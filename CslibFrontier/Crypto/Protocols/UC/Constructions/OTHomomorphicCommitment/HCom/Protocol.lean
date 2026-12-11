/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SetupCheck
public import CslibFrontier.Crypto.Protocols.UC.DynamicMultiSession
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment
public import CslibFrontier.Crypto.Protocols.UC.Functionality.StringOT
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Product

/-!
# Unconditional `fotFixedLen`-Hybrid Protocol for `fHCom 0 cap`

This module defines the unconditional dynamic-SID `fotFixedLen`-hybrid protocol `hComProtocol0 cap`
realizing the unidirectional XOR-homomorphic bit-commitment functionality `fHCom 0 cap` (committer
`0`, verifier `1`, dynamic slot capacity `cap κ`):

1. **Setup (`4 * κ` dynamic sessions of `fotFixedLen (fun κ => cap κ + κ)`):**
   - Committer `0` (`startCommitterSetup`) samples a global difference string `r ∈ {0, 1}^{c + κ}`
     and `4 * κ` mask strings `M_{j,0} ∈ {0, 1}^{c + κ}`, and submits `(M_{j,0}, M_{j,0} ⊕ r)` to
     session `j` of `fotFixedLen`.
   - Verifier `1` (`startVerifierSetup`) samples `Δ ∈ {0, 1}^{4 * κ}` and submits choice bit `Δ[j]`
     to session `j`.
   - Once all `4 * κ` sessions deliver `Q_j = M_{j, Δ[j]}`, verifier `1` (`sendSetupChallenge`)
     samples `κ` uniform challenge vectors `e^{(0)}, …, e^{(κ - 1)} ∈ {0, 1}^c`.
   - Committer `0` (`sendSetupResponse`) opens the `κ` masked linear combinations
     `y_t = r[c + t] ⊕ (e^{(t)} ⬝ᵥ r|_{< c})` with tag vectors
     `T_t[j] = M_{j,0}[c + t] ⊕ (e^{(t)} ⬝ᵥ M_{j,0}|_{< c})`.
   - Verifier `1` (`verifySetup`) checks every `(t, j)` equation and either marks setup passed or
     aborts.
2. **Commit (`sendCommit` / `recvCommit`):** committer publishes `d_{id} = b_{id} ⊕ r[id]`; verifier
   records `d_{id}` once setup has passed.
3. **Linear opening (`sendOpen` / `recvOpen`):** for `ids` whose `d_{id}` have all been published,
   committer sends `(y, T)` with `y = ⨁_{id ∈ ids} b_{id}` and `T[j] = ⨁_{id ∈ ids} M_{j,0}[id]`;
   verifier checks `T[j] = (⨁_{id ∈ ids} Q_j[id]) ⊕ (Δ[j] && (y ⊕ ⨁_{id ∈ ids} d_{id}))` for all
   `j < 4 * κ`, accepting on match and aborting on mismatch.

Honest committer and verifier states (`HComSenderState`, `HComReceiverState`) are strictly isolated
apart from authenticated-channel guards on the network port. Every activation makes at most
`8 * κ + 1` calls (independent of `cap κ`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hComOTLen`, `hComOTCount`: OT string width `cap κ + κ` and session
  count `4 * κ`.
* `Cslib.Crypto.Protocols.UC.HCom.SetupResp`, `HComNetQ`, `HComNetR`, `StringOTPollResult`,
  `HComSenderState`, `HComReceiverState`, `HComHybridState`: wire, network, and party state types.
* `Cslib.Crypto.Protocols.UC.HCom.mkSetupResp`, `checkSetupResp`, `mkOpenTag`, `checkOpenMsg`:
  pure response builders and verification checks.
* `Cslib.Crypto.Protocols.UC.hComHybrid0`, `hComProtocol0`: the `fotFixedLen`-hybrid protocol and
  its `composeDyn` protocol.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.checkSetupResp_honest`, `checkOpenMsg_honest`: exact algebraic
  completeness of honest setup and linear-opening checks.
* `Cslib.Crypto.Protocols.UC.hComHybrid0_polyBounded`, `hComProtocol0_polyBounded`: capacity-
  independent polynomial call-budget bounds (`8 * X + 1` and `8 * X + 2`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.HCom

/-- Fixed string width `cap κ + κ` used in each `fotFixedLen` session for `fHCom`. -/
@[expose] def hComOTLen (cap : ℕ → ℕ) (κ : ℕ) : ℕ :=
  cap κ + κ

/-- Number of dynamic `fotFixedLen` sessions `4 * κ` used in `fHCom` setup. -/
@[expose] def hComOTCount (κ : ℕ) : ℕ :=
  4 * κ

namespace HCom

/-! ### Wire, network, and isolated party state types -/

/-- Committer's setup-check response: `κ` claimed linear-combination bits and `κ` tag vectors of
length `4 * κ`. -/
structure SetupResp : Type where
  /-- Claimed linear combination bits `y_0, …, y_{κ - 1}`. -/
  ys : List Bool
  /-- Tag vectors `T_0, …, T_{κ - 1}`, each of length `4 * κ`. -/
  tags : List (List Bool)
  deriving DecidableEq, Repr

/-- Outer network queries of `hComHybrid0`. -/
inductive HComNetQ : Type
  | startCommitterSetup
  | startVerifierSetup
  | sendSetupChallenge
  | sendSetupResponse (es : List (List Bool))
  | verifySetup (resp : SetupResp)
  | sendCommit (id : ℕ)
  | recvCommit (id : ℕ) (d : Bool)
  | sendOpen (ids : List ℕ)
  | recvOpen (ids : List ℕ) (y : Bool) (tag : List Bool)
  | abort
  deriving DecidableEq, Repr

/-- Outer network replies of `hComHybrid0`. -/
inductive HComNetR : Type
  | challenge (es : Option (List (List Bool)))
  | setupResp (resp : Option SetupResp)
  | commitBit (d : Option Bool)
  | openMsg (msg : Option (Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Result of polling all `4 * κ` dynamic `fotFixedLen` sessions at verifier `1`. -/
inductive StringOTPollResult : Type
  | ready (qs : List (List Bool))
  | aborted
  | pending
  deriving DecidableEq, Repr

/-- Local private state of honest committer `0`. -/
structure HComSenderState : Type where
  /-- Write-once committed bits at slots `id < cap κ`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Linear combinations opened by committer `0`. -/
  opened : List ℕ → Option Bool := fun _ => none
  /-- Setup randomness `(r, M_0)` once `startCommitterSetup` has run. -/
  setup : Option (List Bool × List (List Bool)) := none
  /-- Setup response published on `sendSetupResponse` (write-once). -/
  setupResp : Option SetupResp := none
  /-- Masked commit bits `d_{id}` published on `sendCommit` (write-once). -/
  sentD : ℕ → Option Bool := fun _ => none
  /-- Opening payloads `(y, tag)` published on `sendOpen` (write-once). -/
  sentOpen : List ℕ → Option (Bool × List Bool) := fun _ => none

/-- Local private state of honest verifier `1`. -/
structure HComReceiverState : Type where
  /-- Choice vector `Δ` of length `4 * κ` once `startVerifierSetup` has run. -/
  delta : Option (List Bool) := none
  /-- Collected OT outputs `Q_0, …, Q_{4κ - 1}` and challenge vectors `e^{(0)}, …, e^{(κ - 1)}`. -/
  chal : Option (List (List Bool) × List (List Bool)) := none
  /-- Whether `verifySetup` succeeded. -/
  setupPassed : Bool := false
  /-- Masked commit bits `d_{id}` accepted on `recvCommit` (write-once). -/
  recvD : ℕ → Option Bool := fun _ => none
  /-- Accepted linear openings `ids ↦ y` (write-once). -/
  recvOpen : List ℕ → Option Bool := fun _ => none
  /-- Sticky abort flag. -/
  aborted : Bool := false

/-- Combined state of `hComHybrid0`, pairing isolated committer and verifier states. -/
structure HComHybridState : Type where
  /-- Private state of honest committer `0`. -/
  sender : HComSenderState := {}
  /-- Private state of honest verifier `1`. -/
  receiver : HComReceiverState := {}

/-! ### Sampling helpers, dynamic `fotFixedLen` loops, and pure verification checks -/

/-- Dynamic subroutine party-port specification for `fotFixedLen` sessions indexed by `ℕ`. -/
abbrev StringOTDynSpec : DynSessionCall ℕ 2 (OTInput (List Bool)) → Type :=
  dynPartySpec ℕ 2 (OTInput (List Bool)) (OTOutput (List Bool))

/-- Sample `k` independent uniform `w`-bit lists in `k` oracle calls. -/
@[expose] def sampleBitList : ℕ → ℕ → ProbComp (List (List Bool))
  | 0, _ => pure []
  | k + 1, w => do
    let hd ← uniformBits w
    let tl ← sampleBitList k w
    return hd :: tl

theorem sampleBitList_isQueryBounded : ∀ k w, (sampleBitList k w).IsQueryBounded k
  | 0, _ => OracleComp.IsCostBounded.pure [] 0
  | k + 1, w => by
    rw [sampleBitList, Nat.add_comm]
    exact (uniformBits_isQueryBounded w).bind fun _ =>
      (sampleBitList_isQueryBounded k w).bind_pure

theorem eval_sampleBitList : ∀ k w,
    (sampleBitList k w).eval =
      (PMF.uniformOfFintype (Fin k → BitString w)).map
        (fun f => List.ofFn fun i : Fin k => List.ofFn (f i))
  | 0, w => by
    simp [sampleBitList, PMF.map, Function.comp_def]
  | k + 1, w => by
    simp only [sampleBitList, ProbComp.eval_bind, eval_uniformBits, eval_sampleBitList k w,
      ProbComp.eval_pure, PMF.bind_map, uniformList, Function.comp_def]
    rw [← PMF.uniformOfFintype_map_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => BitString w)),
      PMF.map_comp, ← PMF.uniformOfFintype_prod, PMF.map_bind]
    refine congrArg _ (funext fun hd => ?_)
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, List.ofFn_succ,
      Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

/-- Feed `(m0s[j], m0s[j] ⊕ r)` into dynamic `fotFixedLen` sessions `0, …, k - 1` as sender `0`. -/
@[expose] def sendStringOTLoop (L : ℕ) (r : List Bool) (m0s : List (List Bool)) :
    ℕ → ProbOracleComp StringOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    sendStringOTLoop L r m0s k
    let m0 := m0s.getD k []
    let _ ← ProbOracleComp.query (spec := StringOTDynSpec)
      ⟨k, 0, .send ⟨m0, listXor L [m0, r]⟩⟩
    return ()

/-- Submit choice bits `delta[0], …, delta[k - 1]` to dynamic `fotFixedLen` sessions as party `1`.
-/
@[expose] def chooseStringOTLoop (delta : List Bool) : ℕ → ProbOracleComp StringOTDynSpec Unit
  | 0 => pure ()
  | k + 1 => do
    chooseStringOTLoop delta k
    let _ ← ProbOracleComp.query (spec := StringOTDynSpec)
      ⟨k, 1, .choose (delta.getD k false)⟩
    return ()

/-- Poll dynamic `fotFixedLen` sessions `0, …, k - 1` as party `1`, giving `.aborted` priority over
`.pending`. -/
@[expose] def pollStringOTLoop : ℕ → ProbOracleComp StringOTDynSpec StringOTPollResult
  | 0 => pure (.ready [])
  | k + 1 => do
    let acc ← pollStringOTLoop k
    let o ← ProbOracleComp.query (spec := StringOTDynSpec) ⟨k, 1, .query⟩
    return match acc, o with
      | .aborted, _ => .aborted
      | _, some .aborted => .aborted
      | .ready qs, some (.delivered q) => .ready (qs ++ [q])
      | _, _ => .pending

theorem sendStringOTLoop_isQueryBounded (L : ℕ) (r : List Bool) (m0s : List (List Bool)) :
    ∀ k, OracleComp.IsQueryBounded (sendStringOTLoop L r m0s k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (sendStringOTLoop_isQueryBounded L r m0s k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

theorem chooseStringOTLoop_isQueryBounded (delta : List Bool) :
    ∀ k, OracleComp.IsQueryBounded (chooseStringOTLoop delta k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (chooseStringOTLoop_isQueryBounded delta k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

theorem pollStringOTLoop_isQueryBounded :
    ∀ k, OracleComp.IsQueryBounded (pollStringOTLoop k) k
  | 0 => OracleComp.IsCostBounded.pure _ 0
  | k + 1 => (pollStringOTLoop_isQueryBounded k).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind_pure

/-- Build committer `0`'s setup response `(ys, tags)` from `(r, m0s, es)`. -/
@[expose] def mkSetupResp (c κ : ℕ) (r : List Bool) (m0s es : List (List Bool)) : SetupResp where
  ys := List.ofFn fun t : Fin κ => checkVal c t.val (es.getD t.val []) r
  tags := List.ofFn fun t : Fin κ =>
    List.ofFn fun j : Fin (4 * κ) => checkVal c t.val (es.getD t.val []) (m0s.getD j.val [])

/-- Verifier `1`'s setup consistency check on `resp`. -/
@[expose] def checkSetupResp (c κ : ℕ) (delta : List Bool) (qs es : List (List Bool))
    (resp : SetupResp) : Bool :=
  (List.finRange κ).all fun t =>
    (List.finRange (4 * κ)).all fun j =>
      (resp.tags.getD t.val []).getD j.val false ==
        (checkVal c t.val (es.getD t.val []) (qs.getD j.val []) ^^
          (delta.getD j.val false && resp.ys.getD t.val false))

theorem checkSetupResp_eq_true_iff (c κ : ℕ) (delta : List Bool) (qs es : List (List Bool))
    (resp : SetupResp) :
    checkSetupResp c κ delta qs es resp = true ↔
      ∀ (t : Fin κ) (j : Fin (4 * κ)),
        (resp.tags.getD t.val []).getD j.val false =
          (checkVal c t.val (es.getD t.val []) (qs.getD j.val []) ^^
            (delta.getD j.val false && resp.ys.getD t.val false)) := by
  simp [checkSetupResp, List.all_eq_true, List.mem_finRange]

/-- Honest setup consistency completeness: `mkSetupResp` always passes `checkSetupResp`. -/
theorem checkSetupResp_honest {c κ : ℕ} {delta r : List Bool} {m0s qs es : List (List Bool)}
    (hr : r.length = c + κ)
    (hm : ∀ j : Fin (4 * κ), (m0s.getD j.val []).length = c + κ)
    (hq : ∀ j : Fin (4 * κ),
      qs.getD j.val [] =
        if delta.getD j.val false then listXor (c + κ) [m0s.getD j.val [], r]
        else m0s.getD j.val []) :
    checkSetupResp c κ delta qs es (mkSetupResp c κ r m0s es) = true := by
  rw [checkSetupResp_eq_true_iff]
  intro t j
  have htag : ((mkSetupResp c κ r m0s es).tags.getD t.val []).getD j.val false =
      checkVal c t.val (es.getD t.val []) (m0s.getD j.val []) := by
    simp [mkSetupResp, List.getD_eq_getElem?_getD, t.isLt, j.isLt]
  have hy : (mkSetupResp c κ r m0s es).ys.getD t.val false =
      checkVal c t.val (es.getD t.val []) r := by
    simp [mkSetupResp, List.getD_eq_getElem?_getD, t.isLt]
  have hdiff : listXor (c + κ) [m0s.getD j.val [], listXor (c + κ) [m0s.getD j.val [], r]] = r :=
    listXor_pair_self_left_of_length (m0s.getD j.val []) hr
  have _ := hm j
  rw [htag, hy, hq j, checkVal_select t.isLt, hdiff]
  cases checkVal c t.val (es.getD t.val []) (m0s.getD j.val []) <;>
    cases delta.getD j.val false <;> cases checkVal c t.val (es.getD t.val []) r <;> rfl

/-- Build committer `0`'s opening tag vector `T[j] = ⨁_{id ∈ ids} M_{j,0}[id]`. -/
@[expose] def mkOpenTag (κ : ℕ) (m0s : List (List Bool)) (ids : List ℕ) : List Bool :=
  List.ofFn fun j : Fin (4 * κ) => xorList (m0s.getD j.val []) ids

/-- Verifier `1`'s opening check on `(ids, y, tag)`. -/
@[expose] def checkOpenMsg (κ : ℕ) (delta : List Bool) (qs : List (List Bool))
    (recvD : ℕ → Option Bool) (ids : List ℕ) (y : Bool) (tag : List Bool) : Bool :=
  (List.finRange (4 * κ)).all fun j =>
    tag.getD j.val false ==
      (xorList (qs.getD j.val []) ids ^^
        (delta.getD j.val false && (y ^^ xorBits recvD ids)))

theorem checkOpenMsg_eq_true_iff (κ : ℕ) (delta : List Bool) (qs : List (List Bool))
    (recvD : ℕ → Option Bool) (ids : List ℕ) (y : Bool) (tag : List Bool) :
    checkOpenMsg κ delta qs recvD ids y tag = true ↔
      ∀ j : Fin (4 * κ),
        tag.getD j.val false =
          (xorList (qs.getD j.val []) ids ^^
            (delta.getD j.val false && (y ^^ xorBits recvD ids))) := by
  simp [checkOpenMsg, List.all_eq_true, List.mem_finRange]

/-- Honest linear-opening completeness: `mkOpenTag` with `y = xorBits bits ids` always passes
`checkOpenMsg`. -/
theorem checkOpenMsg_honest {c κ : ℕ} {delta r : List Bool} {m0s qs : List (List Bool)}
    {bits recvD : ℕ → Option Bool} {ids : List ℕ}
    (hr : r.length = c + κ)
    (hids : ∀ id ∈ ids, id < c)
    (hd : ∀ id ∈ ids, recvD id = some ((bits id).getD false ^^ r.getD id false))
    (hq : ∀ j : Fin (4 * κ),
      qs.getD j.val [] =
        if delta.getD j.val false then listXor (c + κ) [m0s.getD j.val [], r]
        else m0s.getD j.val []) :
    checkOpenMsg κ delta qs recvD ids (xorBits bits ids) (mkOpenTag κ m0s ids) = true := by
  have hxorD : xorBits recvD ids = (xorBits bits ids ^^ xorList r ids) := by
    induction ids with
    | nil => rfl
    | cons id rest ih =>
      have h1 := hd id (List.mem_cons_self ..)
      have h2 := ih (fun x hx => hids x (List.mem_cons_of_mem _ hx))
        (fun x hx => hd x (List.mem_cons_of_mem _ hx))
      have hxb1 : xorBits recvD (id :: rest) = ((recvD id).getD false ^^ xorBits recvD rest) := by
        simpa [xorBits] using xorBits_append recvD [id] rest
      have hxb2 : xorBits bits (id :: rest) = ((bits id).getD false ^^ xorBits bits rest) := by
        simpa [xorBits] using xorBits_append bits [id] rest
      rw [hxb1, hxb2, xorList_cons, h1, h2]
      cases (bits id).getD false <;> cases r.getD id false <;>
        cases xorBits bits rest <;> cases xorList r rest <;> rfl
  rw [checkOpenMsg_eq_true_iff]
  intro j
  have htag : (mkOpenTag κ m0s ids).getD j.val false = xorList (m0s.getD j.val []) ids := by
    simp [mkOpenTag, List.getD_eq_getElem?_getD, j.isLt]
  have hidsL : ∀ id ∈ ids, id < c + κ := fun id hid => Nat.lt_of_lt_of_le (hids id hid)
    (Nat.le_add_right c κ)
  have hdiff : listXor (c + κ) [m0s.getD j.val [], listXor (c + κ) [m0s.getD j.val [], r]] = r :=
    listXor_pair_self_left_of_length (m0s.getD j.val []) hr
  rw [htag, hq j, xorList_select (L := c + κ) _ _ _ hidsL, hdiff, hxorD]
  cases xorList (m0s.getD j.val []) ids <;> cases delta.getD j.val false <;>
    cases xorList r ids <;> cases xorBits bits ids <;> rfl

end HCom

/-! ### Hybrid protocol `hComHybrid0` and composed protocol `hComProtocol0` -/

/-- Dynamic-SID `fotFixedLen`-hybrid protocol realizing `fHCom 0 cap` (committer `0`, verifier `1`).
-/
@[expose] def hComHybrid0 (cap : ℕ → ℕ) :
    DynHybridProtocol ℕ 2 HComInput HComOutput HComNetQ HComNetR
      (OTInput (List Bool)) (OTOutput (List Bool)) :=
  fun κ C =>
    let c := cap κ
    let m := hComOTCount κ
    let L := hComOTLen cap κ
    { State := HComHybridState
      init := pure {}
      handle q s :=
        match q with
        | .inl (i, x) =>
          if i = 0 then
            if (0 : Fin 2) ∈ C then pure (none, s)
            else match x with
              | .commit id b =>
                if id < c && (s.sender.bits id).isNone then
                  pure (none, { s with sender :=
                    { s.sender with bits := Function.update s.sender.bits id (some b) } })
                else pure (none, s)
              | .openLin ids =>
                if ids.all (fun id => (s.sender.bits id).isSome) then
                  pure (none, { s with sender :=
                    { s.sender with
                      opened := Function.update s.sender.opened ids
                        (some (xorBits s.sender.bits ids)) } })
                else pure (none, s)
              | .queryCommit _ | .queryOpen _ => pure (none, s)
          else
            if (1 : Fin 2) ∈ C then pure (none, s)
            else match x with
              | .queryCommit id =>
                pure (if (s.receiver.recvD id).isSome then some (.committed id)
                  else if s.receiver.aborted then some .aborted else none, s)
              | .queryOpen ids =>
                pure (match s.receiver.recvOpen ids with
                  | some y => some (.openedLin ids y)
                  | none => if s.receiver.aborted then some .aborted else none, s)
              | .commit _ _ | .openLin _ => pure (none, s)
        | .inr .startCommitterSetup =>
          if (0 : Fin 2) ∈ C || s.sender.setup.isSome then pure (.ack, s)
          else do
            let r ← ProbOracleComp.sample (uniformBits L)
            let m0s ← ProbOracleComp.sample (sampleBitList m L)
            sendStringOTLoop L r m0s m
            return (.ack, { s with sender := { s.sender with setup := some (r, m0s) } })
        | .inr .startVerifierSetup =>
          if (1 : Fin 2) ∈ C || s.receiver.delta.isSome then pure (.ack, s)
          else do
            let delta ← ProbOracleComp.sample (uniformBits m)
            chooseStringOTLoop delta m
            return (.ack, { s with receiver := { s.receiver with delta := some delta } })
        | .inr .sendSetupChallenge =>
          if (1 : Fin 2) ∈ C then pure (.challenge none, s)
          else match s.receiver.chal with
            | some (_, es) => pure (.challenge (some es), s)
            | none =>
              if s.receiver.aborted || s.receiver.delta.isNone then pure (.challenge none, s)
              else do
                match ← pollStringOTLoop m with
                | .ready qs =>
                  let es ← ProbOracleComp.sample (sampleBitList κ c)
                  return (.challenge (some es),
                    { s with receiver := { s.receiver with chal := some (qs, es) } })
                | .aborted =>
                  return (.challenge none,
                    { s with receiver := { s.receiver with aborted := true } })
                | .pending => return (.challenge none, s)
        | .inr (.sendSetupResponse es) =>
          if (0 : Fin 2) ∈ C then pure (.setupResp none, s)
          else match s.sender.setupResp with
            | some resp => pure (.setupResp (some resp), s)
            | none =>
              let authOk := if (1 : Fin 2) ∈ C then true
                else match s.receiver.chal with | some (_, es') => es == es' | none => false
              match s.sender.setup with
              | some (r, m0s) =>
                if authOk && es.length == κ then
                  let resp := mkSetupResp c κ r m0s es
                  pure (.setupResp (some resp),
                    { s with sender := { s.sender with setupResp := some resp } })
                else pure (.setupResp none, s)
              | none => pure (.setupResp none, s)
        | .inr (.verifySetup resp) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || s.receiver.setupPassed then pure (.ack, s)
          else match s.receiver.delta, s.receiver.chal with
            | some delta, some (qs, es) =>
              let authOk := if (0 : Fin 2) ∈ C then true else s.sender.setupResp == some resp
              if !authOk then pure (.ack, s)
              else if checkSetupResp c κ delta qs es resp then
                pure (.ack, { s with receiver := { s.receiver with setupPassed := true } })
              else
                pure (.ack, { s with receiver := { s.receiver with aborted := true } })
            | _, _ => pure (.ack, s)
        | .inr (.sendCommit id) =>
          if (0 : Fin 2) ∈ C then pure (.commitBit none, s)
          else match s.sender.sentD id with
            | some d => pure (.commitBit (some d), s)
            | none =>
              match s.sender.setup, s.sender.bits id with
              | some (r, _), some b =>
                let d := b ^^ r.getD id false
                pure (.commitBit (some d), { s with sender :=
                  { s.sender with sentD := Function.update s.sender.sentD id (some d) } })
              | _, _ => pure (.commitBit none, s)
        | .inr (.recvCommit id d) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
              !(id < c) || (s.receiver.recvD id).isSome then pure (.ack, s)
          else
            let authOk := if (0 : Fin 2) ∈ C then true else s.sender.sentD id == some d
            if authOk then
              pure (.ack, { s with receiver :=
                { s.receiver with recvD := Function.update s.receiver.recvD id (some d) } })
            else pure (.ack, s)
        | .inr (.sendOpen ids) =>
          if (0 : Fin 2) ∈ C then pure (.openMsg none, s)
          else match s.sender.sentOpen ids with
            | some msg => pure (.openMsg (some msg), s)
            | none =>
              match s.sender.setup, s.sender.opened ids with
              | some (_, m0s), some y =>
                if ids.all (fun id => (s.sender.sentD id).isSome) then
                  let tag := mkOpenTag κ m0s ids
                  pure (.openMsg (some (y, tag)), { s with sender :=
                    { s.sender with
                      sentOpen := Function.update s.sender.sentOpen ids (some (y, tag)) } })
                else pure (.openMsg none, s)
              | _, _ => pure (.openMsg none, s)
        | .inr (.recvOpen ids y tag) =>
          if (1 : Fin 2) ∈ C || s.receiver.aborted || !s.receiver.setupPassed ||
              (s.receiver.recvOpen ids).isSome ||
              !ids.all (fun id => (s.receiver.recvD id).isSome) then pure (.ack, s)
          else match s.receiver.delta, s.receiver.chal with
            | some delta, some (qs, _) =>
              let authOk := if (0 : Fin 2) ∈ C then true
                else s.sender.sentOpen ids == some (y, tag)
              if !authOk then pure (.ack, s)
              else if checkOpenMsg κ delta qs s.receiver.recvD ids y tag then
                pure (.ack, { s with receiver :=
                  { s.receiver with
                    recvOpen := Function.update s.receiver.recvOpen ids (some y) } })
              else
                pure (.ack, { s with receiver := { s.receiver with aborted := true } })
            | _, _ => pure (.ack, s)
        | .inr .abort =>
          if (1 : Fin 2) ∈ C then pure (.ack, s)
          else pure (.ack, { s with receiver := { s.receiver with aborted := true } }) }

/-- Composed `fotFixedLen`-hybrid protocol realizing `fHCom 0 cap`. -/
abbrev hComProtocol0 (cap : ℕ → ℕ) :=
  composeDyn (hComHybrid0 cap) (fotFixedLen (hComOTLen cap)).toProtocol

/-! ### Capacity-independent polynomial call-budget bounds -/

private theorem qb_ite_pure {ι α : Type} {I : ι → Type} {n : ℕ} {c : Prop} [Decidable c]
    {a b : ProbOracleComp I α} (ha : OracleComp.IsQueryBounded a n)
    (hb : OracleComp.IsQueryBounded b n) : OracleComp.IsQueryBounded (if c then a else b) n := by
  by_cases h : c
  · simpa only [h, ↓reduceIte] using ha
  · simpa only [h, ↓reduceIte] using hb

private theorem hComHybrid0_net_isQueryBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : HComNetQ) (s : HComHybridState) :
    OracleComp.IsQueryBounded (((hComHybrid0 cap κ C).handle (.inr nq)).run s) (8 * κ + 1) := by
  have hp : ∀ {α : Type} (x : α),
      OracleComp.IsQueryBounded (pure x : ProbOracleComp StringOTDynSpec α) (8 * κ + 1) :=
    fun x => OracleComp.IsCostBounded.pure x _
  dsimp only [hComHybrid0, StateT.run, hComOTCount, hComOTLen]
  cases nq with
  | startCommitterSetup =>
    refine qb_ite_pure (hp _) ?_
    exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
      (Machine.isQueryBounded_sample (sampleBitList_isQueryBounded (4 * κ) _)).bind fun _ =>
        (sendStringOTLoop_isQueryBounded _ _ _ (4 * κ)).bind_pure).mono (by omega)
  | startVerifierSetup =>
    refine qb_ite_pure (hp _) ?_
    exact ((Machine.isQueryBounded_sample (uniformBits_isQueryBounded _)).bind fun _ =>
      (chooseStringOTLoop_isQueryBounded _ (4 * κ)).bind_pure).mono (by omega)
  | sendSetupChallenge =>
    refine qb_ite_pure (hp _) ?_
    cases s.receiver.chal with
    | some _ => exact hp _
    | none =>
      refine qb_ite_pure (hp _) ?_
      refine ((pollStringOTLoop_isQueryBounded (4 * κ)).bind (m := κ) fun res => ?_).mono (by omega)
      cases res with
      | ready _ =>
        exact (Machine.isQueryBounded_sample (sampleBitList_isQueryBounded κ _)).bind_pure
      | aborted | pending => exact OracleComp.IsCostBounded.pure _ κ
  | sendSetupResponse _ =>
    refine qb_ite_pure (hp _) ?_
    cases s.sender.setupResp with
    | some _ => exact hp _
    | none =>
      cases s.sender.setup with
      | none => exact hp _
      | some _ => exact qb_ite_pure (hp _) (hp _)
  | verifySetup _ =>
    refine qb_ite_pure (hp _) ?_
    cases s.receiver.delta with
    | none => exact hp _
    | some _ =>
      cases s.receiver.chal with
      | none => exact hp _
      | some _ => exact qb_ite_pure (hp _) (qb_ite_pure (hp _) (hp _))
  | sendCommit id =>
    refine qb_ite_pure (hp _) ?_
    cases s.sender.sentD id with
    | some _ => exact hp _
    | none =>
      cases s.sender.setup <;> cases s.sender.bits id <;> exact hp _
  | recvCommit _ _ =>
    exact qb_ite_pure (hp _) (qb_ite_pure (hp _) (hp _))
  | sendOpen ids =>
    refine qb_ite_pure (hp _) ?_
    cases s.sender.sentOpen ids with
    | some _ => exact hp _
    | none =>
      cases s.sender.setup <;> cases s.sender.opened ids <;>
        first | exact hp _ | exact qb_ite_pure (hp _) (hp _)
  | recvOpen _ _ _ =>
    refine qb_ite_pure (hp _) ?_
    cases s.receiver.delta with
    | none => exact hp _
    | some _ =>
      cases s.receiver.chal with
      | none => exact hp _
      | some _ => exact qb_ite_pure (hp _) (qb_ite_pure (hp _) (hp _))
  | abort =>
    exact qb_ite_pure (hp _) (hp _)

/-- Every activation of `hComHybrid0 cap` makes at most `8 * κ + 1` calls (independent of `cap`).
-/
theorem hComHybrid0_polyBounded (cap : ℕ → ℕ) :
    (hComHybrid0 cap).PolyBounded (8 * Polynomial.X + 1) := fun κ C => by
  have hev : (8 * Polynomial.X + 1 : Polynomial ℕ).eval κ = 8 * κ + 1 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
  rw [hev]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | nq
  · dsimp only [hComHybrid0, StateT.run]
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h0, ↓reduceIte]
        cases x <;> dsimp only <;>
          first | exact OracleComp.IsCostBounded.pure _ _
                | exact qb_ite_pure (OracleComp.IsCostBounded.pure _ _)
                    (OracleComp.IsCostBounded.pure _ _)
    · simp only [hi, ↓reduceIte]
      by_cases h1 : (1 : Fin 2) ∈ C
      · simp only [h1, ↓reduceIte]; exact OracleComp.IsCostBounded.pure _ _
      · simp only [h1, ↓reduceIte]
        cases x <;> exact OracleComp.IsCostBounded.pure _ _
  · exact hComHybrid0_net_isQueryBounded cap κ C nq s

/-- `hComProtocol0 cap` has capacity-independent polynomial call budget `8 * X + 2`. -/
theorem hComProtocol0_polyBounded (cap : ℕ → ℕ) :
    (hComProtocol0 cap).PolyBounded (8 * Polynomial.X + 2) :=
  (composeDyn_polyBounded (hComHybrid0_polyBounded cap)
      (fotFixedLen_polyBounded (hComOTLen cap))).mono fun κ => by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero, Polynomial.eval_ofNat]
    omega

end Cslib.Crypto.Protocols.UC
