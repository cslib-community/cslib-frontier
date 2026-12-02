/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Ideal UC Concurrent Prover-Anonymous NIZK Functionality (`fnizk`)

This module defines an `(n + 1)`-party concurrent, handle-indexed, prover-anonymous ideal
non-interactive zero-knowledge functionality `fnizk` for the pull-based, static-corruption UC
execution model of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, inspired by multi-instance
simulation-extractable $\mathcal{F}_{\mathrm{NIZK}}$ (Groth–Ostrovsky–Sahai) in pull-port form,
together with ledger invariants, completed-but-unread persistence, party-identity equivariance,
total binary `WordPort` codecs, and a uniform strict-PPT certificate (`fnizk_isPPT`).

Any party `i : Fin (n + 1)` may concurrently submit `prove stmt wit` (checking `R κ stmt wit = true`
and polynomial length bounds while hiding `wit` from the adversary, receiving a fresh handle
`proveHandle h`) and `verify stmt proof` (receiving a fresh handle `verifyHandle h`). Each request
is stored in a handle-indexed queue tagged with its submitting `owner : Fin (n + 1)`, so concurrent
submissions never block one another and unread completed results persist across arbitrary
interleaved party inputs and backdoor queries (`NIZKState.delivered_prove_onInput`,
`NIZKState.delivered_prove_onBackdoor`, `NIZKState.settled_verify_onInput`,
`NIZKState.settled_verify_onBackdoor`).

Party indices are stripped from the backdoor interface (`NIZKBackR` does not even mention `n`):
`NIZKBackQ.poll` exposes only anonymous `(h, stmt)` and `(h, stmt, proof)` entries, while
`pollProof h` and `pollVerify h` remain strictly owner-gated. Consequently, backdoor observations
are invariant under arbitrary party relabelings (`fnizkOnBackdoor_mapClients`) and all party ports
are equivariant under party permutations (`fnizkOnInput_client_mapClients`). The NIZK backdoor adds
no submitting-party index. A spend construction must separately account for its public statement,
routing, and schedule.

Verification verdicts follow the three-rule $\mathcal{F}_{\mathrm{NIZK}}$ law
(`NIZKState.verdict`) over a shared `(stmt, proof)` verdict ledger (protocols requiring separate
instances or contexts domain-separate statements):

1. *completeness*: if `(proof, stmt)` was delivered via `deliverProof`, accept;
2. *consistency*: if `(stmt, proof)` was already verified, repeat the recorded verdict;
3. *extractability (soundness)*: otherwise accept iff the simulator supplies `some w` with
   `w.length ≤ witBound κ` and `R κ stmt w = true`.

Mirroring `SigState.acceptsSig` in `CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`,
`NIZKState.acceptsProof` refuses to deliver a proof `(stmt, proof)` previously rejected in
`verifyTable`. `NIZKState.Inv.extractable_of_verdict_true` is an ideal witness-existence guarantee
under `NIZKState.Inv` (not an executable extractor construction).

`fnizk_polyBounded` certifies zero outgoing oracle calls per activation. `fnizk_isPPT` certifies
fixed-party-count, per-activation strict-PPT word execution and additive canonical-state growth
(`12 * req.length + 8 * n + 16`), not a state-independent `Machine.IsReplyBounded` or unrestricted
ideal-side `ReplyCap`: `NIZKBackQ.poll` returns all pending prove and verify entries, whose lengths
grow with the number of admitted requests, so a consuming construction must separately prove an
execution-level `ReplyCap` from its activation-count and message-length bounds.

## Encoding layout

* `nizkInputPort`: right-nested sum `(List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ`
  for `NIZKInput` and `ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool` for `NIZKOutput`, with binary `encNat` handles.
* `nizkBackPort`: right-nested sum `Unit ⊕ (ℕ × List Bool) ⊕ (ℕ × Option (List Bool))` for
  `NIZKBackQ` and `(List (ℕ × List Bool) × List (ℕ × List Bool × List Bool)) ⊕ Unit` for
  `NIZKBackR`, with binary `encNat` handles.
* Private state codec: `NIZKProveEntry n` stores `(owner : encFinEnum, phase : encSum encBits
  encBits)` and `NIZKVerifyEntry n` stores `(owner : encFinEnum, phase : encSum (encProd encBits
  encBits) encBool)`. In `NIZKState n`, `proveEntries`, `verifyEntries`, and `accepted` are framed
  and `verifyTable` is last (unframed). Moving `stmt` out of `pending` into `accepted` on
  `deliverProof` cancels `4 * stmt.length` exactly, and dropping `(stmt, proof)` on `deliverVerify`
  releases `8 * stmt.length + 4 * proof.length` against at most `4 * stmt.length + 2 * proof.length
  + 9` added to `verifyTable`, giving zero state-dependent bit growth on every transition.

## Main definitions

* `Cslib.Crypto.Protocols.UC.NIZKInput`, `Cslib.Crypto.Protocols.UC.NIZKOutput`,
  `Cslib.Crypto.Protocols.UC.NIZKBackQ`, `Cslib.Crypto.Protocols.UC.NIZKBackR`: typed ports.
* `Cslib.Crypto.Protocols.UC.NIZKProvePhase`, `Cslib.Crypto.Protocols.UC.NIZKProveEntry`,
  `Cslib.Crypto.Protocols.UC.NIZKVerifyPhase`, `Cslib.Crypto.Protocols.UC.NIZKVerifyEntry`,
  `Cslib.Crypto.Protocols.UC.NIZKState`: handle-indexed queue records and state.
* `Cslib.Crypto.Protocols.UC.NIZKState.mapClients`,
  `Cslib.Crypto.Protocols.UC.NIZKState.pendingProves`,
  `Cslib.Crypto.Protocols.UC.NIZKState.pendingVerifies`,
  `Cslib.Crypto.Protocols.UC.NIZKState.lookupVerify`,
  `Cslib.Crypto.Protocols.UC.NIZKState.acceptsProof`,
  `Cslib.Crypto.Protocols.UC.NIZKState.verdict`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Settled`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv`: views, verification rules, and invariant.
* `Cslib.Crypto.Protocols.UC.fnizkOnInput`, `Cslib.Crypto.Protocols.UC.fnizkOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.fnizk`: deterministic transitions and ideal functionality.
* `Cslib.Crypto.Protocols.UC.nizkInputPort`, `Cslib.Crypto.Protocols.UC.nizkPartyPort`,
  `Cslib.Crypto.Protocols.UC.nizkBackPort`: total binary word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.fnizk_polyBounded`: zero oracle call budget per activation.
* `Cslib.Crypto.Protocols.UC.NIZKState.inv_init`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.onBackdoor`: invariant preservation.
* `Cslib.Crypto.Protocols.UC.NIZKState.verdict_of_accepted`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.verdict_of_settled`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.Inv.extractable_of_verdict_true`: completeness,
  consistency, and ideal witness existence.
* `Cslib.Crypto.Protocols.UC.NIZKState.delivered_prove_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.delivered_prove_onBackdoor`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_verify_onInput`,
  `Cslib.Crypto.Protocols.UC.NIZKState.settled_verify_onBackdoor`: completed-but-unread
  persistence across concurrent inputs and backdoor queries.
* `Cslib.Crypto.Protocols.UC.fnizkOnBackdoor_mapClients`,
  `Cslib.Crypto.Protocols.UC.fnizkOnInput_client_mapClients`: backdoor party-identity independence
  and permutation equivariance.
* `Cslib.Crypto.Protocols.UC.fnizk_isPPT`: uniform strict-PPT certificate for `fnizk`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and delayed
  output conventions.
* J. Groth, R. Ostrovsky, and A. Sahai, *Perfect Non-interactive Zero Knowledge for NP*,
  EUROCRYPT 2006 / J. ACM 59(3), 2012: multi-instance $\mathcal{F}_{\mathrm{NIZK}}$ (the
  handle-indexed, prover-anonymous pull-port variant here is a library construction).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fnizk`: any party may submit `prove stmt wit` (receiving a prove handle),
poll a delivered proof by handle (`pollProof h`), submit `verify stmt proof` (receiving a verify
handle), or poll a settled verification verdict by handle (`pollVerify h`). -/
inductive NIZKInput : Type
  | prove (stmt wit : List Bool)
  | pollProof (h : ℕ)
  | verify (stmt proof : List Bool)
  | pollVerify (h : ℕ)
  deriving DecidableEq, Repr

/-- Party outputs of `fnizk`: a freshly assigned prove handle (`proveHandle h`), a delivered proof
(`proof π`), a freshly assigned verify handle (`verifyHandle h`), or a verification verdict
(`verified ok`). -/
inductive NIZKOutput : Type
  | proveHandle (h : ℕ)
  | proof (π : List Bool)
  | verifyHandle (h : ℕ)
  | verified (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries to `fnizk`: poll all pending anonymous prove and verify requests (`poll`),
deliver a proof for pending prove handle `h` (`deliverProof h proof`), or settle pending verify
handle `h` with an optional extracted witness (`deliverVerify h wit?`). -/
inductive NIZKBackQ : Type
  | poll
  | deliverProof (h : ℕ) (proof : List Bool)
  | deliverVerify (h : ℕ) (wit? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies of `fnizk`: pending anonymous prove requests `(h, stmt)` (stripping both
witnesses and prover party indices) and pending anonymous verify requests `(h, stmt, proof)`
(stripping verifier party indices), or an acknowledgement. -/
inductive NIZKBackR : Type
  | pending (proveReqs : List (ℕ × List Bool))
      (verifyReqs : List (ℕ × List Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Lifecycle phase of a handle-indexed proving request. Dropping `stmt` upon delivery releases its
encoded bits inside `NIZKState.proveEntries` as `(proof, stmt)` enters `NIZKState.accepted`. -/
inductive NIZKProvePhase : Type
  | pending (stmt : List Bool)
  | delivered (proof : List Bool)
  deriving DecidableEq, Repr

/-- Proving request record stored at handle index `h` of `NIZKState.proveEntries`. -/
structure NIZKProveEntry (n : ℕ) : Type where
  /-- Submitting prover index (hidden from the backdoor, enforced on `pollProof`). -/
  owner : Fin (n + 1)
  /-- Lifecycle phase (`pending stmt` until delivery, then `delivered proof`). -/
  phase : NIZKProvePhase
  deriving DecidableEq, Repr

/-- Lifecycle phase of a handle-indexed verification request. Dropping `(stmt, proof)` upon
settlement releases their encoded bits inside `NIZKState.verifyEntries` to pay for insertion into
`NIZKState.verifyTable`. -/
inductive NIZKVerifyPhase : Type
  | pending (stmt proof : List Bool)
  | settled (ok : Bool)
  deriving DecidableEq, Repr

/-- Verification request record stored at handle index `h` of `NIZKState.verifyEntries`. -/
structure NIZKVerifyEntry (n : ℕ) : Type where
  /-- Submitting verifier index (hidden from the backdoor, enforced on `pollVerify`). -/
  owner : Fin (n + 1)
  /-- Lifecycle phase (`pending stmt proof` until settlement, then `settled ok`). -/
  phase : NIZKVerifyPhase
  deriving DecidableEq, Repr

/-- Private state of `fnizk`. Prove and verify handles are stored oldest-first so handle `h` is
index `h`. Field ordering aligns framing weights so settling entries into `accepted` or
`verifyTable` adds no state-dependent length. -/
structure NIZKState (n : ℕ) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Proving request records indexed by prove handle `h : ℕ`. -/
  proveEntries : List (NIZKProveEntry n) := []
  /-- Verification request records indexed by verify handle `h : ℕ`. -/
  verifyEntries : List (NIZKVerifyEntry n) := []
  /-- Delivered proofs stored as `(proof, stmt)`, newest first. -/
  accepted : List (List Bool × List Bool) := []
  /-- Recorded verification verdicts `(ok, stmt, proof)`, newest first. Last field (unframed). -/
  verifyTable : List (Bool × List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Views, ledger lookups, and three-rule verification -/

/-- Relabel party indices across all prove and verify entries of a `NIZKState`. -/
@[expose] def NIZKState.mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) (s : NIZKState n) :
    NIZKState n :=
  { s with
    proveEntries := s.proveEntries.map fun e => { e with owner := f e.owner }
    verifyEntries := s.verifyEntries.map fun e => { e with owner := f e.owner } }

/-- Pending anonymous proving requests `(h, stmt)` visible on the backdoor (no prover IDs). -/
@[expose] def NIZKState.pendingProves {n : ℕ} (s : NIZKState n) : List (ℕ × List Bool) :=
  s.proveEntries.zipIdx.filterMap fun p =>
    match p.1.phase with
    | .pending stmt => some (p.2, stmt)
    | .delivered _ => none

/-- Pending anonymous verification requests `(h, stmt, proof)` visible on the backdoor
(no verifier IDs). -/
@[expose] def NIZKState.pendingVerifies {n : ℕ} (s : NIZKState n) :
    List (ℕ × List Bool × List Bool) :=
  s.verifyEntries.zipIdx.filterMap fun p =>
    match p.1.phase with
    | .pending stmt proof => some (p.2, stmt, proof)
    | .settled _ => none

/-- The newest recorded verdict for `(stmt, proof)` in a verification table `tbl`, if any. -/
@[expose] def NIZKState.lookupVerify :
    List (Bool × List Bool × List Bool) → List Bool → List Bool → Option Bool
  | [], _, _ => none
  | (ok, stmt₀, proof₀) :: tbl, stmt, proof =>
    if stmt₀ == stmt && proof₀ == proof then some ok else NIZKState.lookupVerify tbl stmt proof

/-- Guard on `deliverProof`: `proof` fits within `proofBound` and `(stmt, proof)` was not
previously rejected in `verifyTable`. -/
@[expose] def NIZKState.acceptsProof {n : ℕ} (proofBound : ℕ → ℕ) (s : NIZKState n)
    (stmt proof : List Bool) : Bool :=
  decide (proof.length ≤ proofBound s.secParam) &&
    (NIZKState.lookupVerify s.verifyTable stmt proof != some false)

/-- Three-rule $\mathcal{F}_{\mathrm{NIZK}}$ verdict on `(stmt, proof)` with optional extracted
witness `wit?`: completeness (`accepted`), consistency (`verifyTable`), then extractability
(`R s.secParam stmt w = true` with `w.length ≤ witBound s.secParam`). -/
@[expose] def NIZKState.verdict {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (s : NIZKState n) (stmt proof : List Bool) (wit? : Option (List Bool)) :
    Bool × List (Bool × List Bool × List Bool) :=
  if s.accepted.any fun p => p.1 == proof && p.2 == stmt then (true, s.verifyTable)
  else match NIZKState.lookupVerify s.verifyTable stmt proof with
    | some recorded => (recorded, s.verifyTable)
    | none =>
      let ok := match wit? with
        | some w => decide (w.length ≤ witBound s.secParam) && R s.secParam stmt w
        | none => false
      (ok, (ok, stmt, proof) :: s.verifyTable)

/-! ### Transitions and functionality -/

/-- Deterministic party-port step of `fnizk`. Any party `i` may submit `prove stmt wit`
(receiving `proveHandle h`) or `verify stmt proof` (receiving `verifyHandle h`), and read its own
settled results via `pollProof h` or `pollVerify h`. -/
@[expose] def fnizkOnInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (i : Fin (n + 1)) (x : NIZKInput) (s : NIZKState n) :
    Option NIZKOutput × NIZKState n :=
  match x with
  | .prove stmt wit =>
    if decide (stmt.length ≤ stmtBound s.secParam) &&
        decide (wit.length ≤ witBound s.secParam) && R s.secParam stmt wit then
      (some (.proveHandle s.proveEntries.length),
        { s with proveEntries := s.proveEntries ++ [{ owner := i, phase := .pending stmt }] })
    else (none, s)
  | .pollProof h =>
    match s.proveEntries[h]? with
    | some e =>
      if e.owner == i then
        match e.phase with
        | .delivered π => (some (.proof π), s)
        | .pending _ => (none, s)
      else (none, s)
    | none => (none, s)
  | .verify stmt proof =>
    if decide (stmt.length ≤ stmtBound s.secParam) &&
        decide (proof.length ≤ proofBound s.secParam) then
      (some (.verifyHandle s.verifyEntries.length),
        { s with verifyEntries :=
            s.verifyEntries ++ [{ owner := i, phase := .pending stmt proof }] })
    else (none, s)
  | .pollVerify h =>
    match s.verifyEntries[h]? with
    | some e =>
      if e.owner == i then
        match e.phase with
        | .settled ok => (some (.verified ok), s)
        | .pending _ _ => (none, s)
      else (none, s)
    | none => (none, s)

/-- Deterministic backdoor step of `fnizk`. `poll` exposes only anonymous pending handles and
public statements/proofs (never witnesses or party indices). `deliverProof h pf` settles pending
prove handle `h` if `s.acceptsProof proofBound stmt pf`, and `deliverVerify h wit?` settles
pending verify handle `h` via `NIZKState.verdict`. -/
@[expose] def fnizkOnBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (q : NIZKBackQ) (s : NIZKState n) :
    NIZKBackR × NIZKState n :=
  match q with
  | .poll => (.pending s.pendingProves s.pendingVerifies, s)
  | .deliverProof h pf =>
    match s.proveEntries[h]? with
    | some e =>
      match e.phase with
      | .pending stmt =>
        if s.acceptsProof proofBound stmt pf then
          (.ack, { s with
            proveEntries := s.proveEntries.set h { e with phase := .delivered pf }
            accepted := (pf, stmt) :: s.accepted })
        else (.ack, s)
      | .delivered _ => (.ack, s)
    | none => (.ack, s)
  | .deliverVerify h wit? =>
    match s.verifyEntries[h]? with
    | some e =>
      match e.phase with
      | .pending stmt proof =>
        let res := s.verdict R witBound stmt proof wit?
        (.ack, { s with
          verifyEntries := s.verifyEntries.set h { e with phase := .settled res.1 }
          verifyTable := res.2 })
      | .settled _ => (.ack, s)
    | none => (.ack, s)

/-- Ideal `(n + 1)`-party concurrent, prover-anonymous NIZK functionality `fnizk` for a binary-word
NP relation `R` with length bounds `stmtBound`, `witBound`, and `proofBound`. -/
@[expose] def fnizk (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) NIZKInput NIZKOutput NIZKBackQ NIZKBackR where
  State := NIZKState n
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (fnizkOnInput R stmtBound witBound proofBound i x s)
  onBackdoor q s := pure (fnizkOnBackdoor R witBound proofBound q s)

/-- `fnizk` is deterministic and has polynomial oracle call budget `0`. -/
theorem fnizk_polyBounded (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) :
    (fnizk n R stmtBound witBound proofBound).toProtocol.PolyBounded 0 := fun _ _ => by
  rw [Polynomial.eval_zero]
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q _ => ?_⟩
  rcases q with ⟨_, _⟩ | _ <;> exact OracleComp.IsCostBounded.pure _ 0

/-! ### Ledger invariant, completeness, consistency, and extractability -/

private theorem any_accepted_iff {acc : List (List Bool × List Bool)} {stmt proof : List Bool} :
    (acc.any fun p => p.1 == proof && p.2 == stmt) = true ↔ (proof, stmt) ∈ acc := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p₀, s₀⟩, hmem, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(proof, stmt), hmem, by simp⟩

private theorem lookupVerify_cons_eq_some {tbl : List (Bool × List Bool × List Bool)}
    {b₀ b : Bool} {stmt proof stmt' proof' : List Bool}
    (h : NIZKState.lookupVerify ((b₀, stmt, proof) :: tbl) stmt' proof' = some b) :
    (stmt = stmt' ∧ proof = proof' ∧ b₀ = b) ∨
      NIZKState.lookupVerify tbl stmt' proof' = some b := by
  simp only [NIZKState.lookupVerify] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact Or.inl ⟨hc.1, hc.2, Option.some.inj h⟩
  · exact Or.inr h

/-- The verdict on `(stmt, proof)` is settled as `b`: either `b = true` and `(proof, stmt)` was
delivered, or `b` is recorded in `verifyTable`. -/
@[expose] def NIZKState.Settled {n : ℕ} (s : NIZKState n) (stmt proof : List Bool) (b : Bool) :
    Prop :=
  (b = true ∧ (proof, stmt) ∈ s.accepted) ∨ NIZKState.lookupVerify s.verifyTable stmt proof = some b

/-- Soundness and consistency invariant of `NIZKState`: every pending prove entry, delivered proof,
and accepted verification entry admits a bounded witness for `R`, and no rejected pair is in
`accepted`. -/
structure NIZKState.Inv {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (s : NIZKState n) : Prop where
  /-- Every pending proving entry admits a valid bounded witness. -/
  pendingProveValid : ∀ e ∈ s.proveEntries, ∀ stmt, e.phase = .pending stmt →
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true
  /-- Every delivered proof pair admits a valid bounded witness. -/
  acceptedValid : ∀ proof stmt, (proof, stmt) ∈ s.accepted →
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true
  /-- No pair rejected in `verifyTable` appears in `accepted`. -/
  rejectedNotAccepted : ∀ stmt proof,
    NIZKState.lookupVerify s.verifyTable stmt proof = some false → (proof, stmt) ∉ s.accepted
  /-- Every pair accepted in `verifyTable` admits a valid bounded witness. -/
  acceptedTableValid : ∀ stmt proof,
    NIZKState.lookupVerify s.verifyTable stmt proof = some true →
      ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true

/-- The initial state of `fnizk` satisfies `NIZKState.Inv`. -/
theorem NIZKState.inv_init {n : ℕ} (R : ℕ → List Bool → List Bool → Bool) (witBound : ℕ → ℕ)
    (κ : ℕ) : ({ secParam := κ } : NIZKState n).Inv R witBound :=
  ⟨fun _ h => (nomatch h), fun _ _ h => (nomatch h),
    fun _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩

/-- Every party-port transition preserves `NIZKState.Inv`. -/
theorem NIZKState.Inv.onInput {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound)
    (i : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound i x s).2.Inv R witBound := by
  cases x with
  | prove stmt wit =>
    dsimp only [fnizkOnInput]
    split_ifs with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨fun e he stmt' hph => ?_, h.acceptedValid, h.rejectedNotAccepted,
        h.acceptedTableValid⟩
      rcases List.mem_append.1 he with hold | hnew
      · exact h.pendingProveValid e hold stmt' hph
      · rw [List.mem_singleton] at hnew
        subst hnew
        cases hph
        exact ⟨wit, hc.1.2, hc.2⟩
    · exact h
  | pollProof hIdx =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[hIdx]? with
    | none => exact h
    | some e =>
      dsimp only
      split_ifs
      · cases e.phase <;> exact h
      · exact h
  | verify _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs <;> exact ⟨h.pendingProveValid, h.acceptedValid, h.rejectedNotAccepted,
      h.acceptedTableValid⟩
  | pollVerify hIdx =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[hIdx]? with
    | none => exact h
    | some e =>
      dsimp only
      split_ifs
      · cases e.phase <;> exact h
      · exact h

private theorem NIZKState.Inv.deliverVerify_aux {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound)
    (hIdx : ℕ) (e : NIZKVerifyEntry n) (stmt proof : List Bool) (wit? : Option (List Bool)) :
    ({ s with
      verifyEntries := s.verifyEntries.set hIdx
        { e with phase := .settled (s.verdict R witBound stmt proof wit?).1 }
      verifyTable := (s.verdict R witBound stmt proof wit?).2 } : NIZKState n).Inv
      R witBound := by
  unfold NIZKState.verdict
  by_cases ha : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = true
  · simp only [ha, ↓reduceIte]
    exact ⟨h.pendingProveValid, h.acceptedValid, h.rejectedNotAccepted, h.acceptedTableValid⟩
  · simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases hl : NIZKState.lookupVerify s.verifyTable stmt proof with
    | some _ =>
      exact ⟨h.pendingProveValid, h.acceptedValid, h.rejectedNotAccepted, h.acceptedTableValid⟩
    | none =>
      refine ⟨h.pendingProveValid, h.acceptedValid, fun stmt' proof' hrej => ?_,
        fun stmt' proof' hacc => ?_⟩
      · rcases lookupVerify_cons_eq_some hrej with ⟨rfl, rfl, _⟩ | hold
        · exact fun hm => ha (any_accepted_iff.2 hm)
        · exact h.rejectedNotAccepted stmt' proof' hold
      · rcases lookupVerify_cons_eq_some hacc with ⟨rfl, rfl, hok⟩ | hold
        · cases wit? with
          | none => cases hok
          | some w =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            exact ⟨w, hok.1, hok.2⟩
        · exact h.acceptedTableValid stmt' proof' hold

/-- Every backdoor transition preserves `NIZKState.Inv`. -/
theorem NIZKState.Inv.onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.Inv R witBound := by
  cases q with
  | poll => exact h
  | deliverProof hIdx pf =>
    dsimp only [fnizkOnBackdoor]
    cases he : s.proveEntries[hIdx]? with
    | none => exact h
    | some e =>
      dsimp only
      cases hph : e.phase with
      | delivered _ => exact h
      | pending stmt =>
        dsimp only
        split_ifs with hacc
        · simp only [NIZKState.acceptsProof, Bool.and_eq_true, bne_iff_ne] at hacc
          refine ⟨fun e' hm stmt' hph' => ?_, fun proof' stmt' hm => ?_,
            fun stmt' proof' hrej hm => ?_, h.acceptedTableValid⟩
          · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
            by_cases hkh : k = hIdx
            · subst hkh
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1] at hk
              obtain rfl := Option.some.inj hk
              cases hph'
            · rw [List.getElem?_set_ne (Ne.symm hkh)] at hk
              exact h.pendingProveValid e' (List.mem_of_getElem? hk) stmt' hph'
          · rcases List.mem_cons.1 hm with heq | hold
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact h.pendingProveValid e (List.mem_of_getElem? he) stmt' hph
            · exact h.acceptedValid proof' stmt' hold
          · rcases List.mem_cons.1 hm with heq | hold
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact hacc.2 hrej
            · exact h.rejectedNotAccepted stmt' proof' hrej hold
        · exact h
  | deliverVerify hIdx wit? =>
    dsimp only [fnizkOnBackdoor]
    cases s.verifyEntries[hIdx]? with
    | none => exact h
    | some e =>
      dsimp only
      cases e.phase with
      | settled _ => exact h
      | pending stmt proof => exact h.deliverVerify_aux hIdx e stmt proof wit?

/-- Completeness: any previously delivered pair `(proof, stmt) ∈ s.accepted` always verifies to
`true` without re-extracting a witness. -/
theorem NIZKState.verdict_of_accepted {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) {s : NIZKState n} {stmt proof : List Bool}
    (hmem : (proof, stmt) ∈ s.accepted) (wit? : Option (List Bool)) :
    s.verdict R witBound stmt proof wit? = (true, s.verifyTable) := by
  have ha : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = true :=
    any_accepted_iff.2 hmem
  simp [NIZKState.verdict, ha]

/-- Consistency: any settled verdict is repeated by `NIZKState.verdict` regardless of `wit?`. -/
theorem NIZKState.Inv.verdict_of_settled {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) {stmt proof : List Bool}
    {b : Bool} (hs : s.Settled stmt proof b) (wit? : Option (List Bool)) :
    (s.verdict R witBound stmt proof wit?).1 = b := by
  rcases hs with ⟨rfl, hmem⟩ | hl
  · rw [s.verdict_of_accepted R witBound hmem wit?]
  · unfold NIZKState.verdict
    by_cases ha : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = true
    · simp only [ha, ↓reduceIte]
      cases b
      · exact absurd (any_accepted_iff.1 ha) (h.rejectedNotAccepted stmt proof hl)
      · rfl
    · simp [ha, hl]

/-- Once a verdict is settled, every backdoor query preserves it (without requiring `Inv`). -/
theorem NIZKState.settled_onBackdoor {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ} {s : NIZKState n} {stmt proof : List Bool} {b : Bool}
    (hs : s.Settled stmt proof b) (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.Settled stmt proof b := by
  cases q with
  | poll => exact hs
  | deliverProof hIdx _ =>
    dsimp only [fnizkOnBackdoor]
    cases s.proveEntries[hIdx]? with
    | none => exact hs
    | some e =>
      dsimp only
      cases e.phase with
      | delivered _ => exact hs
      | pending _ =>
        dsimp only
        split_ifs
        · rcases hs with ⟨hb, hm⟩ | hl
          · exact Or.inl ⟨hb, List.mem_cons_of_mem _ hm⟩
          · exact Or.inr hl
        · exact hs
  | deliverVerify hIdx wit? =>
    dsimp only [fnizkOnBackdoor]
    cases s.verifyEntries[hIdx]? with
    | none => exact hs
    | some e =>
      dsimp only
      cases e.phase with
      | settled _ => exact hs
      | pending stmt' proof' =>
        rcases hs with ⟨hb, hm⟩ | hl
        · exact Or.inl ⟨hb, hm⟩
        · refine Or.inr ?_
          dsimp only
          unfold NIZKState.verdict
          by_cases ha : (s.accepted.any fun p => p.1 == proof' && p.2 == stmt') = true
          · simpa [ha] using hl
          · cases hl' : NIZKState.lookupVerify s.verifyTable stmt' proof' with
            | some _ => simpa [ha, hl'] using hl
            | none =>
              simp only [ha, Bool.false_eq_true, ↓reduceIte, NIZKState.lookupVerify]
              split_ifs with heq
              · simp only [Bool.and_eq_true, beq_iff_eq] at heq
                rcases heq with ⟨rfl, rfl⟩
                rw [hl'] at hl
                cases hl
              · exact hl

/-- Ideal witness existence (soundness): under `NIZKState.Inv`, every accepted verification
guarantees the existence of a bounded valid witness for `R`. -/
theorem NIZKState.Inv.extractable_of_verdict_true {n : ℕ} {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ} {s : NIZKState n} (h : s.Inv R witBound) {stmt proof : List Bool}
    {wit? : Option (List Bool)} (hok : (s.verdict R witBound stmt proof wit?).1 = true) :
    ∃ w, w.length ≤ witBound s.secParam ∧ R s.secParam stmt w = true := by
  unfold NIZKState.verdict at hok
  by_cases ha : (s.accepted.any fun p => p.1 == proof && p.2 == stmt) = true
  · exact h.acceptedValid proof stmt (any_accepted_iff.1 ha)
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hok
    cases hl : NIZKState.lookupVerify s.verifyTable stmt proof with
    | some b =>
      simp only [hl] at hok
      subst hok
      exact h.acceptedTableValid stmt proof hl
    | none =>
      simp only [hl] at hok
      cases wit? with
      | none => cases hok
      | some w =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact ⟨w, hok.1, hok.2⟩

/-! ### Completed-but-unread persistence -/

/-- Completed-but-unread proof persistence across party inputs: once proving handle `h` is
delivered to `owner`, no subsequent party input (including concurrent submissions by any party)
alters entry `h`. -/
theorem NIZKState.delivered_prove_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool} (he : s.proveEntries[h]? = some { owner := owner, phase := .delivered π })
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.proveEntries[h]? =
      some { owner := owner, phase := .delivered π } := by
  cases x with
  | prove _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs
    · dsimp only
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]
    · exact he
  | pollProof h' =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[h']? with
    | none => exact he
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact he
  | verify _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs <;> exact he
  | pollVerify h' =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[h']? with
    | none => exact he
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact he

/-- Completed-but-unread proof persistence across backdoor queries: once proving handle `h` is
delivered to `owner`, no subsequent backdoor query alters entry `h`. -/
theorem NIZKState.delivered_prove_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {π : List Bool} (he : s.proveEntries[h]? = some { owner := owner, phase := .delivered π })
    (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.proveEntries[h]? =
      some { owner := owner, phase := .delivered π } := by
  cases q with
  | poll => exact he
  | deliverProof h' pf =>
    dsimp only [fnizkOnBackdoor]
    by_cases hEq : h' = h
    · subst hEq; simp [he]
    · cases s.proveEntries[h']? with
      | none => exact he
      | some e =>
        dsimp only
        cases e.phase with
        | delivered _ => exact he
        | pending _ =>
          dsimp only
          split_ifs
          · dsimp only
            rw [List.getElem?_set_ne hEq, he]
          · exact he
  | deliverVerify h' _ =>
    dsimp only [fnizkOnBackdoor]
    cases s.verifyEntries[h']? with
    | none => exact he
    | some e => dsimp only; cases e.phase <;> exact he

/-- Completed-but-unread verification persistence across party inputs: once verify handle `h` is
settled for `owner`, no subsequent party input alters entry `h`. -/
theorem NIZKState.settled_verify_onInput {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool} (he : s.verifyEntries[h]? = some { owner := owner, phase := .settled ok })
    (j : Fin (n + 1)) (x : NIZKInput) :
    (fnizkOnInput R stmtBound witBound proofBound j x s).2.verifyEntries[h]? =
      some { owner := owner, phase := .settled ok } := by
  cases x with
  | prove _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs <;> exact he
  | pollProof h' =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[h']? with
    | none => exact he
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact he
  | verify _ _ =>
    dsimp only [fnizkOnInput]
    split_ifs
    · dsimp only
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]
    · exact he
  | pollVerify h' =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[h']? with
    | none => exact he
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact he

/-- Completed-but-unread verification persistence across backdoor queries: once verify handle `h`
is settled for `owner`, no subsequent backdoor query alters entry `h`. -/
theorem NIZKState.settled_verify_onBackdoor {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) {s : NIZKState n} {h : ℕ} {owner : Fin (n + 1)}
    {ok : Bool} (he : s.verifyEntries[h]? = some { owner := owner, phase := .settled ok })
    (q : NIZKBackQ) :
    (fnizkOnBackdoor R witBound proofBound q s).2.verifyEntries[h]? =
      some { owner := owner, phase := .settled ok } := by
  cases q with
  | poll => exact he
  | deliverProof h' _ =>
    dsimp only [fnizkOnBackdoor]
    cases s.proveEntries[h']? with
    | none => exact he
    | some e =>
      dsimp only
      cases e.phase with
      | delivered _ => exact he
      | pending _ => dsimp only; split_ifs <;> exact he
  | deliverVerify h' _ =>
    dsimp only [fnizkOnBackdoor]
    by_cases hEq : h' = h
    · subst hEq; simp [he]
    · cases s.verifyEntries[h']? with
      | none => exact he
      | some e =>
        dsimp only
        cases e.phase with
        | settled _ => exact he
        | pending _ _ =>
          dsimp only
          rw [List.getElem?_set_ne hEq, he]

/-! ### Prover-identity independence and equivariance -/

private theorem pendingProves_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (s : NIZKState n) : (s.mapClients f).pendingProves = s.pendingProves := by
  simp only [NIZKState.pendingProves, NIZKState.mapClients, List.zipIdx_map,
    List.filterMap_map]
  rfl

private theorem pendingVerifies_mapClients {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (s : NIZKState n) : (s.mapClients f).pendingVerifies = s.pendingVerifies := by
  simp only [NIZKState.pendingVerifies, NIZKState.mapClients, List.zipIdx_map,
    List.filterMap_map]
  rfl

/-- Backdoor observations and transitions of `fnizk` are completely independent of party indices:
relabeling all prove and verify owners by any `f` yields the identical backdoor reply and commutes
with the state update. -/
theorem fnizkOnBackdoor_mapClients {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound proofBound : ℕ → ℕ) (f : Fin (n + 1) → Fin (n + 1)) (q : NIZKBackQ)
    (s : NIZKState n) :
    fnizkOnBackdoor R witBound proofBound q (s.mapClients f) =
      ((fnizkOnBackdoor R witBound proofBound q s).1,
        (fnizkOnBackdoor R witBound proofBound q s).2.mapClients f) := by
  cases q with
  | poll =>
    simp only [fnizkOnBackdoor, pendingProves_mapClients, pendingVerifies_mapClients]
  | deliverProof h pf =>
    simp only [fnizkOnBackdoor, NIZKState.mapClients, List.getElem?_map]
    cases s.proveEntries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      cases e.phase with
      | delivered _ => rfl
      | pending stmt =>
        change (if s.acceptsProof proofBound stmt pf then _ else _) = _
        by_cases hacc : s.acceptsProof proofBound stmt pf = true <;>
          simp [hacc, List.map_set]
  | deliverVerify h wit? =>
    simp only [fnizkOnBackdoor, NIZKState.mapClients, List.getElem?_map]
    cases s.verifyEntries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      cases e.phase with
      | settled _ => rfl
      | pending stmt proof =>
        simp only [NIZKState.verdict, List.map_set]

/-- Any permutation `σ` of parties is an exact equivariance of `fnizkOnInput`: every party receives
the identical output (handles, proofs, and verification verdicts) and the next state is relabeled
by `σ`. -/
theorem fnizkOnInput_client_mapClients {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) (x : NIZKInput) (s : NIZKState n) :
    fnizkOnInput R stmtBound witBound proofBound (σ i) x (s.mapClients σ) =
      ((fnizkOnInput R stmtBound witBound proofBound i x s).1,
        (fnizkOnInput R stmtBound witBound proofBound i x s).2.mapClients σ) := by
  cases x with
  | prove stmt wit =>
    simp only [fnizkOnInput, NIZKState.mapClients, List.length_map]
    split_ifs <;> first | contradiction | simp
  | pollProof h =>
    simp only [fnizkOnInput, NIZKState.mapClients, List.getElem?_map]
    cases s.proveEntries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      by_cases hEq : e.owner = i <;> cases e.phase <;> simp [hEq]
  | verify stmt proof =>
    simp only [fnizkOnInput, NIZKState.mapClients, List.length_map]
    split_ifs <;> first | contradiction | simp
  | pollVerify h =>
    simp only [fnizkOnInput, NIZKState.mapClients, List.getElem?_map]
    cases s.verifyEntries[h]? with
    | none => rfl
    | some e =>
      simp only [Option.map_some]
      by_cases hEq : e.owner = i <;> cases e.phase <;> simp [hEq]

/-! ### Total `WordPort` codecs -/

private def nizkInputEquiv :
    NIZKInput ≃ (List Bool × List Bool) ⊕ ℕ ⊕ (List Bool × List Bool) ⊕ ℕ where
  toFun
    | .prove s w => .inl (s, w)
    | .pollProof h => .inr (.inl h)
    | .verify s p => .inr (.inr (.inl (s, p)))
    | .pollVerify h => .inr (.inr (.inr h))
  invFun
    | .inl (s, w) => .prove s w
    | .inr (.inl h) => .pollProof h
    | .inr (.inr (.inl (s, p))) => .verify s p
    | .inr (.inr (.inr h)) => .pollVerify h
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | _ | ⟨_, _⟩ | _ <;> rfl

private def nizkOutputEquiv : NIZKOutput ≃ ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool where
  toFun
    | .proveHandle h => .inl h
    | .proof π => .inr (.inl π)
    | .verifyHandle h => .inr (.inr (.inl h))
    | .verified ok => .inr (.inr (.inr ok))
  invFun
    | .inl h => .proveHandle h
    | .inr (.inl π) => .proof π
    | .inr (.inr (.inl h)) => .verifyHandle h
    | .inr (.inr (.inr ok)) => .verified ok
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ | _ <;> rfl

private def nizkBackQEquiv :
    NIZKBackQ ≃ Unit ⊕ (ℕ × List Bool) ⊕ (ℕ × Option (List Bool)) where
  toFun
    | .poll => .inl ()
    | .deliverProof h p => .inr (.inl (h, p))
    | .deliverVerify h w? => .inr (.inr (h, w?))
  invFun
    | .inl () => .poll
    | .inr (.inl (h, p)) => .deliverProof h p
    | .inr (.inr (h, w?)) => .deliverVerify h w?
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

private def nizkBackREquiv :
    NIZKBackR ≃ (List (ℕ × List Bool) × List (ℕ × List Bool × List Bool)) ⊕ Unit where
  toFun
    | .pending pr vr => .inl (pr, vr)
    | .ack => .inr ()
  invFun
    | .inl (pr, vr) => .pending pr vr
    | .inr () => .ack
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | ⟨⟩ <;> rfl

/-- Total binary word port for `NIZKInput` / `NIZKOutput`, using binary `encNat` for handles. -/
def nizkInputPort : WordPort NIZKInput NIZKOutput :=
  let encBP := encProd encBits encBits
  let decBP := Decoder.pair Decoder.bits Decoder.bits
  let encIn := encSum encBP (encSum encNat (encSum encBP encNat))
  let decIn := Decoder.sum decBP (Decoder.sum Decoder.nat (Decoder.sum decBP Decoder.nat))
  let encOut := encSum encNat (encSum encBits (encSum encNat encBool))
  let decOut := Decoder.sum Decoder.nat
    (Decoder.sum Decoder.bits (Decoder.sum Decoder.nat Decoder.bool))
  { query := nizkInputEquiv.toEmbedding.trans encIn
    queryDecoder := decIn.mapEquiv nizkInputEquiv
    reply := nizkOutputEquiv.toEmbedding.trans encOut
    replyDecoder := decOut.mapEquiv nizkOutputEquiv }

/-- Total binary party word port for `(n + 1)`-party `fnizk`. -/
abbrev nizkPartyPort (n : ℕ) : WordPort (Fin (n + 1) × NIZKInput) (Option NIZKOutput) :=
  WordPort.party nizkInputPort

/-- Total binary backdoor word port for `fnizk` (independent of `n`, using binary `encNat`
handles). -/
def nizkBackPort : WordPort NIZKBackQ NIZKBackR :=
  let encQ := encSum encUnit
    (encSum (encProd encNat encBits) (encProd encNat (encOption encBits)))
  let decQ := Decoder.sum Decoder.unit
    (Decoder.sum (Decoder.pair Decoder.nat Decoder.bits)
      (Decoder.pair Decoder.nat (Decoder.option Decoder.bits)))
  let encPr := encList (encProd encNat encBits)
  let decPr := Decoder.list (Decoder.pair Decoder.nat Decoder.bits)
  let encVr := encList (encProd encNat (encProd encBits encBits))
  let decVr := Decoder.list (Decoder.pair Decoder.nat (Decoder.pair Decoder.bits Decoder.bits))
  { query := nizkBackQEquiv.toEmbedding.trans encQ
    queryDecoder := decQ.mapEquiv nizkBackQEquiv
    reply := nizkBackREquiv.toEmbedding.trans (encSum (encProd encPr encVr) encUnit)
    replyDecoder := (Decoder.sum (Decoder.pair decPr decVr) Decoder.unit).mapEquiv
      nizkBackREquiv }

/-! ### Private state encoding and additive state-growth bounds -/

private def provePhaseEquiv : NIZKProvePhase ≃ List Bool ⊕ List Bool where
  toFun
    | .pending s => .inl s
    | .delivered p => .inr p
  invFun
    | .inl s => .pending s
    | .inr p => .delivered p
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def verifyPhaseEquiv : NIZKVerifyPhase ≃ (List Bool × List Bool) ⊕ Bool where
  toFun
    | .pending s p => .inl (s, p)
    | .settled ok => .inr ok
  invFun
    | .inl (s, p) => .pending s p
    | .inr ok => .settled ok
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_, _⟩ | _ <;> rfl

private def encNIZKProvePhase : NIZKProvePhase ↪ List Bool :=
  provePhaseEquiv.toEmbedding.trans (encSum encBits encBits)

private def encNIZKVerifyPhase : NIZKVerifyPhase ↪ List Bool :=
  verifyPhaseEquiv.toEmbedding.trans (encSum (encProd encBits encBits) encBool)

private def provePhaseDecoder : Decoder encNIZKProvePhase :=
  (Decoder.sum Decoder.bits Decoder.bits).mapEquiv provePhaseEquiv

private def verifyPhaseDecoder : Decoder encNIZKVerifyPhase :=
  (Decoder.sum (Decoder.pair Decoder.bits Decoder.bits) Decoder.bool).mapEquiv verifyPhaseEquiv

private enc_structure encNIZKProveEntry (n : ℕ) : NIZKProveEntry n where
  owner : (encFinEnum (Fin (n + 1))),
  phase : encNIZKProvePhase

private enc_structure encNIZKVerifyEntry (n : ℕ) : NIZKVerifyEntry n where
  owner : (encFinEnum (Fin (n + 1))),
  phase : encNIZKVerifyPhase

private enc_structure encNIZKState (n : ℕ) : NIZKState n where
  secParam : encUnary,
  proveEntries : (encList (encNIZKProveEntry n)),
  verifyEntries : (encList (encNIZKVerifyEntry n)),
  accepted : (encList (encProd encBits encBits)),
  verifyTable : (encList (encProd encBool (encProd encBits encBits)))

private def proveEntryDecoder (n : ℕ) : Decoder (encNIZKProveEntry n) :=
  (Decoder.pair (WordPort.finDecoder (n + 1)) provePhaseDecoder).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.owner, e.phase)) (fun _ => rfl) (fun _ => rfl)

private def verifyEntryDecoder (n : ℕ) : Decoder (encNIZKVerifyEntry n) :=
  (Decoder.pair (WordPort.finDecoder (n + 1)) verifyPhaseDecoder).map
    (fun t => ⟨t.1, t.2⟩) (fun e => (e.owner, e.phase)) (fun _ => rfl) (fun _ => rfl)

private def nizkStateDecoder (n : ℕ) : Decoder (encNIZKState n) :=
  let dBP := Decoder.pair Decoder.bits Decoder.bits
  (Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list (proveEntryDecoder n))
      (Decoder.pair (Decoder.list (verifyEntryDecoder n))
        (Decoder.pair (Decoder.list dBP)
          (Decoder.list (Decoder.pair Decoder.bool dBP)))))).map
    (fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩)
    (fun s => (s.secParam, s.proveEntries, s.verifyEntries, s.accepted, s.verifyTable))
    (fun _ => rfl)
    (fun _ => rfl)

private def nizkStateCodec (n : ℕ) : WordCodec (NIZKState n) where
  enc := encNIZKState n
  decode := (nizkStateDecoder n).decode
  decode_enc := (nizkStateDecoder n).decode_enc

private theorem length_encNIZKState {n : ℕ} (s : NIZKState n) :
    (encNIZKState n s).length =
      2 * s.secParam +
      2 * (encList (encNIZKProveEntry n) s.proveEntries).length +
      2 * (encList (encNIZKVerifyEntry n) s.verifyEntries).length +
      2 * (encList (encProd encBits encBits) s.accepted).length +
      (encList (encProd encBool (encProd encBits encBits)) s.verifyTable).length + 4 := by
  simp [encNIZKState_apply]
  omega

private theorem nizkInput_decode_len (w : List Bool) :
    (match nizkInputPort.queryDecoder.decode w with
      | .prove stmt _ => 4 * stmt.length
      | .verify stmt proof => 8 * stmt.length + 4 * proof.length
      | _ => 0) ≤ 4 * w.length := by
  change (match nizkInputEquiv.symm _ with
    | .prove stmt _ => 4 * stmt.length
    | .verify stmt proof => 8 * stmt.length + 4 * proof.length
    | _ => 0) ≤ 4 * w.length
  cases hw : w.headD false
  · simp only [Decoder.sum, hw, Bool.false_eq_true, ↓reduceIte, nizkInputEquiv, Decoder.pair,
      Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
    have h1 := length_undelimit_add_dropDelimited_le w.tail
    simp only [List.length_tail] at h1
    have h2 : w.length - 1 ≤ w.length := Nat.sub_le w.length 1
    calc 4 * (undelimit w.tail).length = 2 * (2 * (undelimit w.tail).length) := by omega
      _ ≤ 2 * w.length := by omega
      _ ≤ 4 * w.length := by omega
  · cases hw1 : w.tail.headD false
    · simp only [Decoder.sum, hw, hw1, Bool.false_eq_true, ↓reduceIte, nizkInputEquiv,
        Equiv.coe_fn_symm_mk]
      exact Nat.zero_le _
    · cases hw2 : w.tail.tail.headD false
      · simp only [Decoder.sum, hw, hw1, hw2, Bool.false_eq_true, ↓reduceIte, nizkInputEquiv,
          Decoder.pair, Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
        have h1 := length_undelimit_add_dropDelimited_le w.tail.tail.tail
        simp only [List.length_tail] at h1
        have h2 : w.length - 1 - 1 - 1 ≤ w.length :=
          (Nat.sub_le _ 1).trans ((Nat.sub_le _ 1).trans (Nat.sub_le _ 1))
        calc 8 * (undelimit w.tail.tail.tail).length + 4 * (dropDelimited w.tail.tail.tail).length
            = 4 * (2 * (undelimit w.tail.tail.tail).length +
              (dropDelimited w.tail.tail.tail).length) :=
              by omega
          _ ≤ 4 * w.length := by omega
      · simp only [Decoder.sum, hw, hw1, hw2, ↓reduceIte, nizkInputEquiv, Equiv.coe_fn_symm_mk]
        exact Nat.zero_le _

private theorem nizkBackQ_decode_len (w : List Bool) :
    (match nizkBackPort.queryDecoder.decode w with
      | .deliverProof _ p => p.length
      | _ => 0) ≤ w.length := by
  change (match nizkBackQEquiv.symm _ with | .deliverProof _ p => p.length | _ => 0) ≤ w.length
  cases hw : w.headD false
  · simp only [Decoder.sum, hw, Bool.false_eq_true, ↓reduceIte, nizkBackQEquiv,
      Equiv.coe_fn_symm_mk]
    exact Nat.zero_le _
  · cases hw1 : w.tail.headD false
    · simp only [Decoder.sum, hw, hw1, Bool.false_eq_true, ↓reduceIte, nizkBackQEquiv,
        Decoder.pair, Decoder.bits, Equiv.coe_fn_symm_mk, id_eq]
      have hd := length_dropDelimited_le w.tail.tail
      simp only [List.length_tail] at hd
      exact hd.trans ((Nat.sub_le _ 1).trans (Nat.sub_le _ 1))
    · simp only [Decoder.sum, hw, hw1, ↓reduceIte, nizkBackQEquiv, Equiv.coe_fn_symm_mk]
      exact Nat.zero_le _

private theorem length_encNIZKState_append_prove {n : ℕ} (s : NIZKState n) (i : Fin (n + 1))
    (stmt : List Bool) :
    (encNIZKState n { s with
      proveEntries := s.proveEntries ++ [{ owner := i, phase := .pending stmt }] }).length =
      (encNIZKState n s).length + 8 * (encFinEnum (Fin (n + 1)) i).length +
        4 * stmt.length + 10 := by
  have hadd : (encList (encNIZKProveEntry n)
      (s.proveEntries ++ [{ owner := i, phase := .pending stmt }])).length =
      (encList (encNIZKProveEntry n) s.proveEntries).length +
        (2 * (encNIZKProveEntry n { owner := i, phase := .pending stmt }).length + 1) := by
    simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  have hent : (encNIZKProveEntry n { owner := i, phase := .pending stmt }).length =
      2 * (encFinEnum (Fin (n + 1)) i).length + stmt.length + 2 := by
    simp only [encNIZKProveEntry_apply, encNIZKProvePhase, provePhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk, encSum_inl,
      encProd_apply, encBits_apply, List.length_append, List.length_cons, length_delimit]
    omega
  rw [length_encNIZKState, length_encNIZKState]
  dsimp only
  omega

private theorem length_encNIZKState_append_verify {n : ℕ} (s : NIZKState n) (i : Fin (n + 1))
    (stmt proof : List Bool) :
    (encNIZKState n { s with
      verifyEntries := s.verifyEntries ++
        [{ owner := i, phase := .pending stmt proof }] }).length =
      (encNIZKState n s).length + 8 * (encFinEnum (Fin (n + 1)) i).length +
        8 * stmt.length + 4 * proof.length + 14 := by
  have hadd : (encList (encNIZKVerifyEntry n)
      (s.verifyEntries ++ [{ owner := i, phase := .pending stmt proof }])).length =
      (encList (encNIZKVerifyEntry n) s.verifyEntries).length +
        (2 * (encNIZKVerifyEntry n
          { owner := i, phase := .pending stmt proof }).length + 1) := by
    simp only [length_encList, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton]
  have hent : (encNIZKVerifyEntry n { owner := i, phase := .pending stmt proof }).length =
      2 * (encFinEnum (Fin (n + 1)) i).length + 2 * stmt.length + proof.length + 3 := by
    simp only [encNIZKVerifyEntry_apply, encNIZKVerifyPhase, verifyPhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk, encSum_inl,
      encProd_apply, encBits_apply, List.length_append, List.length_cons, length_delimit]
    omega
  rw [length_encNIZKState, length_encNIZKState]
  dsimp only
  omega

private theorem fnizk_preserve_onInput (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (req : List Bool) (s : NIZKState n)
    (result : Option NIZKOutput × NIZKState n)
    (hr : result ∈ (ProbComp.eval
      (((fnizk n R stmtBound witBound proofBound).onInput
        ((nizkPartyPort n).queryDecoder.decode req).1
        ((nizkPartyPort n).queryDecoder.decode req).2).run s)).support) :
    (encNIZKState n result.2).length ≤
      (encNIZKState n s).length + (12 * req.length + 8 * n + 16) := by
  change result ∈ (PMF.pure _).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst hr
  set i := ((nizkPartyPort n).queryDecoder.decode req).1
  set x := ((nizkPartyPort n).queryDecoder.decode req).2
  have hx : (match x with
      | .prove stmt _ => 4 * stmt.length
      | .verify stmt proof => 8 * stmt.length + 4 * proof.length
      | _ => 0) ≤ 4 * req.length :=
    (nizkInput_decode_len (dropDelimited req)).trans
      (Nat.mul_le_mul_left 4 (length_dropDelimited_le req))
  have hfin : (encFinEnum (Fin (n + 1)) i).length < n + 1 := by
    simpa [Nat.card_eq_fintype_card] using length_encFinEnum_lt i
  cases hxe : x with
  | prove stmt wit =>
    rw [hxe] at hx
    dsimp only [fnizkOnInput]
    split_ifs
    · dsimp only
      rw [length_encNIZKState_append_prove]
      dsimp only at hx
      omega
    · exact Nat.le_add_right _ _
  | verify stmt proof =>
    rw [hxe] at hx
    dsimp only [fnizkOnInput]
    split_ifs
    · dsimp only
      rw [length_encNIZKState_append_verify]
      dsimp only at hx
      omega
    · exact Nat.le_add_right _ _
  | pollProof h =>
    dsimp only [fnizkOnInput]
    cases s.proveEntries[h]? with
    | none => exact Nat.le_add_right _ _
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact Nat.le_add_right _ _
  | pollVerify h =>
    dsimp only [fnizkOnInput]
    cases s.verifyEntries[h]? with
    | none => exact Nat.le_add_right _ _
    | some e => dsimp only; split_ifs <;> cases e.phase <;> exact Nat.le_add_right _ _

private theorem fnizk_preserve_deliverProof {n : ℕ} (s : NIZKState n) (h : ℕ)
    (e : NIZKProveEntry n) (stmt pf : List Bool)
    (he : s.proveEntries[h]? = some e) (hph : e.phase = .pending stmt) :
    (encNIZKState n { s with
      proveEntries := s.proveEntries.set h { e with phase := .delivered pf }
      accepted := (pf, stmt) :: s.accepted }).length =
      (encNIZKState n s).length + 12 * pf.length + 6 := by
  have hset := length_encList_set_eq (encNIZKProveEntry n) s.proveEntries h e
    { e with phase := .delivered pf } he
  simp only [encNIZKProveEntry_apply, hph, encNIZKProvePhase, provePhaseEquiv,
    Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk, encSum_inl,
    encSum_inr, encProd_apply, encBits_apply, List.length_append, List.length_cons,
    length_delimit] at hset
  simp only [length_encNIZKState, encList_cons, encProd_apply, encBits_apply, List.length_append,
    length_delimit]
  omega

private theorem fnizk_preserve_deliverVerify {n : ℕ} (R : ℕ → List Bool → List Bool → Bool)
    (witBound : ℕ → ℕ) (s : NIZKState n) (h : ℕ) (e : NIZKVerifyEntry n)
    (stmt proof : List Bool) (wit? : Option (List Bool))
    (he : s.verifyEntries[h]? = some e) (hph : e.phase = .pending stmt proof) :
    (encNIZKState n { s with
      verifyEntries := s.verifyEntries.set h
        { e with phase := .settled (s.verdict R witBound stmt proof wit?).1 }
      verifyTable := (s.verdict R witBound stmt proof wit?).2 }).length ≤
      (encNIZKState n s).length + 9 := by
  have hset (ok : Bool) :
      (encList (encNIZKVerifyEntry n)
        (s.verifyEntries.set h { e with phase := .settled ok })).length +
        (4 * stmt.length + 2 * proof.length) =
      (encList (encNIZKVerifyEntry n) s.verifyEntries).length := by
    have hs := length_encList_set_eq (encNIZKVerifyEntry n) s.verifyEntries h e
      { e with phase := .settled ok } he
    simp only [encNIZKVerifyEntry_apply, hph, encNIZKVerifyPhase, verifyPhaseEquiv,
      Equiv.toEmbedding_apply, Function.Embedding.trans_apply, Equiv.coe_fn_mk, encSum_inl,
      encSum_inr, encProd_apply, encBits_apply, encBool_apply, List.length_append,
      List.length_cons, List.length_nil, length_delimit] at hs
    omega
  simp only [length_encNIZKState]
  unfold NIZKState.verdict
  split_ifs
  · dsimp only; have := hset true; omega
  · cases NIZKState.lookupVerify s.verifyTable stmt proof with
    | some b => dsimp only; have := hset b; omega
    | none =>
      dsimp only
      have := hset (match wit? with
        | some w => decide (w.length ≤ witBound s.secParam) && R s.secParam stmt w
        | none => false)
      simp only [encList_cons, encProd_apply, encBits_apply, encBool_apply,
        List.length_append, List.length_cons, List.length_nil, length_delimit]
      omega

private theorem fnizk_preserve_onBackdoor (n : ℕ) (R : ℕ → List Bool → List Bool → Bool)
    (stmtBound witBound proofBound : ℕ → ℕ) (req : List Bool) (s : NIZKState n)
    (result : NIZKBackR × NIZKState n)
    (hr : result ∈ (ProbComp.eval
      (((fnizk n R stmtBound witBound proofBound).onBackdoor
        (nizkBackPort.queryDecoder.decode req)).run s)).support) :
    (encNIZKState n result.2).length ≤
      (encNIZKState n s).length + (12 * req.length + 8 * n + 16) := by
  change result ∈ (PMF.pure _).support at hr
  rw [PMF.mem_support_pure_iff] at hr
  subst hr
  have hq : (match nizkBackPort.queryDecoder.decode req with
      | .deliverProof _ p => p.length | _ => 0) ≤ req.length := nizkBackQ_decode_len req
  cases hqe : nizkBackPort.queryDecoder.decode req with
  | poll => exact Nat.le_add_right _ _
  | deliverProof h pf =>
    rw [hqe] at hq
    dsimp only [fnizkOnBackdoor]
    cases he : s.proveEntries[h]? with
    | none => exact Nat.le_add_right _ _
    | some e =>
      dsimp only
      cases hph : e.phase with
      | delivered _ => exact Nat.le_add_right _ _
      | pending stmt =>
        dsimp only
        split_ifs
        · dsimp only
          have hlen := fnizk_preserve_deliverProof s h e stmt pf he hph
          dsimp only at hq
          omega
        · exact Nat.le_add_right _ _
  | deliverVerify h wit? =>
    dsimp only [fnizkOnBackdoor]
    cases he : s.verifyEntries[h]? with
    | none => exact Nat.le_add_right _ _
    | some e =>
      dsimp only
      cases hph : e.phase with
      | settled _ => exact Nat.le_add_right _ _
      | pending stmt proof =>
        dsimp only
        have hlen := fnizk_preserve_deliverVerify R witBound s h e stmt proof wit? he hph
        omega

/-! ### Polynomial-time compilation and strict-PPT certificate -/

private theorem computable_bitsPairBeq {γ : Type} {encIn : γ ↪ List Bool}
    {a₁ a₂ b₁ b₂ : γ → List Bool}
    (ha₁ : ComputableInPolyTime a₁ encIn encBits) (ha₂ : ComputableInPolyTime a₂ encIn encBits)
    (hb₁ : ComputableInPolyTime b₁ encIn encBits) (hb₂ : ComputableInPolyTime b₂ encIn encBits) :
    ComputableInPolyTime (fun x => a₁ x == a₂ x && b₁ x == b₂ x) encIn encBool := by
  have h1 : ComputableInPolyTime (fun x => a₁ x == a₂ x) encIn encBool :=
    (ComputableInPolyTime.decide_eq' ha₁ ha₂).of_enc_eq fun x =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  have h2 : ComputableInPolyTime (fun x => b₁ x == b₂ x) encIn encBool :=
    (ComputableInPolyTime.decide_eq' hb₁ hb₂).of_enc_eq fun x =>
      congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

private theorem computable_lookupVerify :
    ComputableInPolyTime
      (fun p : List (Bool × List Bool × List Bool) × (List Bool × List Bool) =>
        NIZKState.lookupVerify p.1 p.2.1 p.2.2)
      (encProd (encList (encProd encBool (encProd encBits encBits))) (encProd encBits encBits))
      (encOption encBool) := by
  have heq : (fun p : List (Bool × List Bool × List Bool) × (List Bool × List Bool) =>
        NIZKState.lookupVerify p.1 p.2.1 p.2.2) =
      fun p => (p.1.find? fun e => e.2.1 == p.2.1 && e.2.2 == p.2.2).map Prod.fst := by
    funext ⟨tbl, stmt, proof⟩
    induction tbl with
    | nil => rfl
    | cons entry _ ih =>
      rcases entry with ⟨ok, s₀, p₀⟩
      simp only [NIZKState.lookupVerify, List.find?]
      split_ifs with h <;> simp [h, ih]
  rw [heq]
  have htest := computable_bitsPairBeq
    (encIn := encProd (encProd (encList (encProd encBool (encProd encBits encBits)))
      (encProd encBits encBits)) (encProd encBool (encProd encBits encBits)))
    (a₁ := fun q => q.2.2.1) (a₂ := fun q => q.1.2.1)
    (b₁ := fun q => q.2.2.2) (b₂ := fun q => q.1.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (Bool × List Bool × List Bool) × (List Bool × List Bool))
      (e : Bool × List Bool × List Bool) => e.2.1 == p.2.1 && e.2.2 == p.2.2)
    (ComputableInPolyTime.fst _ _) htest
  exact ComputableInPolyTime.optionMapWithInput hfind
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))

private theorem computable_anyAccepted :
    ComputableInPolyTime
      (fun p : List (List Bool × List Bool) × (List Bool × List Bool) =>
        p.1.any fun e => e.1 == p.2.2 && e.2 == p.2.1)
      (encProd (encList (encProd encBits encBits)) (encProd encBits encBits)) encBool := by
  have htest := computable_bitsPairBeq
    (encIn := encProd (encProd (encList (encProd encBits encBits)) (encProd encBits encBits))
      (encProd encBits encBits))
    (a₁ := fun q => q.2.1) (a₂ := fun q => q.1.2.2)
    (b₁ := fun q => q.2.2) (b₂ := fun q => q.1.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.anyWithInput
    (test := fun (p : List (List Bool × List Bool) × (List Bool × List Bool))
      (e : List Bool × List Bool) => e.1 == p.2.2 && e.2 == p.2.1)
    (ComputableInPolyTime.fst _ _) htest

private theorem computable_finEq (n : ℕ) :
    ComputableInPolyTime (fun p : Fin (n + 1) × Fin (n + 1) => p.1 == p.2)
      (encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computable_nizk_pairBounds (n : ℕ) {b₁ b₂ : ℕ → ℕ}
    (hb₁ : ComputableInPolyTime b₁ encUnary encUnary)
    (hb₂ : ComputableInPolyTime b₂ encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        decide (q.2.1.length ≤ b₁ q.1.2.secParam) && decide (q.2.2.length ≤ b₂ q.1.2.secParam))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits))
      encBool := by
  let encQ :=
    encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits)
  have hsec : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.1.2.secParam)
      encQ encUnary := by fun_prop
  have h1 := ComputableInPolyTime.unary_le'
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.2.1.length) encQ encUnary)
    (hb₁.comp hsec)
  have h2 := ComputableInPolyTime.unary_le'
    (by fun_prop : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.2.2.length) encQ encUnary)
    (hb₂.comp hsec)
  exact ComputableInPolyTime.bool_and.comp (h1.prod h2)

private theorem computable_nizk_prove (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime witBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        fnizkOnInput R stmtBound witBound proofBound q.1.1 (.prove q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits))
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  let encQ :=
    encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits)
  have hsec : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.1.2.secParam)
      encQ encUnary := by fun_prop
  have h3 : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        R q.1.2.secParam q.2.1 q.2.2) encQ encBool :=
    hR.comp (hsec.prod (ComputableInPolyTime.snd _ _))
  have hcond := ComputableInPolyTime.bool_and.comp
    ((computable_nizk_pairBounds n hstmt hwit).prod h3)
  have hHandle : ComputableInPolyTime (fun h : ℕ => NIZKOutput.proveHandle h)
      encNat nizkInputPort.reply :=
    (ComputableInPolyTime.sumInl encNat (encSum encBits (encSum encNat encBool))).of_enc_eq
      fun _ => rfl
  have hout : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        some (NIZKOutput.proveHandle q.1.2.proveEntries.length)) encQ (nizkPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp (hHandle.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hph : ComputableInPolyTime (fun s : List Bool => NIZKProvePhase.pending s)
      encBits encNIZKProvePhase :=
    (ComputableInPolyTime.sumInl encBits encBits).of_enc_eq fun _ => rfl
  have hentry : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        ({ owner := q.1.1, phase := .pending q.2.1 } : NIZKProveEntry n))
      encQ (encNIZKProveEntry n) :=
    encNIZKProveEntry_mk_polyTime n (by fun_prop) (hph.comp (by fun_prop))
  have hlistP : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.1.2.proveEntries)
      encQ (encList (encNIZKProveEntry n)) := by fun_prop
  have hst : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        ({ q.1.2 with proveEntries := q.1.2.proveEntries ++
            [{ owner := q.1.1, phase := .pending q.2.1 }] } : NIZKState n))
      encQ (encNIZKState n) :=
    encNIZKState_mk_polyTime n (by fun_prop)
      ((ComputableInPolyTime.snoc (encNIZKProveEntry n)).comp (hlistP.prod hentry))
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.ite_decide hcond (hout.prod hst)
    ((ComputableInPolyTime.const none).prod (by fun_prop))

private theorem computable_nizk_verify (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        fnizkOnInput R stmtBound witBound proofBound q.1.1 (.verify q.2.1 q.2.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits))
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  let encQ :=
    encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) (encProd encBits encBits)
  have hHandle : ComputableInPolyTime (fun h : ℕ => NIZKOutput.verifyHandle h)
      encNat nizkInputPort.reply :=
    (by fun_prop : ComputableInPolyTime
      (fun h : ℕ => (Sum.inr (Sum.inr (Sum.inl h)) : ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool))
      encNat (encSum encNat (encSum encBits (encSum encNat encBool)))).of_enc_eq fun _ => rfl
  have hout : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        some (NIZKOutput.verifyHandle q.1.2.verifyEntries.length)) encQ (nizkPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp (hHandle.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop)))
  have hph : ComputableInPolyTime (fun p : List Bool × List Bool => NIZKVerifyPhase.pending p.1 p.2)
      (encProd encBits encBits) encNIZKVerifyPhase :=
    (ComputableInPolyTime.sumInl (encProd encBits encBits) encBool).of_enc_eq fun _ => rfl
  have hentry : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        ({ owner := q.1.1, phase := .pending q.2.1 q.2.2 } : NIZKVerifyEntry n))
      encQ (encNIZKVerifyEntry n) :=
    encNIZKVerifyEntry_mk_polyTime n (by fun_prop) (hph.comp (by fun_prop))
  have hlistV : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) => q.1.2.verifyEntries)
      encQ (encList (encNIZKVerifyEntry n)) := by fun_prop
  have hst : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × (List Bool × List Bool) =>
        ({ q.1.2 with verifyEntries := q.1.2.verifyEntries ++
            [{ owner := q.1.1, phase := .pending q.2.1 q.2.2 }] } : NIZKState n))
      encQ (encNIZKState n) :=
    encNIZKState_mk_polyTime n (by fun_prop) (by fun_prop)
      ((ComputableInPolyTime.snoc (encNIZKVerifyEntry n)).comp (hlistV.prod hentry))
      (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.ite_decide (computable_nizk_pairBounds n hstmt hproof) (hout.prod hst)
    ((ComputableInPolyTime.const none).prod (by fun_prop))

private theorem computable_nizk_pollHandle (n : ℕ) {E : Type} {encE : E ↪ List Bool}
    (entries : NIZKState n → List E) (ownerOf : E → Fin (n + 1)) (readOut : E → Option NIZKOutput)
    (hentries : ComputableInPolyTime entries (encNIZKState n) (encList encE))
    (howner : ComputableInPolyTime ownerOf encE (encFinEnum (Fin (n + 1))))
    (hread : ComputableInPolyTime readOut encE (nizkPartyPort n).reply) :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × ℕ =>
        (match (entries q.1.2)[q.2]? with
          | some e => if ownerOf e == q.1.1 then readOut e else none
          | none => none, q.1.2))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) encNat)
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  let encQ := encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) encNat
  let encR := encProd encQ encE
  have hst : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × ℕ => q.1.2) encQ (encNIZKState n) := by fun_prop
  have hget : ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × ℕ => (entries q.1.2)[q.2]?)
      encQ (encOption encE) :=
    (ComputableInPolyTime.listGetElem?_binary encE).comp ((hentries.comp hst).prod (by fun_prop))
  have hfp : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × NIZKState n) × ℕ) × E => (ownerOf r.2, r.1.1.1))
      encR (encProd (encFinEnum (Fin (n + 1))) (encFinEnum (Fin (n + 1)))) :=
    (howner.comp (ComputableInPolyTime.snd encQ encE)).prod (by fun_prop)
  have hsome : ComputableInPolyTime
      (fun r : ((Fin (n + 1) × NIZKState n) × ℕ) × E =>
        if ownerOf r.2 == r.1.1.1 then readOut r.2 else none) encR (nizkPartyPort n).reply :=
    (ComputableInPolyTime.ite_decide ((computable_finEq n).comp hfp)
      (hread.comp (ComputableInPolyTime.snd encQ encE))
      (ComputableInPolyTime.const (encOut := (nizkPartyPort n).reply) none)).of_enc_eq fun r => by
        by_cases h : ownerOf r.2 = r.1.1.1 <;> simp [h]
  exact ((ComputableInPolyTime.optionElimWithInput
    (body := fun (q : (Fin (n + 1) × NIZKState n) × ℕ) (e : E) =>
      if ownerOf e == q.1.1 then readOut e else none)
    hget (ComputableInPolyTime.const none) hsome).prod hst).of_enc_eq fun q => by
      cases (entries q.1.2)[q.2]? <;> rfl

private theorem computable_nizk_polls (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ} :
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × ℕ =>
        fnizkOnInput R stmtBound witBound proofBound q.1.1 (.pollProof q.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) encNat)
      (encProd (nizkPartyPort n).reply (encNIZKState n)) ∧
    ComputableInPolyTime
      (fun q : (Fin (n + 1) × NIZKState n) × ℕ =>
        fnizkOnInput R stmtBound witBound proofBound q.1.1 (.pollVerify q.2) q.1.2)
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n)) encNat)
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  have hproofOut : ComputableInPolyTime (fun π : List Bool => some (NIZKOutput.proof π))
      encBits (nizkPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp
      ((by fun_prop : ComputableInPolyTime
        (fun π : List Bool => (Sum.inr (Sum.inl π) : ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool))
        encBits (encSum encNat (encSum encBits (encSum encNat encBool)))).of_enc_eq fun _ => rfl)
  have hphP : ComputableInPolyTime (fun e : NIZKProveEntry n => provePhaseEquiv e.phase)
      (encNIZKProveEntry n) (encSum encBits encBits) :=
    (by fun_prop : ComputableInPolyTime (fun e : NIZKProveEntry n => e.phase)
      (encNIZKProveEntry n) encNIZKProvePhase).of_enc_eq fun _ => rfl
  have hreadP : ComputableInPolyTime
      (fun e : NIZKProveEntry n => match e.phase with | .delivered π => some (.proof π) | _ => none)
      (encNIZKProveEntry n) (nizkPartyPort n).reply :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none) hproofOut).comp
      hphP).of_enc_eq fun ⟨_, ph⟩ => by cases ph <;> rfl
  have hverOut : ComputableInPolyTime (fun ok : Bool => some (NIZKOutput.verified ok))
      encBool (nizkPartyPort n).reply :=
    (ComputableInPolyTime.optionSome _).comp
      ((by fun_prop : ComputableInPolyTime
        (fun ok : Bool => (Sum.inr (Sum.inr (Sum.inr ok)) : ℕ ⊕ List Bool ⊕ ℕ ⊕ Bool))
        encBool (encSum encNat (encSum encBits (encSum encNat encBool)))).of_enc_eq fun _ => rfl)
  have hphV : ComputableInPolyTime (fun e : NIZKVerifyEntry n => verifyPhaseEquiv e.phase)
      (encNIZKVerifyEntry n) (encSum (encProd encBits encBits) encBool) :=
    (by fun_prop : ComputableInPolyTime (fun e : NIZKVerifyEntry n => e.phase)
      (encNIZKVerifyEntry n) encNIZKVerifyPhase).of_enc_eq fun _ => rfl
  have hreadV : ComputableInPolyTime
      (fun e : NIZKVerifyEntry n =>
        match e.phase with | .settled ok => some (.verified ok) | _ => none)
      (encNIZKVerifyEntry n) (nizkPartyPort n).reply :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const none) hverOut).comp
      hphV).of_enc_eq fun ⟨_, ph⟩ => by cases ph <;> rfl
  refine ⟨(computable_nizk_pollHandle n (fun s => s.proveEntries) (fun e => e.owner)
      (fun e => match e.phase with | .delivered π => some (.proof π) | _ => none)
      (by fun_prop) (by fun_prop) hreadP).of_enc_eq fun q => ?_,
    (computable_nizk_pollHandle n (fun s => s.verifyEntries) (fun e => e.owner)
      (fun e => match e.phase with | .settled ok => some (.verified ok) | _ => none)
      (by fun_prop) (by fun_prop) hreadV).of_enc_eq fun q => ?_⟩
  · cases he : q.1.2.proveEntries[q.2]? with
    | none => simp [fnizkOnInput, he]
    | some e => by_cases ho : e.owner = q.1.1 <;> cases hph : e.phase <;>
        simp [fnizkOnInput, he, ho, hph]
  · cases he : q.1.2.verifyEntries[q.2]? with
    | none => simp [fnizkOnInput, he]
    | some e => by_cases ho : e.owner = q.1.1 <;> cases hph : e.phase <;>
        simp [fnizkOnInput, he, ho, hph]

private theorem computable_fnizkOnInput (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : (Fin (n + 1) × NIZKInput) × NIZKState n =>
        fnizkOnInput R stmtBound witBound proofBound p.1.1 p.1.2 p.2)
      (encProd (nizkPartyPort n).query (encNIZKState n))
      (encProd (nizkPartyPort n).reply (encNIZKState n)) := by
  have hpolls := computable_nizk_polls n (R := R) (stmtBound := stmtBound)
    (witBound := witBound) (proofBound := proofBound)
  have hpair : ComputableInPolyTime
      (fun p : (Fin (n + 1) × NIZKInput) × NIZKState n => ((p.1.1, p.2), nizkInputEquiv p.1.2))
      (encProd (nizkPartyPort n).query (encNIZKState n))
      (encProd (encProd (encFinEnum (Fin (n + 1))) (encNIZKState n))
        (encSum (encProd encBits encBits)
          (encSum encNat (encSum (encProd encBits encBits) encNat)))) :=
    (((ComputableInPolyTime.fst (encFinEnum (Fin (n + 1))) nizkInputPort.query).comp
      (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)).prod
      (((ComputableInPolyTime.snd (encFinEnum (Fin (n + 1))) nizkInputPort.query).comp
        (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ => rfl)
  let b1 : (Fin (n + 1) × NIZKState n) → List Bool × List Bool →
      Option NIZKOutput × NIZKState n :=
    fun b sw => fnizkOnInput R stmtBound witBound proofBound b.1 (.prove sw.1 sw.2) b.2
  let b2 : (Fin (n + 1) × NIZKState n) → ℕ → Option NIZKOutput × NIZKState n :=
    fun b h => fnizkOnInput R stmtBound witBound proofBound b.1 (.pollProof h) b.2
  let b3 : (Fin (n + 1) × NIZKState n) → List Bool × List Bool →
      Option NIZKOutput × NIZKState n :=
    fun b sp => fnizkOnInput R stmtBound witBound proofBound b.1 (.verify sp.1 sp.2) b.2
  let b4 : (Fin (n + 1) × NIZKState n) → ℕ → Option NIZKOutput × NIZKState n :=
    fun b h => fnizkOnInput R stmtBound witBound proofBound b.1 (.pollVerify h) b.2
  have ht2 := ComputableInPolyTime.sumElimSnd (left := b3) (right := b4)
    (computable_nizk_verify n hstmt hproof) hpolls.2
  have ht1 := ComputableInPolyTime.sumElimSnd (left := b2)
    (right := fun b s => Sum.elim (b3 b) (b4 b) s) hpolls.1 ht2
  have hsum := (ComputableInPolyTime.sumElimSnd (left := b1)
    (right := fun b s => Sum.elim (b2 b) (fun s' => Sum.elim (b3 b) (b4 b) s') s)
    (computable_nizk_prove n hR hstmt hwit) ht1).comp hpair
  refine hsum.of_enc_eq fun ⟨⟨_, x⟩, _⟩ => ?_
  cases x <;> rfl

private theorem computable_nizk_verdict (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hwit : ComputableInPolyTime witBound encUnary encUnary) :
    ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) =>
        r.1.1.verdict R witBound r.2.1 r.2.2 r.1.2)
      (encProd (encProd (encNIZKState n) (encOption encBits)) (encProd encBits encBits))
      (encProd encBool (encList (encProd encBool (encProd encBits encBits)))) := by
  let encR := encProd (encProd (encNIZKState n) (encOption encBits)) (encProd encBits encBits)
  let encTbl := encList (encProd encBool (encProd encBits encBits))
  have hacc := computable_anyAccepted.comp
    (by fun_prop : ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) =>
        (r.1.1.accepted, r.2))
      encR (encProd (encList (encProd encBits encBits)) (encProd encBits encBits)))
  have hlook := computable_lookupVerify.comp
    (by fun_prop : ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) =>
        (r.1.1.verifyTable, r.2)) encR (encProd encTbl (encProd encBits encBits)))
  have hsecW : ComputableInPolyTime
      (fun q : ((NIZKState n × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
        q.1.1.1.secParam) (encProd encR encBits) encUnary := by fun_prop
  have hwitOk := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le'
      (by fun_prop : ComputableInPolyTime
        (fun q : ((NIZKState n × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          q.2.length) (encProd encR encBits) encUnary)
      (hwit.comp hsecW)).prod
      (hR.comp (by fun_prop : ComputableInPolyTime
        (fun q : ((NIZKState n × Option (List Bool)) × (List Bool × List Bool)) × List Bool =>
          (q.1.1.1.secParam, q.1.2.1, q.2))
        (encProd encR encBits) (encProd encUnary (encProd encBits encBits)))))
  have hwOpt : ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) => r.1.2)
      encR (encOption encBits) := by fun_prop
  have hok := ComputableInPolyTime.optionElimWithInput
    (body := fun (r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool))
      (w : List Bool) => decide (w.length ≤ witBound r.1.1.secParam) && R r.1.1.secParam r.2.1 w)
    hwOpt (ComputableInPolyTime.const false) hwitOk
  have hvt : ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) => r.1.1.verifyTable)
      encR encTbl := by fun_prop
  have hnone := hok.prod (ComputableInPolyTime.cons'
    (hok.prod (ComputableInPolyTime.snd _ _)) hvt)
  have hsome : ComputableInPolyTime
      (fun q : ((NIZKState n × Option (List Bool)) × (List Bool × List Bool)) × Bool =>
        (q.2, q.1.1.1.verifyTable)) (encProd encR encBool) (encProd encBool encTbl) := by fun_prop
  have helse := ComputableInPolyTime.optionElimWithInput
    (body := fun (r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool))
      (b : Bool) => (b, r.1.1.verifyTable)) hlook hnone hsome
  have haccD : ComputableInPolyTime
      (fun r : (NIZKState n × Option (List Bool)) × (List Bool × List Bool) =>
        decide ((r.1.1.accepted.any fun p => p.1 == r.2.2 && p.2 == r.2.1) = true))
      encR encBool :=
    hacc.of_enc_eq fun _ => by simp only [Bool.decide_eq_true, Function.comp_apply]
  refine (ComputableInPolyTime.ite_decide haccD
    ((ComputableInPolyTime.const true).prod hvt) helse).of_enc_eq fun r => ?_
  unfold NIZKState.verdict
  by_cases ha : (r.1.1.accepted.any fun p => p.1 == r.2.2 && p.2 == r.2.1) = true
  · simp [ha, encTbl]
  · cases hl : NIZKState.lookupVerify r.1.1.verifyTable r.2.1 r.2.2 with
    | none => cases r.1.2 <;> simp [ha, hl, encTbl]
    | some b => simp [ha, hl, encTbl]

private theorem computable_pendingProves (n : ℕ) :
    ComputableInPolyTime (NIZKState.pendingProves (n := n))
      (encNIZKState n) (encList (encProd encNat encBits)) := by
  have heq : (NIZKState.pendingProves (n := n)) = fun s =>
      (s.proveEntries.zipIdx.filter fun p =>
          match p.1.phase with | .pending _ => true | .delivered _ => false).map fun p =>
        (p.2, match p.1.phase with | .pending stmt => stmt | .delivered _ => []) := by
    funext s
    unfold NIZKState.pendingProves
    generalize s.proveEntries.zipIdx = l
    induction l with
    | nil => rfl
    | cons p _ ih => rcases p with ⟨⟨_, _ | _⟩, _⟩ <;> simp [ih]
  rw [heq]
  have hph : ComputableInPolyTime (fun p : NIZKProveEntry n × ℕ => provePhaseEquiv p.1.phase)
      (encProd (encNIZKProveEntry n) encUnary) (encSum encBits encBits) :=
    (by fun_prop : ComputableInPolyTime (fun p : NIZKProveEntry n × ℕ => p.1.phase)
      (encProd (encNIZKProveEntry n) encUnary) encNIZKProvePhase).of_enc_eq fun _ => rfl
  have htest : ComputableInPolyTime
      (fun p : NIZKProveEntry n × ℕ =>
        match p.1.phase with | .pending _ => true | .delivered _ => false)
      (encProd (encNIZKProveEntry n) encUnary) encBool :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const (encOut := encBool) true)
      (ComputableInPolyTime.const (encOut := encBool) false)).comp hph).of_enc_eq
      fun ⟨⟨_, ph⟩, _⟩ => by cases ph <;> rfl
  have hstmt : ComputableInPolyTime
      (fun p : NIZKProveEntry n × ℕ =>
        match p.1.phase with | .pending stmt => stmt | .delivered _ => [])
      (encProd (encNIZKProveEntry n) encUnary) encBits :=
    ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encBits) [])).comp hph).of_enc_eq
      fun ⟨⟨_, ph⟩, _⟩ => by cases ph <;> rfl
  have hmap : ComputableInPolyTime
      (fun p : NIZKProveEntry n × ℕ =>
        (p.2, match p.1.phase with | .pending stmt => stmt | .delivered _ => []))
      (encProd (encNIZKProveEntry n) encUnary) (encProd encNat encBits) :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod hstmt
  exact (ComputableInPolyTime.map hmap).comp
    ((ComputableInPolyTime.filter htest).comp (by fun_prop))

private theorem computable_pendingVerifies (n : ℕ) :
    ComputableInPolyTime (NIZKState.pendingVerifies (n := n))
      (encNIZKState n) (encList (encProd encNat (encProd encBits encBits))) := by
  have heq : (NIZKState.pendingVerifies (n := n)) = fun s =>
      (s.verifyEntries.zipIdx.filter fun p =>
          match p.1.phase with | .pending _ _ => true | .settled _ => false).map fun p =>
        (p.2, match p.1.phase with | .pending s pf => (s, pf) | .settled _ => ([], [])) := by
    funext s
    unfold NIZKState.pendingVerifies
    generalize s.verifyEntries.zipIdx = l
    induction l with
    | nil => rfl
    | cons p _ ih => rcases p with ⟨⟨_, _ | _⟩, _⟩ <;> simp [ih]
  rw [heq]
  have hph : ComputableInPolyTime (fun p : NIZKVerifyEntry n × ℕ => verifyPhaseEquiv p.1.phase)
      (encProd (encNIZKVerifyEntry n) encUnary) (encSum (encProd encBits encBits) encBool) :=
    (by fun_prop : ComputableInPolyTime (fun p : NIZKVerifyEntry n × ℕ => p.1.phase)
      (encProd (encNIZKVerifyEntry n) encUnary) encNIZKVerifyPhase).of_enc_eq fun _ => rfl
  have htest : ComputableInPolyTime
      (fun p : NIZKVerifyEntry n × ℕ =>
        match p.1.phase with | .pending _ _ => true | .settled _ => false)
      (encProd (encNIZKVerifyEntry n) encUnary) encBool :=
    ((ComputableInPolyTime.sumElim (ComputableInPolyTime.const (encOut := encBool) true)
      (ComputableInPolyTime.const (encOut := encBool) false)).comp hph).of_enc_eq
      fun ⟨⟨_, ph⟩, _⟩ => by cases ph <;> rfl
  have hsp : ComputableInPolyTime
      (fun p : NIZKVerifyEntry n × ℕ =>
        match p.1.phase with | .pending s pf => (s, pf) | .settled _ => ([], []))
      (encProd (encNIZKVerifyEntry n) encUnary) (encProd encBits encBits) :=
    ((ComputableInPolyTime.sumElim ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encOut := encProd encBits encBits) ([], []))).comp
        hph).of_enc_eq fun ⟨⟨_, ph⟩, _⟩ => by cases ph <;> rfl
  have hmap : ComputableInPolyTime
      (fun p : NIZKVerifyEntry n × ℕ =>
        (p.2, match p.1.phase with | .pending s pf => (s, pf) | .settled _ => ([], [])))
      (encProd (encNIZKVerifyEntry n) encUnary) (encProd encNat (encProd encBits encBits)) :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)).prod hsp
  exact (ComputableInPolyTime.map hmap).comp
    ((ComputableInPolyTime.filter htest).comp (by fun_prop))

private theorem computable_nizk_delProof_pending (n : ℕ) {proofBound : ℕ → ℕ}
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
        if q.1.1.1.acceptsProof proofBound q.2 q.1.1.2.2 then
          ({ q.1.1.1 with
            proveEntries := q.1.1.1.proveEntries.set q.1.1.2.1
              { q.1.2 with phase := .delivered q.1.1.2.2 }
            accepted := (q.1.1.2.2, q.2) :: q.1.1.1.accepted } : NIZKState n)
        else q.1.1.1)
      (encProd (encProd (encProd (encNIZKState n) (encProd encNat encBits)) (encNIZKProveEntry n))
        encBits)
      (encNIZKState n) := by
  let encQ :=
    encProd (encProd (encProd (encNIZKState n) (encProd encNat encBits)) (encNIZKProveEntry n))
      encBits
  have hne : ComputableInPolyTime (fun o : Option Bool => o != some false)
      (encOption encBool) encBool := ComputableInPolyTime.of_finite _
  have hsec : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
        q.1.1.1.secParam) encQ encUnary := by fun_prop
  have hacc := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le'
      (by fun_prop : ComputableInPolyTime
        (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
          q.1.1.2.2.length) encQ encUnary)
      (hproof.comp hsec)).prod
      (hne.comp (computable_lookupVerify.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
            (q.1.1.1.verifyTable, q.2, q.1.1.2.2))
          encQ (encProd (encList (encProd encBool (encProd encBits encBits)))
            (encProd encBits encBits))))))
  have hdel : ComputableInPolyTime (fun pf : List Bool => NIZKProvePhase.delivered pf)
      encBits encNIZKProvePhase :=
    (ComputableInPolyTime.sumInr encBits encBits).of_enc_eq fun _ => rfl
  have hentry : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
        ({ q.1.2 with phase := .delivered q.1.1.2.2 } : NIZKProveEntry n))
      encQ (encNIZKProveEntry n) :=
    encNIZKProveEntry_mk_polyTime n (by fun_prop) (hdel.comp (by fun_prop))
  have hset : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
        q.1.1.1.proveEntries.set q.1.1.2.1 { q.1.2 with phase := .delivered q.1.1.2.2 })
      encQ (encList (encNIZKProveEntry n)) :=
    (ComputableInPolyTime.listSet_binary (encNIZKProveEntry n)).comp
      (((by fun_prop : ComputableInPolyTime
        (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
          (q.1.1.1.proveEntries, q.1.1.2.1))
        encQ (encProd (encList (encNIZKProveEntry n)) encNat))).prod hentry)
  have hmk : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) × List Bool =>
        ({ q.1.1.1 with
          proveEntries := q.1.1.1.proveEntries.set q.1.1.2.1
            { q.1.2 with phase := .delivered q.1.1.2.2 }
          accepted := (q.1.1.2.2, q.2) :: q.1.1.1.accepted } : NIZKState n))
      encQ (encNIZKState n) :=
    encNIZKState_mk_polyTime n (by fun_prop) hset (by fun_prop) (by fun_prop) (by fun_prop)
  exact (ComputableInPolyTime.ite_decide hacc hmk (by fun_prop)).of_enc_eq fun _ => rfl

private theorem computable_nizk_delProof (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ}
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : NIZKState n × (ℕ × List Bool) =>
        fnizkOnBackdoor R witBound proofBound (.deliverProof p.2.1 p.2.2) p.1)
      (encProd (encNIZKState n) (encProd encNat encBits))
      (encProd nizkBackPort.reply (encNIZKState n)) := by
  let encP := encProd (encNIZKState n) (encProd encNat encBits)
  let encR := encProd encP (encNIZKProveEntry n)
  have hget : ComputableInPolyTime
      (fun p : NIZKState n × (ℕ × List Bool) => p.1.proveEntries[p.2.1]?)
      encP (encOption (encNIZKProveEntry n)) :=
    (ComputableInPolyTime.listGetElem?_binary (encNIZKProveEntry n)).comp
      (by fun_prop : ComputableInPolyTime
        (fun p : NIZKState n × (ℕ × List Bool) => (p.1.proveEntries, p.2.1))
        encP (encProd (encList (encNIZKProveEntry n)) encNat))
  have hunpack : ComputableInPolyTime
      (fun r : (NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n =>
        (r, provePhaseEquiv r.2.phase))
      encR (encProd encR (encSum encBits encBits)) :=
    ComputableInPolyTime.id'.prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : (NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n => r.2.phase)
        encR encNIZKProvePhase).of_enc_eq fun _ => rfl)
  let bPend : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) → List Bool → NIZKState n :=
    fun r stmt =>
      if r.1.1.acceptsProof proofBound stmt r.1.2.2 then
        { r.1.1 with
          proveEntries := r.1.1.proveEntries.set r.1.2.1 { r.2 with phase := .delivered r.1.2.2 }
          accepted := (r.1.2.2, stmt) :: r.1.1.accepted }
      else r.1.1
  let bDone : ((NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n) → List Bool → NIZKState n :=
    fun r _ => r.1.1
  have hsome : ComputableInPolyTime
      (fun r : (NIZKState n × (ℕ × List Bool)) × NIZKProveEntry n =>
        match r.2.phase with
        | .pending stmt => bPend r stmt
        | .delivered _ => r.1.1) encR (encNIZKState n) :=
    ((ComputableInPolyTime.sumElimSnd (left := bPend) (right := bDone)
      (computable_nizk_delProof_pending n hproof) (by fun_prop)).comp hunpack).of_enc_eq
      fun ⟨_, ⟨_, ph⟩⟩ => by cases ph <;> rfl
  have hp1 : ComputableInPolyTime (fun p : NIZKState n × (ℕ × List Bool) => p.1)
      encP (encNIZKState n) := by fun_prop
  have hst := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : NIZKState n × (ℕ × List Bool)) (e : NIZKProveEntry n) =>
      match e.phase with
      | .pending stmt => bPend (p, e) stmt
      | .delivered _ => p.1)
    hget hp1 hsome
  refine ((ComputableInPolyTime.const (encOut := nizkBackPort.reply) NIZKBackR.ack).prod
    hst).of_enc_eq fun p => ?_
  cases he : p.1.proveEntries[p.2.1]? with
  | none => simp [fnizkOnBackdoor, he]
  | some e =>
    cases hph : e.phase with
    | delivered _ => simp [fnizkOnBackdoor, he, hph]
    | pending stmt =>
      by_cases ha : p.1.acceptsProof proofBound stmt p.2.2 <;>
        simp [fnizkOnBackdoor, he, hph, ha, bPend]

private theorem computable_nizk_delVerify_pending (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hwit : ComputableInPolyTime witBound encUnary encUnary) :
    ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) ×
          (List Bool × List Bool) =>
        let res := q.1.1.1.verdict R witBound q.2.1 q.2.2 q.1.1.2.2
        ({ q.1.1.1 with
          verifyEntries := q.1.1.1.verifyEntries.set q.1.1.2.1
            { q.1.2 with phase := .settled res.1 }
          verifyTable := res.2 } : NIZKState n))
      (encProd (encProd (encProd (encNIZKState n) (encProd encNat (encOption encBits)))
        (encNIZKVerifyEntry n)) (encProd encBits encBits))
      (encNIZKState n) := by
  let encQ :=
    encProd (encProd (encProd (encNIZKState n) (encProd encNat (encOption encBits)))
      (encNIZKVerifyEntry n)) (encProd encBits encBits)
  have hv := (computable_nizk_verdict n hR hwit).comp
    (by fun_prop : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) ×
          (List Bool × List Bool) => ((q.1.1.1, q.1.1.2.2), q.2))
      encQ (encProd (encProd (encNIZKState n) (encOption encBits)) (encProd encBits encBits)))
  have hsettled : ComputableInPolyTime (fun ok : Bool => NIZKVerifyPhase.settled ok)
      encBool encNIZKVerifyPhase :=
    (ComputableInPolyTime.sumInr (encProd encBits encBits) encBool).of_enc_eq fun _ => rfl
  have hentry : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) ×
          (List Bool × List Bool) =>
        ({ q.1.2 with phase := .settled (q.1.1.1.verdict R witBound q.2.1 q.2.2 q.1.1.2.2).1 } :
          NIZKVerifyEntry n))
      encQ (encNIZKVerifyEntry n) :=
    encNIZKVerifyEntry_mk_polyTime n (by fun_prop)
      (hsettled.comp ((ComputableInPolyTime.fst _ _).comp hv))
  have hset := (ComputableInPolyTime.listSet_binary (encNIZKVerifyEntry n)).comp
    ((by fun_prop : ComputableInPolyTime
      (fun q : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) ×
          (List Bool × List Bool) => (q.1.1.1.verifyEntries, q.1.1.2.1))
      encQ (encProd (encList (encNIZKVerifyEntry n)) encNat)).prod hentry)
  exact encNIZKState_mk_polyTime n (by fun_prop) (by fun_prop) hset (by fun_prop)
    ((ComputableInPolyTime.snd _ _).comp hv)

private theorem computable_nizk_delVerify (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hwit : ComputableInPolyTime witBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : NIZKState n × (ℕ × Option (List Bool)) =>
        fnizkOnBackdoor R witBound proofBound (.deliverVerify p.2.1 p.2.2) p.1)
      (encProd (encNIZKState n) (encProd encNat (encOption encBits)))
      (encProd nizkBackPort.reply (encNIZKState n)) := by
  let encP := encProd (encNIZKState n) (encProd encNat (encOption encBits))
  let encR := encProd encP (encNIZKVerifyEntry n)
  have hget : ComputableInPolyTime
      (fun p : NIZKState n × (ℕ × Option (List Bool)) => p.1.verifyEntries[p.2.1]?)
      encP (encOption (encNIZKVerifyEntry n)) :=
    (ComputableInPolyTime.listGetElem?_binary (encNIZKVerifyEntry n)).comp
      (by fun_prop : ComputableInPolyTime
        (fun p : NIZKState n × (ℕ × Option (List Bool)) => (p.1.verifyEntries, p.2.1))
        encP (encProd (encList (encNIZKVerifyEntry n)) encNat))
  have hunpack : ComputableInPolyTime
      (fun r : (NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n =>
        (r, verifyPhaseEquiv r.2.phase))
      encR (encProd encR (encSum (encProd encBits encBits) encBool)) :=
    ComputableInPolyTime.id'.prod
      ((by fun_prop : ComputableInPolyTime
        (fun r : (NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n => r.2.phase)
        encR encNIZKVerifyPhase).of_enc_eq fun _ => rfl)
  let bPend : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) →
      (List Bool × List Bool) → NIZKState n :=
    fun r sp =>
      let res := r.1.1.verdict R witBound sp.1 sp.2 r.1.2.2
      { r.1.1 with
        verifyEntries := r.1.1.verifyEntries.set r.1.2.1 { r.2 with phase := .settled res.1 }
        verifyTable := res.2 }
  let bDone : ((NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n) → Bool → NIZKState n :=
    fun r _ => r.1.1
  have hsome : ComputableInPolyTime
      (fun r : (NIZKState n × (ℕ × Option (List Bool))) × NIZKVerifyEntry n =>
        match r.2.phase with
        | .pending stmt proof => bPend r (stmt, proof)
        | .settled _ => r.1.1) encR (encNIZKState n) :=
    ((ComputableInPolyTime.sumElimSnd (left := bPend) (right := bDone)
      (computable_nizk_delVerify_pending n hR hwit) (by fun_prop)).comp hunpack).of_enc_eq
      fun ⟨_, ⟨_, ph⟩⟩ => by cases ph <;> rfl
  have hp1 : ComputableInPolyTime (fun p : NIZKState n × (ℕ × Option (List Bool)) => p.1)
      encP (encNIZKState n) := by fun_prop
  have hst := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : NIZKState n × (ℕ × Option (List Bool))) (e : NIZKVerifyEntry n) =>
      match e.phase with
      | .pending stmt proof => bPend (p, e) (stmt, proof)
      | .settled _ => p.1)
    hget hp1 hsome
  refine ((ComputableInPolyTime.const (encOut := nizkBackPort.reply) NIZKBackR.ack).prod
    hst).of_enc_eq fun p => ?_
  cases he : p.1.verifyEntries[p.2.1]? with
  | none => simp [fnizkOnBackdoor, he]
  | some e => cases hph : e.phase <;> simp [fnizkOnBackdoor, he, hph, bPend]

private theorem computable_fnizkOnBackdoor (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    ComputableInPolyTime
      (fun p : NIZKBackQ × NIZKState n => fnizkOnBackdoor R witBound proofBound p.1 p.2)
      (encProd nizkBackPort.query (encNIZKState n))
      (encProd nizkBackPort.reply (encNIZKState n)) := by
  have hpend : ComputableInPolyTime
      (fun s : NIZKState n => NIZKBackR.pending s.pendingProves s.pendingVerifies)
      (encNIZKState n) nizkBackPort.reply :=
    ((ComputableInPolyTime.sumInl _ encUnit).comp
      ((computable_pendingProves n).prod (computable_pendingVerifies n))).of_enc_eq fun _ => rfl
  let bPoll : NIZKState n → Unit → NIZKBackR × NIZKState n :=
    fun s _ => fnizkOnBackdoor R witBound proofBound .poll s
  let bP : NIZKState n → ℕ × List Bool → NIZKBackR × NIZKState n :=
    fun s hp => fnizkOnBackdoor R witBound proofBound (.deliverProof hp.1 hp.2) s
  let bV : NIZKState n → ℕ × Option (List Bool) → NIZKBackR × NIZKState n :=
    fun s hw => fnizkOnBackdoor R witBound proofBound (.deliverVerify hw.1 hw.2) s
  have hpoll : ComputableInPolyTime (fun p : NIZKState n × Unit => bPoll p.1 p.2)
      (encProd (encNIZKState n) encUnit) (encProd nizkBackPort.reply (encNIZKState n)) :=
    (hpend.comp (by fun_prop)).prod (by fun_prop)
  have hswap : ComputableInPolyTime
      (fun p : NIZKBackQ × NIZKState n => (p.2, nizkBackQEquiv p.1))
      (encProd nizkBackPort.query (encNIZKState n))
      (encProd (encNIZKState n)
        (encSum encUnit
          (encSum (encProd encNat encBits) (encProd encNat (encOption encBits))))) :=
    (ComputableInPolyTime.snd _ _).prod ((ComputableInPolyTime.fst _ _).of_enc_eq fun _ => rfl)
  have htail := ComputableInPolyTime.sumElimSnd (left := bP) (right := bV)
    (computable_nizk_delProof n hproof) (computable_nizk_delVerify n hR hwit)
  have hsum := (ComputableInPolyTime.sumElimSnd (left := bPoll)
    (right := fun s u => Sum.elim (bP s) (bV s) u) hpoll htail).comp hswap
  refine hsum.of_enc_eq fun ⟨q, _⟩ => ?_
  cases q <;> rfl

/-- Uniform strict-PPT certificate for `fnizk` given polynomial-time relation `R` and polynomial
length bounds `stmtBound`, `witBound`, `proofBound`. -/
theorem fnizk_isPPT (n : ℕ) {R : ℕ → List Bool → List Bool → Bool}
    {stmtBound witBound proofBound : ℕ → ℕ}
    (hR : ComputableInPolyTime (fun ⟨κ, stmt, wit⟩ => R κ stmt wit)
      (encProd encUnary (encProd encBits encBits)) encBool)
    (hstmt : ComputableInPolyTime stmtBound encUnary encUnary)
    (hwit : ComputableInPolyTime witBound encUnary encUnary)
    (hproof : ComputableInPolyTime proofBound encUnary encUnary) :
    (fnizk n R stmtBound witBound proofBound).IsPPT (nizkPartyPort n) nizkBackPort := by
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin (n + 1)) => encNIZKState n { secParam := p.1 })
      (encProd encUnary (encFinite (Finset (Fin (n + 1))))) encBits :=
    (by fun_prop : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin (n + 1)) => ({ secParam := p.1 } : NIZKState n))
      (encProd encUnary (encFinite (Finset (Fin (n + 1))))) (encNIZKState n)).of_enc_eq fun _ => rfl
  have hwordIn : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let q := (nizkPartyPort n).queryDecoder.decode p.1
        let r := fnizkOnInput R stmtBound witBound proofBound q.1 q.2
          ((nizkStateDecoder n).decode p.2)
        ((nizkPartyPort n).reply r.1, encNIZKState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_fnizkOnInput n hR hstmt hwit hproof).comp
      (((nizkPartyPort n).queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst _ _)).prod ((nizkStateDecoder n).computableInPolyTime.comp
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  have hwordBack : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let r := fnizkOnBackdoor R witBound proofBound (nizkBackPort.queryDecoder.decode p.1)
          ((nizkStateDecoder n).decode p.2)
        (nizkBackPort.reply r.1, encNIZKState n r.2))
      (encProd encBits encBits) (encProd encBits encBits) :=
    ((computable_fnizkOnBackdoor n hR hwit hproof).comp
      ((nizkBackPort.queryDecoder.computableInPolyTime.comp
        (ComputableInPolyTime.fst _ _)).prod ((nizkStateDecoder n).computableInPolyTime.comp
          (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl
  refine ⟨{
    stateCodec := nizkStateCodec n
    init := hinit.isPPTOn.congr fun _ => by
      simp only [fnizk, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map]; rfl
    onInput := hwordIn.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fnizk, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    onBackdoor := hwordBack.isPPTOn.congr fun _ => by
      simp only [IdealFunctionality.wordStep, fnizk, StateT.run, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map]; rfl
    normalize := (nizkStateDecoder n).computableInPolyTime.of_enc_eq fun _ => rfl
    growth := fun req => 12 * req.length + 8 * n + 16
    growth_poly := PolyBounded.of_forall_le (8 * n + 28) 1 fun w => by
      simp only [pow_one, Nat.mul_add, Nat.add_mul, Nat.mul_one]; omega
    preserve_onInput := fnizk_preserve_onInput n R stmtBound witBound proofBound
    preserve_onBackdoor := fnizk_preserve_onBackdoor n R stmtBound witBound proofBound }⟩

end Cslib.Crypto.Protocols.UC
