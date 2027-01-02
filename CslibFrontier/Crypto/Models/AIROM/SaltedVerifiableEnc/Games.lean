/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector

/-!
# Salted Verifiable Encryption: Secrecy and Soundness Experiments, Reduction, and Query Bounds

This module defines the `BF-ROM` and `AI-ROM` secrecy and soundness/extractability experiments,
games, explicit `CDH` reduction, and query-count preservation lemmas for the salted verifiable
encryption scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs`:

* **Secrecy experiments**: single-challenge ciphertext real-vs-random (`IND$-CPA`) and
  left-vs-right (`IND-CPA`) experiments (`saltedVEncRealExp`, `saltedVEncRandExp`,
  `saltedVEncLRExp`), their `AI-ROM` games, the salted `CDH` experiment `saltedVEncCDHExp`, and
  the explicit `2 * T`-query random-self-reducible inverter `vencToCDH` wrapped in
  `saltedVEncExtractCDHGame`. (Ciphertext secrecy omits the consistency proof because any publicly
  verifiable proof for `stmt = w * g` trivially distinguishes `w0 != w1` via `saltedVEncVerify`
  when `k |-> k * g` is injective.)
* **Soundness / extractability experiments**: `saltedVEncSoundExp` (verifying proof while checked
  trustee decryption fails to recover any discrete logarithm of `stmt`) and
  `saltedVEncFalseStmtExp` (verifying proof on a false statement `not exists w, w * g = stmt`),
  together with their `AI-ROM` games.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSecInput`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSecAction`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncLRReq`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncOnline`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncAdversary`: secrecy adversary interface.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSoundInput`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSoundOutput`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSoundOnline`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.VEncSoundAdversary`: soundness adversary interface.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncRealExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncRandExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncLRExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncRealGame`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncRandGame`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncLRGame`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncCDHExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.vencToCDH`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncExtractCDHGame`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSoundExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncSoundGame`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncFalseStmtExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncFalseStmtGame`: experiments and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncRealExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncRandExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncLRExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_vencToCDH`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncSoundExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableEnc.isQueryBounded_saltedVEncFalseStmtExp`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Adversary Interfaces -/

/-- Input delivered to a two-stage secrecy adversary: salt, trustee public key, and optional
`(state, ciphertext)` challenge reply. -/
public structure VEncSecInput (Salt G State : Type) (q κ : ℕ) where
  /-- Public salt. -/
  salt : Salt
  /-- Trustee public key `skT * g`. -/
  pkT : G
  /-- Stage-2 state and challenge ciphertext, or `none` in stage 1. -/
  challenge : Option (State × VEncCiphertext G q κ)

/-- Action output by a two-stage secrecy adversary. -/
public inductive VEncSecAction (Req State : Type) where
  /-- Request challenge encryption of `req` carrying `nextState` into stage 2. -/
  | challenge (req : Req) (nextState : State)
  /-- Output final distinguishing bit `bit`. -/
  | guess (bit : Bool)

/-- Challenge request for single-challenge left-vs-right `IND-CPA`: context label and witness
pair `(left, right)`. -/
public structure VEncLRReq (Lbl : Type) (q : ℕ) where
  /-- Associated context label. -/
  lbl : Lbl
  /-- Left witness (`side = false`). -/
  left : ZMod q
  /-- Right witness (`side = true`). -/
  right : ZMod q

/-- Online two-stage secrecy adversary callback. -/
public abbrev VEncOnline (Salt G Lbl State Req : Type) (q κ : ℕ) : Type :=
  VEncSecInput Salt G State q κ →
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) (VEncSecAction Req State)

/-- `(S, T)`-`AI-ROM` secrecy adversary type. -/
public abbrev VEncAdversary (Salt G Lbl State Req : Type) (q κ S : ℕ) : Type :=
  AIROMAdversary (VEncDomain Salt G Lbl q κ) (VEncRange q κ) S
    (VEncSecInput Salt G State q κ) (VEncSecAction Req State)

/-- Input to a soundness / decryption-extractability adversary. -/
public structure VEncSoundInput (Salt G : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- Trustee public key `skT * g`. -/
  pkT : G

/-- Candidate forgery `(lbl, stmt, ct, proof)` output by a soundness adversary. -/
public structure VEncSoundOutput (G Lbl : Type) (q κ : ℕ) where
  /-- Associated context label. -/
  lbl : Lbl
  /-- Target discrete-logarithm statement. -/
  stmt : G
  /-- Ciphertext under `pkT`. -/
  ct : VEncCiphertext G q κ
  /-- Claimed consistency proof. -/
  proof : VEncProof G q κ

/-- Online soundness / decryption-extractability adversary callback. -/
public abbrev VEncSoundOnline (Salt G Lbl : Type) (q κ : ℕ) : Type :=
  VEncSoundInput Salt G →
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) (VEncSoundOutput G Lbl q κ)

/-- `(S, T)`-`AI-ROM` soundness / decryption-extractability adversary type. -/
public abbrev VEncSoundAdversary (Salt G Lbl : Type) (q κ S : ℕ) : Type :=
  AIROMAdversary (VEncDomain Salt G Lbl q κ) (VEncRange q κ) S
    (VEncSoundInput Salt G) (VEncSoundOutput G Lbl q κ)

/-- Input `(salt, pkT, eph)` to the salted `CDH` experiment over `VEncDomain`. -/
public structure VEncCDHInput (Salt G : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- First group element `skT * g`. -/
  pkT : G
  /-- Second group element `rStar * g`. -/
  eph : G

/-! ### Loops, Experiments, Reduction, and Games -/

section LoopsAndReduction

variable {Salt G Lbl State Req : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-challenge real secrecy loop encrypting `selWitness req` under `selLbl req`. -/
@[expose] public noncomputable def saltedVEncRealLoop (g : G) (selLbl : Req → Lbl)
    (selWitness : Req → ZMod q) (a : Salt) (skT : ZMod q) (w0 r0 r1 : Fin κ → ZMod q)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let pkT := skT • g
  match ← B ⟨a, pkT, none⟩ with
  | .guess b => pure b
  | .challenge req st =>
    let lbl := selLbl req
    let w := selWitness req
    let m0 ← OracleComp.pi fun i : Fin κ =>
      ProbOracleComp.query (a, .enc pkT (r0 i • g) (r0 i • pkT) lbl i false)
    let m1 ← OracleComp.pi fun i : Fin κ =>
      ProbOracleComp.query (a, .enc pkT (r1 i • g) (r1 i • pkT) lbl i true)
    let ct : VEncCiphertext G q κ :=
      { left := fun i => ⟨r0 i • g, w0 i + (m0 i).1⟩
        right := fun i => ⟨r1 i • g, (w - w0 i) + (m1 i).1⟩ }
    match ← B ⟨a, pkT, some (st, ct)⟩ with
    | .guess b => pure b
    | .challenge _ _ => pure false

/-- Single-challenge ideal random-ciphertext secrecy loop. -/
@[expose] public noncomputable def saltedVEncRandLoop [NeZero q] (g : G) (a : Salt) (skT : ZMod q)
    (r0 r1 : Fin κ → ZMod q) (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let pkT := skT • g
  match ← B ⟨a, pkT, none⟩ with
  | .guess b => pure b
  | .challenge _ st =>
    let u0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
    let u1 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
    let ct : VEncCiphertext G q κ :=
      { left := fun i => ⟨r0 i • g, u0 i⟩
        right := fun i => ⟨r1 i • g, u1 i⟩ }
    match ← B ⟨a, pkT, some (st, ct)⟩ with
    | .guess b => pure b
    | .challenge _ _ => pure false

/-- Black-box `2 * T`-query random-self-reducible `CDH` reduction from a two-stage secrecy
adversary: for `T = 0` returns `0` with zero queries; for `T = t + 1`, shifts the single `CDH`
challenge `inp.eph` by uniform `(a0, a1)` across all `2 * kappa` branches, logs queries via
`OracleComp.traceHandler`, samples `idx : Fin (2 * t + 2)` over the padded log (mapping `.proof`
entries and out-of-range indices to `0`), and unshifts `.enc` entries by `shift * inp.pkT`. -/
@[expose] public noncomputable def vencToCDH [NeZero q] (g : G) (T : ℕ)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    VEncCDHInput Salt G →
      ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) G :=
  fun inp =>
    match T with
    | 0 => pure 0
    | t + 1 =>
      let trace := OracleComp.traceHandler
        (ProbOracleComp.query (spec := fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ))
        (fun d _ => [d])
      ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q)) >>= fun a0 =>
        ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q)) >>= fun a1 =>
          ((ProbOracleComp.simulateState trace (B ⟨inp.salt, inp.pkT, none⟩)).run [] >>=
            fun (r1, l1) =>
              match r1 with
              | .guess _ => pure l1
              | .challenge _ st => do
                let u0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
                let u1 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
                let ct : VEncCiphertext G q κ :=
                  { left := fun i => ⟨inp.eph + a0 i • g, u0 i⟩
                    right := fun i => ⟨inp.eph + a1 i • g, u1 i⟩ }
                let (_, l2) ←
                  (ProbOracleComp.simulateState trace
                    (B ⟨inp.salt, inp.pkT, some (st, ct)⟩)).run l1
                pure l2) >>= fun log =>
            ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun idx =>
              let cands := log.map fun (_, tag) =>
                match tag with
                | .enc _ _ dh _ i b => dh - (if b then a1 i else a0 i) • inp.pkT
                | .proof _ _ _ _ => 0
              pure (cands.getD idx.val 0)

/-- `vencToCDH g T B` makes at most `2 * T` random-oracle queries whenever `B` is `T`-query
bounded per stage. -/
public theorem isQueryBounded_vencToCDH [NeZero q] {T : ℕ} (g : G)
    {B : VEncOnline Salt G Lbl State Req q κ} (hB : ∀ c, (B c).IsQueryBounded T)
    (inp : VEncCDHInput Salt G) :
    (vencToCDH g T B inp).IsQueryBounded (2 * T) := by
  cases T with
  | zero => exact .pure 0 0
  | succ t =>
    unfold vencToCDH
    let trace := OracleComp.traceHandler
      (ProbOracleComp.query (spec := fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ))
      (fun d _ => [d])
    have htrace (d : VEncDomain Salt G Lbl q κ) (l : List (VEncDomain Salt G Lbl q κ)) :
        (trace d l).IsQueryBounded 1 := by
      simp only [trace, OracleComp.traceHandler_apply, map_eq_pure_bind]
      exact (IsQueryBounded.query d).bind fun _ => .pure _ 0
    have hpick (log : List (VEncDomain Salt G Lbl q κ))
        (a0 a1 : Fin κ → ZMod q) :
        (ProbOracleComp.sample ($ᵗ Fin (2 * t + 2)) >>= fun idx =>
          (pure ((log.map fun (_, tag) => match tag with
            | .enc _ _ dh _ i b => dh - (if b then a1 i else a0 i) • inp.pkT
            | .proof _ _ _ _ => 0).getD idx.val 0) :
            ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) G)
        ).IsQueryBounded 0 :=
      ((IsQueryBounded.sample _).bind fun _ => .pure _ 0).mono (Nat.zero_add _).le
    refine ((IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind (m := 2 * t + 2) fun a0 =>
      ((IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind (m := 2 * t + 2) fun a1 =>
        ((((simulateState_isQueryBounded trace htrace (hB ⟨inp.salt, inp.pkT, none⟩) []).bind
          (m := t + 1) fun ⟨r1, l1⟩ => ?_).mono (by omega : 1 * (t + 1) + (t + 1) ≤ 2 * t + 2)).bind
          (m := 0) fun log => hpick log a0 a1).mono (Nat.add_zero _).le).mono
        (Nat.zero_add _).le).mono (by omega : 0 + (2 * t + 2) ≤ 2 * (t + 1))
    dsimp only
    cases r1 with
    | guess _ => exact .pure l1 (t + 1)
    | challenge _ st =>
      exact ((IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind (m := t + 1) fun u0 =>
        ((IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind (m := t + 1) fun u1 =>
          ((simulateState_isQueryBounded trace htrace (hB _) l1).mono
            (by omega : 1 * (t + 1) ≤ t + 1)).bind (m := 0) fun ⟨_, l2⟩ => .pure l2 0).mono
          (by omega : 0 + (t + 1 + 0) ≤ t + 1)).mono (Nat.zero_add _).le

end LoopsAndReduction

section Experiments

variable {Salt G Lbl State Req : Type} {q κ : ℕ}
  [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- Single-challenge real `IND$-CPA` secrecy experiment. -/
@[expose] public noncomputable def saltedVEncRealExp (g : G) (selLbl : Req → Lbl)
    (selWitness : Req → ZMod q) (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
  let w0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
  let r0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
  let r1 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
  saltedVEncRealLoop g selLbl selWitness a skT w0 r0 r1 B

/-- Single-challenge ideal random-ciphertext `IND$-CPA` experiment. -/
@[expose] public noncomputable def saltedVEncRandExp (g : G)
    (B : VEncOnline Salt G Lbl State Req q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r0 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
  let r1 ← ProbOracleComp.sample ($ᵗ (Fin κ → ZMod q))
  saltedVEncRandLoop g a skT r0 r1 B

/-- Single-challenge left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedVEncLRExp (g : G) (side : Bool)
    (B : VEncOnline Salt G Lbl State (VEncLRReq Lbl q) q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool :=
  saltedVEncRealExp g VEncLRReq.lbl (fun req => if side then req.right else req.left) B

/-- Salted `CDH` experiment over `(G, g)` with random oracle `VEncDomain -> VEncRange`. -/
@[expose] public noncomputable def saltedVEncCDHExp (g : G)
    (C : VEncCDHInput Salt G →
      ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) G) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
  let rStar ← ProbOracleComp.sample ($ᵗ ZMod q)
  let dh ← C ⟨a, skT • g, rStar • g⟩
  pure (@decide (dh = (rStar * skT) • g) (Classical.propDecidable _))

/-- Soundness / decryption-extractability experiment: adversary receives `(a, skT * g)` and outputs
`(lbl, stmt, ct, proof)`, winning iff `proof` verifies while checked trustee decryption fails to
recover any discrete logarithm of `stmt`. -/
@[expose] public noncomputable def saltedVEncSoundExp [DecidableEq G] (g : G)
    (B : VEncSoundOnline Salt G Lbl q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
  let pkT := skT • g
  let out ← B ⟨a, pkT⟩
  let ct := out.ct
  let left := ct.left
  let right := ct.right
  let prf := out.proof
  let resp := prf.resp
  let com : VEncCommit G q κ := ⟨prf.schnorrCom, prf.shareImg, ct⟩
  let chal ← ProbOracleComp.query (a, .proof pkT out.lbl out.stmt com)
  let m0 ← OracleComp.pi fun i : Fin κ =>
    ProbOracleComp.query (a, .enc pkT (left i).eph (skT • (left i).eph) out.lbl i false)
  let m1 ← OracleComp.pi fun i : Fin κ =>
    ProbOracleComp.query (a, .enc pkT (right i).eph (skT • (right i).eph) out.lbl i true)
  let verified :=
    decide (resp.schnorrResp • g = com.schnorrCom + chal.1 • out.stmt) &&
      (List.finRange κ).all fun i =>
        let b := chal.2 i
        let target := if b then out.stmt - com.shareImg i else com.shareImg i
        let br := if b then right i else left i
        let mask := if b then (m1 i).1 else (m0 i).1
        decide (resp.openShare i • g = target ∧
          resp.openRand i • g = br.eph ∧
          br.body = resp.openShare i + mask)
  let decNone := (List.finRange κ).all fun i =>
    let w' := ((left i).body - (m0 i).1) + ((right i).body - (m1 i).1)
    decide (w' • g ≠ out.stmt)
  pure (verified && decNone)

/-- False-statement soundness experiment: adversary wins iff its proof verifies for a statement
`stmt` admitting no discrete logarithm `w * g = stmt`. -/
@[expose] public noncomputable def saltedVEncFalseStmtExp [DecidableEq G] (g : G)
    (B : VEncSoundOnline Salt G Lbl q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
  let pkT := skT • g
  let out ← B ⟨a, pkT⟩
  let ct := out.ct
  let left := ct.left
  let right := ct.right
  let prf := out.proof
  let resp := prf.resp
  let com : VEncCommit G q κ := ⟨prf.schnorrCom, prf.shareImg, ct⟩
  let chal ← ProbOracleComp.query (a, .proof pkT out.lbl out.stmt com)
  let masks ← OracleComp.pi fun i : Fin κ =>
    let b := chal.2 i
    let br := if b then right i else left i
    ProbOracleComp.query (a, .enc pkT br.eph (resp.openRand i • pkT) out.lbl i b)
  let verified :=
    decide (resp.schnorrResp • g = com.schnorrCom + chal.1 • out.stmt) &&
      (List.finRange κ).all fun i =>
        let b := chal.2 i
        let target := if b then out.stmt - com.shareImg i else com.shareImg i
        let br := if b then right i else left i
        decide (resp.openShare i • g = target ∧
          resp.openRand i • g = br.eph ∧
          br.body = resp.openShare i + (masks i).1)
  let falseStmt := @decide (¬ ∃ w : ZMod q, w • g = out.stmt) (Classical.propDecidable _)
  pure (verified && falseStmt)

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G] [Fintype Lbl] [DecidableEq Lbl]

/-- The `AI-ROM` real `IND$-CPA` secrecy game. -/
@[expose] public noncomputable def saltedVEncRealGame {S : ℕ} (g : G)
    (A : VEncAdversary Salt G Lbl State (Lbl × ZMod q) q κ S) : Game :=
  airomGame (saltedVEncRealExp g Prod.fst Prod.snd) A

/-- The `AI-ROM` ideal random-ciphertext `IND$-CPA` secrecy game. -/
@[expose] public noncomputable def saltedVEncRandGame {S : ℕ} (g : G)
    (A : VEncAdversary Salt G Lbl State (Lbl × ZMod q) q κ S) : Game :=
  airomGame (saltedVEncRandExp g) A

/-- The `AI-ROM` left-vs-right `IND-CPA` secrecy game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedVEncLRGame {S : ℕ} (g : G) (side : Bool)
    (A : VEncAdversary Salt G Lbl State (VEncLRReq Lbl q) q κ S) : Game :=
  airomGame (saltedVEncLRExp g side) A

/-- The `BF-ROM` query-extraction `CDH` game running `saltedVEncCDHExp g` on the explicit
`2 * T`-query inverter `vencToCDH g T B`. Carries no adversary efficiency class or inverter
efficiency witness, so bounding it directly is a reduction step rather than a standalone
computational hardness assumption. -/
@[expose] public noncomputable def saltedVEncExtractCDHGame {P : ℕ} (g : G) (T : ℕ)
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    (B : VEncOnline Salt G Lbl State Req q κ) : Game :=
  bfromGame O (saltedVEncCDHExp g) (vencToCDH g T B)

/-- The `AI-ROM` soundness / decryption-extractability game. -/
@[expose] public noncomputable def saltedVEncSoundGame {S : ℕ} (g : G)
    (A : VEncSoundAdversary Salt G Lbl q κ S) : Game :=
  airomGame (saltedVEncSoundExp g) A

/-- The `AI-ROM` false-statement soundness game. -/
@[expose] public noncomputable def saltedVEncFalseStmtGame {S : ℕ} (g : G)
    (A : VEncSoundAdversary Salt G Lbl q κ S) : Game :=
  airomGame (saltedVEncFalseStmtExp g) A

end Games

/-! ### Query Bounds -/

/-- `saltedVEncRealExp` lifts a per-stage `T`-query adversary to `2 * T + 2 * kappa` queries. -/
public theorem isQueryBounded_saltedVEncRealExp {T : ℕ} (g : G) (selLbl : Req → Lbl)
    (selWitness : Req → ZMod q) {B : VEncOnline Salt G Lbl State Req q κ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVEncRealExp g selLbl selWitness B).IsQueryBounded (2 * T + 2 * κ) := by
  unfold saltedVEncRealExp saltedVEncRealLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skT =>
      (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun w0 =>
        (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun r0 =>
          (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun r1 =>
            (hB ⟨a, skT • g, none⟩).bind (m := κ + κ + T) fun resp => ?_).mono (by omega)
  cases resp with
  | guess b => exact .pure b _
  | challenge req st =>
    refine ((isQueryBounded_pi_query _).bind fun m0 =>
      (isQueryBounded_pi_query _).bind fun m1 =>
        (hB _).bind (m := 0) fun resp2 => ?_).mono (by omega)
    cases resp2 with
    | guess b => exact .pure b 0
    | challenge _ _ => exact .pure false 0

/-- `saltedVEncRandExp` lifts a per-stage `T`-query adversary to `2 * T` queries. -/
public theorem isQueryBounded_saltedVEncRandExp {T : ℕ} (g : G)
    {B : VEncOnline Salt G Lbl State Req q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVEncRandExp g B).IsQueryBounded (2 * T) := by
  unfold saltedVEncRandExp saltedVEncRandLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skT =>
      (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun r0 =>
        (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun r1 =>
          (hB ⟨a, skT • g, none⟩).bind (m := T) fun resp => ?_).mono (by omega)
  cases resp with
  | guess b => exact .pure b _
  | challenge _ st =>
    refine ((IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun u0 =>
      (IsQueryBounded.sample ($ᵗ (Fin κ → ZMod q))).bind fun u1 =>
        (hB _).bind (m := 0) fun resp2 => ?_).mono (by omega)
    cases resp2 with
    | guess b => exact .pure b 0
    | challenge _ _ => exact .pure false 0

/-- `saltedVEncLRExp` lifts a per-stage `T`-query adversary to `2 * T + 2 * kappa` queries. -/
public theorem isQueryBounded_saltedVEncLRExp {T : ℕ} (g : G) (side : Bool)
    {B : VEncOnline Salt G Lbl State (VEncLRReq Lbl q) q κ}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVEncLRExp g side B).IsQueryBounded (2 * T + 2 * κ) :=
  isQueryBounded_saltedVEncRealExp g VEncLRReq.lbl
    (fun req => if side then req.right else req.left) hB

/-- `saltedVEncSoundExp` lifts a `T`-query adversary to `T + 2 * kappa + 1` queries. -/
public theorem isQueryBounded_saltedVEncSoundExp [DecidableEq G] {T : ℕ} (g : G)
    {B : VEncSoundOnline Salt G Lbl q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVEncSoundExp g B).IsQueryBounded (T + 2 * κ + 1) := by
  unfold saltedVEncSoundExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skT =>
      (hB ⟨a, skT • g⟩).bind fun out =>
        (IsQueryBounded.query _).bind fun _ =>
          (isQueryBounded_pi_query _).bind fun _ =>
            (isQueryBounded_pi_query _).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedVEncFalseStmtExp` lifts a `T`-query adversary to `T + kappa + 1` queries. -/
public theorem isQueryBounded_saltedVEncFalseStmtExp [DecidableEq G] {T : ℕ} (g : G)
    {B : VEncSoundOnline Salt G Lbl q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVEncFalseStmtExp g B).IsQueryBounded (T + κ + 1) := by
  unfold saltedVEncFalseStmtExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ ZMod q)).bind fun skT =>
      (hB ⟨a, skT • g⟩).bind fun out =>
        (IsQueryBounded.query _).bind fun _ =>
          (isQueryBounded_pi_query _).bind fun _ => .pure _ 0).mono (by omega)

end Experiments

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
