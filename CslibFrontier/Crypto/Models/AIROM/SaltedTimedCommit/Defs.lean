/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.WesolowskiVDF
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
import Mathlib.Tactic.DeriveFintype

/-!
# Salted Random-Oracle Verifiable Timed Commitments: Definitions and Correctness

This module defines a Wesolowski-style verifiable timed commitment over a commutative group `G`,
salted by a public salt `a : Salt` and driven by a single random oracle
`H : Salt x SaltedTCTag x G x G -> R` into an additive group `R` of messages. The oracle serves
two domain-separated purposes:

* `SaltedTCTag.chal`: `H (a, chal, x, y)` is mapped by `chal : R -> Nat` to the Fiat-Shamir
  challenge `l` of the Wesolowski proof that `y = eval x t` (`PietrzakVDF.eval x t = x ^ 2 ^ t`).
* `SaltedTCTag.mask`: `H (a, mask, x, eval x t)` masks the committed message `m`.

A commitment to `m` is `(x, m + H (a, mask, x, eval x t))`. Fast opening reveals `m`, `y` and
the Wesolowski proof `prove x t l`; forced opening recomputes `eval x t` by `t` sequential
squarings and unmasks `m`. The scheme reuses `PietrzakVDF.eval` and
`WesolowskiVDF.{prove, verify}` without duplicating them.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedTCTag`, `Cslib.Crypto.AIROM.SaltedTCDomain`: domain separation tags
  and the random-oracle domain.
* `Cslib.Crypto.AIROM.SaltedTCCommitment`, `Cslib.Crypto.AIROM.SaltedTCOpening`: commitments and
  fast openings.
* `Cslib.Crypto.AIROM.saltedTcCommit`, `Cslib.Crypto.AIROM.saltedTcOpen`,
  `Cslib.Crypto.AIROM.saltedTcVerify`, `Cslib.Crypto.AIROM.saltedTcForceOpen`: honest commitment,
  fast opening, fast-opening verification, and forced opening.
* `Cslib.Crypto.AIROM.saltedTcRootWin`: Fiat-Shamir non-interactive Wesolowski soundness win
  predicate (an accepted proof for a wrong output `y != eval x t` under the oracle-derived
  challenge; distinct from interactive prime-challenge Adaptive Root).
* `Cslib.Crypto.AIROM.saltedTcBindExperiment`, `Cslib.Crypto.AIROM.saltedTcRootExperiment`,
  `Cslib.Crypto.AIROM.saltedTcBindGame`, `Cslib.Crypto.AIROM.saltedTcRootGame`: forced-vs-fast
  opening consistency (binding) and Fiat-Shamir Wesolowski soundness experiments and `AI-ROM`
  games.
* `Cslib.Crypto.AIROM.saltedTcHideRealExperiment`,
  `Cslib.Crypto.AIROM.saltedTcHideIdealExperiment`,
  `Cslib.Crypto.AIROM.saltedTcHideHitExperiment`, `Cslib.Crypto.AIROM.saltedTcHideRealGame`,
  `Cslib.Crypto.AIROM.saltedTcHideIdealGame`: real, uniformly masked, and mask-point hitting
  hiding experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.saltedTcVerify_open`: honest fast openings verify.
* `Cslib.Crypto.AIROM.saltedTcForceOpen_commit`: forced opening recovers the committed message.
* `Cslib.Crypto.AIROM.saltedTcForceOpen_eq_of_verify`: an accepted fast opening with the correct
  output `y = eval x t` agrees with forced opening.
* `Cslib.Crypto.AIROM.saltedTcRootWin_of_verify_of_ne`: every accepted fast opening that
  disagrees with forced opening is a Wesolowski adaptive-root win.
* Query-bound lemmas for all experiments.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.PietrzakVDF (eval)
open Cslib.Crypto.Protocols.WesolowskiVDF (prove verify verify_prove)

/-! ### Scheme -/

/-- Domain separation tags of the salted timed-commitment random oracle. -/
public inductive SaltedTCTag : Type
  /-- Tag `tagChal` deriving the Wesolowski Fiat-Shamir challenge. -/
  | chal
  /-- Tag `tagMask` deriving the time-locked message mask. -/
  | mask
  deriving DecidableEq, Fintype

/-- Random-oracle domain `Salt x SaltedTCTag x G x G` of queries `(a, tag, x, y)`. -/
public abbrev SaltedTCDomain (Salt G : Type) : Type :=
  Salt × SaltedTCTag × G × G

/-- A timed commitment: the puzzle base `point = x` and the masked message `masked`. -/
public structure SaltedTCCommitment (G R : Type) where
  /-- Puzzle base `x`; forced opening computes `eval x t`. -/
  point : G
  /-- Masked message `m + H (a, mask, x, eval x t)`. -/
  masked : R

/-- A fast opening: claimed message, claimed puzzle output `y`, and Wesolowski proof. -/
public structure SaltedTCOpening (G R : Type) where
  /-- Claimed committed message. -/
  msg : R
  /-- Claimed puzzle output `y = eval x t`. -/
  out : G
  /-- Wesolowski proof that `out = eval point t`. -/
  proof : G

section Scheme

variable {Salt G R : Type} [CommGroup G] [AddCommGroup R]

/-- Honest commitment to `m` with puzzle base `x`: `(x, m + H (a, mask, x, eval x t))`. -/
@[expose] public def saltedTcCommit (t : ℕ) (a : Salt) (H : SaltedTCDomain Salt G → R) (x : G)
    (m : R) : SaltedTCCommitment G R :=
  ⟨x, m + H (a, .mask, x, eval x t)⟩

/-- Honest fast opening: reveal `m`, `y = eval x t`, and the Wesolowski proof under challenge
`chal (H (a, chal, x, y))`. -/
@[expose] public def saltedTcOpen (chal : R → ℕ) (t : ℕ) (a : Salt)
    (H : SaltedTCDomain Salt G → R) (x : G) (m : R) : SaltedTCOpening G R :=
  ⟨m, eval x t, prove x t (chal (H (a, .chal, x, eval x t)))⟩

/-- Fast-opening verification: the Wesolowski proof for `out` verifies under the oracle-derived
challenge and the commitment unmasks to `msg` at `out`. -/
@[expose] public def saltedTcVerify [DecidableEq G] [DecidableEq R] (chal : R → ℕ) (t : ℕ)
    (a : Salt) (H : SaltedTCDomain Salt G → R) (com : SaltedTCCommitment G R)
    (op : SaltedTCOpening G R) : Bool :=
  decide (verify com.point op.out op.proof t (chal (H (a, .chal, com.point, op.out)))) &&
    decide (com.masked = op.msg + H (a, .mask, com.point, op.out))

/-- Forced opening: compute `eval x t` by sequential squaring and unmask. -/
@[expose] public def saltedTcForceOpen (t : ℕ) (a : Salt) (H : SaltedTCDomain Salt G → R)
    (com : SaltedTCCommitment G R) : R :=
  com.masked - H (a, .mask, com.point, eval com.point t)

/-- Wesolowski Fiat-Shamir non-interactive soundness win: the claimed output differs from
`eval x t` and its proof verifies under the oracle-derived challenge (distinct from interactive
prime-challenge Adaptive Root). -/
@[expose] public def saltedTcRootWin [DecidableEq G] (chal : R → ℕ) (t : ℕ) (a : Salt)
    (H : SaltedTCDomain Salt G → R) (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    Bool :=
  decide (op.out ≠ eval com.point t) &&
    decide (verify com.point op.out op.proof t (chal (H (a, .chal, com.point, op.out))))

/-- **Correctness of fast opening.** Honest fast openings of honest commitments verify. -/
@[simp] public theorem saltedTcVerify_open [DecidableEq G] [DecidableEq R] (chal : R → ℕ)
    (t : ℕ) (a : Salt) (H : SaltedTCDomain Salt G → R) (x : G) (m : R) :
    saltedTcVerify chal t a H (saltedTcCommit t a H x m) (saltedTcOpen chal t a H x m) = true := by
  simp only [saltedTcVerify, saltedTcCommit, saltedTcOpen, Bool.and_eq_true]
  exact ⟨decide_eq_true (verify_prove x t _), by simp⟩

/-- **Correctness of forced opening.** Forced opening of an honest commitment returns `m`. -/
@[simp] public theorem saltedTcForceOpen_commit (t : ℕ) (a : Salt)
    (H : SaltedTCDomain Salt G → R) (x : G) (m : R) :
    saltedTcForceOpen t a H (saltedTcCommit t a H x m) = m := by
  simp [saltedTcForceOpen, saltedTcCommit]

/-- **Consistency at the correct output.** An accepted fast opening whose claimed output is the
true puzzle output `eval x t` agrees with forced opening. -/
public theorem saltedTcForceOpen_eq_of_verify [DecidableEq G] [DecidableEq R] {chal : R → ℕ}
    {t : ℕ} {a : Salt} {H : SaltedTCDomain Salt G → R} {com : SaltedTCCommitment G R}
    {op : SaltedTCOpening G R} (hver : saltedTcVerify chal t a H com op = true)
    (hout : op.out = eval com.point t) :
    saltedTcForceOpen t a H com = op.msg := by
  simp only [saltedTcVerify, Bool.and_eq_true] at hver
  rw [saltedTcForceOpen, ← hout, of_decide_eq_true hver.right, add_sub_cancel_right]

/-- **Binding reduces to adaptive roots.** An accepted fast opening that disagrees with forced
opening is a Wesolowski adaptive-root win. -/
public theorem saltedTcRootWin_of_verify_of_ne [DecidableEq G] [DecidableEq R] {chal : R → ℕ}
    {t : ℕ} {a : Salt} {H : SaltedTCDomain Salt G → R} {com : SaltedTCCommitment G R}
    {op : SaltedTCOpening G R} (hver : saltedTcVerify chal t a H com op = true)
    (hne : saltedTcForceOpen t a H com ≠ op.msg) :
    saltedTcRootWin chal t a H com op = true := by
  have hout : op.out ≠ eval com.point t := fun h => hne (saltedTcForceOpen_eq_of_verify hver h)
  simp only [saltedTcVerify, Bool.and_eq_true] at hver
  simp only [saltedTcRootWin, Bool.and_eq_true]
  exact ⟨decide_eq_true hout, hver.left⟩

end Scheme

/-! ### Adversaries, Experiments, and Games -/

/-- Online binding adversary: given the salt, output a commitment and a fast opening. -/
public abbrev SaltedTCBindOnline (Salt G R : Type) : Type :=
  Salt → ProbOracleComp (fun _ : SaltedTCDomain Salt G => R)
    (SaltedTCCommitment G R × SaltedTCOpening G R)

/-- `(S, T)`-`AI-ROM` binding adversary. -/
public abbrev SaltedTCBindAdversary (Salt G R : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedTCDomain Salt G) R S Salt (SaltedTCCommitment G R × SaltedTCOpening G R)

/-- Online hiding adversary: given the salt and a commitment, output a guess bit. -/
public abbrev SaltedTCHideOnline (Salt G R : Type) : Type :=
  Salt × SaltedTCCommitment G R → ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool

/-- `(S, T)`-`AI-ROM` hiding adversary. -/
public abbrev SaltedTCHideAdversary (Salt G R : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedTCDomain Salt G) R S (Salt × SaltedTCCommitment G R) Bool

section Binding

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [CommGroup G] [DecidableEq G]
  [AddCommGroup R]

/-- Oracle program deciding whether an accepted fast opening disagrees with forced opening (three
oracle queries). -/
@[expose] public def saltedTcBindCheck [DecidableEq R] (chal : R → ℕ) (t : ℕ) (a : Salt)
    (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let hc ← ProbOracleComp.query (a, .chal, com.point, op.out)
  let hm ← ProbOracleComp.query (a, .mask, com.point, op.out)
  let hf ← ProbOracleComp.query (a, .mask, com.point, eval com.point t)
  pure (decide (verify com.point op.out op.proof t (chal hc)) &&
    decide (com.masked = op.msg + hm) && !decide (com.masked - hf = op.msg))

/-- Oracle program deciding the Fiat-Shamir non-interactive Wesolowski soundness win (one oracle
query). -/
@[expose] public def saltedTcRootCheck (chal : R → ℕ) (t : ℕ) (a : Salt)
    (com : SaltedTCCommitment G R) (op : SaltedTCOpening G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let hc ← ProbOracleComp.query (a, .chal, com.point, op.out)
  pure (decide (op.out ≠ eval com.point t) &&
    decide (verify com.point op.out op.proof t (chal hc)))

/-- Binding (forced-vs-fast opening consistency) experiment: the adversary wins when its fast
opening verifies but forced opening yields a different message. -/
@[expose] public noncomputable def saltedTcBindExperiment [DecidableEq R] (chal : R → ℕ) (t : ℕ)
    (B : SaltedTCBindOnline Salt G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let z ← B a
  saltedTcBindCheck chal t a z.1 z.2

/-- Fiat-Shamir non-interactive Wesolowski soundness experiment in the random-oracle model: the
adversary wins when its proof for a wrong output verifies under the oracle-derived challenge. This
is the non-interactive Fiat-Shamir variant, distinct from interactive prime-challenge Adaptive
Root. -/
@[expose] public noncomputable def saltedTcRootExperiment (chal : R → ℕ) (t : ℕ)
    (B : SaltedTCBindOnline Salt G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let z ← B a
  saltedTcRootCheck chal t a z.1 z.2

/-- Query bound for `saltedTcBindExperiment`: `T + 3` queries. -/
public theorem isQueryBounded_saltedTcBindExperiment [DecidableEq R] {T : ℕ} (chal : R → ℕ)
    (t : ℕ) {B : SaltedTCBindOnline Salt G R} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedTcBindExperiment chal t B).IsQueryBounded (T + 3) := by
  unfold saltedTcBindExperiment saltedTcBindCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 3) fun a =>
    (hB a).bind (m := 3) fun z => ?_).mono (by omega)
  exact (IsQueryBounded.query _).bind (m := 2) fun _ =>
    (IsQueryBounded.query _).bind (m := 1) fun _ =>
      ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0)

omit [AddCommGroup R] in
/-- Query bound for `saltedTcRootExperiment`: `T + 1` queries. -/
public theorem isQueryBounded_saltedTcRootExperiment {T : ℕ} (chal : R → ℕ) (t : ℕ)
    {B : SaltedTCBindOnline Salt G R} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedTcRootExperiment chal t B).IsQueryBounded (T + 1) := by
  unfold saltedTcRootExperiment saltedTcRootCheck
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a =>
    (hB a).bind (m := 1) fun z => ?_).mono (by omega)
  exact (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

variable [DecidableEq Salt] [Fintype G] [Fintype R] {S : ℕ}

/-- `AI-ROM` binding game. -/
@[expose] public noncomputable def saltedTcBindGame [DecidableEq R] (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) : Game :=
  airomGame (saltedTcBindExperiment chal t) A

omit [AddCommGroup R] in
/-- `AI-ROM` Fiat-Shamir non-interactive Wesolowski soundness game. -/
@[expose] public noncomputable def saltedTcRootGame [Nonempty R] (chal : R → ℕ) (t : ℕ)
    (A : SaltedTCBindAdversary Salt G R S) : Game :=
  airomGame (saltedTcRootExperiment chal t) A

end Binding

section Hiding

variable {Salt G R : Type} [Fintype Salt] [Nonempty Salt] [CommGroup G] [Fintype G]

/-- Real hiding experiment for message `m`: commit to `m` under a uniform puzzle base. -/
@[expose] public noncomputable def saltedTcHideRealExperiment [AddCommGroup R] (t : ℕ) (m : R)
    (B : SaltedTCHideOnline Salt G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ G)
  let r ← ProbOracleComp.query (a, .mask, x, eval x t)
  B (a, ⟨x, m + r⟩)

/-- Query bound for `saltedTcHideRealExperiment`: `T + 1` queries. -/
public theorem isQueryBounded_saltedTcHideRealExperiment [AddCommGroup R] {T : ℕ} (t : ℕ) (m : R)
    {B : SaltedTCHideOnline Salt G R} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTcHideRealExperiment t m B).IsQueryBounded (T + 1) := by
  unfold saltedTcHideRealExperiment
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ G)).bind fun x =>
      (IsQueryBounded.query _).bind fun _ => hB _).mono (by omega)

variable [Fintype R]

/-- Ideal hiding experiment: the masked message is uniform and independent of the oracle. -/
@[expose] public noncomputable def saltedTcHideIdealExperiment [Nonempty R]
    (B : SaltedTCHideOnline Salt G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ G)
  let c ← ProbOracleComp.sample ($ᵗ R)
  B (a, ⟨x, c⟩)

/-- Query bound for `saltedTcHideIdealExperiment`: `T` queries. -/
public theorem isQueryBounded_saltedTcHideIdealExperiment [Nonempty R] {T : ℕ}
    {B : SaltedTCHideOnline Salt G R} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTcHideIdealExperiment B).IsQueryBounded T := by
  unfold saltedTcHideIdealExperiment
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ G)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun _ => hB _).mono (by omega)

variable [DecidableEq Salt] [DecidableEq G]

/-- Mask-point hitting experiment: run the ideal hiding experiment while logging queries, and
accept iff the adversary queries the mask point `(a, mask, x, eval x t)`. -/
@[expose] public noncomputable def saltedTcHideHitExperiment [Nonempty R] (t : ℕ)
    (B : SaltedTCHideOnline Salt G R) :
    ProbOracleComp (fun _ : SaltedTCDomain Salt G => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ G)
  let c ← ProbOracleComp.sample ($ᵗ R)
  let z ← (simulateState logHandler (B (a, ⟨x, c⟩))).run []
  pure (z.2.any fun p => decide (p.1 = (a, .mask, x, eval x t)))

/-- Query bound for `saltedTcHideHitExperiment`: `T` queries. -/
public theorem isQueryBounded_saltedTcHideHitExperiment [Nonempty R] {T : ℕ} (t : ℕ)
    {B : SaltedTCHideOnline Salt G R} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTcHideHitExperiment t B).IsQueryBounded T := by
  unfold saltedTcHideHitExperiment
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ G)).bind fun x =>
      (IsQueryBounded.sample ($ᵗ R)).bind fun c =>
        (simulateState_isQueryBounded logHandler isQueryBounded_logHandler (hB _) []).bind
          (m := 0) fun _ => .pure _ 0).mono (by simp)

variable {S : ℕ}

/-- Real `AI-ROM` hiding game for message `m`. -/
@[expose] public noncomputable def saltedTcHideRealGame [AddCommGroup R] (t : ℕ) (m : R)
    (A : SaltedTCHideAdversary Salt G R S) : Game :=
  airomGame (saltedTcHideRealExperiment t m) A

/-- Ideal `AI-ROM` hiding game. -/
@[expose] public noncomputable def saltedTcHideIdealGame [Nonempty R]
    (A : SaltedTCHideAdversary Salt G R S) : Game :=
  airomGame saltedTcHideIdealExperiment A

end Hiding

end Cslib.Crypto.AIROM
