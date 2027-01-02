/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryFin

/-!
# Salted Traceable Ring Signatures: Security Games and Query Bounds

This module defines the four single-stage oracle security experiments and `(S, T)`-`AI-ROM` games
for the salted Fujisaki-Suzuki traceable ring signature of
`CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Defs` and proves their exact query-count
bounds:

1. **Tag-linkability** (`saltedTrsTagLinkExperiment`, `saltedTrsTagLinkGame`): the adversary picks
   an arbitrary issue tag `L = (issue, ring)` of size `n` and outputs `n + 1` message-signature
   pairs; it wins iff all `n + 1` verify and every distinct pair traces as `independent`.
2. **Adaptive unforgeability** (`saltedTrsForgeExperiment`, `saltedTrsForgeGame`): on a fresh
   uniform ring, the adversary makes up to `qSign` adaptive signing queries `(issue, j, m)` and
   outputs a verifying forgery `(issue, m, sig)` with `(issue, m)` unqueried.
3. **Adaptive exculpability** (`saltedTrsExculpExperiment`, `saltedTrsExculpGame`): given a single
   honest public key `pkStar = skStar * g`, the adversary may pick arbitrary rings containing
   `pkStar`, request up to `qSign` honest signatures from `skStar`, and wins by outputting an
   injective ring `tag.ring` with `tag.ring iStar = pkStar` and two verifying signatures tracing as
   `accused pkStar` such that at least one `(tag, m_b)` was never signed honestly.
4. **Adaptive signer anonymity** (`saltedTrsAnonExperiment`, `saltedTrsAnonGame`): parameterized by
   `side : Bool`, on a fresh uniform ring the adversary makes up to `qSign` adaptive signing
   queries and one challenge query `(issueStar, j0, j1, mStar)` on a distinct issue tag (neither
   previously nor subsequently signed), receives an honest signature by `cond side j1 j0`, and
   outputs a guess bit.

## Main results

* `isQueryBounded_saltedTrsTagLinkExperiment`: `T + (2 * n + 3)` total queries.
* `isQueryBounded_saltedTrsForgeExperiment`: `(qSign + 1) * (T + 3)` total queries.
* `isQueryBounded_saltedTrsExculpExperiment`: `(qSign + 1) * T + 3 * qSign + 5` total queries.
* `isQueryBounded_saltedTrsAnonExperiment`: `(qSign + 2) * T + 3 * (qSign + 1)` total queries.
* `trsSearchBudget`, `trsDistBudget`: single balanced presampling budgets for asymptotic lifts.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### 1. Tag-Linkability -/

/-- Candidate output of a tag-linkability adversary: one issue tag `tag` and `n + 1`
message-signature pairs. -/
@[ext] public structure SaltedTRSTagLinkOutput (Issue M G : Type) (q n : ℕ) : Type where
  /-- Chosen issue tag `L = (issue, ring)` (all keys may be adversarially generated). -/
  tag : SaltedTRSTag Issue G n
  /-- Messages for the `n + 1` candidate signatures. -/
  msgs : Fin (n + 1) → M
  /-- Candidate signatures over `tag`. -/
  sigs : Fin (n + 1) → SaltedTRSSig G q n

/-- Online callback of a tag-linkability adversary. -/
public abbrev SaltedTRSTagLinkOnline (Salt Issue M G : Type) (q n : ℕ) : Type :=
  Salt → SaltedTRSComp Salt Issue M G q n (SaltedTRSTagLinkOutput Issue M G q n)

/-- `AI-ROM` tag-linkability adversary with `S` bits of preprocessing advice. -/
public abbrev SaltedTRSTagLinkAdversary (Salt Issue M G : Type) (q n S : ℕ) : Type :=
  AIROMAdversary (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) S
    Salt (SaltedTRSTagLinkOutput Issue M G q n)

section TagLink

variable {Salt Issue M G : Type} {q n : ℕ} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Tag-linkability predicate: all `n + 1` signatures verify and all distinct pairs trace as
`independent`. Uses `2 * n + 3` oracle queries (`1` tag base, `n + 1` message bases, `n + 1`
challenges). -/
@[expose] public def saltedTrsTagLinkCheck (g : G) (a : Salt)
    (out : SaltedTRSTagLinkOutput Issue M G q n) : SaltedTRSComp Salt Issue M G q n Bool := do
  let hOut ← ProbOracleComp.query (a, .inl (.inl out.tag))
  let a0s ← queryFin (fun k => (a, .inl (.inr (out.tag, out.msgs k))))
  let cs ← queryFin (fun k =>
    (a, .inr ⟨out.tag, out.msgs k, (out.sigs k).a1,
      trsCommitG g out.tag (out.sigs k),
      trsCommitH hOut.1 (a0s k).1 (out.sigs k)⟩))
  let allVer := decide (∀ k : Fin (n + 1), (cs k).2 = ∑ i : Fin n, (out.sigs k).chal i)
  let allInd := decide (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ →
    saltedTrsTraceOfBases out.tag (a0s k₁).1 (a0s k₂).1 (out.sigs k₁) (out.sigs k₂) =
      .independent)
  pure (allVer && allInd)

/-- Running `saltedTrsTagLinkCheck` against a fixed oracle `H` evaluates verification and pairwise
independence directly via `saltedTrsVerify` and `saltedTrsTrace`. -/
@[simp] public theorem run_saltedTrsTagLinkCheck (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt)
    (out : SaltedTRSTagLinkOutput Issue M G q n) :
    (saltedTrsTagLinkCheck g a out).run (fun d => pure (H d)) =
      pure (decide (∀ k : Fin (n + 1), saltedTrsVerify g H a out.tag (out.msgs k) (out.sigs k) =
        true) &&
        decide (∀ k₁ k₂ : Fin (n + 1), k₁ ≠ k₂ →
          saltedTrsTrace H a out.tag (out.msgs k₁) (out.sigs k₁) (out.msgs k₂) (out.sigs k₂) =
            .independent)) := by
  simp only [saltedTrsTagLinkCheck, saltedTrsVerify, saltedTrsTrace, trsTagBase, trsMsgBase,
    trsChal, run_bind, run_query, run_queryFin, pure_bind, run_pure]
  congr 1
  congr 1
  exact decide_eq_decide.mpr (forall_congr' fun _ => decide_eq_true_iff.symm)

/-- Salt-indexed body of the tag-linkability experiment. -/
@[expose] public def saltedTrsTagLinkBody (g : G) (B : SaltedTRSTagLinkOnline Salt Issue M G q n)
    (a : Salt) : SaltedTRSComp Salt Issue M G q n Bool :=
  B a >>= saltedTrsTagLinkCheck g a

/-- Tag-linkability experiment over the salted random oracle. -/
@[expose] public noncomputable def saltedTrsTagLinkExperiment [Fintype Salt] [Nonempty Salt]
    (q n : ℕ) [Module (ZMod q) G] (g : G) (B : SaltedTRSTagLinkOnline Salt Issue M G q n) :
    SaltedTRSComp Salt Issue M G q n Bool :=
  ProbOracleComp.sample ($ᵗ Salt) >>= saltedTrsTagLinkBody g B

/-- `AI-ROM` tag-linkability game. -/
@[expose] public noncomputable def saltedTrsTagLinkGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [Fintype G] (q n : ℕ) [NeZero q] [Module (ZMod q) G] {S : ℕ}
    (g : G) (A : SaltedTRSTagLinkAdversary Salt Issue M G q n S) : Game :=
  airomGame (saltedTrsTagLinkExperiment q n g) A

/-- `saltedTrsTagLinkExperiment` makes at most `T + (2 * n + 3)` oracle queries. -/
public theorem isQueryBounded_saltedTrsTagLinkExperiment [Fintype Salt] [Nonempty Salt] {T : ℕ}
    (g : G) {B : SaltedTRSTagLinkOnline Salt Issue M G q n} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedTrsTagLinkExperiment q n g B).IsQueryBounded (T + (2 * n + 3)) := by
  have hchk (a : Salt) (out : SaltedTRSTagLinkOutput Issue M G q n) :
      (saltedTrsTagLinkCheck g a out).IsQueryBounded (2 * n + 3) :=
    ((IsQueryBounded.query _).bind fun _ =>
      (isQueryBounded_queryFin _).bind fun _ =>
        (isQueryBounded_queryFin _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
  exact ((IsQueryBounded.sample _).bind fun a => (hB a).bind (hchk a)).mono (by omega)

end TagLink

/-! ### 2. Adaptive Unforgeability (`EUF-CMA`) -/

/-- Per-round input for an adaptive unforgeability adversary. -/
public structure SaltedTRSForgeInput (Salt G State : Type) (q n : ℕ) : Type where
  /-- Public salt. -/
  salt : Salt
  /-- Public-key ring `ring j = sk j * g`. -/
  ring : Fin n → G
  /-- Saved state and signature from the previous signing call, if any. -/
  reply : Option (State × SaltedTRSSig G q n)

/-- One action of an adaptive unforgeability adversary. -/
public inductive SaltedTRSForgeAction (Issue M G State : Type) (q n : ℕ) : Type where
  /-- Request a signature on `msg` under `(issue, ring)` from ring member `signer`. -/
  | sign (issue : Issue) (signer : Fin n) (msg : M) (nextState : State)
  /-- Submit a candidate forgery `sig` on `msg` under `(issue, ring)`. -/
  | forge (issue : Issue) (msg : M) (sig : SaltedTRSSig G q n)

/-- Online callback of an adaptive unforgeability adversary. -/
public abbrev SaltedTRSForgeOnline (Salt Issue M G State : Type) (q n : ℕ) : Type :=
  SaltedTRSForgeInput Salt G State q n →
    SaltedTRSComp Salt Issue M G q n (SaltedTRSForgeAction Issue M G State q n)

/-- `AI-ROM` adaptive unforgeability adversary with `S` advice bits. -/
public abbrev SaltedTRSForgeAdversary (Salt Issue M G State : Type) (q n S : ℕ) : Type :=
  AIROMAdversary (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) S
    (SaltedTRSForgeInput Salt G State q n) (SaltedTRSForgeAction Issue M G State q n)

section Forge

variable {Salt Issue M G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] [DecidableEq Issue] [DecidableEq M]

/-- Adaptive unforgeability loop with remaining signing budget `r`. -/
@[expose] public noncomputable def saltedTrsForgeLoop (g : G) (a : Salt) (sk : Fin n → ZMod q)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) :
    ℕ → List (Issue × M) → Option (State × SaltedTRSSig G q n) →
      SaltedTRSComp Salt Issue M G q n Bool
  | 0, log, st => do
    match ← B ⟨a, fun j => sk j • g, st⟩ with
    | .sign _ _ _ _ => pure false
    | .forge issue m sig => do
      let ok ← saltedTrsVerifyComp g a ⟨issue, fun j => sk j • g⟩ m sig
      pure (ok && decide ((issue, m) ∉ log))
  | r + 1, log, st => do
    match ← B ⟨a, fun j => sk j • g, st⟩ with
    | .forge issue m sig => do
      let ok ← saltedTrsVerifyComp g a ⟨issue, fun j => sk j • g⟩ m sig
      pure (ok && decide ((issue, m) ∉ log))
    | .sign issue j m st' => do
      let sig ← saltedTrsSignRand g a ⟨issue, fun k => sk k • g⟩ m j (sk j)
      saltedTrsForgeLoop g a sk B r ((issue, m) :: log) (some (st', sig))

/-- Salt-indexed body of the adaptive unforgeability experiment. -/
@[expose] public noncomputable def saltedTrsForgeBody (g : G) (qSign : ℕ)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) (a : Salt) :
    SaltedTRSComp Salt Issue M G q n Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (Fin n → ZMod q))
  saltedTrsForgeLoop g a sk B qSign [] none

/-- Adaptive `qSign`-signing-query unforgeability experiment (at `qSign = 0`, key-only attack). -/
@[expose] public noncomputable def saltedTrsForgeExperiment [Fintype Salt] [Nonempty Salt]
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign : ℕ)
    (B : SaltedTRSForgeOnline Salt Issue M G State q n) : SaltedTRSComp Salt Issue M G q n Bool :=
  ProbOracleComp.sample ($ᵗ Salt) >>= saltedTrsForgeBody g qSign B

/-- `AI-ROM` adaptive unforgeability game. -/
@[expose] public noncomputable def saltedTrsForgeGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M]
    [Fintype G] [DecidableEq G] (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] {S : ℕ}
    (g : G) (qSign : ℕ) (A : SaltedTRSForgeAdversary Salt Issue M G State q n S) : Game :=
  airomGame (saltedTrsForgeExperiment q n g qSign) A

omit [Fact q.Prime] in
private theorem isQueryBounded_forgeCheck (g : G) (a : Salt) (tag : SaltedTRSTag Issue G n)
    (m : M) (sig : SaltedTRSSig G q n) (log : List (Issue × M)) :
    (saltedTrsVerifyComp g a tag m sig >>= fun ok =>
      pure (ok && decide ((tag.issue, m) ∉ log))).IsQueryBounded 3 :=
  ((isQueryBounded_saltedTrsVerifyComp g a tag m sig).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0).mono (Nat.add_zero 3).le

private theorem isQueryBounded_saltedTrsForgeLoop {T : ℕ} (g : G) (a : Salt) (sk : Fin n → ZMod q)
    {B : SaltedTRSForgeOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (Issue × M)) (st : Option (State × SaltedTRSSig G q n)),
      (saltedTrsForgeLoop g a sk B r log st).IsQueryBounded ((r + 1) * (T + 3))
  | 0, log, st =>
    ((hB _).bind (m := 3) fun act => by
      cases act with
      | sign => exact (OracleComp.IsCostBounded.pure _ 0).mono (Nat.zero_le 3)
      | forge issue m sig => exact isQueryBounded_forgeCheck g a ⟨issue, _⟩ m sig log).mono
      (by omega)
  | r + 1, log, st =>
    ((hB _).bind (m := 3 + (r + 1) * (T + 3)) fun act => by
      cases act with
      | forge issue m sig =>
        exact (isQueryBounded_forgeCheck g a ⟨issue, _⟩ m sig log).mono (by omega)
      | sign issue j m st' =>
        exact (isQueryBounded_saltedTrsSignRand g a ⟨issue, _⟩ m j (sk j)).bind fun sig =>
          isQueryBounded_saltedTrsForgeLoop g a sk hB r _ (some (st', sig))).mono
      (by ring_nf; omega)

/-- `saltedTrsForgeExperiment` makes at most `(qSign + 1) * (T + 3)` oracle queries. -/
public theorem isQueryBounded_saltedTrsForgeExperiment [Fintype Salt] [Nonempty Salt] {qSign T : ℕ}
    (g : G) {B : SaltedTRSForgeOnline Salt Issue M G State q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTrsForgeExperiment q n g qSign B).IsQueryBounded ((qSign + 1) * (T + 3)) :=
  ((IsQueryBounded.sample _).bind fun a =>
    (IsQueryBounded.sample _).bind fun sk =>
      isQueryBounded_saltedTrsForgeLoop g a sk hB qSign [] none).mono (by omega)

end Forge

/-! ### 3. Adaptive Exculpability (Framing Resistance) -/

/-- Per-round input for an adaptive exculpability adversary. -/
public structure SaltedTRSExculpInput (Salt G State : Type) (q n : ℕ) : Type where
  /-- Public salt. -/
  salt : Salt
  /-- Honest signer's public key `pkStar = skStar * g`. -/
  pkStar : G
  /-- Saved state and signature from the previous honest signing call, if any. -/
  reply : Option (State × SaltedTRSSig G q n)

/-- One action of an adaptive exculpability adversary. -/
public inductive SaltedTRSExculpAction (Issue M G State : Type) (q n : ℕ) : Type where
  /-- Ask the honest signer at index `iStar` (requiring `tag.ring iStar = pkStar`) to sign `msg`
  under `tag` (with arbitrary adversary-chosen keys at all other positions). -/
  | sign (tag : SaltedTRSTag Issue G n) (iStar : Fin n) (msg : M) (nextState : State)
  /-- Attempt to frame `pkStar` with two signatures under `tag`. -/
  | frame (tag : SaltedTRSTag Issue G n) (iStar : Fin n)
      (m₁ : M) (sig₁ : SaltedTRSSig G q n) (m₂ : M) (sig₂ : SaltedTRSSig G q n)

/-- Online callback of an adaptive exculpability adversary. -/
public abbrev SaltedTRSExculpOnline (Salt Issue M G State : Type) (q n : ℕ) : Type :=
  SaltedTRSExculpInput Salt G State q n →
    SaltedTRSComp Salt Issue M G q n (SaltedTRSExculpAction Issue M G State q n)

/-- `AI-ROM` adaptive exculpability adversary with `S` advice bits. -/
public abbrev SaltedTRSExculpAdversary (Salt Issue M G State : Type) (q n S : ℕ) : Type :=
  AIROMAdversary (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) S
    (SaltedTRSExculpInput Salt G State q n) (SaltedTRSExculpAction Issue M G State q n)

section Exculp

variable {Salt Issue M G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq Issue] [DecidableEq M] [DecidableEq G]

/-- Framing check (`5` oracle queries): verifies `tag.ring iStar = pkStar`, injectivity of
`tag.ring`, freshness of at least one `(tag, m_b)`, both signatures, and tracing to `accused
pkStar`. -/
@[expose] public def saltedTrsExculpCheck (g : G) (a : Salt) (pkStar : G)
    (log : List (SaltedTRSTag Issue G n × M)) (tag : SaltedTRSTag Issue G n) (iStar : Fin n)
    (m₁ : M) (sig₁ : SaltedTRSSig G q n) (m₂ : M) (sig₂ : SaltedTRSSig G q n) :
    SaltedTRSComp Salt Issue M G q n Bool := do
  let hOut ← ProbOracleComp.query (a, .inl (.inl tag))
  let a0₁ ← ProbOracleComp.query (a, .inl (.inr (tag, m₁)))
  let a0₂ ← ProbOracleComp.query (a, .inl (.inr (tag, m₂)))
  let c₁ ← ProbOracleComp.query (a, .inr ⟨tag, m₁, sig₁.a1,
    trsCommitG g tag sig₁, trsCommitH hOut.1 a0₁.1 sig₁⟩)
  let c₂ ← ProbOracleComp.query (a, .inr ⟨tag, m₂, sig₂.a1,
    trsCommitG g tag sig₂, trsCommitH hOut.1 a0₂.1 sig₂⟩)
  pure (decide (tag.ring iStar = pkStar) &&
    decide (Function.Injective tag.ring) &&
    decide ((tag, m₁) ∉ log ∨ (tag, m₂) ∉ log) &&
    decide (c₁.2 = ∑ i : Fin n, sig₁.chal i) &&
    decide (c₂.2 = ∑ i : Fin n, sig₂.chal i) &&
    decide (saltedTrsTraceOfBases tag a0₁.1 a0₂.1 sig₁ sig₂ = .accused pkStar))

/-- Running `saltedTrsExculpCheck` against a fixed oracle matches `saltedTrsVerify` and
`saltedTrsTrace`. -/
@[simp] public theorem run_saltedTrsExculpCheck (g : G)
    (H : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) (a : Salt) (pkStar : G)
    (log : List (SaltedTRSTag Issue G n × M)) (tag : SaltedTRSTag Issue G n) (iStar : Fin n)
    (m₁ : M) (sig₁ : SaltedTRSSig G q n) (m₂ : M) (sig₂ : SaltedTRSSig G q n) :
    (saltedTrsExculpCheck g a pkStar log tag iStar m₁ sig₁ m₂ sig₂).run (fun d => pure (H d)) =
      pure (decide (tag.ring iStar = pkStar) &&
        decide (Function.Injective tag.ring) &&
        decide ((tag, m₁) ∉ log ∨ (tag, m₂) ∉ log) &&
        saltedTrsVerify g H a tag m₁ sig₁ &&
        saltedTrsVerify g H a tag m₂ sig₂ &&
        decide (saltedTrsTrace H a tag m₁ sig₁ m₂ sig₂ = .accused pkStar)) := by
  simp only [saltedTrsExculpCheck, saltedTrsVerify, saltedTrsTrace, trsTagBase, trsMsgBase, trsChal,
    run_bind, run_query, pure_bind, run_pure]
  congr 1

private theorem isQueryBounded_exculpCheck (g : G) (a : Salt) (pkStar : G)
    (log : List (SaltedTRSTag Issue G n × M)) (tag : SaltedTRSTag Issue G n) (iStar : Fin n)
    (m₁ : M) (sig₁ : SaltedTRSSig G q n) (m₂ : M) (sig₂ : SaltedTRSSig G q n) :
    (saltedTrsExculpCheck g a pkStar log tag iStar m₁ sig₁ m₂ sig₂).IsQueryBounded 5 :=
  ((IsQueryBounded.query _).bind fun _ =>
    (IsQueryBounded.query _).bind fun _ =>
      (IsQueryBounded.query _).bind fun _ =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)

section ExculpLoop

variable [Fact q.Prime]

/-- Adaptive exculpability loop with remaining honest signing budget `r`. -/
@[expose] public noncomputable def saltedTrsExculpLoop (g : G) (a : Salt) (skStar : ZMod q)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) :
    ℕ → List (SaltedTRSTag Issue G n × M) → Option (State × SaltedTRSSig G q n) →
      SaltedTRSComp Salt Issue M G q n Bool
  | 0, log, st => do
    match ← B ⟨a, skStar • g, st⟩ with
    | .sign _ _ _ _ => pure false
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      saltedTrsExculpCheck g a (skStar • g) log tag iStar m₁ sig₁ m₂ sig₂
  | r + 1, log, st => do
    match ← B ⟨a, skStar • g, st⟩ with
    | .frame tag iStar m₁ sig₁ m₂ sig₂ =>
      saltedTrsExculpCheck g a (skStar • g) log tag iStar m₁ sig₁ m₂ sig₂
    | .sign tag iStar m st' =>
      if tag.ring iStar = skStar • g then do
        let sig ← saltedTrsSignRand g a tag m iStar skStar
        saltedTrsExculpLoop g a skStar B r ((tag, m) :: log) (some (st', sig))
      else pure false

/-- Salt-indexed body of the adaptive exculpability experiment. -/
@[expose] public noncomputable def saltedTrsExculpBody (g : G) (qSign : ℕ)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (a : Salt) :
    SaltedTRSComp Salt Issue M G q n Bool := do
  let skStar ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedTrsExculpLoop g a skStar B qSign [] none

/-- Adaptive `qSign`-signing-query exculpability experiment. -/
@[expose] public noncomputable def saltedTrsExculpExperiment [Fintype Salt] [Nonempty Salt]
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign : ℕ)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) : SaltedTRSComp Salt Issue M G q n Bool :=
  ProbOracleComp.sample ($ᵗ Salt) >>= saltedTrsExculpBody g qSign B

/-- `AI-ROM` adaptive exculpability game. -/
@[expose] public noncomputable def saltedTrsExculpGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M] [Fintype G]
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] {S : ℕ} (g : G) (qSign : ℕ)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n S) : Game :=
  airomGame (saltedTrsExculpExperiment q n g qSign) A

private theorem isQueryBounded_saltedTrsExculpLoop {T : ℕ} (g : G) (a : Salt) (skStar : ZMod q)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List (SaltedTRSTag Issue G n × M)) (st : Option (State × SaltedTRSSig G q n)),
      (saltedTrsExculpLoop g a skStar B r log st).IsQueryBounded ((r + 1) * T + 3 * r + 5)
  | 0, log, st =>
    ((hB _).bind (m := 5) fun act => by
      cases act with
      | sign => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | frame => exact isQueryBounded_exculpCheck g a _ log _ _ _ _ _ _).mono (by omega)
  | r + 1, log, st =>
    ((hB _).bind (m := 3 + ((r + 1) * T + 3 * r + 5)) fun act => by
      cases act with
      | frame => exact (isQueryBounded_exculpCheck g a _ log _ _ _ _ _ _).mono (by omega)
      | sign tag iStar m st' =>
        dsimp only
        split_ifs
        · exact (isQueryBounded_saltedTrsSignRand g a tag m iStar skStar).bind fun sig =>
            isQueryBounded_saltedTrsExculpLoop g a skStar hB r _ (some (st', sig))
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)).mono (by ring_nf; omega)

/-- `saltedTrsExculpExperiment` makes at most `(qSign + 1) * T + 3 * qSign + 5` oracle queries. -/
public theorem isQueryBounded_saltedTrsExculpExperiment [Fintype Salt] [Nonempty Salt]
    {qSign T : ℕ} (g : G) {B : SaltedTRSExculpOnline Salt Issue M G State q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTrsExculpExperiment q n g qSign B).IsQueryBounded ((qSign + 1) * T + 3 * qSign + 5) :=
  ((IsQueryBounded.sample _).bind fun a =>
    (IsQueryBounded.sample _).bind fun skStar =>
      isQueryBounded_saltedTrsExculpLoop g a skStar hB qSign [] none).mono (by omega)

end ExculpLoop

end Exculp

/-! ### 4. Adaptive Signer Anonymity (Distinct Issue Tags) -/

/-- One action of an adaptive signer-anonymity adversary. -/
public inductive SaltedTRSAnonAction (Issue M State : Type) (n : ℕ) : Type where
  /-- Request a signature on `msg` under `(issue, ring)` from `signer` (`issue` must differ from
  the challenge issue). -/
  | sign (issue : Issue) (signer : Fin n) (msg : M) (nextState : State)
  /-- Request a single challenge signature on `(issue, msg)` from `cond side j1 j0` (`issue` must
  not have been previously signed). -/
  | challenge (issue : Issue) (j₀ j₁ : Fin n) (msg : M) (nextState : State)
  /-- Output the final distinguishing bit `bit`. -/
  | guess (bit : Bool)

/-- Online callback of an adaptive signer-anonymity adversary. -/
public abbrev SaltedTRSAnonOnline (Salt Issue M G State : Type) (q n : ℕ) : Type :=
  SaltedTRSForgeInput Salt G State q n →
    SaltedTRSComp Salt Issue M G q n (SaltedTRSAnonAction Issue M State n)

/-- `AI-ROM` adaptive signer-anonymity adversary with `S` advice bits. -/
public abbrev SaltedTRSAnonAdversary (Salt Issue M G State : Type) (q n S : ℕ) : Type :=
  AIROMAdversary (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) S
    (SaltedTRSForgeInput Salt G State q n) (SaltedTRSAnonAction Issue M State n)

section Anon

variable {Salt Issue M G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [Fact q.Prime] [DecidableEq Issue]

/-- Post-challenge anonymity loop with remaining signing budget `r` and challenge issue `chal`. -/
@[expose] public noncomputable def saltedTrsAnonPostLoop (g : G) (a : Salt) (sk : Fin n → ZMod q)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (chal : Issue) :
    ℕ → Option (State × SaltedTRSSig G q n) → SaltedTRSComp Salt Issue M G q n Bool
  | r, st => do
    match ← B ⟨a, fun j => sk j • g, st⟩ with
    | .guess bit => pure bit
    | .challenge _ _ _ _ _ => pure false
    | .sign issue j m st' =>
      match r with
      | 0 => pure false
      | r' + 1 =>
        if issue = chal then pure false
        else do
          let sig ← saltedTrsSignRand g a ⟨issue, fun k => sk k • g⟩ m j (sk j)
          saltedTrsAnonPostLoop g a sk B chal r' (some (st', sig))

/-- Pre-challenge anonymity loop tracking `signedIssues` and remaining signing budget `r`. -/
@[expose] public noncomputable def saltedTrsAnonPreLoop (g : G) (side : Bool) (a : Salt)
    (sk : Fin n → ZMod q) (B : SaltedTRSAnonOnline Salt Issue M G State q n) :
    ℕ → List Issue → Option (State × SaltedTRSSig G q n) → SaltedTRSComp Salt Issue M G q n Bool
  | r, seen, st => do
    match ← B ⟨a, fun j => sk j • g, st⟩ with
    | .guess bit => pure bit
    | .challenge issue j₀ j₁ m st' =>
      if issue ∈ seen then pure false
      else do
        let j := cond side j₁ j₀
        let sig ← saltedTrsSignRand g a ⟨issue, fun k => sk k • g⟩ m j (sk j)
        saltedTrsAnonPostLoop g a sk B issue r (some (st', sig))
    | .sign issue j m st' =>
      match r with
      | 0 => pure false
      | r' + 1 => do
        let sig ← saltedTrsSignRand g a ⟨issue, fun k => sk k • g⟩ m j (sk j)
        saltedTrsAnonPreLoop g side a sk B r' (issue :: seen) (some (st', sig))

/-- Salt-indexed body of the adaptive signer-anonymity experiment. -/
@[expose] public noncomputable def saltedTrsAnonBody (g : G) (side : Bool) (qSign : ℕ)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) (a : Salt) :
    SaltedTRSComp Salt Issue M G q n Bool := do
  let sk ← ProbOracleComp.sample ($ᵗ (Fin n → ZMod q))
  saltedTrsAnonPreLoop g side a sk B qSign [] none

/-- Adaptive `qSign`-signing-query distinct-issue signer-anonymity experiment for bit `side`. -/
@[expose] public noncomputable def saltedTrsAnonExperiment [Fintype Salt] [Nonempty Salt]
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (side : Bool) (qSign : ℕ)
    (B : SaltedTRSAnonOnline Salt Issue M G State q n) : SaltedTRSComp Salt Issue M G q n Bool :=
  ProbOracleComp.sample ($ᵗ Salt) >>= saltedTrsAnonBody g side qSign B

/-- `AI-ROM` adaptive signer-anonymity game for bit `side`. -/
@[expose] public noncomputable def saltedTrsAnonGame
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [Fintype M] [DecidableEq M]
    [Fintype G] [DecidableEq G] (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] {S : ℕ}
    (g : G) (side : Bool) (qSign : ℕ)
    (A : SaltedTRSAnonAdversary Salt Issue M G State q n S) : Game :=
  airomGame (saltedTrsAnonExperiment q n g side qSign) A

private theorem isQueryBounded_saltedTrsAnonPostLoop {T : ℕ} (g : G) (a : Salt)
    (sk : Fin n → ZMod q) {B : SaltedTRSAnonOnline Salt Issue M G State q n}
    (hB : ∀ c, (B c).IsQueryBounded T) (chal : Issue) :
    ∀ (r : ℕ) (st : Option (State × SaltedTRSSig G q n)),
      (saltedTrsAnonPostLoop g a sk B chal r st).IsQueryBounded ((r + 1) * T + 3 * r)
  | r, st => by
    rw [saltedTrsAnonPostLoop]
    refine ((hB _).bind (m := r * T + 3 * r) fun act => ?_).mono (by ring_nf; omega)
    cases act with
    | guess => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | challenge => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | sign issue j m st' =>
      cases r with
      | zero => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | succ r' =>
        dsimp only
        split_ifs
        · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        · exact ((isQueryBounded_saltedTrsSignRand g a ⟨issue, _⟩ m j (sk j)).bind
            (m := (r' + 1) * T + 3 * r') fun sig =>
              isQueryBounded_saltedTrsAnonPostLoop g a sk hB chal r' (some (st', sig))).mono
            (by ring_nf; omega)

private theorem isQueryBounded_saltedTrsAnonPreLoop {T : ℕ} (g : G) (side : Bool) (a : Salt)
    (sk : Fin n → ZMod q) {B : SaltedTRSAnonOnline Salt Issue M G State q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (seen : List Issue) (st : Option (State × SaltedTRSSig G q n)),
      (saltedTrsAnonPreLoop g side a sk B r seen st).IsQueryBounded ((r + 2) * T + 3 * (r + 1))
  | r, seen, st => by
    rw [saltedTrsAnonPreLoop]
    refine ((hB _).bind (m := (r + 1) * T + 3 * (r + 1)) fun act => ?_).mono (by ring_nf; omega)
    cases act with
    | guess => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
    | challenge issue j₀ j₁ m st' =>
      dsimp only
      split_ifs
      · exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      · exact ((isQueryBounded_saltedTrsSignRand g a ⟨issue, _⟩ m (cond side j₁ j₀) _).bind
          (m := (r + 1) * T + 3 * r) fun sig =>
            isQueryBounded_saltedTrsAnonPostLoop g a sk hB issue r (some (st', sig))).mono
          (by ring_nf; omega)
    | sign issue j m st' =>
      cases r with
      | zero => exact (OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | succ r' =>
        exact ((isQueryBounded_saltedTrsSignRand g a ⟨issue, _⟩ m j (sk j)).bind
          (m := (r' + 2) * T + 3 * (r' + 1)) fun sig =>
            isQueryBounded_saltedTrsAnonPreLoop g side a sk hB r' _ (some (st', sig))).mono
          (by ring_nf; omega)

/-- `saltedTrsAnonExperiment` makes at most `(qSign + 2) * T + 3 * (qSign + 1)` oracle queries. -/
public theorem isQueryBounded_saltedTrsAnonExperiment [Fintype Salt] [Nonempty Salt]
    {qSign T : ℕ} (g : G) (side : Bool) {B : SaltedTRSAnonOnline Salt Issue M G State q n}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedTrsAnonExperiment q n g side qSign B).IsQueryBounded
      ((qSign + 2) * T + 3 * (qSign + 1)) :=
  ((IsQueryBounded.sample _).bind fun a =>
    (IsQueryBounded.sample _).bind fun sk =>
      isQueryBounded_saltedTrsAnonPreLoop g side a sk hB qSign [] none).mono (by omega)

end Anon

/-! ### Single Balanced Presampling Budgets for Asymptotic Lifts -/

/-- Single balanced presampling budget `P*` for search games: `(S + k + 1) * T_exp`. -/
@[expose] public def trsSearchBudget (S T_exp k : ℕ) : ℕ :=
  (S + (k + 1)) * T_exp

/-- Single balanced presampling budget `P*` for distinguishing games:
`Nat.sqrt ((S + k + 1) * T_exp * saltCard) + 1`. -/
@[expose] public def trsDistBudget (S T_exp saltCard k : ℕ) : ℕ :=
  Nat.sqrt ((S + (k + 1)) * T_exp * saltCard) + 1

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
