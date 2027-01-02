/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.SqDH
public import CslibFrontier.Languages.Probabilistic.Oracle.Trace
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Query-Tracing Square-DH Extractor for Salted 1-out-of-n OT

Defines the uniform pad sampler `oneOfNOTRandAllPads`, the two-stage query tracer
`oneOfNOTTwoStageLog`, the black-box `(2 * T + 1)`-query Square-DH extractor `oneOfNOTToSqDH`, and
the proof-built extraction experiments `saltedOneOfNOTExtractSqDHExp` /
`saltedOneOfNOTExtractCDHExp`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTRandAllPads`: uniform random pad vector sampler.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTTwoStageLog`: traces stage-1 and stage-2 oracle
  queries (excluding the challenger's single branch-`c` query).
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTToSqDH`: black-box `(2 * T + 1)`-query Square-DH
  extractor sampling `r` internally and picking a uniform logged query.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTExtractSqDHExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTExtractCDHExp`: proof-built Square-DH and CDH
  extraction experiments.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_oneOfNOTToSqDH`: query budget `2 * T + 1`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.eval_run_oneOfNOTQueryPads`: exact evaluation of
  `oneOfNOTQueryPads` under a deterministic oracle `H`.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-- Internal query-logging handler used by `oneOfNOTTwoStageLog`. -/
public abbrev otTrace (Salt G : Type) (n mLen : ℕ) :=
  OracleComp.traceHandler
    (ProbOracleComp.query (spec := fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen))
    (fun d _ => [d])

private theorem isQueryBounded_otTrace {Salt G : Type} {n mLen : ℕ}
    (d : SaltedOneOfNOTDomain Salt G n) (l : List (SaltedOneOfNOTDomain Salt G n)) :
    (otTrace Salt G n mLen d l).IsQueryBounded 1 := by
  simp only [otTrace, OracleComp.traceHandler_apply, map_eq_pure_bind]
  exact (IsQueryBounded.query d).bind fun _ => .pure _ 0

/-- Sample independent uniform bitstrings for every branch `i : Fin n` (the `c` slot is later
overwritten with the honest chosen-branch ciphertext). -/
@[expose] public noncomputable def oneOfNOTRandAllPads {Salt G : Type} {n mLen : ℕ} :
    ∀ (k : ℕ), k ≤ n →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
        (Fin n → BitString mLen)
  | 0, _ => pure (fun _ _ => false)
  | k + 1, hk => do
    let pads ← oneOfNOTRandAllPads k (Nat.le_of_succ_le hk)
    let pad ← ProbOracleComp.sample ($ᵗ BitString mLen)
    pure (Function.update pads ⟨k, hk⟩ pad)

private theorem isQueryBounded_oneOfNOTRandAllPads {Salt G : Type} {n mLen : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n),
      (oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen) k hk).IsQueryBounded 0
  | 0, _ => .pure _ 0
  | k + 1, hk =>
    ((isQueryBounded_oneOfNOTRandAllPads k (Nat.le_of_succ_le hk)).bind (m := 0) fun pads =>
      (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun pad =>
        .pure (Function.update pads ⟨k, hk⟩ pad) 0).mono (Nat.add_zero 0).le

/-- Two-stage query trace of a sender-security adversary given `(a, pk, c, r)` and a single-branch
selector `selC` for the chosen index `c`. Does not log the challenger's own query at branch `c`. -/
@[expose] public noncomputable def oneOfNOTTwoStageLog {Salt G State Req : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (c : Fin n) (selC : Req → BitString mLen)
    (a : Salt) (pk : G) (r : ZMod q)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
      (List (SaltedOneOfNOTDomain Salt G n)) :=
  (ProbOracleComp.simulateState (otTrace Salt G n mLen) (B ⟨a, pk, r, none⟩)).run [] >>=
    fun (r₁, l₁) => match r₁ with
      | Sum.inr _ => pure l₁
      | Sum.inl (req, st) => do
        let u := oneOfNOTReceiverMsg g pk c r
        let padC ← ProbOracleComp.query (a, pk, u, c, r • pk)
        let pads ← oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen) n le_rfl
        let ct := Function.update pads c (selC req + padC)
        let (_, l₂) ← (ProbOracleComp.simulateState (otTrace Salt G n mLen)
          (B ⟨a, pk, r, some (st, ct)⟩)).run l₁
        pure l₂

/-- Black-box `(2 * T + 1)`-query salted Square-DH extractor: samples `r <- $t ZMod q`, runs
`oneOfNOTTwoStageLog`, chooses a uniform logged query `(a', pk', u', i, k)` among `2 * T` slots,
and outputs `((c - i)^-1) smul (k - r smul pk)`. -/
@[expose] public noncomputable def oneOfNOTToSqDH {Salt G State Req : Type} {q n mLen : ℕ}
    [AddCommGroup G] [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (selC : Req → BitString mLen) (T : ℕ)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G :=
  fun inp =>
    match T with
    | 0 => pure 0
    | t + 1 => do
      let r ← ProbOracleComp.sample ($ᵗ ZMod q)
      let log ← oneOfNOTTwoStageLog g c selC inp.salt inp.pk r B
      let idx ← ProbOracleComp.sample ($ᵗ Fin (2 * t + 2))
      let u := oneOfNOTReceiverMsg g inp.pk c r
      let d := log.getD idx.val (inp.salt, inp.pk, u, c, 0)
      let (_, _, _, i, k) := d
      pure (((c.val : ZMod q) - (i.val : ZMod q))⁻¹ • (k - r • inp.pk))

/-- `oneOfNOTToSqDH` makes at most `2 * T + 1` random-oracle queries when `B` is `T`-query bounded
per stage. -/
public theorem isQueryBounded_oneOfNOTToSqDH {Salt G State Req : Type} {q n mLen T : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g : G) (c : Fin n) (selC : Req → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T)
    (inp : SaltedPKInput Salt G) :
    (oneOfNOTToSqDH g c selC T B inp).IsQueryBounded (2 * T + 1) := by
  cases T with
  | zero => exact .pure 0 _
  | succ t =>
    unfold oneOfNOTToSqDH oneOfNOTTwoStageLog
    refine ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * (t + 1) + 1) fun r =>
      (((simulateState_isQueryBounded (otTrace Salt G n mLen) isQueryBounded_otTrace
        (hB ⟨inp.salt, inp.pk, r, none⟩) []).bind (m := t + 2) fun ⟨r₁, l₁⟩ => ?_).mono
        (by omega)).bind (m := 0) fun _ =>
          ((IsQueryBounded.sample ($ᵗ Fin (2 * t + 2))).bind (m := 0) fun _ => .pure _ 0).mono
            (Nat.zero_add 0).le |>.mono (Nat.add_zero _).le).mono (Nat.zero_add _).le
    dsimp only
    cases r₁ with
    | inr _ => exact .pure l₁ (t + 2)
    | inl p =>
      rcases p with ⟨req, st⟩
      exact ((IsQueryBounded.query _).bind (m := t + 1) fun _ =>
        ((isQueryBounded_oneOfNOTRandAllPads (Salt := Salt) (G := G) (mLen := mLen) n le_rfl).bind
          (m := t + 1) fun pads =>
          ((simulateState_isQueryBounded (otTrace Salt G n mLen) isQueryBounded_otTrace
            (hB ⟨inp.salt, inp.pk, r, some (st, Function.update pads c (selC req + _))⟩) l₁).bind
            (m := 0) fun ⟨_, l₂⟩ => .pure l₂ 0).mono (by omega)).mono
          (Nat.zero_add _).le).mono (by omega)

/-- Traced Square-DH extraction experiment for a fixed `(a, x, r)` challenge, returning `false`
at `T = 0`. -/
@[expose] public noncomputable def extractSqDHAt {Salt G State Req : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (c : Fin n) (selC : Req → BitString mLen) (T : ℕ)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool :=
  match T with
  | 0 => pure false
  | t + 1 => do
    let log ← oneOfNOTTwoStageLog g c selC a (x • g) r B
    let idx ← ProbOracleComp.sample ($ᵗ Fin (2 * t + 2))
    let u := oneOfNOTReceiverMsg g (x • g) c r
    let d := log.getD idx.val (a, x • g, u, c, 0)
    let (_, _, _, i, k) := d
    pure (@decide ((((c.val : ZMod q) - (i.val : ZMod q))⁻¹ •
      (k - r • (x • g))) = (x * x) • g) (Classical.propDecidable _))

/-- Query-extraction salted Square-DH experiment built on `oneOfNOTToSqDH`. -/
@[expose] public noncomputable def saltedOneOfNOTExtractSqDHExp
    {Salt G State Req : Type} {q n mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (selC : Req → BitString mLen) (T : ℕ)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool :=
  saltedSqDHExperiment q g (oneOfNOTToSqDH g c selC T B)

/-- Query-extraction salted CDH experiment built on `saltedSqDHToCDH` and `oneOfNOTToSqDH`. -/
@[expose] public noncomputable def saltedOneOfNOTExtractCDHExp
    {Salt G State Req : Type} {q n mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [AddCommGroup G] [DecidableEq G] [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (selC : Req → BitString mLen) (T : ℕ)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool :=
  saltedCDHExperiment q g (saltedSqDHToCDH (q := q) g (oneOfNOTToSqDH g c selC T B))

/-- Exact evaluation of `oneOfNOTQueryPads` under a deterministic oracle `H`. -/
public theorem eval_run_oneOfNOTQueryPads {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (a : Salt) (x : ZMod q) (u : G)
    (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ProbComp.eval ((oneOfNOTQueryPads g a x u k hk).run fun d => pure (H d)) =
        ProbComp.eval (pure fun i =>
          if i.val < k then H (a, x • g, u, i, oneOfNOTSenderKey g x u i) else fun _ => false)
  | 0, _ => by simp [oneOfNOTQueryPads, run_pure]
  | k + 1, hk => by
    simp only [oneOfNOTQueryPads, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      eval_run_oneOfNOTQueryPads g a x u H k (Nat.le_of_succ_le hk), ProbComp.eval_pure,
      PMF.pure_bind]
    refine congrArg PMF.pure (funext fun i => ?_)
    by_cases hi : i = ⟨k, hk⟩
    · subst hi
      simp
    · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      simp [Function.update_of_ne hi, hiff]

end Cslib.Crypto.AIROM.SaltedOneOfNOT
