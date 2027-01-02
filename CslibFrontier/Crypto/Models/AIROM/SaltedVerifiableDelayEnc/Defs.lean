/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle Verifiable Delay Encryption: Definitions and Correctness

Defines salted random-oracle iterated-hash time-lock / verifiable delay encryption over a public
salt space `Salt`, chain state space `X`, message space `BitString mLen` (coordinatewise XOR `+`),
and sequential delay parameter `d : Nat`.

Two domain-separated salted random oracles are bundled into a single oracle with domain
`VdeDomain Salt X d = Salt x ((Fin d x X) + X)` and uniform range
`VdeRange X mLen = X x BitString mLen`:

* `vdeH1 H a i x = (H (a, Sum.inl (i, x))).1` advances step `i : Fin d` of the chain
  `x_{i+1} = H1(a, (i, x_i))`.
* `vdeH2 H a x = (H (a, Sum.inr x)).2` derives the one-time pad `H2(a, x_d)` masking the message
  as `m + H2(a, x_d)`.

Because each step index `i : Fin d` is included in the query domain, the `d + 1` chain queries are
automatically pairwise distinct for every oracle `H` and initial seed `x0`.

Opening verifies the direct iterated-hash transcript `Fin (d + 1) -> X` (not a succinct or
constant-size proof such as Wesolowski/Pietrzak VDF proofs) and recovers `m` by XORing with
`H2(a, x_d)`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeDomain`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeRange`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeH1`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeH2`: domain-separated salted oracle projections.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeChain`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeEvalProof`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeVerify`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeCiphertext`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeEncrypt`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeDecrypt`: pure sequential evaluation, full
  transcript verification, encryption, and decryption.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeChainM`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeEncryptM`: monadic oracle implementations.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeOnline`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeAdversary`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeOnline.IsQueryBoundedTwo`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.VdeAdversary.IsQueryBoundedTwo`: two-stage
  adversary interfaces and per-stage query bounds.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeLRExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeIdealExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeSolveExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.saltedVdeKeyExp`,
  and their `AI-ROM` games (`saltedVdeLRGame`, `saltedVdeIdealGame`, `saltedVdeSolveGame`,
  `saltedVdeKeyGame`).

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeDecrypt_encrypt`: exact sequential decryption
  correctness.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeVerify_evalProof`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.vdeVerify_eq_true_iff`: completeness and exact
  unconditional soundness/uniqueness of chain-transcript verification.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_vdeChainM`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.run_vdeChainM`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_vdeEncryptM`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.run_vdeEncryptM`: query bounds and deterministic
  evaluation laws.
* `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeLRExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeIdealExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeSolveExp`,
  `Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc.isQueryBounded_saltedVdeKeyExp`: experiment query
  bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain-Separated Salted Oracles and Scheme Definition -/

/-- Domain `Salt x ((Fin d x X) + X)` bundling the step-indexed chain oracle `H1` (`Sum.inl`) and
the mask oracle `H2` (`Sum.inr`) under a shared public salt `a : Salt`. -/
public abbrev VdeDomain (Salt X : Type) (d : ℕ) : Type :=
  Salt × ((Fin d × X) ⊕ X)

/-- Uniform product range `X x BitString mLen` so `H1` (first coordinate) and `H2` (second
coordinate) are independent and uniformly distributed on `X` and `BitString mLen`. -/
public abbrev VdeRange (X : Type) (mLen : ℕ) : Type :=
  X × BitString mLen

/-- Step-indexed chain oracle projection `H1(a, (i, x))`. -/
@[expose] public def vdeH1 {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (i : Fin d) (x : X) : X :=
  (H (a, Sum.inl (i, x))).1

/-- Final mask oracle projection `H2(a, x)`. -/
@[expose] public def vdeH2 {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x : X) : BitString mLen :=
  (H (a, Sum.inr x)).2

/-- Pure `k`-step prefix evaluation of the step-indexed salted chain `x_{i+1} = H1(a, (i, x_i))`
for any `k <= d`. -/
@[expose] public def vdeChain {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    (k : ℕ) → k ≤ d → X
  | 0, _ => x0
  | k + 1, hk => vdeH1 H a ⟨k, hk⟩ (vdeChain H a x0 k (Nat.le_of_succ_le hk))

/-- Full trajectory `(x_0, ..., x_d)` serving as the direct transcript proof of sequential
evaluation. -/
@[expose] public def vdeEvalProof {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) : Fin (d + 1) → X :=
  fun i => vdeChain H a x0 i.val (Nat.le_of_lt_succ i.isLt)

/-- Deterministic verification of a direct chain-evaluation transcript `proof` against endpoints
`(x0, xd)`. -/
@[expose] public def vdeVerify {Salt X : Type} [DecidableEq X] {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 xd : X)
    (proof : Fin (d + 1) → X) : Bool :=
  decide (proof 0 = x0) &&
    decide (proof ⟨d, Nat.lt_succ_self d⟩ = xd) &&
    decide (∀ i : Fin d, vdeH1 H a i (proof i.castSucc) = proof i.succ)

/-- Ciphertext `(a, x0, c)` of salted verifiable delay encryption. -/
public structure VdeCiphertext (Salt X : Type) (mLen : ℕ) where
  /-- Public random salt `a`. -/
  salt : Salt
  /-- Initial chain seed `x0`. -/
  seed : X
  /-- Masked payload `m + H2(a, x_d)`. -/
  body : BitString mLen
  deriving DecidableEq

/-- Deterministic encryption `Enc(H, a, x0, m) = (a, x0, m + H2(a, x_d))`. -/
@[expose] public def vdeEncrypt {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (m : BitString mLen) :
    VdeCiphertext Salt X mLen :=
  ⟨a, x0, m + vdeH2 H a (vdeChain H a x0 d le_rfl)⟩

/-- Sequential decryption recovering `m` by evaluating the `d`-step chain and unmasking `ct.body`.
-/
@[expose] public def vdeDecrypt {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (ct : VdeCiphertext Salt X mLen) :
    BitString mLen :=
  ct.body + vdeH2 H ct.salt (vdeChain H ct.salt ct.seed d le_rfl)

/-- **Exact decryption correctness.** Sequential decryption always recovers the encrypted message.
-/
@[simp] public theorem vdeDecrypt_encrypt {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (m : BitString mLen) :
    vdeDecrypt H (vdeEncrypt H a x0 m) = m :=
  BitString.add_cancel_right m (vdeH2 H a (vdeChain H a x0 d le_rfl))

/-- **Verification completeness.** The honest trajectory `vdeEvalProof H a x0` passes `vdeVerify`.
-/
@[simp] public theorem vdeVerify_evalProof {Salt X : Type} [DecidableEq X] {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    vdeVerify H a x0 (vdeChain H a x0 d le_rfl) (vdeEvalProof H a x0) = true := by
  simp [vdeVerify, vdeEvalProof, vdeChain]

/-- **Exact verification soundness and uniqueness.** A transcript passes `vdeVerify` if and only if
it equals `vdeEvalProof H a x0` and its endpoint equals `vdeChain H a x0 d le_rfl`. -/
public theorem vdeVerify_eq_true_iff {Salt X : Type} [DecidableEq X] {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 xd : X)
    (proof : Fin (d + 1) → X) :
    vdeVerify H a x0 xd proof = true ↔
      xd = vdeChain H a x0 d le_rfl ∧ proof = vdeEvalProof H a x0 := by
  constructor
  · intro hv
    simp only [vdeVerify, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨h0, hd⟩, hstep⟩ := hv
    have hproof : ∀ (k : ℕ) (hk : k ≤ d),
        proof ⟨k, Nat.lt_succ_of_le hk⟩ = vdeChain H a x0 k hk := by
      intro k
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk
        calc proof ⟨k + 1, Nat.lt_succ_of_le hk⟩
            = vdeH1 H a ⟨k, hk⟩ (proof ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) :=
              (hstep ⟨k, hk⟩).symm
          _ = vdeH1 H a ⟨k, hk⟩ (vdeChain H a x0 k (Nat.le_of_succ_le hk)) :=
              congrArg (vdeH1 H a ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk))
    refine ⟨hd.symm.trans (hproof d le_rfl),
      funext fun i => hproof i.val (Nat.le_of_lt_succ i.isLt)⟩
  · rintro ⟨rfl, rfl⟩
    exact vdeVerify_evalProof H a x0

/-! ### Monadic Oracle Evaluation -/

/-- Monadic `k`-step evaluation of the salted step-indexed chain (`k <= d`). -/
@[expose] public noncomputable def vdeChainM {Salt X : Type} {mLen d : ℕ}
    (a : Salt) (x0 : X) : (k : ℕ) → k ≤ d →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X
  | 0, _ => pure x0
  | k + 1, hk => do
    let x ← vdeChainM a x0 k (Nat.le_of_succ_le hk)
    let r ← ProbOracleComp.query (a, Sum.inl (⟨k, hk⟩, x))
    return r.1

/-- `vdeChainM a x0 k hk` makes at most `k` oracle queries on every execution path. -/
public theorem isQueryBounded_vdeChainM {Salt X : Type} {mLen d : ℕ}
    (a : Salt) (x0 : X) : ∀ (k : ℕ) (hk : k ≤ d),
      (vdeChainM (mLen := mLen) a x0 k hk).IsQueryBounded k
  | 0, _ => .pure x0 0
  | k + 1, hk =>
    ((isQueryBounded_vdeChainM a x0 k (Nat.le_of_succ_le hk)).bind fun x =>
      (IsQueryBounded.query (a, Sum.inl ((⟨k, hk⟩ : Fin d), x))).bind fun r =>
        OracleComp.IsCostBounded.pure r.1 0).mono (by omega)

/-- Running `vdeChainM` against a fixed oracle `H` returns `vdeChain H`. -/
@[simp] public theorem run_vdeChainM {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) :
    ∀ (k : ℕ) (hk : k ≤ d),
      (vdeChainM a x0 k hk).run (fun q => pure (H q)) = pure (vdeChain H a x0 k hk)
  | 0, _ => by simp [vdeChainM, vdeChain, run_pure]
  | k + 1, hk => by
    simp [vdeChainM, vdeChain, vdeH1, run_bind, run_query, run_vdeChainM]

/-- Monadic encryption making `d + 1` sequential oracle queries. -/
@[expose] public noncomputable def vdeEncryptM {Salt X : Type} {mLen d : ℕ}
    (a : Salt) (x0 : X) (m : BitString mLen) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (VdeCiphertext Salt X mLen) := do
  let xd ← vdeChainM a x0 d le_rfl
  let r ← ProbOracleComp.query (a, Sum.inr xd)
  return ⟨a, x0, m + r.2⟩

/-- `vdeEncryptM` makes at most `d + 1` oracle queries on every execution path. -/
public theorem isQueryBounded_vdeEncryptM {Salt X : Type} {mLen d : ℕ}
    (a : Salt) (x0 : X) (m : BitString mLen) :
    (vdeEncryptM (d := d) a x0 m).IsQueryBounded (d + 1) :=
  ((isQueryBounded_vdeChainM a x0 d le_rfl).bind fun xd =>
    (IsQueryBounded.query (a, Sum.inr xd)).bind fun r =>
      OracleComp.IsCostBounded.pure (⟨a, x0, m + r.2⟩ : VdeCiphertext Salt X mLen) 0).mono
    (by omega)

/-- Running `vdeEncryptM` against a fixed oracle `H` returns `vdeEncrypt H`. -/
@[simp] public theorem run_vdeEncryptM {Salt X : Type} {mLen d : ℕ}
    (H : VdeDomain Salt X d → VdeRange X mLen) (a : Salt) (x0 : X) (m : BitString mLen) :
    (vdeEncryptM a x0 m).run (fun q => pure (H q)) = pure (vdeEncrypt H a x0 m) := by
  simp [vdeEncryptM, vdeEncrypt, vdeH2, run_bind, run_query, run_vdeChainM]

/-! ### Adversary Interfaces, Experiments, and `AI-ROM` Games -/

/-- Online two-stage IND-CPA adversary callback: receives `none` in stage 1 (find) to output
`Sum.inl ((m0, m1), st)` (or halt early with `Sum.inr b`), and `some (st, ct)` in stage 2 (guess)
to output `Sum.inr b`. -/
public abbrev VdeOnline (Salt X State : Type) (mLen d : ℕ) : Type :=
  Option (State × VdeCiphertext Salt X mLen) →
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen)
      (((BitString mLen × BitString mLen) × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for two-stage salted verifiable delay encryption IND-CPA. -/
public abbrev VdeAdversary (Salt X State : Type) (mLen d S : ℕ) : Type :=
  AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S
    (Option (State × VdeCiphertext Salt X mLen))
    (((BitString mLen × BitString mLen) × State) ⊕ Bool)

/-- Per-stage query bound: stage 1 makes at most `T1` queries and stage 2 makes at most `T2`
queries. -/
@[expose] public def VdeOnline.IsQueryBoundedTwo {Salt X State : Type} {mLen d : ℕ}
    (B : VdeOnline Salt X State mLen d) (T₁ T₂ : ℕ) : Prop :=
  (B none).IsQueryBounded T₁ ∧ ∀ st ct, (B (some (st, ct))).IsQueryBounded T₂

/-- Per-stage query bound for an `AI-ROM` two-stage adversary across all advice strings. -/
@[expose] public def VdeAdversary.IsQueryBoundedTwo {Salt X State : Type} {mLen d S : ℕ}
    (A : VdeAdversary Salt X State mLen d S) (T₁ T₂ : ℕ) : Prop :=
  ∀ σ, VdeOnline.IsQueryBoundedTwo (A.online σ) T₁ T₂

/-- Any per-stage `(T1, T2)`-bounded two-stage adversary is uniformly `max T1 T2`-bounded. -/
public theorem VdeAdversary.IsQueryBoundedTwo.isQueryBounded_max {Salt X State : Type}
    {mLen d S T₁ T₂ : ℕ} {A : VdeAdversary Salt X State mLen d S}
    (hA : A.IsQueryBoundedTwo T₁ T₂) : A.IsQueryBounded (max T₁ T₂) :=
  AIROMAdversary.isQueryBounded_of_forall fun σ inp => by
    cases inp with
    | none => exact (hA σ).1.mono (Nat.le_max_left T₁ T₂)
    | some p => exact ((hA σ).2 p.1 p.2).mono (Nat.le_max_right T₁ T₂)

/-- Stage-2 wrapper interpreting `Sum.inl _` as `false`. -/
@[expose] public noncomputable def saltedVdeStage2 {Salt X State : Type} {mLen d : ℕ}
    (B : VdeOnline Salt X State mLen d) (st : State) (ct : VdeCiphertext Salt X mLen) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool := do
  match ← B (some (st, ct)) with
  | .inl _ => pure false
  | .inr b => pure b

/-- Left-or-right two-stage IND-CPA experiment (`side = false` encrypts `m0`, `side = true` encrypts
`m1`). -/
@[expose] public noncomputable def saltedVdeLRExp {Salt X State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (side : Bool) (d : ℕ)
    (B : VdeOnline Salt X State mLen d) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool := do
  match ← B none with
  | .inr b => pure b
  | .inl ((m0, m1), st) =>
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let x0 ← ProbOracleComp.sample ($ᵗ X)
    let ct ← vdeEncryptM a x0 (if side then m1 else m0)
    saltedVdeStage2 B st ct

/-- Ideal two-stage IND$-CPA experiment returning a fresh uniform pad `r : BitString mLen`. -/
@[expose] public noncomputable def saltedVdeIdealExp {Salt X State : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (B : VdeOnline Salt X State mLen d) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool := do
  match ← B none with
  | .inr b => pure b
  | .inl (_, st) =>
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let x0 ← ProbOracleComp.sample ($ᵗ X)
    let r ← ProbOracleComp.sample ($ᵗ BitString mLen)
    saltedVdeStage2 B st ⟨a, x0, r⟩

/-- Chain-endpoint recovery (`Solve`) experiment: given `(a, x0)`, output `x_d`. -/
@[expose] public noncomputable def saltedVdeSolveExp {Salt X : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool :=
  open scoped Classical in do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x0 ← ProbOracleComp.sample ($ᵗ X)
  let xd ← vdeChainM a x0 d le_rfl
  let x' ← B (a, x0)
  return decide (x' = xd)

/-- Mask recovery (`Key`) experiment: given `(a, x0)`, output `H2(a, x_d)`. -/
@[expose] public noncomputable def saltedVdeKeyExp {Salt X : Type} {mLen : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (B : Salt × X →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen)) :
    ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x0 ← ProbOracleComp.sample ($ᵗ X)
  let xd ← vdeChainM a x0 d le_rfl
  let r ← ProbOracleComp.query (a, Sum.inr xd)
  let y' ← B (a, x0)
  return decide (y' = r.2)

/-- `AI-ROM` left-or-right IND-CPA game. -/
@[expose] public noncomputable def saltedVdeLRGame {Salt X State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (side : Bool) (d : ℕ)
    (A : VdeAdversary Salt X State mLen d S) : Game :=
  open scoped Classical in
  airomGame (saltedVdeLRExp side d) A

/-- `AI-ROM` ideal IND$-CPA game. -/
@[expose] public noncomputable def saltedVdeIdealGame {Salt X State : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (A : VdeAdversary Salt X State mLen d S) : Game :=
  open scoped Classical in
  airomGame (saltedVdeIdealExp d) A

/-- `AI-ROM` chain-endpoint recovery (`Solve`) game. -/
@[expose] public noncomputable def saltedVdeSolveGame {Salt X : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) X) : Game :=
  open scoped Classical in
  airomGame (saltedVdeSolveExp d) A

/-- `AI-ROM` mask recovery (`Key`) game. -/
@[expose] public noncomputable def saltedVdeKeyGame {Salt X : Type} {mLen S : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (d : ℕ)
    (A : AIROMAdversary (VdeDomain Salt X d) (VdeRange X mLen) S (Salt × X) (BitString mLen)) :
    Game :=
  open scoped Classical in
  airomGame (saltedVdeKeyExp d) A

/-! ### Experiment Query Bounds -/

/-- `saltedVdeStage2 B st ct` inherits stage 2's query bound. -/
public theorem isQueryBounded_saltedVdeStage2 {Salt X State : Type} {mLen d T₂ : ℕ}
    {B : VdeOnline Salt X State mLen d} {st : State} {ct : VdeCiphertext Salt X mLen}
    (hB : (B (some (st, ct))).IsQueryBounded T₂) :
    (saltedVdeStage2 B st ct).IsQueryBounded T₂ :=
  (hB.bind fun r => match r with | .inl _ => .pure false 0 | .inr b => .pure b 0).mono (by omega)

/-- `saltedVdeLRExp` maps any uniformly `T`-bounded adversary to a `(2 * T + d + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedVdeLRExp {Salt X State : Type} {mLen d T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X] (side : Bool)
    {B : VdeOnline Salt X State mLen d} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVdeLRExp side d B).IsQueryBounded (2 * T + d + 1) := by
  unfold saltedVdeLRExp
  have hcont : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool, (match r with
      | .inr b => pure b
      | .inl ((m0, m1), st) => do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x0 ← ProbOracleComp.sample ($ᵗ X)
        let ct ← vdeEncryptM a x0 (if side then m1 else m0)
        saltedVdeStage2 B st ct).IsQueryBounded (T + d + 1) := fun r => by
    cases r with
    | inr b => exact .pure b (T + d + 1)
    | inl p =>
      exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
          (isQueryBounded_vdeEncryptM a x0 (if side then p.1.2 else p.1.1)).bind fun ct =>
            isQueryBounded_saltedVdeStage2 (hB (some (p.2, ct)))).mono (by omega)
  exact ((hB none).bind hcont).mono (by omega)

/-- `saltedVdeIdealExp` maps any uniformly `T`-bounded adversary to a `(2 * T + d + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedVdeIdealExp {Salt X State : Type} {mLen d T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    {B : VdeOnline Salt X State mLen d} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVdeIdealExp d B).IsQueryBounded (2 * T + d + 1) := by
  unfold saltedVdeIdealExp
  have hcont : ∀ r : ((BitString mLen × BitString mLen) × State) ⊕ Bool, (match r with
      | .inr b => pure b
      | .inl (_, st) => do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x0 ← ProbOracleComp.sample ($ᵗ X)
        let pad ← ProbOracleComp.sample ($ᵗ BitString mLen)
        saltedVdeStage2 B st ⟨a, x0, pad⟩).IsQueryBounded (T + d + 1) := fun r => by
    cases r with
    | inr b => exact .pure b (T + d + 1)
    | inl p =>
      exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
        (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
          (IsQueryBounded.sample ($ᵗ BitString mLen)).bind fun pad =>
            isQueryBounded_saltedVdeStage2 (hB (some (p.2, ⟨a, x0, pad⟩)))).mono (by omega)
  exact ((hB none).bind hcont).mono (by omega)

/-- `saltedVdeSolveExp` maps any `T`-bounded adversary to a `(T + d)`-query experiment. -/
public theorem isQueryBounded_saltedVdeSolveExp {Salt X : Type} {mLen d T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    {B : Salt × X → ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) X}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVdeSolveExp d B).IsQueryBounded (T + d) := by
  open scoped Classical in
  unfold saltedVdeSolveExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
      (isQueryBounded_vdeChainM a x0 d le_rfl).bind fun xd =>
        (hB (a, x0)).bind fun x' =>
          OracleComp.IsCostBounded.pure (decide (x' = xd)) 0).mono (by omega)

/-- `saltedVdeKeyExp` maps any `T`-bounded adversary to a `(T + d + 1)`-query experiment. -/
public theorem isQueryBounded_saltedVdeKeyExp {Salt X : Type} {mLen d T : ℕ}
    [Fintype Salt] [Nonempty Salt] [Fintype X] [Nonempty X]
    {B : Salt × X →
      ProbOracleComp (fun _ : VdeDomain Salt X d => VdeRange X mLen) (BitString mLen)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedVdeKeyExp d B).IsQueryBounded (T + d + 1) := by
  unfold saltedVdeKeyExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ X)).bind fun x0 =>
      (isQueryBounded_vdeChainM a x0 d le_rfl).bind fun xd =>
        (IsQueryBounded.query (a, Sum.inr xd)).bind fun r =>
          (hB (a, x0)).bind fun y' =>
            OracleComp.IsCostBounded.pure (decide (y' = r.2)) 0).mono (by omega)

end Cslib.Crypto.AIROM.SaltedVerifiableDelayEnc
