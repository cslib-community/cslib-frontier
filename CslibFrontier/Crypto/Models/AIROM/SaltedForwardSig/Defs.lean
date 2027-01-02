/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Random-Oracle Forward-Secure Symmetric Signatures (MACs): Definitions

This module defines a salted random-oracle forward-secure key-evolving symmetric signature
(MAC-style authentication) scheme over a random oracle
`H : Salt x ((K x E) + (K x (E x M))) -> K`. Verification is symmetric (secret-key / MAC-style,
not asymmetric public-key verification). Given a public salt `a : Salt`, epoch labels `e : E`, and
the epoch-`e` secret signing key `sk_e : K`:

* key evolution computes `sk_{e+1} = H (a, tagEvolve (e, sk_e))`, and the old key is erased;
* epoch signing (MAC tag generation) computes `sigma = H (a, tagSign (e, sk_e, m))`;
* symmetric verification takes the epoch secret key `sk_e`, recomputes the epoch tag, and compares.

The forgery experiment models state compromise after `L` epochs: it samples a uniform salt and
initial key `sk_0`, runs `L` epochs, signing the public message `msg i` in epoch `i` and evolving
the key, and hands the adversary the salt, the `L` honest symmetric tags/signatures, and the
compromised current state `sk_L`. The adversary wins by forging a valid symmetric tag/signature
(verified under the past epoch secret key `sk_i`) on a fresh message for any past epoch `i < L`.
The key-recovery experiment instead asks for any past epoch key `sk_i`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedForwardSig.FSDomain`, `tagEvolve`, `tagSign`: domain-separated salted
  oracle domain and tags.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsEvolve`, `fsSign`, `fsVerify`, `fsKeys`, `fsSigs`: pure
  key evolution, symmetric epoch signing, secret-key verification, epoch-key schedule, and honest
  tag/signature schedule.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsChainM`, `fsVerifyM`: oracle evaluation of the honest
  `L`-epoch run (`2 * L` queries) and one-query secret-key forgery verification.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsForgeExp`, `fsForgeGame`, `fsKeyExp`, `fsKeyGame`:
  past-epoch symmetric forgery and past-epoch key-recovery experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_eq_true_iff`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_fsSign`: exact secret-key verification correctness.
* `Cslib.Crypto.AIROM.SaltedForwardSig.run_fsChainM`: the oracle run computes the pure schedule.
* `Cslib.Crypto.AIROM.SaltedForwardSig.fsVerify_fsSigs`: every honest epoch tag verifies under its
  epoch secret key.
* `Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_fsForgeExp`,
  `Cslib.Crypto.AIROM.SaltedForwardSig.isQueryBounded_fsKeyExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedForwardSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Tags, and the Pure Scheme -/

/-- Tag space: `Sum.inl (sk, e)` evolves the epoch-`e` key and `Sum.inr (sk, (e, m))` signs `m`. -/
public abbrev FSTag (K E M : Type) := (K × E) ⊕ (K × (E × M))

/-- Salted random-oracle domain of the symmetric forward-secure signature (MAC) scheme. -/
public abbrev FSDomain (Salt K E M : Type) := Salt × FSTag K E M

/-- Key-evolution tag `tagEvolve (e, sk)`. -/
public abbrev tagEvolve {K E : Type} (M : Type) (e : E) (sk : K) : FSTag K E M :=
  Sum.inl (sk, e)

/-- Epoch-signing tag `tagSign (e, sk, m)`. -/
public abbrev tagSign {K E M : Type} (e : E) (sk : K) (m : M) : FSTag K E M :=
  Sum.inr (sk, (e, m))

variable {Salt K E M : Type}

/-- Key evolution `sk_{e+1} = H (a, tagEvolve (e, sk_e))`. -/
@[expose] public def fsEvolve (H : FSDomain Salt K E M → K) (a : Salt) (e : E) (sk : K) : K :=
  H (a, tagEvolve M e sk)

/-- Epoch signing (symmetric MAC tag) `sigma = H (a, tagSign (e, sk_e, m))`. -/
@[expose] public def fsSign (H : FSDomain Salt K E M → K) (a : Salt) (e : E) (sk : K) (m : M) :
    K :=
  H (a, tagSign e sk m)

/-- Symmetric (secret-key / MAC-style) verification recomputes the epoch tag using the epoch
secret key `sk` and compares it with `sigma`. -/
@[expose] public def fsVerify [DecidableEq K] (H : FSDomain Salt K E M → K) (a : Salt) (e : E)
    (sk : K) (m : M) (sigma : K) : Bool :=
  decide (fsSign H a e sk m = sigma)

/-- **Exact secret-key verification correctness.** A tag verifies under `sk` iff it equals the
epoch tag `fsSign H a e sk m`. -/
public theorem fsVerify_eq_true_iff [DecidableEq K] (H : FSDomain Salt K E M → K) (a : Salt)
    (e : E) (sk : K) (m : M) (sigma : K) :
    fsVerify H a e sk m sigma = true ↔ sigma = fsSign H a e sk m := by
  rw [fsVerify, decide_eq_true_iff, eq_comm]

/-- Honestly produced epoch tags/signatures always verify under their epoch secret key. -/
@[simp] public theorem fsVerify_fsSign [DecidableEq K] (H : FSDomain Salt K E M → K) (a : Salt)
    (e : E) (sk : K) (m : M) :
    fsVerify H a e sk m (fsSign H a e sk m) = true :=
  (fsVerify_eq_true_iff H a e sk m _).mpr rfl

/-- Epoch-key schedule `sk_0, ..., sk_L` along epoch labels `ep : Fin L -> E`. -/
@[expose] public def fsKeys (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ} (sk0 : K)
    (ep : Fin L → E) : Fin (L + 1) → K :=
  Fin.induction sk0 fun i prev => fsEvolve H a (ep i) prev

/-- The first epoch key is `sk0`. -/
@[simp] public theorem fsKeys_zero (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ} (sk0 : K)
    (ep : Fin L → E) : fsKeys H a sk0 ep 0 = sk0 :=
  rfl

/-- Key-evolution recurrence `sk_{i+1} = fsEvolve H a (ep i) sk_i`. -/
@[simp] public theorem fsKeys_succ (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ} (sk0 : K)
    (ep : Fin L → E) (i : Fin L) :
    fsKeys H a sk0 ep i.succ = fsEvolve H a (ep i) (fsKeys H a sk0 ep i.castSucc) := by
  simp [fsKeys]

/-- Dropping the first epoch restarts the schedule at `sk_1`. -/
public theorem fsKeys_tail (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ} (sk0 : K)
    (ep : Fin (L + 1) → E) (j : Fin (L + 1)) :
    fsKeys H a (fsEvolve H a (ep 0) sk0) (Fin.tail ep) j = fsKeys H a sk0 ep j.succ := by
  induction j using Fin.induction with
  | zero =>
    rw [fsKeys_zero, fsKeys_succ]
    rfl
  | succ j ih =>
    rw [fsKeys_succ, ih, fsKeys_succ H a sk0 ep j.succ, Fin.succ_castSucc]
    rfl

/-- Honest symmetric tag/signature schedule: in epoch `i` the key `sk_i` signs `msg i`. -/
@[expose] public def fsSigs (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ} (sk0 : K)
    (ep : Fin L → E) (msg : Fin L → M) : Fin L → K :=
  fun i => fsSign H a (ep i) (fsKeys H a sk0 ep i.castSucc) (msg i)

/-- Every honest epoch tag/signature verifies under its epoch secret key. -/
public theorem fsVerify_fsSigs [DecidableEq K] (H : FSDomain Salt K E M → K) (a : Salt) {L : ℕ}
    (sk0 : K) (ep : Fin L → E) (msg : Fin L → M) (i : Fin L) :
    fsVerify H a (ep i) (fsKeys H a sk0 ep i.castSucc) (msg i) (fsSigs H a sk0 ep msg i) = true :=
  fsVerify_fsSign H a _ _ _

/-! ### Oracle Evaluation -/

/-- Oracle evaluation of `L` honest epochs: sign `msg i`, then evolve. Returns the honest
signatures and the full key schedule `sk_0, ..., sk_L`. -/
@[expose] public noncomputable def fsChainM (a : Salt) :
    {L : ℕ} → K → (Fin L → E) → (Fin L → M) →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) ((Fin L → K) × (Fin (L + 1) → K))
  | 0, sk, _, _ => pure (Fin.elim0, fun _ => sk)
  | _ + 1, sk, ep, msg => do
    let s0 ← ProbOracleComp.query (a, tagSign (ep 0) sk (msg 0))
    let sk1 ← ProbOracleComp.query (a, tagEvolve M (ep 0) sk)
    let res ← fsChainM a sk1 (Fin.tail ep) (Fin.tail msg)
    pure (Fin.cons s0 res.1, Fin.cons sk res.2)

/-- `fsChainM` makes at most `2 * L` oracle queries. -/
public theorem isQueryBounded_fsChainM (a : Salt) :
    ∀ {L : ℕ} (sk : K) (ep : Fin L → E) (msg : Fin L → M),
      (fsChainM a sk ep msg).IsQueryBounded (2 * L)
  | 0, _, _, _ => .pure _ 0
  | L + 1, sk, ep, msg => by
    unfold fsChainM
    have hrest (s0 sk1 : K) :
        (fsChainM a sk1 (Fin.tail ep) (Fin.tail msg) >>= fun res =>
          (pure (Fin.cons (α := fun _ => K) s0 res.1, Fin.cons (α := fun _ => K) sk res.2) :
            ProbOracleComp (fun _ : FSDomain Salt K E M => K)
              ((Fin (L + 1) → K) × (Fin (L + 1 + 1) → K)))).IsQueryBounded (2 * L) := by
      simpa only [Nat.add_zero] using
        (isQueryBounded_fsChainM a sk1 (Fin.tail ep) (Fin.tail msg)).bind (m := 0) fun res =>
          OracleComp.IsCostBounded.pure
            (Fin.cons (α := fun _ => K) s0 res.1, Fin.cons (α := fun _ => K) sk res.2) 0
    have hstep (s0 : K) :=
      (IsQueryBounded.query (spec := fun _ : FSDomain Salt K E M => K)
        (a, tagEvolve M (ep 0) sk)).bind (m := 2 * L) fun sk1 => hrest s0 sk1
    exact ((IsQueryBounded.query (a, tagSign (ep 0) sk (msg 0))).bind (m := 1 + 2 * L)
      hstep).mono (by omega)

/-- Running `fsChainM` against a fixed oracle `H` computes the pure honest schedule. -/
@[simp] public theorem run_fsChainM (H : FSDomain Salt K E M → K) (a : Salt) :
    ∀ {L : ℕ} (sk : K) (ep : Fin L → E) (msg : Fin L → M),
      (fsChainM a sk ep msg).run (fun q => pure (H q)) =
        pure (fsSigs H a sk ep msg, fsKeys H a sk ep)
  | 0, sk, ep, msg => by
    simp only [fsChainM, run_pure]
    congr 2
    · exact funext fun i => i.elim0
    · exact funext fun i => by rw [Fin.fin_one_eq_zero i, fsKeys_zero]
  | _ + 1, sk, ep, msg => by
    simp only [fsChainM, run_bind, run_query, pure_bind, run_fsChainM H a, run_pure]
    refine congrArg pure (Prod.ext (funext fun i => Fin.cases rfl (fun j => ?_) i)
      (funext fun i => Fin.cases rfl (fun j => fsKeys_tail H a sk ep j) i))
    change fsSign H a (ep j.succ) (fsKeys H a (fsEvolve H a (ep 0) sk) (Fin.tail ep) j.castSucc)
      (msg j.succ) = _
    rw [fsKeys_tail, Fin.succ_castSucc]
    rfl

/-- One-query symmetric verification of a claimed forgery `(i, m, sigma)` against the epoch
secret key schedule `keys`: the forgery must be on a fresh message `m != msg i`. -/
@[expose] public noncomputable def fsVerifyM [DecidableEq K] [DecidableEq M] (a : Salt) {L : ℕ}
    (ep : Fin L → E) (msg : Fin L → M) (keys : Fin (L + 1) → K) :
    Option (Fin L × M × K) → ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool
  | none => pure false
  | some (i, m, sigma) =>
    if m = msg i then pure false else do
      let s ← ProbOracleComp.query (a, tagSign (ep i) (keys i.castSucc) m)
      pure (decide (s = sigma))

/-- `fsVerifyM` makes at most one oracle query. -/
public theorem isQueryBounded_fsVerifyM [DecidableEq K] [DecidableEq M] (a : Salt) {L : ℕ}
    (ep : Fin L → E) (msg : Fin L → M) (keys : Fin (L + 1) → K) :
    ∀ out, (fsVerifyM a ep msg keys out).IsQueryBounded 1
  | none => .pure _ 1
  | some (i, m, sigma) => by
    dsimp only [fsVerifyM]
    by_cases h : m = msg i
    · simp only [h, ↓reduceIte]
      exact .pure _ 1
    · simp only [h, ↓reduceIte]
      exact (IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0

/-! ### Forgery and Key-Recovery Experiments -/

/-- Adversary view after state compromise at epoch `L`: salt, honest signatures, and `sk_L`. -/
public abbrev FSView (Salt K : Type) (L : ℕ) := Salt × (Fin L → K) × K

/-- Past-epoch symmetric forgery experiment (MAC-style verification under `keys i.castSucc`)
after state compromise at epoch `L`. -/
@[expose] public noncomputable def fsForgeExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [DecidableEq K] [DecidableEq M] {L : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))) :
    ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ K)
  let res ← fsChainM a sk ep msg
  let out ← B (a, res.1, res.2 (Fin.last L))
  fsVerifyM a ep msg res.2 out

/-- Past-epoch key check: the guess `(i, k)` wins iff `k = sk_i`. -/
@[expose] public def fsKeyCheck [DecidableEq K] {L : ℕ} (keys : Fin (L + 1) → K) :
    Option (Fin L × K) → Bool
  | none => false
  | some (i, k) => decide (keys i.castSucc = k)

/-- Past-epoch key-recovery experiment (epoch-key forward secrecy) after state compromise at
epoch `L`. -/
@[expose] public noncomputable def fsKeyExp [Fintype Salt] [Nonempty Salt] [Fintype K]
    [Nonempty K] [DecidableEq K] {L : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))) :
    ProbOracleComp (fun _ : FSDomain Salt K E M => K) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ K)
  let res ← fsChainM a sk ep msg
  let out ← B (a, res.1, res.2 (Fin.last L))
  pure (fsKeyCheck res.2 out)

/-- `AI-ROM` past-epoch symmetric forgery game. -/
@[expose] public noncomputable def fsForgeGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype E] [DecidableEq E] [Fintype M]
    [DecidableEq M] {S L : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × M × K))) :
    Game :=
  airomGame (fsForgeExp ep msg) A

/-- `AI-ROM` past-epoch key-recovery game. -/
@[expose] public noncomputable def fsKeyGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K] [Fintype E] [DecidableEq E] [Fintype M]
    [DecidableEq M] {S L : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    (A : AIROMAdversary (FSDomain Salt K E M) K S (FSView Salt K L) (Option (Fin L × K))) :
    Game :=
  airomGame (fsKeyExp ep msg) A

/-- `fsForgeExp` lifts a `T`-query forger to a `(2 * L + T + 1)`-query program. -/
public theorem isQueryBounded_fsForgeExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq K] [DecidableEq M] {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    {B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × M × K))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (fsForgeExp ep msg B).IsQueryBounded (2 * L + T + 1) := by
  rw [Nat.add_assoc]
  unfold fsForgeExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun sk =>
      (isQueryBounded_fsChainM a sk ep msg).bind fun res =>
        (hB (a, res.1, res.2 (Fin.last L))).bind fun out =>
          isQueryBounded_fsVerifyM a ep msg res.2 out

/-- `fsKeyExp` lifts a `T`-query key-recovery adversary to a `(2 * L + T)`-query program. -/
public theorem isQueryBounded_fsKeyExp [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq K] {L T : ℕ} (ep : Fin L → E) (msg : Fin L → M)
    {B : FSView Salt K L →
      ProbOracleComp (fun _ : FSDomain Salt K E M => K) (Option (Fin L × K))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (fsKeyExp ep msg B).IsQueryBounded (2 * L + T) := by
  unfold fsKeyExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun sk =>
      (isQueryBounded_fsChainM a sk ep msg).bind fun res =>
        (hB (a, res.1, res.2 (Fin.last L))).bind fun out =>
          OracleComp.IsCostBounded.pure (fsKeyCheck res.2 out) 0

end Cslib.Crypto.AIROM.SaltedForwardSig
