/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState

/-!
# Salted Random-Oracle Key-Insulated Public-Key Encryption: Definitions

This module defines a Dodis-Katz-Xu-Yung-style period-indexed key-insulated public-key encryption
scheme over a domain-separated salted random oracle:

`H : ((Salt x K x Period) + (Salt x Period x PKt x R)) -> BitString kLen`.

A physically secure helper holds a master secret key `sk* : K` and derives epoch decryption keys
`sk_t = H (Sum.inl (a, sk*, t))` for time periods `t : Period` using public salt `a : Salt`.
The period public key is `pk t = derivePK sk_t` (non-compact: size `|Period|`, requiring
`[Fintype Period]` and `|Period|` RO queries in `kiPublicKeyM`, unlike canonical DKXY's
constant-size public key), and the helper refreshes epoch `t` to `t'` via the XOR update delta
`upd = sk_t + sk_{t'}`. Encryption under `(a, pk, t, r, m)` (for message length `mLen <= kLen`)
outputs `(t, f (pk t) r, m + truncBits hm (H (Sum.inr (a, t, pk t, r))))`, and period-`t`
decryption checks `ct.period = t` before inverting `ct.head` with `inv sk_t` and unmasking
`ct.body`.

The module defines exact key-update correctness, epoch independence, period decryption correctness,
adaptive pre- and post-challenge period-corruption IND-CPA / IND$-CPA experiments and `AI-ROM`
games (enforcing a total corruption-query budget `q : Nat`, including refused post-challenge
corruptions on `t*`, with no key-update interception oracle, no decryption oracle, and no helper
master-key compromise), and blind seed-hitting and trapdoor-free single-period OWF extraction
experiments. Query-bound lemmas live in
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.QueryBounds`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain, Scheme Primitives, and Correctness -/

/-- Domain-separated salted random oracle domain: `Sum.inl (a, sk*, t)` derives the epoch key for
master key `sk*` and period `t`, and `Sum.inr (a, t, pk_t, r)` derives the encryption mask. -/
public abbrev KIDomain (Salt K Period PKt R : Type) : Type :=
  (Salt × K × Period) ⊕ (Salt × Period × PKt × R)

/-- Ciphertext `(t, f (pk t) r, m + truncBits hm (H (Sum.inr (a, t, pk t, r))))`. -/
public structure KICiphertext (Period C : Type) (mLen : ℕ) where
  /-- Time period tag under which the ciphertext was encrypted. -/
  period : Period
  /-- Trapdoor image `f (pk period) r`. -/
  head : C
  /-- Masked message `m + truncBits hm pad` (coordinatewise XOR on `BitString mLen`). -/
  body : BitString mLen
  deriving DecidableEq

/-- Prefix truncation from `kLen` bits to `mLen` bits when `mLen <= kLen`. -/
@[expose] public def truncBits {mLen kLen : ℕ} (hm : mLen ≤ kLen)
    (x : BitString kLen) : BitString mLen :=
  fun i => x (Fin.castLE hm i)

/-- Helper-derived epoch secret key `sk_t = H (Sum.inl (a, sk*, t))`. -/
@[expose] public def kiEpochKey {Salt K Period PKt R : Type} {kLen : ℕ}
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t : Period) : BitString kLen :=
  H (Sum.inl (a, sk, t))

/-- Period-indexed public key `pk t = derivePK (sk_t)`. -/
@[expose] public def kiPublicKey {Salt K Period PKt R : Type} {kLen : ℕ}
    (derivePK : BitString kLen → PKt) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t : Period) : PKt :=
  derivePK (kiEpochKey H a sk t)

/-- Helper key-update delta refreshing epoch `t` to epoch `t'`. -/
@[expose] public def kiKeyUpdate {Salt K Period PKt R : Type} {kLen : ℕ}
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t t' : Period) : BitString kLen :=
  kiEpochKey H a sk t + kiEpochKey H a sk t'

/-- Apply a helper key-update delta to the user's current epoch secret key. -/
@[expose] public def kiApplyUpdate {kLen : ℕ} (sk upd : BitString kLen) : BitString kLen :=
  sk + upd

/-- Key-update correctness: updating `sk_t` with `kiKeyUpdate H a sk* t t'` yields `sk_{t'}`. -/
@[simp] public theorem kiApplyUpdate_keyUpdate {Salt K Period PKt R : Type} {kLen : ℕ}
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t t' : Period) :
    kiApplyUpdate (kiEpochKey H a sk t) (kiKeyUpdate H a sk t t') = kiEpochKey H a sk t' := by
  simp [kiApplyUpdate, kiKeyUpdate, BitString.add_cancel_left]

/-- Epoch independence: the key obtained by refreshing to period `t'` is independent of the
starting period (`t1` vs. `t2`). -/
public theorem kiKeyUpdate_epoch_indep {Salt K Period PKt R : Type} {kLen : ℕ}
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t₁ t₂ t' : Period) :
    kiApplyUpdate (kiEpochKey H a sk t₁) (kiKeyUpdate H a sk t₁ t') =
      kiApplyUpdate (kiEpochKey H a sk t₂) (kiKeyUpdate H a sk t₂ t') := by
  simp only [kiApplyUpdate_keyUpdate]

/-- Deterministic period-`t` encryption using explicit seed `r`. -/
@[expose] public def kiEncrypt {Salt K Period PKt R C : Type} {kLen mLen : ℕ}
    (f : PKt → R → C) (hm : mLen ≤ kLen)
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (pk : Period → PKt) (t : Period) (r : R) (m : BitString mLen) :
    KICiphertext Period C mLen :=
  ⟨t, f (pk t) r, m + truncBits hm (H (Sum.inr (a, t, pk t, r)))⟩

/-- Period-`t` decryption returning `some m` when `ct.period = t` and `none` on period mismatch. -/
@[expose] public def kiDecrypt {Salt K Period PKt R C : Type} {kLen mLen : ℕ} [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (inv : BitString kLen → C → R) (hm : mLen ≤ kLen)
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk_t : BitString kLen) (t : Period) (ct : KICiphertext Period C mLen) :
    Option (BitString mLen) :=
  if ct.period = t then
    some (ct.body + truncBits hm (H (Sum.inr (a, t, derivePK sk_t, inv sk_t ct.head))))
  else
    none

/-- **Period decryption correctness.** Decrypting a period-`t'` ciphertext under epoch key `sk_t`
recovers `some m` when `t' = t` (given left inverse `inv sk_t (f (derivePK sk_t) r) = r`) and
rejects with `none` when `t' != t`. -/
public theorem kiDecrypt_encrypt_eq {Salt K Period PKt R C : Type} {kLen mLen : ℕ}
    [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (inv : BitString kLen → C → R)
    (hm : mLen ≤ kLen) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t t' : Period) (r : R) (m : BitString mLen)
    (hinv : inv (kiEpochKey H a sk t) (f (kiPublicKey derivePK H a sk t) r) = r) :
    kiDecrypt derivePK inv hm H a (kiEpochKey H a sk t) t
      (kiEncrypt f hm H a (kiPublicKey derivePK H a sk) t' r m) =
      if t' = t then some m else none := by
  by_cases h : t' = t
  · subst h
    have hi : inv (kiEpochKey H a sk t') (f (derivePK (kiEpochKey H a sk t')) r) = r := hinv
    simp [kiDecrypt, kiEncrypt, kiPublicKey, hi, BitString.add_cancel_right]
  · simp [kiDecrypt, kiEncrypt, h]

/-- Exact same-period decryption correctness (`some m`). -/
@[simp] public theorem kiDecrypt_encrypt_self {Salt K Period PKt R C : Type} {kLen mLen : ℕ}
    [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (inv : BitString kLen → C → R)
    (hm : mLen ≤ kLen) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t : Period) (r : R) (m : BitString mLen)
    (hinv : inv (kiEpochKey H a sk t) (f (kiPublicKey derivePK H a sk t) r) = r) :
    kiDecrypt derivePK inv hm H a (kiEpochKey H a sk t) t
      (kiEncrypt f hm H a (kiPublicKey derivePK H a sk) t r m) = some m := by
  simpa using kiDecrypt_encrypt_eq derivePK f inv hm H a sk t t r m hinv

/-- Cross-period rejection: decrypting a period-`t'` ciphertext with period-`t` key (`t' != t`)
returns `none`. -/
public theorem kiDecrypt_encrypt_ne {Salt K Period PKt R C : Type} {kLen mLen : ℕ}
    [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (inv : BitString kLen → C → R)
    (hm : mLen ≤ kLen) (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) {t t' : Period} (hne : t' ≠ t) (r : R) (m : BitString mLen) :
    kiDecrypt derivePK inv hm H a (kiEpochKey H a sk t) t
      (kiEncrypt f hm H a (kiPublicKey derivePK H a sk) t' r m) = none := by
  simp [kiDecrypt, kiEncrypt, hne]

/-- Same-period decryption correctness specialized to a bijective family `f (derivePK s)`. -/
public theorem kiDecrypt_encrypt_of_bijective {Salt K Period PKt R C : Type} {kLen mLen : ℕ}
    [DecidableEq Period]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (a : Salt) (sk : K) (t : Period) (r : R) (m : BitString mLen)
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s))) :
    kiDecrypt derivePK (fun s c => (Equiv.ofBijective (f (derivePK s)) (hbij s)).symm c)
      hm H a (kiEpochKey H a sk t) t
      (kiEncrypt f hm H a (kiPublicKey derivePK H a sk) t r m) = some m := by
  refine kiDecrypt_encrypt_self derivePK f _ hm H a sk t r m ?_
  exact (Equiv.ofBijective (f (derivePK (kiEpochKey H a sk t)))
    (hbij (kiEpochKey H a sk t))).left_inv r

/-! ### Adaptive Period-Compromise Adversary Interface -/

/-- Adaptive adversary action: corrupt period `t`, issue the challenge query on period `t`, or
output a final distinguishing bit `b`. -/
public inductive KIAction (Period Req State : Type) where
  /-- Request the epoch secret key `sk_t` for period `t` (saving `st`). -/
  | corrupt (t : Period) (st : State)
  /-- Request the single challenge ciphertext at uncorrupted period `t` (saving `st`). -/
  | challenge (t : Period) (req : Req) (st : State)
  /-- Output final Boolean guess `b`. -/
  | guess (b : Bool)

/-- Observation passed to the online adversary: salt `a`, full period public key `pk`, and
optional saved state paired with either a corruption reply (`none` if refused at `t*`) or the
challenge ciphertext. -/
public abbrev KIObs (Salt Period PKt C State : Type) (kLen mLen : ℕ) : Type :=
  Salt × (Period → PKt) × Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen))

/-- Online adaptive adversary callback for period-compromise key-insulated PKE games. -/
public abbrev KIOnline (Salt K Period PKt R C State Req : Type) (kLen mLen : ℕ) : Type :=
  KIObs Salt Period PKt C State kLen mLen →
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen)
      (KIAction Period Req State)

/-- `(S, T)`-`AI-ROM` adversary type for period-compromise key-insulated PKE games. -/
public abbrev KIAdversary (Salt K Period PKt R C State Req : Type) (kLen mLen S : ℕ) : Type :=
  AIROMAdversary (KIDomain Salt K Period PKt R) (BitString kLen) S
    (KIObs Salt Period PKt C State kLen mLen) (KIAction Period Req State)

section Loops

variable {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}

/-- Oracle-based computation of period public keys `t |-> derivePK (H (Sum.inl (a, sk*, t)))`. -/
@[expose] public noncomputable def kiQueryAllVecM (derivePK : BitString kLen → PKt)
    (a : Salt) (sk : K) :
    ∀ {m : ℕ}, (Fin m → Period) →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (Fin m → PKt)
  | 0, _ => pure Fin.elim0
  | _ + 1, ts => do
    let s0 ← ProbOracleComp.query (Sum.inl (a, sk, ts 0))
    let rest ← kiQueryAllVecM derivePK a sk (Fin.tail ts)
    pure (Fin.cons (derivePK s0) rest)

/-- Query all epoch public keys for a finite `Period` type under `(a, sk*)`. -/
@[expose] public noncomputable def kiPublicKeyM [Fintype Period]
    (derivePK : BitString kLen → PKt) (a : Salt) (sk : K) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (Period → PKt) := do
  let v ← kiQueryAllVecM derivePK a sk (Fintype.equivFin Period).symm
  pure fun t => v (Fintype.equivFin Period t)

/-- Running `kiQueryAllVecM` on fixed oracle `H` returns `i |-> kiPublicKey H a sk* (ts i)`. -/
@[simp] public theorem run_kiQueryAllVecM (derivePK : BitString kLen → PKt)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (a : Salt) (sk : K) :
    ∀ {m : ℕ} (ts : Fin m → Period),
      (kiQueryAllVecM derivePK a sk ts).run (fun q => pure (H q)) =
        pure (fun i => kiPublicKey derivePK H a sk (ts i))
  | 0, _ => by
    simp only [kiQueryAllVecM, run_pure]
    exact congrArg pure (funext fun i => i.elim0)
  | _ + 1, ts => by
    simp only [kiQueryAllVecM, run_bind, run_query, run_kiQueryAllVecM derivePK H a sk, pure_bind,
      run_pure]
    refine congrArg pure (funext fun i => ?_)
    refine Fin.cases rfl (fun _ => rfl) i

/-- Running `kiPublicKeyM` against a fixed oracle `H` returns `kiPublicKey derivePK H a sk*`. -/
@[simp] public theorem run_kiPublicKeyM [Fintype Period] (derivePK : BitString kLen → PKt)
    (H : KIDomain Salt K Period PKt R → BitString kLen) (a : Salt) (sk : K) :
    (kiPublicKeyM derivePK a sk).run (fun q => pure (H q)) =
      pure (kiPublicKey derivePK H a sk) := by
  simp only [kiPublicKeyM, run_bind, run_kiQueryAllVecM, pure_bind, run_pure]
  exact congrArg pure (funext fun t => by simp)

/-- Pre-challenge adaptive corruption loop returning either a final guess `Sum.inl b` or a valid
uncorrupted challenge request `Sum.inr (qRem', t*, req, st)`. -/
@[expose] public noncomputable def kiPreLoop [DecidableEq Period]
    (corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen))
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) :
    ℕ → Finset Period →
      Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen)) →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen)
        (Bool ⊕ (ℕ × Period × Req × State))
  | qRem, corrupted, last => do
    match ← B (a, pk, last) with
    | .guess b => pure (Sum.inl b)
    | .challenge t req st =>
      if t ∈ corrupted then pure (Sum.inl false)
      else pure (Sum.inr (qRem, t, req, st))
    | .corrupt t st =>
      match qRem with
      | 0 => pure (Sum.inl false)
      | q' + 1 =>
        let sk_t ← corruptFn t
        kiPreLoop corruptFn B a pk q' (insert t corrupted) (some (st, Sum.inl (some sk_t)))

/-- Post-challenge adaptive corruption loop refusing corruption queries on the challenge period
`t*` (returning `none`) and returning `b` on `.guess b`. -/
@[expose] public noncomputable def kiPostLoop [DecidableEq Period]
    (corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen))
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (tStar : Period) :
    ℕ → Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen)) →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool
  | qRem, last => do
    match ← B (a, pk, last) with
    | .guess b => pure b
    | .challenge _ _ _ => pure false
    | .corrupt t st =>
      match qRem with
      | 0 => pure false
      | q' + 1 =>
        if t = tStar then
          kiPostLoop corruptFn B a pk tStar q' (some (st, Sum.inl none))
        else
          let sk_t ← corruptFn t
          kiPostLoop corruptFn B a pk tStar q' (some (st, Sum.inl (some sk_t)))

/-- Pre-challenge loop targeting a fixed uncorrupted period `t0`: aborts immediately with
`Sum.inl false` if `B` attempts to corrupt `t0` or challenges any period `t != t0`, so the epoch
secret key at `t0` is never queried. -/
@[expose] public noncomputable def kiPreLoopAt [DecidableEq Period]
    (g : Period → BitString kLen)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (a : Salt) (pk : Period → PKt) (t0 : Period) :
    ℕ → Option (State × (Option (BitString kLen) ⊕ KICiphertext Period C mLen)) →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen)
        (Bool ⊕ (ℕ × Req × State))
  | qRem, last => do
    match ← B (a, pk, last) with
    | .guess _ => pure (Sum.inl false)
    | .challenge t req st =>
      if t = t0 then pure (Sum.inr (qRem, req, st)) else pure (Sum.inl false)
    | .corrupt t st =>
      match qRem with
      | 0 => pure (Sum.inl false)
      | q' + 1 =>
        if t = t0 then pure (Sum.inl false)
        else kiPreLoopAt g B a pk t0 q' (some (st, Sum.inl (some (g t))))

/-- Oracle-based real key-derivation query for period `t` under `(a, sk*)`. -/
@[expose] public def kiCorruptM (a : Salt) (sk : K) (t : Period) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen) :=
  ProbOracleComp.query (Sum.inl (a, sk, t))

/-- Fixed-`(a, pk, r)` real challenge body querying `H (Sum.inr (a, t*, pk t*, r))`. -/
@[expose] public noncomputable def kiRealBody [DecidableEq Period]
    (f : PKt → R → C) (hm : mLen ≤ kLen) (sel : Req → BitString mLen)
    (corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen))
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  match ← kiPreLoop corruptFn B a pk q ∅ none with
  | Sum.inl b => pure b
  | Sum.inr (qRem, tStar, req, st) =>
    let pad ← ProbOracleComp.query (Sum.inr (a, tStar, pk tStar, r))
    let ct : KICiphertext Period C mLen := ⟨tStar, f (pk tStar) r, sel req + truncBits hm pad⟩
    kiPostLoop corruptFn B a pk tStar qRem (some (st, Sum.inr ct))

/-- Fixed-`(a, pk, r, u)` blind challenge body ignoring `req` and passing `(t*, f (pk t*) r, u)`. -/
@[expose] public noncomputable def kiBlindBody [DecidableEq Period]
    (f : PKt → R → C)
    (corruptFn : Period →
      ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) (BitString kLen))
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen)
    (q : ℕ) (a : Salt) (pk : Period → PKt) (r : R) (u : BitString mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  match ← kiPreLoop corruptFn B a pk q ∅ none with
  | Sum.inl b => pure b
  | Sum.inr (qRem, tStar, _, st) =>
    let ct : KICiphertext Period C mLen := ⟨tStar, f (pk tStar) r, u⟩
    kiPostLoop corruptFn B a pk tStar qRem (some (st, Sum.inr ct))

end Loops

/-! ### Adaptive Security Experiments and `AI-ROM` Games -/

section Experiments

variable {Salt K Period PKt R C State Req : Type} {kLen mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
  [Fintype Period] [DecidableEq Period] [Fintype R] [Nonempty R]

/-- Real adaptive period-compromise experiment with message selector `sel`. -/
@[expose] public noncomputable def kiRealSelExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (sel : Req → BitString mLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ K)
  let r ← ProbOracleComp.sample ($ᵗ R)
  let pk ← kiPublicKeyM derivePK a sk
  kiRealBody f hm sel (kiCorruptM a sk) B q a pk r

/-- Real adaptive period-compromise experiment for real-vs-ideal / IND$-CPA. -/
@[expose] public noncomputable def kiRealExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen) kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool :=
  kiRealSelExp derivePK f hm id q B

/-- Adaptive left-vs-right IND-CPA experiment (`false` left, `true` right). -/
@[expose] public noncomputable def kiLRExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (side : Bool) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool :=
  kiRealSelExp derivePK f hm (fun p => if side then p.2 else p.1) q B

/-- Ideal adaptive period-compromise experiment: independent uniform epoch keys `g` and uniform
challenge mask `u` (retaining ciphertext head `f (pk t*) r`). -/
@[expose] public noncomputable def kiIdealExp
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u

/-- Uniform-ciphertext adaptive experiment: independent uniform epoch keys `g`, uniform head
`y : C`, and uniform body `u : BitString mLen`. -/
@[expose] public noncomputable def kiUniformExp [Fintype C] [Nonempty C]
    (derivePK : BitString kLen → PKt) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let y ← ProbOracleComp.sample ($ᵗ C)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  match ← kiPreLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) q ∅ none with
  | Sum.inl b => pure b
  | Sum.inr (qRem, tStar, _, st) =>
    kiPostLoop (fun t => pure (g t)) B a (fun t => derivePK (g t)) tStar qRem
      (some (st, Sum.inr ⟨tStar, y, u⟩))

/-- Full blind seed-hitting experiment: accept iff `B` queries `Sum.inr (a, _, _, r)` at any point
during the blind independent-epoch-key run. -/
@[expose] public noncomputable def kiSeedHitExp [DecidableEq Salt] [DecidableEq R]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let (_, log) ← (simulateState logHandler
    (kiBlindBody f (fun t => pure (g t)) B q a (fun t => derivePK (g t)) r u)).run []
  return log.any fun e => match e.1 with
    | Sum.inr (a', _, _, r') => decide (a' = a ∧ r' = r)
    | Sum.inl _ => false

/-- Post-challenge blind seed-hitting experiment: accept iff `B` queries `Sum.inr (a, _, _, r)`
after receiving the blind challenge ciphertext at period `t*`. -/
@[expose] public noncomputable def kiPostHitExp [DecidableEq Salt] [DecidableEq R]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let pk : Period → PKt := fun t => derivePK (g t)
  match ← kiPreLoop (fun t => pure (g t)) B a pk q ∅ none with
  | Sum.inl _ => pure false
  | Sum.inr (qRem, tStar, _, st) =>
    let (_, log) ← (simulateState logHandler
      (kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
        (some (st, Sum.inr ⟨tStar, f (pk tStar) r, u⟩)))).run []
    return log.any fun e => match e.1 with
      | Sum.inr (a', _, _, r') => decide (a' = a ∧ r' = r)
      | Sum.inl _ => false

/-- Full trapdoor-free preimage-extraction experiment for `f (pk t*)`: returns `true` iff the
adversary's full query log contains a query `Sum.inr (a, _, _, r')` with
`f (pk t*) r' = f (pk t*) r`. -/
@[expose] public noncomputable def kiInvertExp [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let pk : Period → PKt := fun t => derivePK (g t)
  let (optT, log) ← (simulateState logHandler (do
    match ← kiPreLoop (fun t => pure (g t)) B a pk q ∅ none with
    | Sum.inl _ => pure none
    | Sum.inr (qRem, tStar, _, st) =>
      let _ ← kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
        (some (st, Sum.inr ⟨tStar, f (pk tStar) r, u⟩))
      pure (some tStar))).run []
  match optT with
  | none => pure false
  | some tStar =>
    let y := f (pk tStar) r
    match log.findSome? fun (dom, _) => match dom with
      | Sum.inr (a', _, _, r') => if a' = a ∧ f (pk tStar) r' = y then some r' else none
      | Sum.inl _ => none with
    | some r' => pure (decide (f (pk tStar) r' = y))
    | none => pure false

/-- Post-challenge trapdoor-free preimage-extraction experiment for `f (pk t*)`. -/
@[expose] public noncomputable def kiPostInvertExp [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let pk : Period → PKt := fun t => derivePK (g t)
  match ← kiPreLoop (fun t => pure (g t)) B a pk q ∅ none with
  | Sum.inl _ => pure false
  | Sum.inr (qRem, tStar, _, st) =>
    let y := f (pk tStar) r
    let (_, log) ← (simulateState logHandler
      (kiPostLoop (fun t => pure (g t)) B a pk tStar qRem
        (some (st, Sum.inr ⟨tStar, y, u⟩)))).run []
    match log.findSome? fun (dom, _) => match dom with
      | Sum.inr (a', _, _, r') => if a' = a ∧ f (pk tStar) r' = y then some r' else none
      | Sum.inl _ => none with
    | some r' => pure (decide (f (pk tStar) r' = y))
    | none => pure false

/-- Trapdoor-free single-period OWF inversion experiment: embeds a single challenge key
`pkStar = derivePK sStar` and image `y = f pkStar r` at a uniformly guessed period `t0` (never
exposing `sStar` or any trapdoor inverse), answers corruptions for `t != t0` from independent keys
`g`, and succeeds iff `B` challenges `t0` without corrupting it and queries a preimage `r'` of `y`
under `f pkStar` post-challenge. -/
@[expose] public noncomputable def kiSinglePeriodOWFExp
    [Nonempty Period] [DecidableEq Salt] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (B : KIOnline Salt K Period PKt R C State Req kLen mLen) :
    ProbOracleComp (fun _ : KIDomain Salt K Period PKt R => BitString kLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let t0 ← ProbOracleComp.sample ($ᵗ Period)
  let sStar ← ProbOracleComp.sample ($ᵗ BitString kLen)
  let g ← ProbOracleComp.sample ($ᵗ (Period → BitString kLen))
  let r ← ProbOracleComp.sample ($ᵗ R)
  let u ← ProbOracleComp.sample ($ᵗ BitString mLen)
  let pkStar := derivePK sStar
  let y := f pkStar r
  let pk : Period → PKt := fun t => if t = t0 then pkStar else derivePK (g t)
  match ← kiPreLoopAt g B a pk t0 q none with
  | Sum.inl _ => pure false
  | Sum.inr (qRem, _, st) =>
    let (_, log) ← (simulateState logHandler
      (kiPostLoop (fun t => pure (g t)) B a pk t0 qRem
        (some (st, Sum.inr ⟨t0, y, u⟩)))).run []
    match log.findSome? fun (dom, _) => match dom with
      | Sum.inr (a', _, _, r') => if a' = a ∧ f pkStar r' = y then some r' else none
      | Sum.inl _ => none with
    | some r' => pure (decide (f pkStar r' = y))
    | none => pure false

section Games

variable [DecidableEq Salt] [DecidableEq K] [Fintype PKt] [DecidableEq PKt] [DecidableEq R]

/-- The `AI-ROM` real adaptive period-compromise game for salted key-insulated PKE. -/
@[expose] public noncomputable def kiRealGame {S : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen) (q : ℕ)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen) kLen mLen S) : Game :=
  airomGame (kiRealExp derivePK f hm q) A

/-- The `AI-ROM` adaptive left-vs-right IND-CPA game (`false` left, `true` right). -/
@[expose] public noncomputable def kiLRGame {S : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (hm : mLen ≤ kLen)
    (side : Bool) (q : ℕ)
    (A : KIAdversary Salt K Period PKt R C State (BitString mLen × BitString mLen) kLen mLen S) :
    Game :=
  airomGame (kiLRExp derivePK f hm side q) A

/-- The `AI-ROM` ideal adaptive period-compromise game (independent epoch keys and uniform mask). -/
@[expose] public noncomputable def kiIdealGame {S : ℕ}
    (derivePK : BitString kLen → PKt) (f : PKt → R → C) (q : ℕ)
    (A : KIAdversary Salt K Period PKt R C State Req kLen mLen S) : Game :=
  airomGame (kiIdealExp derivePK f q) A

/-- The `AI-ROM` uniform-ciphertext adaptive game (independent epoch keys and uniform `(y, u)`).
-/
@[expose] public noncomputable def kiUniformGame [Fintype C] [Nonempty C] {S : ℕ}
    (derivePK : BitString kLen → PKt) (q : ℕ)
    (A : KIAdversary Salt K Period PKt R C State Req kLen mLen S) : Game :=
  airomGame (kiUniformExp derivePK q) A

end Games

end Experiments

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
