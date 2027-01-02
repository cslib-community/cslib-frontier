/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Salted Random-Oracle 1-out-of-n Oblivious Transfer: Definitions, Correctness, and Privacy

This module defines Naor-Pinkas / Chou-Orlandi-style salted random-oracle 1-out-of-`n` oblivious
transfer (OT) over an additive `ZMod q`-module `(G, g)` with receiver choice `c : Fin n`:

* Sender secret key: `x : ZMod q`; public key: `pk = x • g`.
* Receiver choice `c : Fin n` and randomness `r : ZMod q`:
  `u = (c.val : ZMod q) • pk + r • g`.
* Sender key for branch `i : Fin n`:
  `k_i = x • (u - (i.val : ZMod q) • (x • g))`.
* Encryption under public salt `a : Salt` and random oracle
  `H : Salt × G × G × Fin n × G → BitString mLen`:
  `ct_i = m_i + H (a, x • g, u, i, k_i)`.
* Decryption by the receiver at choice `c : Fin n`:
  `ct_c + H (a, pk, u, c, r • pk)`.

Proves exact decryption correctness for every `c : Fin n`, exact information-theoretic receiver
privacy against unbounded malicious senders (for every `pk` in the span of `g`, and hence for all
`pk : G` whenever `k ↦ k • g` is surjective), and defines the semi-honest-receiver multi-message
hiding experiments (`IND$-CPA` except `c` and left-vs-right `IND-CPA` agreeing at `c`, where `c` is
fixed, `r` is sampled uniformly, and `u = (c.val : ZMod q) • pk + r • g` is honestly generated),
the malicious-receiver two-index extraction experiment (where the adversary chooses an arbitrary
`u : G`), the salted Square-DH and CDH target experiments, their `AI-ROM` games, and their query
bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.SaltedOneOfNOTDomain`: RO domain `Salt × G × G × Fin n × G`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.SaltedOneOfNOTView`: structured adversary view.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.SaltedPKInput`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.SaltedCDHInput`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.SaltedOneOfNOTTwoIndexOutput`: structured records.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTReceiverMsg`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTSenderKey`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTEncrypt`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTDecrypt`: protocol maps.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTRealExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTRandExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTLRExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedOneOfNOTTwoIndexExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedSqDHExperiment`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.saltedCDHExperiment`: oracle experiments and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTDecrypt_encrypt`: exact correctness for all `c`.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy_of_mem_span`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOT_receiver_privacy_adv`: exact receiver privacy.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.oneOfNOTSenderKey_sub`: algebraic Square-DH difference law.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTRealExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTRandExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTLRExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedOneOfNOTTwoIndexExp`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedSqDHExperiment`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.isQueryBounded_saltedCDHExperiment`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain, Records, and Protocol Maps -/

/-- Random oracle domain `Salt × G × G × Fin n × G` representing `(a, pk, u, i, k)`. -/
public abbrev SaltedOneOfNOTDomain (Salt G : Type) (n : ℕ) : Type :=
  Salt × G × G × Fin n × G

/-- Structured view handed to a two-stage semi-honest-receiver multi-message hiding adversary
(where `u = (c.val : ZMod q) • pk + r • g` is honestly generated from the fixed choice `c` and
uniform randomness `r`). -/
public structure SaltedOneOfNOTView (Salt G State : Type) (q n mLen : ℕ) where
  /-- Public per-instance salt. -/
  salt : Salt
  /-- Sender public key `pk = x • g`. -/
  pk : G
  /-- Receiver randomness `r : ZMod q` (determining `u = c • pk + r • g`). -/
  recRand : ZMod q
  /-- Adversary state and sender ciphertext vector delivered in stage 2, if any. -/
  reply : Option (State × (Fin n → BitString mLen))

/-- Two-stage online adversary callback for salted 1-out-of-`n` OT semi-honest-receiver
multi-message hiding (not malicious-receiver sender security). -/
public abbrev SaltedOneOfNOTOnline (Salt G State Req : Type) (q n mLen : ℕ) : Type :=
  SaltedOneOfNOTView Salt G State q n mLen →
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) ((Req × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for salted 1-out-of-`n` OT semi-honest-receiver
multi-message hiding (not malicious-receiver sender security). -/
public abbrev SaltedOneOfNOTAdversary (Salt G State Req : Type) (q n mLen S : ℕ) : Type :=
  AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) S
    (SaltedOneOfNOTView Salt G State q n mLen) ((Req × State) ⊕ Bool)

/-- Public input `(salt, pk)` for salted Square-DH and two-index extraction adversaries. -/
public structure SaltedPKInput (Salt G : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- Group challenge `pk = x • g`. -/
  pk : G

/-- Public input `(salt, pk₀, pk₁)` for salted CDH adversaries. -/
public structure SaltedCDHInput (Salt G : Type) where
  /-- Public salt. -/
  salt : Salt
  /-- First group challenge `x • g`. -/
  pk₀ : G
  /-- Second group challenge `y • g`. -/
  pk₁ : G

/-- Output of a malicious receiver attempting to extract two distinct sender OT keys. -/
public structure SaltedOneOfNOTTwoIndexOutput (G : Type) (n : ℕ) where
  /-- Arbitrary malicious receiver message `u : G`. -/
  recMsg : G
  /-- First candidate index. -/
  idx₀ : Fin n
  /-- Second candidate index. -/
  idx₁ : Fin n
  /-- Claimed sender key at `idx₀`. -/
  key₀ : G
  /-- Claimed sender key at `idx₁`. -/
  key₁ : G

/-- Online adversary callback for the malicious-receiver two-index extraction game. -/
public abbrev SaltedOneOfNOTTwoIndexOnline (Salt G : Type) (n mLen : ℕ) : Type :=
  SaltedPKInput Salt G →
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
      (SaltedOneOfNOTTwoIndexOutput G n)

/-- Receiver message `u = (c.val : ZMod q) • pk + r • g` for choice `c : Fin n` and scalar `r`. -/
@[expose] public def oneOfNOTReceiverMsg {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g pk : G) (c : Fin n) (r : ZMod q) : G :=
  (c.val : ZMod q) • pk + r • g

/-- Sender Diffie-Hellman key `x • (u - (i.val : ZMod q) • (x • g))` for branch `i : Fin n`. -/
@[expose] public def oneOfNOTSenderKey {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (x : ZMod q) (u : G) (i : Fin n) : G :=
  x • (u - (i.val : ZMod q) • (x • g))

/-- Sender encryption of `m : Fin n → BitString mLen` under salt `a`, secret `x`, and message `u`.
-/
@[expose] public def oneOfNOTEncrypt {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (a : Salt) (x : ZMod q) (u : G) (m : Fin n → BitString mLen) :
    Fin n → BitString mLen :=
  fun i => m i + H (a, x • g, u, i, oneOfNOTSenderKey g x u i)

/-- Receiver decryption of branch `c : Fin n` using `(a, pk, c, r)`. -/
@[expose] public def oneOfNOTDecrypt {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (a : Salt) (pk : G) (c : Fin n) (r : ZMod q)
    (ct : Fin n → BitString mLen) : BitString mLen :=
  ct c + H (a, pk, oneOfNOTReceiverMsg g pk c r, c, r • pk)

/-! ### Algebraic Key Identities, Exact Correctness, and Receiver Privacy -/

/-- At an honest receiver message `u = c • pk + r • g`, branch `c` yields `r • (x • g)`. -/
@[simp] public theorem oneOfNOTSenderKey_receiverMsg {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (x r : ZMod q) (c : Fin n) :
    oneOfNOTSenderKey g x (oneOfNOTReceiverMsg g (x • g) c r) c = r • (x • g) := by
  simp only [oneOfNOTSenderKey, oneOfNOTReceiverMsg, add_sub_cancel_left]
  rw [← mul_smul, mul_comm, mul_smul]

/-- Difference of two sender keys equals `((j - i) * x * x) • g`, independent of `u`. -/
public theorem oneOfNOTSenderKey_sub {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (x : ZMod q) (u : G) (i j : Fin n) :
    oneOfNOTSenderKey g x u i - oneOfNOTSenderKey g x u j =
      ((j.val : ZMod q) - (i.val : ZMod q)) • ((x * x) • g) := by
  simp only [oneOfNOTSenderKey, smul_sub, sub_sub_sub_cancel_left]
  rw [show x • (j.val : ZMod q) • (x • g) = (x * (j.val : ZMod q) * x) • g by
      rw [smul_smul, smul_smul]]
  rw [show x • (i.val : ZMod q) • (x • g) = (x * (i.val : ZMod q) * x) • g by
      rw [smul_smul, smul_smul]]
  rw [← sub_smul, ← mul_smul]
  refine congrArg (· • g) ?_
  ring

/-- Exact decryption correctness for every receiver choice `c : Fin n`. -/
@[simp] public theorem oneOfNOTDecrypt_encrypt {Salt G : Type} {q n mLen : ℕ}
    [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (H : SaltedOneOfNOTDomain Salt G n → BitString mLen)
    (a : Salt) (x r : ZMod q) (c : Fin n) (m : Fin n → BitString mLen) :
    oneOfNOTDecrypt g H a (x • g) c r
        (oneOfNOTEncrypt g H a x (oneOfNOTReceiverMsg g (x • g) c r) m) = m c := by
  simp only [oneOfNOTDecrypt, oneOfNOTEncrypt, oneOfNOTSenderKey_receiverMsg]
  exact BitString.add_cancel_right (m c) _

/-- Exact information-theoretic receiver privacy for every `pk` in the span of `g`. -/
public theorem oneOfNOT_receiver_privacy_of_mem_span {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g pk : G) (hpk : ∃ x : ZMod q, x • g = pk) (c₀ c₁ : Fin n) :
    ProbComp.eval (do
        let r ← $ᵗ ZMod q
        pure (oneOfNOTReceiverMsg g pk c₀ r)) =
      ProbComp.eval (do
        let r ← $ᵗ ZMod q
        pure (oneOfNOTReceiverMsg g pk c₁ r)) := by
  obtain ⟨x, rfl⟩ := hpk
  let e : ZMod q ≃ ZMod q := Equiv.addRight (((c₁.val : ZMod q) - (c₀.val : ZMod q)) * x)
  have hcomp : oneOfNOTReceiverMsg g (x • g) c₀ ∘ e = oneOfNOTReceiverMsg g (x • g) c₁ := by
    funext r
    change (c₀.val : ZMod q) • (x • g) +
        (r + ((c₁.val : ZMod q) - (c₀.val : ZMod q)) * x) • g =
      (c₁.val : ZMod q) • (x • g) + r • g
    rw [add_smul, sub_mul, sub_smul, mul_smul, mul_smul]
    abel
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change (PMF.uniformOfFintype (ZMod q)).map (oneOfNOTReceiverMsg g (x • g) c₀) =
    (PMF.uniformOfFintype (ZMod q)).map (oneOfNOTReceiverMsg g (x • g) c₁)
  rw [← hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_map_equiv e]

/-- Exact information-theoretic receiver privacy against arbitrary malicious sender keys `pk : G`
whenever `k ↦ k • g` is surjective. -/
public theorem oneOfNOT_receiver_privacy {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g pk : G) (hsg : Function.Surjective fun k : ZMod q => k • g) (c₀ c₁ : Fin n) :
    ProbComp.eval (do
        let r ← $ᵗ ZMod q
        pure (oneOfNOTReceiverMsg g pk c₀ r)) =
      ProbComp.eval (do
        let r ← $ᵗ ZMod q
        pure (oneOfNOTReceiverMsg g pk c₁ r)) :=
  oneOfNOT_receiver_privacy_of_mem_span g pk (hsg pk) c₀ c₁

/-- Any (even computationally unbounded) malicious sender distinguisher has zero advantage
distinguishing receiver choices `c₀` and `c₁` whenever `k ↦ k • g` is surjective. -/
public theorem oneOfNOT_receiver_privacy_adv {G : Type} {q n : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero q]
    (g pk : G) (hsg : Function.Surjective fun k : ZMod q => k • g)
    (c₀ c₁ : Fin n) (D : G → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (do
        let r ← $ᵗ ZMod q
        D (oneOfNOTReceiverMsg g pk c₀ r)))
      (ProbComp.eval (do
        let r ← $ᵗ ZMod q
        D (oneOfNOTReceiverMsg g pk c₁ r))) = 0 := by
  have hfactor (c : Fin n) :
      ProbComp.eval (do
          let r ← $ᵗ ZMod q
          D (oneOfNOTReceiverMsg g pk c r)) =
        (ProbComp.eval (do
          let r ← $ᵗ ZMod q
          pure (oneOfNOTReceiverMsg g pk c r))).bind fun u => ProbComp.eval (D u) := by
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
  rw [hfactor c₀, hfactor c₁, oneOfNOT_receiver_privacy g pk hsg c₀ c₁, Game.advantage_self]

/-! ### Oracle Pad Loops, Experiments, and Games -/

section Experiments

variable {Salt G State Req : Type} {q n mLen : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]

/-- Query the random oracle for the first `k` sender branch pads `i.val < k`. -/
@[expose] public def oneOfNOTQueryPads (g : G) (a : Salt) (x : ZMod q) (u : G) :
    ∀ (k : ℕ), k ≤ n →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
        (Fin n → BitString mLen)
  | 0, _ => pure (fun _ _ => false)
  | k + 1, hk => do
    let pads ← oneOfNOTQueryPads g a x u k (Nat.le_of_succ_le hk)
    let pad ← ProbOracleComp.query (a, x • g, u, (⟨k, hk⟩ : Fin n),
      oneOfNOTSenderKey g x u ⟨k, hk⟩)
    pure (Function.update pads ⟨k, hk⟩ pad)

/-- For the first `k` branches, query the oracle at `idx = c` and sample uniform pads elsewhere. -/
@[expose] public noncomputable def oneOfNOTSamplePads
    (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G) :
    ∀ (k : ℕ), k ≤ n →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
        (Fin n → BitString mLen)
  | 0, _ => pure (fun _ _ => false)
  | k + 1, hk => do
    let pads ← oneOfNOTSamplePads g a x c u k (Nat.le_of_succ_le hk)
    let pad ← if (⟨k, hk⟩ : Fin n) = c then
        ProbOracleComp.query (a, x • g, u, (⟨k, hk⟩ : Fin n),
          oneOfNOTSenderKey g x u ⟨k, hk⟩)
      else
        ProbOracleComp.sample ($ᵗ BitString mLen)
    pure (Function.update pads ⟨k, hk⟩ pad)

/-- Real two-stage execution loop encrypting `sel req` across all `n` branches against a
semi-honest receiver (fixed choice `c`, honestly generated `u = oneOfNOTReceiverMsg g pk c r`). -/
@[expose] public def saltedOneOfNOTRealLoop (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let pk := x • g
  match ← B ⟨a, pk, r, none⟩ with
  | Sum.inr b => pure b
  | Sum.inl (req, st) =>
    let u := oneOfNOTReceiverMsg g pk c r
    let pads ← oneOfNOTQueryPads g a x u n le_rfl
    let ct : Fin n → BitString mLen := fun i => sel req i + pads i
    match ← B ⟨a, pk, r, some (st, ct)⟩ with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

/-- Ideal-except-`c` loop against a semi-honest receiver (fixed `c`, honest
`u = oneOfNOTReceiverMsg g pk c r`): encrypts `sel req c` honestly and replaces all `i != c`
ciphertexts with independent uniform random bitstrings. -/
@[expose] public noncomputable def saltedOneOfNOTRandLoop (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen)
    (a : Salt) (x r : ZMod q) (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let pk := x • g
  match ← B ⟨a, pk, r, none⟩ with
  | Sum.inr b => pure b
  | Sum.inl (req, st) =>
    let u := oneOfNOTReceiverMsg g pk c r
    let pads ← oneOfNOTSamplePads g a x c u n le_rfl
    let ct : Fin n → BitString mLen := fun i => if i = c then sel req c + pads c else pads i
    match ← B ⟨a, pk, r, some (st, ct)⟩ with
    | Sum.inr b => pure b
    | Sum.inl _ => pure false

/-- Selector for left-vs-right `IND-CPA` forcing agreement at the receiver choice `c`. -/
@[expose] public def lrSelect (c : Fin n) (side : Bool)
    (p : (Fin n → BitString mLen) × (Fin n → BitString mLen)) :
    Fin n → BitString mLen :=
  fun i => if side && decide (i ≠ c) then p.2 i else p.1 i

variable [Fintype Salt] [Nonempty Salt]

/-- Real semi-honest-receiver multi-message hiding experiment (`IND$-CPA` except `c`; fixes `c`,
samples uniform `r`, and computes `u = oneOfNOTReceiverMsg g (x • g) c r` honestly). -/
@[expose] public noncomputable def saltedOneOfNOTRealExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedOneOfNOTRealLoop g c sel a x r B

/-- Ideal semi-honest-receiver multi-message hiding experiment (`IND$-CPA` except `c`; fixes `c`,
samples uniform `r`, and computes `u = oneOfNOTReceiverMsg g (x • g) c r` honestly). -/
@[expose] public noncomputable def saltedOneOfNOTRandExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (sel : Req → Fin n → BitString mLen)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ ZMod q)
  saltedOneOfNOTRandLoop g c sel a x r B

/-- Left-vs-right semi-honest-receiver multi-message hiding experiment forcing agreement at choice
`c` (honestly generated `u = oneOfNOTReceiverMsg g (x • g) c r` from fixed `c` and uniform `r`).
-/
@[expose] public noncomputable def saltedOneOfNOTLRExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (c : Fin n) (side : Bool)
    (B : SaltedOneOfNOTOnline Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool :=
  saltedOneOfNOTRealExp q g c (lrSelect c side) B

/-- Malicious-receiver two-index extraction experiment: output `(u, i, j, k_i, k_j)` with `i != j`
matching both sender keys for an arbitrary chosen `u : G`. -/
@[expose] public noncomputable def saltedOneOfNOTTwoIndexExp (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let out ← B ⟨a, x • g⟩
  pure (@decide (out.idx₀ ≠ out.idx₁ ∧
    out.key₀ = oneOfNOTSenderKey g x out.recMsg out.idx₀ ∧
    out.key₁ = oneOfNOTSenderKey g x out.recMsg out.idx₁) (Classical.propDecidable _))

/-- Salted Square-DH experiment over the 1-out-of-`n` OT random oracle domain. -/
@[expose] public noncomputable def saltedSqDHExperiment (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G)
    (C : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let w ← C ⟨a, x • g⟩
  pure (@decide (w = (x * x) • g) (Classical.propDecidable _))

/-- Salted CDH experiment over the 1-out-of-`n` OT random oracle domain. -/
@[expose] public noncomputable def saltedCDHExperiment (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G)
    (C : SaltedCDHInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G) :
    ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ ZMod q)
  let y ← ProbOracleComp.sample ($ᵗ ZMod q)
  let w ← C ⟨a, x • g, y • g⟩
  pure (@decide (w = (x * y) • g) (Classical.propDecidable _))

section Games

variable [DecidableEq Salt] [Fintype G] [DecidableEq G]

/-- The `AI-ROM` real semi-honest-receiver multi-message hiding game (`IND$-CPA` except `c`). -/
@[expose] public noncomputable def saltedOneOfNOTRealGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (c : Fin n)
    (A : SaltedOneOfNOTAdversary Salt G State (Fin n → BitString mLen) q n mLen S) : Game :=
  airomGame (saltedOneOfNOTRealExp q g c id) A

/-- The `AI-ROM` ideal semi-honest-receiver multi-message hiding game (`IND$-CPA` except `c`). -/
@[expose] public noncomputable def saltedOneOfNOTRandGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (c : Fin n)
    (A : SaltedOneOfNOTAdversary Salt G State (Fin n → BitString mLen) q n mLen S) : Game :=
  airomGame (saltedOneOfNOTRandExp q g c id) A

/-- The `AI-ROM` left-vs-right semi-honest-receiver multi-message hiding game agreeing at `c`. -/
@[expose] public noncomputable def saltedOneOfNOTLRGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (c : Fin n) (side : Bool)
    (A : SaltedOneOfNOTAdversary Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen S) : Game :=
  airomGame (saltedOneOfNOTLRExp q g c side) A

/-- The `AI-ROM` malicious-receiver two-index extraction game. -/
@[expose] public noncomputable def saltedOneOfNOTTwoIndexGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (A : AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) S
      (SaltedPKInput Salt G) (SaltedOneOfNOTTwoIndexOutput G n)) : Game :=
  airomGame (saltedOneOfNOTTwoIndexExp q g) A

/-- The `AI-ROM` salted Square-DH game. -/
@[expose] public noncomputable def saltedSqDHGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (A : AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) S
      (SaltedPKInput Salt G) G) : Game :=
  airomGame (saltedSqDHExperiment q g) A

/-- The `AI-ROM` salted CDH game. -/
@[expose] public noncomputable def saltedCDHGame {S : ℕ} (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G)
    (A : AIROMAdversary (SaltedOneOfNOTDomain Salt G n) (BitString mLen) S
      (SaltedCDHInput Salt G) G) : Game :=
  airomGame (saltedCDHExperiment q g) A

end Games

/-! ### Query Bounds -/

section QueryBounds

variable {Salt G State Req : Type} {q n mLen : ℕ}

/-- `oneOfNOTQueryPads` makes at most `k` random-oracle queries. -/
public theorem isQueryBounded_oneOfNOTQueryPads [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (a : Salt) (x : ZMod q) (u : G) :
    ∀ (k : ℕ) (hk : k ≤ n), (oneOfNOTQueryPads (mLen := mLen) g a x u k hk).IsQueryBounded k
  | 0, _ => .pure _ 0
  | k + 1, hk => by
    unfold oneOfNOTQueryPads
    refine (isQueryBounded_oneOfNOTQueryPads g a x u k (Nat.le_of_succ_le hk)).bind (m := 1)
      fun pads => ?_
    exact ((IsQueryBounded.query (spec := fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
        (a, x • g, u, (⟨k, hk⟩ : Fin n), oneOfNOTSenderKey g x u ⟨k, hk⟩)).bind (m := 0)
      fun (pad : BitString mLen) => .pure (Function.update pads ⟨k, hk⟩ pad) 0).mono
      (Nat.add_zero 1).le

/-- `oneOfNOTSamplePads` makes at most `1` random-oracle query (at branch `c`). -/
public theorem isQueryBounded_oneOfNOTSamplePads [AddCommGroup G] [Module (ZMod q) G]
    (g : G) (a : Salt) (x : ZMod q) (c : Fin n) (u : G) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (oneOfNOTSamplePads (mLen := mLen) g a x c u k hk).IsQueryBounded
        (if c.val < k then 1 else 0)
  | 0, _ => .pure _ 0
  | k + 1, hk => by
    have ih := isQueryBounded_oneOfNOTSamplePads g a x c u k (Nat.le_of_succ_le hk)
    by_cases hck : (⟨k, hk⟩ : Fin n) = c
    · have hval : c.val = k := by
        have := congrArg Fin.val hck
        simpa using this.symm
      refine ((ih.bind (m := 1) fun pads => ?_).mono ?_)
      · dsimp only
        rw [ite_eq_left hck]
        exact ((IsQueryBounded.query
            (spec := fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen)
            (a, x • g, u, (⟨k, hk⟩ : Fin n), oneOfNOTSenderKey g x u ⟨k, hk⟩)).bind (m := 0)
          fun (pad : BitString mLen) => .pure (Function.update pads ⟨k, hk⟩ pad) 0).mono
          (Nat.add_zero 1).le
      · simp [hval]
    · have hval : c.val ≠ k := fun h => hck (Fin.ext h.symm)
      refine ((ih.bind (m := 0) fun pads => ?_).mono ?_)
      · dsimp only
        rw [ite_eq_right hck]
        exact ((IsQueryBounded.sample ($ᵗ BitString mLen)).bind (m := 0)
          fun (pad : BitString mLen) =>
            .pure (Function.update pads ⟨k, hk⟩ pad) 0).mono (Nat.zero_add 0).le
      · have hiff : c.val < k + 1 ↔ c.val < k := by omega
        simp [hiff]

private theorem isQueryBounded_stage2 {T : ℕ}
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T)
    (a : Salt) (pk : G) (r : ZMod q) (st : State) (ct : Fin n → BitString mLen) :
    (B ⟨a, pk, r, some (st, ct)⟩ >>= fun resp2 =>
      match resp2 with
      | Sum.inr b => pure b
      | Sum.inl _ => pure false).IsQueryBounded T :=
  ((hB ⟨a, pk, r, some (st, ct)⟩).bind (m := 0) fun resp2 =>
    match resp2 with
    | Sum.inr b => .pure b 0
    | Sum.inl _ => .pure false 0).mono (Nat.add_zero T).le

end QueryBounds

variable [NeZero q]

/-- `saltedOneOfNOTRealExp` lifts a per-stage `T`-query adversary to `2 * T + n` queries. -/
public theorem isQueryBounded_saltedOneOfNOTRealExp {T : ℕ} (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T) :
    (saltedOneOfNOTRealExp q g c sel B).IsQueryBounded (2 * T + n) := by
  unfold saltedOneOfNOTRealExp saltedOneOfNOTRealLoop
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + n) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + n) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + n) fun r =>
        ((hB ⟨a, x • g, r, none⟩).bind (m := n + T) fun resp =>
          match resp with
          | Sum.inr b => .pure b (n + T)
          | Sum.inl (req, st) =>
            (isQueryBounded_oneOfNOTQueryPads g a x
              (oneOfNOTReceiverMsg g (x • g) c r) n le_rfl).bind fun pads =>
              isQueryBounded_stage2 B hB a (x • g) r st fun i => sel req i + pads i).mono
          (by omega)).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedOneOfNOTRandExp` lifts a per-stage `T`-query adversary to `2 * T + n` queries. -/
public theorem isQueryBounded_saltedOneOfNOTRandExp {T : ℕ} (g : G) (c : Fin n)
    (sel : Req → Fin n → BitString mLen)
    {B : SaltedOneOfNOTOnline Salt G State Req q n mLen} (hB : ∀ v, (B v).IsQueryBounded T) :
    (saltedOneOfNOTRandExp q g c sel B).IsQueryBounded (2 * T + n) := by
  unfold saltedOneOfNOTRandExp saltedOneOfNOTRandLoop
  have h1n : (if c.val < n then 1 else 0) ≤ n := by
    split_ifs
    · exact Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
    · exact Nat.zero_le n
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := 2 * T + n) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + n) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := 2 * T + n) fun r =>
        ((hB ⟨a, x • g, r, none⟩).bind (m := n + T) fun resp =>
          match resp with
          | Sum.inr b => .pure b (n + T)
          | Sum.inl (req, st) =>
            ((isQueryBounded_oneOfNOTSamplePads g a x c
              (oneOfNOTReceiverMsg g (x • g) c r) n le_rfl).mono h1n).bind fun pads =>
              isQueryBounded_stage2 B hB a (x • g) r st fun i =>
                if i = c then sel req c + pads c else pads i).mono
          (by omega)).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedOneOfNOTLRExp` lifts a per-stage `T`-query adversary to `2 * T + n` queries. -/
public theorem isQueryBounded_saltedOneOfNOTLRExp {T : ℕ} (g : G) (c : Fin n) (side : Bool)
    {B : SaltedOneOfNOTOnline Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen}
    (hB : ∀ v, (B v).IsQueryBounded T) :
    (saltedOneOfNOTLRExp q g c side B).IsQueryBounded (2 * T + n) :=
  isQueryBounded_saltedOneOfNOTRealExp g c (lrSelect c side) hB

/-- `saltedOneOfNOTTwoIndexExp` preserves any query budget `Q`. -/
public theorem isQueryBounded_saltedOneOfNOTTwoIndexExp {Q : ℕ} (g : G)
    {B : SaltedOneOfNOTTwoIndexOnline Salt G n mLen} (hB : ∀ v, (B v).IsQueryBounded Q) :
    (saltedOneOfNOTTwoIndexExp q g B).IsQueryBounded Q := by
  unfold saltedOneOfNOTTwoIndexExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := Q) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun x =>
      ((hB ⟨a, x • g⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero Q).le).mono
      (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedSqDHExperiment` preserves any query budget `Q`. -/
public theorem isQueryBounded_saltedSqDHExperiment {Q : ℕ} (g : G)
    {C : SaltedPKInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G}
    (hC : ∀ v, (C v).IsQueryBounded Q) :
    (saltedSqDHExperiment q g C).IsQueryBounded Q := by
  unfold saltedSqDHExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := Q) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun x =>
      ((hC ⟨a, x • g⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero Q).le).mono
      (Nat.zero_add _).le).mono (Nat.zero_add _).le

/-- `saltedCDHExperiment` preserves any query budget `Q`. -/
public theorem isQueryBounded_saltedCDHExperiment {Q : ℕ} (g : G)
    {C : SaltedCDHInput Salt G →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) G}
    (hC : ∀ v, (C v).IsQueryBounded Q) :
    (saltedCDHExperiment q g C).IsQueryBounded Q := by
  unfold saltedCDHExperiment
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := Q) fun a =>
    ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun x =>
      ((IsQueryBounded.sample ($ᵗ ZMod q)).bind (m := Q) fun y =>
        ((hC ⟨a, x • g, y • g⟩).bind (m := 0) fun _ => .pure _ 0).mono (Nat.add_zero Q).le).mono
        (Nat.zero_add _).le).mono (Nat.zero_add _).le).mono (Nat.zero_add _).le

end Experiments

end Cslib.Crypto.AIROM.SaltedOneOfNOT
