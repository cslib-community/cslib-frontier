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
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle Burmester-Desmedt Group Key Agreement: Scheme and Correctness

This module defines the data types, multi-party Burmester-Desmedt (BD) cyclic-ring Diffie-Hellman
group key agreement protocol over an additive `F`-module group `(G, g)` with `m` participants
indexed by `ZMod m` (`[NeZero m]`), salted key derivation `K = H(a, (transcript, sharedKey))`,
and exact multi-party correctness:

* Round 1: participant `i : ZMod m` samples ephemeral secret `r i : F` and broadcasts
  `z i = r i * g`.
* Round 2: participant `i` broadcasts `X i = r i * (z (i + 1) - z (i - 1))`.
* Raw group Diffie-Hellman secret: participant `i` derives
  `m * (r i * z (i - 1)) + sum_{k = 0}^{m - 1} (m - 1 - k) * X (i + k)`, which equals the common
  cyclic secret `(sum_{j : ZMod m} r j * r (j + 1)) * g` for every participant `i : ZMod m`.
* Salted session key derivation: given public salt `a : Salt` and session identifier `sid : Sid`,
  every participant derives `K = H(a, (sid, (z, X)), sharedKey)` in `BitString kLen`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedGroupKA.BDTranscript`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.GroupKATranscript`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.SaltedGroupKADomain`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.SessionKeyPair`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.SessionOutput`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.TestSession`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.SaltedGroupKAChallenge`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.SaltedGroupKAQuery`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.BDCDHInstance`: domain records and adversary interfaces.
* `Cslib.Crypto.AIROM.SaltedGroupKA.bdRound1`, `bdRound2`, `bdTranscript`, `bdSharedSecret`,
  `bdDeriveShared`, `bdSessionKey`, `bdDeriveKey`: multi-party Burmester-Desmedt scheme.

## Main results

* `Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveShared_transcript`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveKey_transcript`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bdDeriveKey_eq_all`: exact multi-party correctness proving all
  `m` participants derive the identical group session key.
* `Cslib.Crypto.AIROM.SaltedGroupKA.sum_bdRound2_eq_zero`: cyclic telescoping consistency on
  round-2 broadcasts.
* `Cslib.Crypto.AIROM.SaltedGroupKA.bdTranscript_eq_of_round1_eq`,
  `Cslib.Crypto.AIROM.SaltedGroupKA.bdSharedSecret_eq_of_round1_eq`: round-1 broadcasts determine
  both the full transcript and shared secret without assuming generator injectivity.
-/

namespace Cslib.Crypto.AIROM.SaltedGroupKA

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Domain Structures and Adversary Interfaces -/

/-- Two-round public broadcast transcript of an `m`-party Burmester-Desmedt execution in `G`. -/
public structure BDTranscript (m : ℕ) (G : Type) where
  /-- Round-1 broadcasts `z_i = r_i * g` for each participant `i : ZMod m`. -/
  round1 : ZMod m → G
  /-- Round-2 broadcasts `X_i = r_i * (z_{i+1} - z_{i-1})` for each participant `i : ZMod m`. -/
  round2 : ZMod m → G

/-- Authenticated session transcript pairing a session identifier `sid` with the two-round
Burmester-Desmedt broadcast transcript `bd`. -/
public structure GroupKATranscript (Sid : Type) (m : ℕ) (G : Type) where
  /-- Session identifier / authentication context. -/
  sid : Sid
  /-- Two-round Burmester-Desmedt broadcast transcript. -/
  bd : BDTranscript m G

/-- Salted random-oracle input `(salt, transcript, shared)` for group key derivation
`K = H(salt, (transcript, shared))`. -/
public structure SaltedGroupKADomain (Salt Sid : Type) (m : ℕ) (G : Type) where
  /-- Public per-deployment salt. -/
  salt : Salt
  /-- Public authenticated session transcript. -/
  transcript : GroupKATranscript Sid m G
  /-- Candidate raw Burmester-Desmedt group Diffie-Hellman key. -/
  shared : G

/-- Left-vs-right challenge session-key pair holding one real key and one random key. -/
public structure SessionKeyPair (kLen : ℕ) where
  /-- Left candidate session key. -/
  left : BitString kLen
  /-- Right candidate session key. -/
  right : BitString kLen
  deriving DecidableEq

/-- Output returned to the adversary by an honest `.execute` session query. -/
public structure SessionOutput (Sid : Type) (m kLen : ℕ) (G : Type) where
  /-- Public transcript of the executed honest session. -/
  transcript : GroupKATranscript Sid m G
  /-- Derived session key of the executed honest session. -/
  key : BitString kLen

/-- Challenge test session delivered after the adversary invokes `.test`. -/
public structure TestSession (Sid : Type) (m : ℕ) (G Key : Type) where
  /-- Public transcript of the challenge test session. -/
  transcript : GroupKATranscript Sid m G
  /-- Challenge key payload (`BitString kLen` for real-vs-random, `SessionKeyPair kLen` for LR). -/
  key : Key

/-- Per-round input delivered to an adaptive multi-session group key agreement adversary. -/
public structure SaltedGroupKAChallenge (Salt Sid : Type) (m kLen : ℕ) (G Key State : Type) where
  /-- Public per-deployment salt. -/
  salt : Salt
  /-- Designated fresh session identifier for the challenge test session. -/
  testSid : Sid
  /-- Challenge test transcript and key payload, populated once `.test` has been called. -/
  testSession : Option (TestSession Sid m G Key)
  /-- Adversary state carried from the previous round, if any. -/
  state : Option State
  /-- Transcript and revealed session key from the previous `.execute` query, if any. -/
  lastExecute : Option (SessionOutput Sid m kLen G)

/-- Adaptive multi-session group key agreement adversary action. -/
public inductive SaltedGroupKAQuery (Sid State : Type) where
  /-- Execute a fresh honest `m`-party session under `sid != testSid` and reveal `(tr, K)`. -/
  | execute (sid : Sid) (nextState : State)
  /-- Invoke the challenge test session under `testSid` (allowed at most once). -/
  | test (nextState : State)
  /-- Output the final distinguishing bit. -/
  | guess (bit : Bool)

/-- Trapdoor-free instance given to a salted BD-CDH solver: public salt and honest transcript. -/
public structure BDCDHInstance (Salt Sid : Type) (m : ℕ) (G : Type) where
  /-- Public per-deployment salt. -/
  salt : Salt
  /-- Public authenticated Burmester-Desmedt transcript of the target session. -/
  transcript : GroupKATranscript Sid m G

/-- Online adaptive adversary callback for salted group key agreement. -/
public abbrev SaltedGroupKAOnline (Salt Sid : Type) (m kLen : ℕ) (G Key State : Type) : Type :=
  SaltedGroupKAChallenge Salt Sid m kLen G Key State →
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen)
      (SaltedGroupKAQuery Sid State)

/-- `(S, T)`-`AI-ROM` adaptive adversary for salted group key agreement. -/
public abbrev SaltedGroupKAAdversary (Salt Sid : Type) (m kLen : ℕ) (G Key State : Type)
    (S : ℕ) : Type :=
  AIROMAdversary (SaltedGroupKADomain Salt Sid m G) (BitString kLen) S
    (SaltedGroupKAChallenge Salt Sid m kLen G Key State) (SaltedGroupKAQuery Sid State)

/-- Online salted BD-CDH solver callback receiving only `(salt, transcript)`. -/
public abbrev BDCDHOnline (Salt Sid : Type) (m kLen : ℕ) (G : Type) : Type :=
  BDCDHInstance Salt Sid m G →
    ProbOracleComp (fun _ : SaltedGroupKADomain Salt Sid m G => BitString kLen) G

/-- `(S, T)`-`AI-ROM` salted BD-CDH solver. -/
public abbrev BDCDHAdversary (Salt Sid : Type) (m kLen : ℕ) (G : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedGroupKADomain Salt Sid m G) (BitString kLen) S
    (BDCDHInstance Salt Sid m G) G

section Instances

/-- Equivalence between `SessionKeyPair kLen` and `BitString kLen x BitString kLen`. -/
@[expose] public def sessionKeyPairEquiv (kLen : ℕ) :
    SessionKeyPair kLen ≃ BitString kLen × BitString kLen where
  toFun p := (p.left, p.right)
  invFun := fun ⟨l, r⟩ => ⟨l, r⟩
  left_inv _ := rfl
  right_inv _ := rfl

public instance instDecidableEqBDTranscript {m : ℕ} [NeZero m] {G : Type} [DecidableEq G] :
    DecidableEq (BDTranscript m G) := fun a b =>
  if h1 : a.round1 = b.round1 then
    if h2 : a.round2 = b.round2 then
      isTrue (by
        cases a
        cases b
        simp_all)
    else isFalse (fun h => h2 (congrArg BDTranscript.round2 h))
  else isFalse (fun h => h1 (congrArg BDTranscript.round1 h))

public instance instDecidableEqGroupKATranscript {Sid : Type} [DecidableEq Sid] {m : ℕ} [NeZero m]
    {G : Type} [DecidableEq G] : DecidableEq (GroupKATranscript Sid m G) := fun a b =>
  if h1 : a.sid = b.sid then
    if h2 : a.bd = b.bd then
      isTrue (by
        cases a
        cases b
        simp_all)
    else isFalse (fun h => h2 (congrArg GroupKATranscript.bd h))
  else isFalse (fun h => h1 (congrArg GroupKATranscript.sid h))

public instance instDecidableEqSaltedGroupKADomain {Salt Sid : Type} [DecidableEq Salt]
    [DecidableEq Sid] {m : ℕ} [NeZero m] {G : Type} [DecidableEq G] :
    DecidableEq (SaltedGroupKADomain Salt Sid m G) := fun a b =>
  if h1 : a.salt = b.salt then
    if h2 : a.transcript = b.transcript then
      if h3 : a.shared = b.shared then
        isTrue (by
          cases a
          cases b
          simp_all)
      else isFalse (fun h => h3 (congrArg SaltedGroupKADomain.shared h))
    else isFalse (fun h => h2 (congrArg SaltedGroupKADomain.transcript h))
  else isFalse (fun h => h1 (congrArg SaltedGroupKADomain.salt h))

public instance instFintypeBDTranscript {m : ℕ} [NeZero m] {G : Type} [Fintype G] :
    Fintype (BDTranscript m G) :=
  Fintype.ofEquiv ((ZMod m → G) × (ZMod m → G))
    { toFun := fun ⟨r1, r2⟩ => ⟨r1, r2⟩
      invFun := fun tr => (tr.round1, tr.round2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance instFintypeGroupKATranscript {Sid : Type} [Fintype Sid] {m : ℕ} [NeZero m]
    {G : Type} [Fintype G] : Fintype (GroupKATranscript Sid m G) :=
  Fintype.ofEquiv (Sid × BDTranscript m G)
    { toFun := fun ⟨sid, bd⟩ => ⟨sid, bd⟩
      invFun := fun tr => (tr.sid, tr.bd)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance instFintypeSaltedGroupKADomain {Salt Sid : Type} [Fintype Salt] [Fintype Sid]
    {m : ℕ} [NeZero m] {G : Type} [Fintype G] : Fintype (SaltedGroupKADomain Salt Sid m G) :=
  Fintype.ofEquiv (Salt × GroupKATranscript Sid m G × G)
    { toFun := fun ⟨a, tr, sh⟩ => ⟨a, tr, sh⟩
      invFun := fun d => (d.salt, d.transcript, d.shared)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public instance instFintypeSessionKeyPair {kLen : ℕ} : Fintype (SessionKeyPair kLen) :=
  Fintype.ofEquiv _ (sessionKeyPairEquiv kLen).symm

public instance instNonemptySessionKeyPair {kLen : ℕ} : Nonempty (SessionKeyPair kLen) :=
  ⟨⟨fun _ => false, fun _ => false⟩⟩

end Instances

/-! ### Multi-Party Burmester-Desmedt Scheme and Exact Correctness -/

section Scheme

variable {F G Salt Sid : Type} {m kLen : ℕ}
  [CommRing F] [AddCommGroup G] [Module F G]

/-- Round-1 Burmester-Desmedt broadcasts: `z_i = r_i * g`. -/
@[expose] public def bdRound1 (g : G) (r : ZMod m → F) : ZMod m → G :=
  fun i => r i • g

/-- Round-2 Burmester-Desmedt broadcasts: `X_i = r_i * (z_{i+1} - z_{i-1})`. -/
@[expose] public def bdRound2 (z : ZMod m → G) (r : ZMod m → F) : ZMod m → G :=
  fun i => r i • (z (i + 1) - z (i - 1))

/-- Full honest two-round Burmester-Desmedt broadcast transcript for secret vector `r`. -/
@[expose] public def bdTranscript (g : G) (r : ZMod m → F) : BDTranscript m G :=
  ⟨bdRound1 g r, bdRound2 (bdRound1 g r) r⟩

/-- Common raw Burmester-Desmedt cyclic group Diffie-Hellman secret
`(sum_{j : ZMod m} r_j * r_{j+1}) * g`. -/
@[expose] public def bdSharedSecret [NeZero m] (g : G) (r : ZMod m → F) : G :=
  (∑ j : ZMod m, r j * r (j + 1)) • g

/-- Local raw group secret computed by participant `i : ZMod m` from public transcript `tr` and
its own ephemeral scalar `ri : F`:
`m * (ri * tr.round1 (i - 1)) + sum_{k : Fin m} (m - 1 - k) * tr.round2 (i + k)`. -/
@[expose] public def bdDeriveShared (tr : BDTranscript m G) (i : ZMod m) (ri : F) : G :=
  m • (ri • tr.round1 (i - 1)) +
    ∑ k : Fin m, (m - 1 - k.val) • tr.round2 (i + (k.val : ZMod m))

/-- Common salted group session key `H(a, (sid, bdTranscript g r), bdSharedSecret g r)`. -/
@[expose] public def bdSessionKey [NeZero m]
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (a : Salt) (sid : Sid) (g : G) (r : ZMod m → F) : BitString kLen :=
  H ⟨a, ⟨sid, bdTranscript g r⟩, bdSharedSecret g r⟩

/-- Local salted session key derived by participant `i : ZMod m` from transcript `tr` and secret
`ri : F`. -/
@[expose] public def bdDeriveKey
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (a : Salt) (tr : GroupKATranscript Sid m G) (i : ZMod m) (ri : F) : BitString kLen :=
  H ⟨a, tr, bdDeriveShared tr.bd i ri⟩

private theorem smul_pair_eq_of_round1_eq {r₁ r₂ : ZMod m → F} (g : G)
    (h : bdRound1 g r₁ = bdRound1 g r₂) (i j : ZMod m) :
    (r₁ i * r₁ j) • g = (r₂ i * r₂ j) • g := by
  have hi : r₁ i • g = r₂ i • g := congrFun h i
  have hj : r₁ j • g = r₂ j • g := congrFun h j
  calc (r₁ i * r₁ j) • g = r₁ i • (r₁ j • g) := mul_smul _ _ _
    _ = r₁ i • (r₂ j • g) := by rw [hj]
    _ = (r₂ j * r₁ i) • g := by rw [← mul_smul, mul_comm]
    _ = r₂ j • (r₁ i • g) := mul_smul _ _ _
    _ = r₂ j • (r₂ i • g) := by rw [hi]
    _ = (r₂ i * r₂ j) • g := by rw [← mul_smul, mul_comm]

/-- Round-1 broadcasts determine the full Burmester-Desmedt transcript without assuming
injectivity of `k |-> k * g`. -/
public theorem bdTranscript_eq_of_round1_eq {r₁ r₂ : ZMod m → F} (g : G)
    (h : bdRound1 g r₁ = bdRound1 g r₂) :
    bdTranscript g r₁ = bdTranscript g r₂ := by
  refine congrArg₂ BDTranscript.mk h (funext fun i => ?_)
  simp only [bdRound2, bdRound1, smul_sub, ← mul_smul]
  rw [smul_pair_eq_of_round1_eq g h i (i + 1), smul_pair_eq_of_round1_eq g h i (i - 1)]

/-- Round-1 broadcasts determine the raw Burmester-Desmedt shared secret without assuming
injectivity of `k |-> k * g`. -/
public theorem bdSharedSecret_eq_of_round1_eq [NeZero m] {r₁ r₂ : ZMod m → F} (g : G)
    (h : bdRound1 g r₁ = bdRound1 g r₂) :
    bdSharedSecret g r₁ = bdSharedSecret g r₂ := by
  simp only [bdSharedSecret, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => smul_pair_eq_of_round1_eq g h j (j + 1)

private theorem bdRound2_eq_sub (g : G) (r : ZMod m → F) (j : ZMod m) :
    bdRound2 (bdRound1 g r) r j = (r j * r (j + 1)) • g - (r (j - 1) * r j) • g := by
  simp only [bdRound2, bdRound1, smul_sub, ← mul_smul]
  rw [mul_comm (r j) (r (j - 1))]

/-- Cyclic telescoping consistency: the round-2 broadcasts of any honest Burmester-Desmedt run sum
to `0` in `G`. -/
public theorem sum_bdRound2_eq_zero [NeZero m] (g : G) (r : ZMod m → F) :
    ∑ i : ZMod m, (bdTranscript g r).round2 i = 0 := by
  simp_rw [bdTranscript, bdRound2_eq_sub]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) _ _ fun j => by
    simp only [Equiv.coe_addRight, add_sub_cancel_right]

private theorem telescoping_cyclic_sum [NeZero m] (c : ZMod m → G) (i : ZMod m) :
    m • c (i - 1) +
      ∑ k : Fin m, (m - 1 - k.val) • (c (i + (k.val : ZMod m)) - c (i + (k.val : ZMod m) - 1)) =
      ∑ j : ZMod m, c j := by
  let f : ℕ → G := fun k => (m - k) • c (i + (k : ZMod m) - 1)
  have hstep (k : ℕ) (hk : k < m) :
      (m - 1 - k) • (c (i + (k : ZMod m)) - c (i + (k : ZMod m) - 1)) =
        (f (k + 1) - f k) + c (i + (k : ZMod m) - 1) := by
    have hidx : i + ((k + 1 : ℕ) : ZMod m) - 1 = i + (k : ZMod m) := by
      push_cast
      ring
    have hmk : m - k = (m - 1 - k) + 1 := by omega
    have hmk1 : m - (k + 1) = m - 1 - k := by omega
    dsimp only [f]
    rw [hidx, hmk1, hmk, succ_nsmul, smul_sub]
    abel
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (m - 1 - k) • (c (i + (k : ZMod m)) - c (i + (k : ZMod m) - 1))) m]
  rw [Finset.sum_congr rfl fun k hk => hstep k (Finset.mem_range.mp hk),
    Finset.sum_add_distrib, Finset.sum_range_sub]
  have hfm : f m = 0 := by simp [f]
  have hf0 : f 0 = m • c (i - 1) := by simp [f]
  rw [hfm, hf0, zero_sub, add_neg_cancel_left]
  rw [← Fin.sum_univ_eq_sum_range (fun k => c (i + (k : ZMod m) - 1)) m]
  let e : Fin m ≃ ZMod m :=
    { toFun := fun k => i + (k.val : ZMod m) - 1
      invFun := fun j => ⟨(j - i + 1).val, ZMod.val_lt _⟩
      left_inv := fun k => Fin.ext (by
        dsimp only
        have h : i + (k.val : ZMod m) - 1 - i + 1 = (k.val : ZMod m) := by ring
        rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun j => by
        dsimp only
        rw [ZMod.natCast_zmod_val]
        ring }
  exact Fintype.sum_equiv e _ c fun _ => rfl

/-- **Exact Multi-Party Raw Secret Agreement.** Every participant `i : ZMod m` derives the common
raw Burmester-Desmedt secret `bdSharedSecret g r` from the public transcript and its own scalar
`r i`. -/
public theorem bdDeriveShared_transcript [NeZero m] (g : G) (r : ZMod m → F) (i : ZMod m) :
    bdDeriveShared (bdTranscript g r) i (r i) = bdSharedSecret g r := by
  let c : ZMod m → G := fun j => (r j * r (j + 1)) • g
  have h1 : r i • (bdTranscript g r).round1 (i - 1) = c (i - 1) := by
    simp only [bdTranscript, bdRound1, c, ← mul_smul, sub_add_cancel, mul_comm]
  have h2 (j : ZMod m) : (bdTranscript g r).round2 j = c j - c (j - 1) := by
    simpa only [bdTranscript, c, sub_add_cancel] using bdRound2_eq_sub g r j
  simp only [bdDeriveShared, h1, h2]
  simpa only [bdSharedSecret, Finset.sum_smul, c] using telescoping_cyclic_sum c i

/-- **Exact Multi-Party Session-Key Correctness.** Every participant `i : ZMod m` derives the
common salted group session key `bdSessionKey H a sid g r`. -/
@[simp] public theorem bdDeriveKey_transcript [NeZero m]
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (a : Salt) (sid : Sid) (g : G) (r : ZMod m → F) (i : ZMod m) :
    bdDeriveKey H a ⟨sid, bdTranscript g r⟩ i (r i) = bdSessionKey H a sid g r := by
  simp only [bdDeriveKey, bdSessionKey, bdDeriveShared_transcript]

/-- **All-Party Key Agreement.** Any two participants `i, j : ZMod m` derive the identical salted
group session key from an honest Burmester-Desmedt transcript. -/
public theorem bdDeriveKey_eq_all [NeZero m]
    (H : SaltedGroupKADomain Salt Sid m G → BitString kLen)
    (a : Salt) (sid : Sid) (g : G) (r : ZMod m → F) (i j : ZMod m) :
    bdDeriveKey H a ⟨sid, bdTranscript g r⟩ i (r i) =
      bdDeriveKey H a ⟨sid, bdTranscript g r⟩ j (r j) := by
  rw [bdDeriveKey_transcript, bdDeriveKey_transcript]

end Scheme

end Cslib.Crypto.AIROM.SaltedGroupKA
