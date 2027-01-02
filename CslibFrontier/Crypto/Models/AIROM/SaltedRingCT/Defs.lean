/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Protocols.LinkableRingSig
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Abel

/-!
# Salted Random-Oracle Ring Confidential Transactions: Definitions and Algebra

Core definitions, Pedersen-commitment balance preservation, salted random-oracle MLSAG (two-row
linkable ring signature over committed transaction outputs with key image `I = x * H_p(a, P)`),
exact spend/balance verification correctness, deterministic linkability, Chaum-Pedersen and
balance special-soundness extraction, and pigeonhole double-spend prevention over a prime-order
additive `ZMod q`-module `G` with generators `g` (value/public-key base) and `h` (blinding base).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRingCT.pedersenCommit`: `v * g + r * h`.
* `Cslib.Crypto.AIROM.SaltedRingCT.RingCTCoin`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTTx`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTChalInput`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTDomain`,
  `Cslib.Crypto.AIROM.SaltedRingCT.RingCTSig`: domain records and oracle domain
  `Salt x (G + RingCTChalInput)`.
* `Cslib.Crypto.AIROM.SaltedRingCT.hashToPoint`,
  `Cslib.Crypto.AIROM.SaltedRingCT.hashToChal`: salted hash-to-point and challenge-hash views of a
  single random oracle `H : RingCTDomain Salt G M n k -> G` via an explicit bijection
  `e : G Equiv ZMod q`.
* `Cslib.Crypto.AIROM.SaltedRingCT.totalOutComm`,
  `Cslib.Crypto.AIROM.SaltedRingCT.balanceDiff`,
  `Cslib.Crypto.AIROM.SaltedRingCT.extractBalanceDlog`: output commitment sum, ring balance
  difference, and DLOG extraction from an unbalanced opening.
* `Cslib.Crypto.AIROM.SaltedRingCT.mlsagStep`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagWalk`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagSignChal`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagSign`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagLink`: salted two-row MLSAG cyclic chain, signing,
  verification, and key-image linkability.
* `Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerifyProg`: oracle verification program making at most
  `2 * n` random-oracle queries.

## Main results

* `Cslib.Crypto.AIROM.SaltedRingCT.balanceDiff_eq_smul_of_balance`,
  `Cslib.Crypto.AIROM.SaltedRingCT.extractBalanceDlog_smul_eq`,
  `Cslib.Crypto.AIROM.SaltedRingCT.sum_balance_preserved_of_pseudoComms`: exact Pedersen balance
  preservation and multi-input balance binding reduction to DLOG.
* `Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_of_cyclic`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_sign`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagVerify_sign_of_balance`: exact spend and balance
  verification correctness.
* `Cslib.Crypto.AIROM.SaltedRingCT.mlsagLink_sign_iff`: deterministic linkability on a shared
  `(salt, pk)` whenever `H_p(a, pk) != 0`.
* `Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_row0`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_row1`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsagExtract_balance_dlog`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsag_keyImage_eq_of_extracted`,
  `Cslib.Crypto.AIROM.SaltedRingCT.mlsag_no_n_plus_one_distinct_keyImages`: special-soundness
  extraction and pigeonhole double-spend prevention.
* `Cslib.Crypto.AIROM.SaltedRingCT.run_mlsagVerifyProg`,
  `Cslib.Crypto.AIROM.SaltedRingCT.isQueryBounded_mlsagVerifyProg`: oracle verification semantics
  and `2 * n` query bound.
-/

namespace Cslib.Crypto.AIROM.SaltedRingCT

open Cslib.ProbOracleComp
open Fin.NatCast

/-! ### Domain Records and Finite Instances -/

/-- A committed transaction output / ring member: one-time public key `pk` and Pedersen
commitment `comm`. -/
public structure RingCTCoin (G : Type) where
  /-- One-time public spend key `P = x * g`. -/
  pk : G
  /-- Pedersen amount commitment `C = v * g + r * h`. -/
  comm : G
  deriving DecidableEq

/-- Finite instance for `RingCTCoin G`. -/
public instance instFintypeRingCTCoin {G : Type} [Fintype G] : Fintype (RingCTCoin G) :=
  Fintype.ofEquiv (G × G)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun c => (c.pk, c.comm)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Nonempty instance for `RingCTCoin G`. -/
public instance instNonemptyRingCTCoin {G : Type} [Nonempty G] : Nonempty (RingCTCoin G) :=
  ⟨⟨Classical.arbitrary G, Classical.arbitrary G⟩⟩

/-- A RingCT transaction spending from a ring of `n` coins into `k` output commitments with public
fee `fee` and message `msg`. -/
public structure RingCTTx (G M : Type) (q n k : ℕ) where
  /-- Input ring of `n` committed coins. -/
  ring : Fin n → RingCTCoin G
  /-- Output Pedersen commitments. -/
  outs : Fin k → G
  /-- Public transaction fee. -/
  fee : ZMod q
  /-- Associated transaction message or metadata. -/
  msg : M
  deriving DecidableEq

/-- Finite instance for `RingCTTx G M q n k`. -/
public instance instFintypeRingCTTx {G M : Type} {q n k : ℕ} [NeZero q]
    [Fintype G] [Fintype M] : Fintype (RingCTTx G M q n k) :=
  Fintype.ofEquiv ((Fin n → RingCTCoin G) × (Fin k → G) × ZMod q × M)
    { toFun := fun ⟨r, o, f, m⟩ => ⟨r, o, f, m⟩
      invFun := fun tx => (tx.ring, tx.outs, tx.fee, tx.msg)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Nonempty instance for `RingCTTx G M q n k`. -/
public instance instNonemptyRingCTTx {G M : Type} {q n k : ℕ}
    [Nonempty G] [Nonempty M] : Nonempty (RingCTTx G M q n k) :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _, 0, Classical.arbitrary _⟩⟩

/-- Challenge-hash input for one MLSAG ring step. -/
public structure RingCTChalInput (G M : Type) (q n k : ℕ) where
  /-- Transaction being signed. -/
  tx : RingCTTx G M q n k
  /-- Key image `I = x * H_p(a, P)`. -/
  keyImage : G
  /-- Key-row commitment `L0 = sKey * g + c * P`. -/
  lKey : G
  /-- Tag-row commitment `R0 = sKey * H_p(a, P) + c * I`. -/
  rKey : G
  /-- Balance-row commitment `L1 = sBal * h + c * (C - C_out)`. -/
  lBal : G
  deriving DecidableEq

/-- Finite instance for `RingCTChalInput G M q n k`. -/
public instance instFintypeRingCTChalInput {G M : Type} {q n k : ℕ} [NeZero q]
    [Fintype G] [Fintype M] : Fintype (RingCTChalInput G M q n k) :=
  Fintype.ofEquiv (RingCTTx G M q n k × G × G × G × G)
    { toFun := fun ⟨tx, I, lK, rK, lB⟩ => ⟨tx, I, lK, rK, lB⟩
      invFun := fun x => (x.tx, x.keyImage, x.lKey, x.rKey, x.lBal)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Unified salted random-oracle domain separating hash-to-point queries (`Sum.inl`) from
challenge-hash queries (`Sum.inr`). -/
public abbrev RingCTDomain (Salt G M : Type) (q n k : ℕ) : Type :=
  Salt × (G ⊕ RingCTChalInput G M q n k)

/-- Salted MLSAG signature over a ring of size `n`. -/
public structure RingCTSig (Salt G : Type) (q n : ℕ) where
  /-- Per-transaction or per-epoch public salt. -/
  salt : Salt
  /-- Linkability key image `I = x * H_p(salt, P)`. -/
  keyImage : G
  /-- Initial challenge `c_0` at ring position `0`. -/
  c0 : ZMod q
  /-- Key-row responses `sKey i`. -/
  sKey : Fin n → ZMod q
  /-- Balance-row responses `sBal i`. -/
  sBal : Fin n → ZMod q
  deriving DecidableEq

/-- Salted hash-to-point view of a unified oracle `H : RingCTDomain Salt G M q n k -> G`. -/
@[expose] public def hashToPoint {Salt G M : Type} {q n k : ℕ}
    (H : RingCTDomain Salt G M q n k → G) : Salt × G → G :=
  fun (a, pk) => H (a, .inl pk)

/-- Salted challenge-hash view of a unified oracle `H` via a bijection `e : G Equiv ZMod q`. -/
@[expose] public def hashToChal {Salt G M : Type} {q n k : ℕ} (e : G ≃ ZMod q)
    (H : RingCTDomain Salt G M q n k → G) : Salt × RingCTChalInput G M q n k → ZMod q :=
  fun (a, ctx) => e (H (a, .inr ctx))

/-! ### Pedersen Commitments and Balance Preservation -/

section Pedersen

variable {q n k m : ℕ} {G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Pedersen commitment `v * g + r * h` to value `v` with blinding factor `r`. -/
@[expose] public def pedersenCommit (g h : G) (v r : ZMod q) : G :=
  v • g + r • h

/-- Homomorphic addition of Pedersen commitments. -/
@[simp] public theorem pedersenCommit_add (g h : G) (v₁ r₁ v₂ r₂ : ZMod q) :
    pedersenCommit g h v₁ r₁ + pedersenCommit g h v₂ r₂ =
      pedersenCommit g h (v₁ + v₂) (r₁ + r₂) := by
  simp only [pedersenCommit, add_smul]
  abel

/-- Homomorphic subtraction of Pedersen commitments. -/
@[simp] public theorem pedersenCommit_sub (g h : G) (v₁ r₁ v₂ r₂ : ZMod q) :
    pedersenCommit g h v₁ r₁ - pedersenCommit g h v₂ r₂ =
      pedersenCommit g h (v₁ - v₂) (r₁ - r₂) := by
  simp only [pedersenCommit, sub_smul]
  abel

/-- Homomorphic finite sum of Pedersen commitments. -/
public theorem sum_pedersenCommit {ι : Type} (s : Finset ι) (g h : G) (v r : ι → ZMod q) :
    ∑ j ∈ s, pedersenCommit g h (v j) (r j) =
      pedersenCommit g h (∑ j ∈ s, v j) (∑ j ∈ s, r j) := by
  simp only [pedersenCommit, Finset.sum_add_distrib, Finset.sum_smul]

/-- Total output commitment including the public transaction fee: `(sum j, outs j) + fee * g`. -/
@[expose] public def totalOutComm (g : G) (outs : Fin k → G) (fee : ZMod q) : G :=
  (∑ j, outs j) + fee • g

/-- Balance commitment difference for ring member `i`: `(tx.ring i).comm - totalOutComm`. -/
@[expose] public def balanceDiff (g : G) (tx : RingCTTx G M q n k) (i : Fin n) : G :=
  (tx.ring i).comm - totalOutComm g tx.outs tx.fee

private theorem totalOutComm_eq_pedersenCommit (g h : G) (outs : Fin k → G) (fee : ZMod q)
    (vOut rOut : Fin k → ZMod q)
    (hOut : ∀ j, outs j = pedersenCommit g h (vOut j) (rOut j)) :
    totalOutComm g outs fee = pedersenCommit g h ((∑ j, vOut j) + fee) (∑ j, rOut j) := by
  have hs : ∑ j, outs j = pedersenCommit g h (∑ j, vOut j) (∑ j, rOut j) := by
    simp only [hOut, sum_pedersenCommit]
  simp only [totalOutComm, hs, pedersenCommit, add_smul]
  abel

/-- Exact algebraic balance identity: if input `pi` and all outputs open to Pedersen commitments
with `vIn = (sum j, vOut j) + fee`, then `balanceDiff g tx pi = (rIn - sum j, rOut j) * h`. -/
public theorem balanceDiff_eq_smul_of_balance (g h : G) (tx : RingCTTx G M q n k) (π : Fin n)
    (vIn rIn : ZMod q) (vOut rOut : Fin k → ZMod q)
    (hIn : (tx.ring π).comm = pedersenCommit g h vIn rIn)
    (hOut : ∀ j, tx.outs j = pedersenCommit g h (vOut j) (rOut j))
    (hBal : vIn = (∑ j, vOut j) + tx.fee) :
    balanceDiff g tx π = (rIn - ∑ j, rOut j) • h := by
  rw [balanceDiff, hIn, totalOutComm_eq_pedersenCommit g h tx.outs tx.fee vOut rOut hOut,
    pedersenCommit_sub, hBal, sub_self, pedersenCommit, zero_smul, zero_add]

/-- Extract a discrete logarithm candidate for `h` in base `g` from an unbalanced opening whose
difference commitment equals `z * h`. -/
@[expose] public def extractBalanceDlog (vIn vOutSum fee rIn rOutSum z : ZMod q) : ZMod q :=
  (z - (rIn - rOutSum))⁻¹ * (vIn - (vOutSum + fee))

/-- In a prime-order module, scalar multiplication by any nonzero element is injective. -/
public theorem smul_injective_of_ne_zero [Fact q.Prime] {g : G} (hg : g ≠ 0) :
    Function.Injective (fun k : ZMod q => k • g) := by
  intro x y hxy
  by_contra hne
  have hzero : (x - y) • g = 0 := by rw [sub_smul, sub_eq_zero.mpr hxy]
  have hg0 : g = 0 := by
    simpa [inv_smul_smul₀ (sub_ne_zero.mpr hne) g] using congrArg ((x - y)⁻¹ • ·) hzero
  exact hg hg0

/-- **Pedersen balance binding to DLOG.** Under `g != 0` and `h = alpha * g`, if input `pi` and all
outputs open with `vIn != (sum j, vOut j) + fee` yet `balanceDiff g tx pi = z * h`, then
`extractBalanceDlog` recovers `alpha` (and hence satisfies `alpha' * g = h`). -/
public theorem extractBalanceDlog_eq [Fact q.Prime] {g h : G} (hg : g ≠ 0) {α : ZMod q}
    (hh : h = α • g) (tx : RingCTTx G M q n k) (π : Fin n)
    (vIn rIn z : ZMod q) (vOut rOut : Fin k → ZMod q)
    (hIn : (tx.ring π).comm = pedersenCommit g h vIn rIn)
    (hOut : ∀ j, tx.outs j = pedersenCommit g h (vOut j) (rOut j))
    (hZ : balanceDiff g tx π = z • h)
    (hUnbal : vIn ≠ (∑ j, vOut j) + tx.fee) :
    extractBalanceDlog vIn (∑ j, vOut j) tx.fee rIn (∑ j, rOut j) z = α := by
  have hdiff : (vIn - ((∑ j, vOut j) + tx.fee)) • g =
      (z - (rIn - ∑ j, rOut j)) • h := by
    have h1 : balanceDiff g tx π =
        pedersenCommit g h (vIn - ((∑ j, vOut j) + tx.fee)) (rIn - ∑ j, rOut j) := by
      rw [balanceDiff, hIn, totalOutComm_eq_pedersenCommit g h tx.outs tx.fee vOut rOut hOut,
        pedersenCommit_sub]
    rw [h1, pedersenCommit] at hZ
    rw [sub_smul z, eq_sub_of_add_eq hZ]
  rw [hh, ← mul_smul] at hdiff
  have heq := smul_injective_of_ne_zero hg hdiff
  have hdv : vIn - ((∑ j, vOut j) + tx.fee) ≠ 0 := sub_ne_zero.mpr hUnbal
  have hdz : z - (rIn - ∑ j, rOut j) ≠ 0 := fun hz => by
    rw [hz, zero_mul] at heq
    exact hdv heq
  simp only [extractBalanceDlog, heq, inv_mul_cancel_left₀ hdz]

/-- **DLOG output form of `extractBalanceDlog_eq`.** -/
public theorem extractBalanceDlog_smul_eq [Fact q.Prime] {g h : G} (hg : g ≠ 0) {α : ZMod q}
    (hh : h = α • g) (tx : RingCTTx G M q n k) (π : Fin n)
    (vIn rIn z : ZMod q) (vOut rOut : Fin k → ZMod q)
    (hIn : (tx.ring π).comm = pedersenCommit g h vIn rIn)
    (hOut : ∀ j, tx.outs j = pedersenCommit g h (vOut j) (rOut j))
    (hZ : balanceDiff g tx π = z • h)
    (hUnbal : vIn ≠ (∑ j, vOut j) + tx.fee) :
    extractBalanceDlog vIn (∑ j, vOut j) tx.fee rIn (∑ j, rOut j) z • g = h := by
  rw [extractBalanceDlog_eq hg hh tx π vIn rIn z vOut rOut hIn hOut hZ hUnbal, hh]

/-- **Multi-input Pedersen balance preservation.** If pseudo-commitments satisfy
`sum t, pseudoComms t = totalOutComm g outs fee` and all commitments open under `(g, h)` with
`h = alpha * g` and `g != 0`, then either total input value equals total output value plus fee, or
`extractBalanceDlog` (with `z = 0`) recovers `alpha`. -/
public theorem sum_balance_preserved_of_pseudoComms [Fact q.Prime] {g h : G} (hg : g ≠ 0)
    {α : ZMod q} (hh : h = α • g) (pseudoComms : Fin m → G) (outs : Fin k → G) (fee : ZMod q)
    (vIn rIn : Fin m → ZMod q) (vOut rOut : Fin k → ZMod q)
    (hPseudo : ∀ t, pseudoComms t = pedersenCommit g h (vIn t) (rIn t))
    (hOut : ∀ j, outs j = pedersenCommit g h (vOut j) (rOut j))
    (hSum : ∑ t, pseudoComms t = totalOutComm g outs fee) :
    (∑ t, vIn t) = (∑ j, vOut j) + fee ∨
      extractBalanceDlog (∑ t, vIn t) (∑ j, vOut j) fee (∑ t, rIn t) (∑ j, rOut j) 0 = α := by
  by_cases hBal : (∑ t, vIn t) = (∑ j, vOut j) + fee
  · exact .inl hBal
  · right
    let tx : RingCTTx G Unit q 1 k :=
      ⟨fun _ => ⟨0, ∑ t, pseudoComms t⟩, outs, fee, ()⟩
    have hIn : (tx.ring 0).comm = pedersenCommit g h (∑ t, vIn t) (∑ t, rIn t) := by
      simp only [tx, hPseudo, sum_pedersenCommit]
    have hZ : balanceDiff g tx 0 = (0 : ZMod q) • h := by
      simp only [balanceDiff, tx, hSum, sub_self, zero_smul]
    exact extractBalanceDlog_eq hg hh tx 0 (∑ t, vIn t) (∑ t, rIn t) 0 vOut rOut hIn hOut hZ hBal

end Pedersen

/-! ### Salted Two-Row MLSAG Chain, Signing, Verification, and Linkability -/

section MLSAG

variable {q n k : ℕ} {Salt G M : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- One step of the salted MLSAG cyclic challenge chain at a ring coin `coin`. -/
@[expose] public def mlsagStep (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (I : G) (coin : RingCTCoin G) (sK sB c : ZMod q) : ZMod q :=
  Hc (a, ⟨tx, I, sK • g + c • coin.pk, sK • Hp (a, coin.pk) + c • I,
    sB • h + c • (coin.comm - totalOutComm g tx.outs tx.fee)⟩)

variable [NeZero n]

/-- Walk `steps` positions around the ring starting at index `start` with challenge `c`. -/
@[expose] public def mlsagWalk (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (I : G) (sK sB : Fin n → ZMod q) (start : Fin n) (c : ZMod q) : ℕ → ZMod q
  | 0 => c
  | j + 1 =>
    let idx := start + (j : Fin n)
    mlsagStep g h Hp Hc a tx I (tx.ring idx) (sK idx) (sB idx)
      (mlsagWalk g h Hp Hc a tx I sK sB start c j)

/-- Verification of a salted MLSAG signature `sigma` for transaction `tx` under public salt `a`:
the signature's salt matches `a` and walking once around the ring returns to `sigma.c0`. -/
@[expose] public def mlsagVerify [DecidableEq Salt] (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (σ : RingCTSig Salt G q n) : Bool :=
  decide (σ.salt = a ∧ mlsagWalk g h Hp Hc a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 n = σ.c0)

/-- Honest signer's challenge at position `i`, starting from `pi + 1` with nonce `(uK, uB)`. -/
@[expose] public def mlsagSignChal (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (I : G) (π : Fin n) (uK uB : ZMod q) (sKOthers sBOthers : Fin n → ZMod q) (i : Fin n) :
    ZMod q :=
  let cStart := Hc (a, ⟨tx, I, uK • g, uK • Hp (a, (tx.ring π).pk), uB • h⟩)
  mlsagWalk g h Hp Hc a tx I sKOthers sBOthers (π + 1) cStart (i - (π + 1)).val

/-- Honest salted MLSAG signature at ring index `pi` with spend key `x`, balance blinding key `z`,
nonces `(uK, uB)`, and decoy responses `(sKOthers, sBOthers)`. -/
@[expose] public def mlsagSign (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (π : Fin n) (x z uK uB : ZMod q) (sKOthers sBOthers : Fin n → ZMod q) :
    RingCTSig Salt G q n :=
  let I := x • Hp (a, (tx.ring π).pk)
  let c := mlsagSignChal g h Hp Hc a tx I π uK uB sKOthers sBOthers
  { salt := a
    keyImage := I
    c0 := c 0
    sKey := Function.update sKOthers π (uK - c π * x)
    sBal := Function.update sBOthers π (uB - c π * z) }

/-- Any closed MLSAG challenge chain produces an accepting signature. -/
public theorem mlsagVerify_of_cyclic [DecidableEq Salt] (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    (I : G) (sK sB c : Fin n → ZMod q)
    (hc : ∀ i, c (i + 1) = mlsagStep g h Hp Hc a tx I (tx.ring i) (sK i) (sB i) (c i)) :
    mlsagVerify g h Hp Hc a tx ⟨a, I, c 0, sK, sB⟩ = true := by
  have hwalk : ∀ j : ℕ, mlsagWalk g h Hp Hc a tx I sK sB 0 (c 0) j = c (j : Fin n) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change mlsagStep g h Hp Hc a tx I (tx.ring (0 + (j : Fin n))) (sK (0 + (j : Fin n)))
        (sB (0 + (j : Fin n))) (mlsagWalk g h Hp Hc a tx I sK sB 0 (c 0) j) =
        c ((j + 1 : ℕ) : Fin n)
      rw [ih, zero_add, Nat.cast_succ, hc]
  simp only [mlsagVerify, decide_eq_true_eq, true_and, hwalk, Fin.natCast_self]

/-- The honest signer's challenge chain is closed at every ring position. -/
public theorem mlsagSignChal_add_one (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    {π : Fin n} {x z : ZMod q} (hpk : (tx.ring π).pk = x • g)
    (hbal : balanceDiff g tx π = z • h) (uK uB : ZMod q)
    (sKOthers sBOthers : Fin n → ZMod q) (i : Fin n) :
    let σ := mlsagSign g h Hp Hc a tx π x z uK uB sKOthers sBOthers
    let c := mlsagSignChal g h Hp Hc a tx σ.keyImage π uK uB sKOthers sBOthers
    c (i + 1) = mlsagStep g h Hp Hc a tx σ.keyImage (tx.ring i) (σ.sKey i) (σ.sBal i) (c i) := by
  intro σ c
  by_cases hi : i = π
  · subst i
    simp only [σ, c, mlsagSign, Function.update_self, mlsagSignChal, sub_self, Fin.val_zero,
      mlsagWalk, mlsagStep, hpk]
    have hbal' : (tx.ring π).comm - totalOutComm g tx.outs tx.fee = z • h := hbal
    rw [hbal']
    simp only [sub_smul, mul_smul, sub_add_cancel]
  · simp only [σ, c, mlsagSign, Function.update_of_ne hi, mlsagSignChal]
    rw [Protocols.LinkableRingSig.val_sub_add_one hi]
    change mlsagStep g h Hp Hc a tx _ (tx.ring (π + 1 + ((i - (π + 1)).val : Fin n)))
      (sKOthers (π + 1 + ((i - (π + 1)).val : Fin n)))
      (sBOthers (π + 1 + ((i - (π + 1)).val : Fin n))) _ = _
    rw [Fin.cast_val_eq_self, add_sub_cancel]

/-- **Exact MLSAG spend correctness.** -/
public theorem mlsagVerify_sign [DecidableEq Salt] (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    {π : Fin n} {x z : ZMod q} (hpk : (tx.ring π).pk = x • g)
    (hbal : balanceDiff g tx π = z • h) (uK uB : ZMod q)
    (sKOthers sBOthers : Fin n → ZMod q) :
    mlsagVerify g h Hp Hc a tx (mlsagSign g h Hp Hc a tx π x z uK uB sKOthers sBOthers) =
      true :=
  mlsagVerify_of_cyclic g h Hp Hc a tx _ _ _ _
    (mlsagSignChal_add_one g h Hp Hc a tx hpk hbal uK uB sKOthers sBOthers)

/-- **Combined RingCT spend and Pedersen-balance verification correctness.** -/
public theorem mlsagVerify_sign_of_balance [DecidableEq Salt] (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx : RingCTTx G M q n k)
    {π : Fin n} {x vIn rIn : ZMod q} {vOut rOut : Fin k → ZMod q}
    (hpk : (tx.ring π).pk = x • g)
    (hIn : (tx.ring π).comm = pedersenCommit g h vIn rIn)
    (hOut : ∀ j, tx.outs j = pedersenCommit g h (vOut j) (rOut j))
    (hBal : vIn = (∑ j, vOut j) + tx.fee) (uK uB : ZMod q)
    (sKOthers sBOthers : Fin n → ZMod q) :
    mlsagVerify g h Hp Hc a tx
      (mlsagSign g h Hp Hc a tx π x (rIn - ∑ j, rOut j) uK uB sKOthers sBOthers) = true :=
  mlsagVerify_sign g h Hp Hc a tx hpk
    (balanceDiff_eq_smul_of_balance g h tx π vIn rIn vOut rOut hIn hOut hBal)
    uK uB sKOthers sBOthers

/-- Two RingCT signatures are linked when their key images coincide. -/
@[expose] public def mlsagLink (σ₁ σ₂ : RingCTSig Salt G q n) : Prop :=
  σ₁.keyImage = σ₂.keyImage

/-- Decidability of `mlsagLink`. -/
public instance instDecidableMlsagLink [DecidableEq G] (σ₁ σ₂ : RingCTSig Salt G q n) :
    Decidable (mlsagLink σ₁ σ₂) :=
  inferInstanceAs (Decidable (σ₁.keyImage = σ₂.keyImage))

/-- **Deterministic salted linkability.** Two honest signatures sharing the same salt `a` and
public key `P` with `Hp (a, P) != 0` link if and only if they use the same secret key. -/
public theorem mlsagLink_sign_iff [Fact q.Prime] (g h : G) (Hp : Salt × G → G)
    (Hc : Salt × RingCTChalInput G M q n k → ZMod q) (a : Salt) (tx₁ tx₂ : RingCTTx G M q n k)
    (π₁ π₂ : Fin n) (hpk : (tx₁.ring π₁).pk = (tx₂.ring π₂).pk)
    (hHp : Hp (a, (tx₁.ring π₁).pk) ≠ 0)
    (x₁ x₂ z₁ z₂ uK₁ uK₂ uB₁ uB₂ : ZMod q)
    (sK₁ sK₂ sB₁ sB₂ : Fin n → ZMod q) :
    mlsagLink (mlsagSign g h Hp Hc a tx₁ π₁ x₁ z₁ uK₁ uB₁ sK₁ sB₁)
      (mlsagSign g h Hp Hc a tx₂ π₂ x₂ z₂ uK₂ uB₂ sK₂ sB₂) ↔ x₁ = x₂ := by
  simp only [mlsagLink, mlsagSign, ← hpk]
  exact (smul_injective_of_ne_zero hHp).eq_iff

/-! ### Special-Soundness Extraction and Pigeonhole Double-Spend Prevention -/

/-- Witness scalar extracted from two Schnorr/Chaum-Pedersen equations sharing a commitment with
distinct challenges `c1 != c2`. -/
@[expose] public def mlsagExtractScalar (s₁ s₂ c₁ c₂ : ZMod q) : ZMod q :=
  (s₁ - s₂) * (c₂ - c₁)⁻¹

private theorem extract_of_eq [Fact q.Prime] {base target : G} {s₁ s₂ c₁ c₂ : ZMod q}
    (hne : c₁ ≠ c₂) (heq : s₁ • base + c₁ • target = s₂ • base + c₂ • target) :
    target = mlsagExtractScalar s₁ s₂ c₁ c₂ • base := by
  have hsub : (s₁ - s₂) • base = (c₂ - c₁) • target := by
    rw [sub_smul, sub_smul]
    exact eq_of_sub_eq_zero (by
      have h := sub_eq_zero.mpr heq
      rw [← h]
      abel)
  have hinv := congrArg ((c₂ - c₁)⁻¹ • ·) hsub
  rw [← mul_smul, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_smul,
    mul_comm] at hinv
  exact hinv.symm

/-- **Row-0 Chaum-Pedersen special soundness.** From matching `(L0, R0)` commitments with distinct
challenges `c1 != c2`, `mlsagExtractScalar` recovers `x` with `pk = x * g` and `I = x * hp`. -/
public theorem mlsagExtract_row0 [Fact q.Prime] {g hp pk I : G}
    {sK₁ sK₂ c₁ c₂ : ZMod q} (hne : c₁ ≠ c₂)
    (hL : sK₁ • g + c₁ • pk = sK₂ • g + c₂ • pk)
    (hR : sK₁ • hp + c₁ • I = sK₂ • hp + c₂ • I) :
    let x := mlsagExtractScalar sK₁ sK₂ c₁ c₂
    pk = x • g ∧ I = x • hp :=
  ⟨extract_of_eq hne hL, extract_of_eq hne hR⟩

/-- **Row-1 balance special soundness.** From matching `L1` commitments with distinct challenges
`c1 != c2`, `mlsagExtractScalar` recovers `z` with `diff = z * h`. -/
public theorem mlsagExtract_row1 [Fact q.Prime] {h diff : G}
    {sB₁ sB₂ c₁ c₂ : ZMod q} (hne : c₁ ≠ c₂)
    (hL : sB₁ • h + c₁ • diff = sB₂ • h + c₂ • diff) :
    diff = mlsagExtractScalar sB₁ sB₂ c₁ c₂ • h :=
  extract_of_eq hne hL

omit [NeZero n] in
/-- **Combined forked-balance DLOG extraction.** -/
public theorem mlsagExtract_balance_dlog [Fact q.Prime] {g h : G} (hg : g ≠ 0) {α : ZMod q}
    (hh : h = α • g) (tx : RingCTTx G M q n k) (i : Fin n)
    {sB₁ sB₂ c₁ c₂ : ZMod q} (hne : c₁ ≠ c₂)
    (hL : sB₁ • h + c₁ • balanceDiff g tx i = sB₂ • h + c₂ • balanceDiff g tx i)
    (vIn rIn : ZMod q) (vOut rOut : Fin k → ZMod q)
    (hIn : (tx.ring i).comm = pedersenCommit g h vIn rIn)
    (hOut : ∀ j, tx.outs j = pedersenCommit g h (vOut j) (rOut j))
    (hUnbal : vIn ≠ (∑ j, vOut j) + tx.fee) :
    extractBalanceDlog vIn (∑ j, vOut j) tx.fee rIn (∑ j, rOut j)
      (mlsagExtractScalar sB₁ sB₂ c₁ c₂) • g = h :=
  extractBalanceDlog_smul_eq hg hh tx i vIn rIn _ vOut rOut hIn hOut
    (mlsagExtract_row1 hne hL) hUnbal

/-- Two extracted spend witnesses for the same ring public key yield identical key images. -/
public theorem mlsag_keyImage_eq_of_extracted [Fact q.Prime] {g hp pk I₁ I₂ : G} (hg : g ≠ 0)
    {x₁ x₂ : ZMod q} (hpk₁ : pk = x₁ • g) (hpk₂ : pk = x₂ • g)
    (hI₁ : I₁ = x₁ • hp) (hI₂ : I₂ = x₂ • hp) :
    I₁ = I₂ := by
  have hx : x₁ = x₂ := smul_injective_of_ne_zero hg (hpk₁.symm.trans hpk₂)
  rw [hI₁, hI₂, hx]

omit [NeZero n] in
/-- **Pigeonhole double-spend prevention.** Any `n + 1` signatures each admitting an extracted
`(i, x)` witness against the same ring of size `n` (with `g != 0`) cannot carry pairwise distinct
key images. -/
public theorem mlsag_no_n_plus_one_distinct_keyImages [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (ring : Fin n → RingCTCoin G) (hp : Fin n → G)
    (sigs : Fin (n + 1) → RingCTSig Salt G q n)
    (hex : ∀ j, ∃ (i : Fin n) (x : ZMod q),
      (ring i).pk = x • g ∧ (sigs j).keyImage = x • hp i) :
    ¬ Function.Injective (fun j => (sigs j).keyImage) := by
  intro hinj
  choose idx x hpk hI using hex
  obtain ⟨j₁, j₂, hne, hidx⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  have hIeq : (sigs j₁).keyImage = (sigs j₂).keyImage :=
    mlsag_keyImage_eq_of_extracted hg (hpk j₁) (hidx ▸ hpk j₂) (hI j₁) (hidx ▸ hI j₂)
  exact hne (hinj hIeq)

/-! ### Oracle Verification Program and Query Bound -/

/-- Oracle program verifying a salted MLSAG signature by querying `H_p` and `H_c` at each of the
`n` ring positions (making at most `2 * n` queries). -/
@[expose] public def mlsagWalkOracle (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start : Fin n) (c0 : ZMod q) :
    ℕ → ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) (ZMod q)
  | 0 => pure c0
  | j + 1 => do
    let c ← mlsagWalkOracle g h e a tx I sK sB start c0 j
    let idx := start + (j : Fin n)
    let coin := tx.ring idx
    let hp ← ProbOracleComp.query (a, .inl coin.pk)
    let ctx : RingCTChalInput G M q n k :=
      ⟨tx, I, sK idx • g + c • coin.pk, sK idx • hp + c • I,
        sB idx • h + c • (coin.comm - totalOutComm g tx.outs tx.fee)⟩
    let raw ← ProbOracleComp.query (a, .inr ctx)
    pure (e raw)

/-- Oracle verification program for a salted MLSAG signature. -/
@[expose] public def mlsagVerifyProg [DecidableEq Salt] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) :
    ProbOracleComp (fun _ : RingCTDomain Salt G M q n k => G) Bool := do
  let cEnd ← mlsagWalkOracle g h e a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 n
  pure (decide (σ.salt = a ∧ cEnd = σ.c0))

/-- Running `mlsagWalkOracle` against a deterministic oracle table `H` computes `mlsagWalk`. -/
@[simp] public theorem run_mlsagWalkOracle (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start : Fin n) (c0 : ZMod q)
    (H : RingCTDomain Salt G M q n k → G) :
    ∀ j : ℕ,
      (mlsagWalkOracle g h e a tx I sK sB start c0 j).run (fun d => pure (H d)) =
        pure (mlsagWalk g h (hashToPoint H) (hashToChal e H) a tx I sK sB start c0 j)
  | 0 => rfl
  | j + 1 => by
    simp only [mlsagWalkOracle, mlsagWalk, mlsagStep, hashToPoint, hashToChal,
      run_bind, run_query, run_pure, pure_bind,
      run_mlsagWalkOracle g h e a tx I sK sB start c0 H j]

/-- Running `mlsagVerifyProg` against a deterministic oracle table `H` computes `mlsagVerify`. -/
@[simp] public theorem run_mlsagVerifyProg [DecidableEq Salt] (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) (H : RingCTDomain Salt G M q n k → G) :
    (mlsagVerifyProg g h e a tx σ).run (fun d => pure (H d)) =
      pure (mlsagVerify g h (hashToPoint H) (hashToChal e H) a tx σ) := by
  simp only [mlsagVerifyProg, mlsagVerify, run_bind, run_mlsagWalkOracle, run_pure, pure_bind]

/-- `mlsagWalkOracle` makes at most `2 * j` random-oracle queries. -/
public theorem isQueryBounded_mlsagWalkOracle (g h : G) (e : G ≃ ZMod q) (a : Salt)
    (tx : RingCTTx G M q n k) (I : G) (sK sB : Fin n → ZMod q) (start : Fin n) (c0 : ZMod q) :
    ∀ j : ℕ, (mlsagWalkOracle g h e a tx I sK sB start c0 j).IsQueryBounded (2 * j)
  | 0 => .pure c0 0
  | j + 1 => by
    refine ((isQueryBounded_mlsagWalkOracle g h e a tx I sK sB start c0 j).bind (m := 2)
      fun c => ?_).mono (by omega)
    refine ((IsQueryBounded.query _).bind (m := 1) fun hp => ?_).mono (by omega)
    exact (IsQueryBounded.query _).bind (m := 0) fun raw => .pure (e raw) 0

/-- `mlsagVerifyProg` makes at most `2 * n` random-oracle queries. -/
public theorem isQueryBounded_mlsagVerifyProg [DecidableEq Salt] (g h : G) (e : G ≃ ZMod q)
    (a : Salt) (tx : RingCTTx G M q n k) (σ : RingCTSig Salt G q n) :
    (mlsagVerifyProg g h e a tx σ).IsQueryBounded (2 * n) :=
  ((isQueryBounded_mlsagWalkOracle g h e a tx σ.keyImage σ.sKey σ.sBal 0 σ.c0 n).bind (m := 0)
    fun _ => .pure _ 0).mono (by omega)

end MLSAG

end Cslib.Crypto.AIROM.SaltedRingCT
