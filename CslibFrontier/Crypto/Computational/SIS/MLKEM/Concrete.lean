/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity
public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Probabilistic.Oracle.Time.Capture
import CslibFrontier.Computability.Probabilistic.Time
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete `(t, q, ε)` security of K-PKE (ML-KEM core)

This module establishes explicit concrete `(t, q, ε)` bounds (`Game.IndistinguishableWithin`)
for the word-level K-PKE schemes of ML-KEM:

* **Ideal-coin K-PKE (`kpke P`)**: IND-CPA security within `AdversaryWithinTime` against
  concrete `(t', ε_key)` `k × k` decision Module-LWE and `(t', ε_ct)` `(k + 1) × k` decision
  Module-LWE (`indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin`).
* **PRF-expanded K-PKE (`kpkePRF P F`)**: joint concrete `(t, q, ε)` IND-CPA security with
  query bounds `2 * k` (key generation) and `2 * k + 1` (encryption) against concrete
  `WithinTimeAndQueries` PRF security `ε_prf` and concrete Module-LWE security
  (`indCPAWithin_kpkePRF_of_concrete`).

All concrete security statements target `Game.IndistinguishableWithin` directly and certify every
reduction through halting `(ComputesInTimeOn, ComputesOracleInTimeOn)` witnesses.

Note on `#11120`: `Game.WithinTimeUpTo`, `Game.WithinTimeAndQueries`, and
`Encryption.AdversaryWithinTime` bound step counts (and query counts) per `κ` without bounding
finite control (`states` / `tapes`), so per-parameter `Negligible` schedules cannot recover
uniform `IsPPT` / `IsOraclePPT` hardness. These theorems serve as finite conditional transfers;
for uniform asymptotic `INDCPA` security, see `MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`
in `CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic` and
`MLKEM.indCPA_kpkePRF_of_decisionModuleLWEWith` in
`CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity`.

## Main definitions

* `Cslib.Crypto.MLKEM.mlweSampleLen`: bit-length upper bound on an encoded `m × d` decision
  Module-LWE sample over `ℤ_q[X]/(X^n + 1)`.
* `Cslib.Crypto.MLKEM.kpkePkLen`: bit-length upper bound on an encoded `kpke P` public-key word.

## Main results

* `Cslib.Crypto.MLKEM.indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin`: concrete IND-CPA
  bound for ideal-coin K-PKE.
* `Cslib.Crypto.MLKEM.indCPAWithin_kpkePRF_of_concrete`: joint concrete `(t, q, ε)` IND-CPA bound
  for PRF-expanded K-PKE.
-/

@[expose] public section

namespace Cslib.Crypto.MLKEM

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

/-! ### Bit-length bounds for encoded Module-LWE samples and K-PKE keys -/

/-- Bit-length upper bound for an encoded `m × d` Module-LWE sample over `ℤ_q[X]/(X^n + 1)`. -/
def mlweSampleLen (m d n q : ℕ) : ℕ :=
  2 * ((m * n) * (2 * ((d * n) * (2 * q.size + 1)) + 1)) + 1 + (m * n) * (2 * q.size + 1)

/-- Upper bound on the bit length of an encoded `kpke P` public key word. -/
def kpkePkLen (P : Params) : ℕ :=
  2 * (P.k * (2 * (P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)) + 1)) + 1 +
    P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)

private theorem length_encList_of_le {α : Type} (e : α ↪ List Bool) {m b : ℕ} {xs : List α}
    (hlen : xs.length ≤ m) (hx : ∀ x ∈ xs, (e x).length ≤ b) :
    (encList e xs).length ≤ m * (2 * b + 1) := by
  induction xs generalizing m with
  | nil => change ([] : List Bool).length ≤ m * (2 * b + 1); simp
  | cons x xs ih =>
    cases m with
    | zero => simp at hlen
    | succ m =>
      have hx0 : (e x).length ≤ b := hx x (by simp)
      have hxs : (encList e xs).length ≤ m * (2 * b + 1) :=
        ih (by simpa using hlen) (fun y hy => hx y (by simp [hy]))
      have hdel : (delimit (e x)).length = 2 * (e x).length + 1 := by simp
      have hcons : encList e (x :: xs) = delimit (e x) ++ encList e xs := rfl
      calc (encList e (x :: xs)).length
          = (delimit (e x)).length + (encList e xs).length := by
            rw [hcons, List.length_append]
        _ ≤ (2 * b + 1) + m * (2 * b + 1) := by omega
        _ = (m + 1) * (2 * b + 1) := by ring

private theorem length_encList_encNat_le {m d : ℕ} {xs : List ℕ}
    (hlen : xs.length ≤ m) (hx : ∀ x ∈ xs, x < 2 ^ d) :
    (encList encNat xs).length ≤ m * (2 * d + 1) :=
  length_encList_of_le encNat hlen fun x hxmem =>
    length_encNat_le_of_lt_two_pow (hx x hxmem)

private theorem length_encPolyVecResidues_le {k n d : ℕ} {v : List (List ℕ)}
    (hlen : v.length ≤ k) (hrow : ∀ p ∈ v, p.length ≤ n ∧ ∀ x ∈ p, x < 2 ^ d) :
    (encPolyVecResidues v).length ≤ k * (2 * (n * (2 * d + 1)) + 1) :=
  length_encList_of_le (encList encNat) hlen fun p hp =>
    length_encList_encNat_le (hrow p hp).1 (hrow p hp).2

/-- Every encoded Module-LWE sample `(A, b)` over `ZMod q` has bit length at most
`mlweSampleLen m d n q`. -/
theorem length_encodeSample_le {m d n q : ℕ} [NeZero q]
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q)) (b : Fin m → Fin n → ZMod q) :
    (ModuleLWE.encodeSample (A, b)).length ≤ mlweSampleLen m d n q := by
  have hlt : ∀ x : ZMod q, x.val < 2 ^ q.size := fun x =>
    (ZMod.val_lt x).trans (Nat.lt_size_self q)
  have hmat : (ModuleSIS.encodeMatrix A).length ≤
      (m * n) * (2 * ((d * n) * (2 * q.size + 1)) + 1) := by
    rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix]
    refine length_encList_of_le (encList encNat) List.length_ofFn.le fun row hrow => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hrow
    exact length_encList_encNat_le List.length_ofFn.le fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hx
      exact hlt _
  have hvec : (encList encNat (List.ofFn fun c => (flattenPolyVec b c).val)).length ≤
      (m * n) * (2 * q.size + 1) :=
    length_encList_encNat_le List.length_ofFn.le fun x hx => by
      obtain ⟨c, _, rfl⟩ := List.mem_ofFn.mp hx
      exact hlt _
  change (encProd encBits (encList encNat)
    (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val)).length ≤
    mlweSampleLen m d n q
  have hp : (encProd encBits (encList encNat)
      (ModuleSIS.encodeMatrix A, List.ofFn fun c => (flattenPolyVec b c).val)).length =
      2 * (ModuleSIS.encodeMatrix A).length + 1 +
        (encList encNat (List.ofFn fun c => (flattenPolyVec b c).val)).length := by
    enc_len
  rw [hp]; dsimp only [mlweSampleLen]; omega

/-- Every encoded `kpke P` public key `(A, b)` has bit length at most `kpkePkLen P`. -/
theorem length_encodePublicKey_le {P : Params} [NeZero P.q] (pk : PublicKey P) :
    (encodePublicKey pk).length ≤ kpkePkLen P := by
  have hlt : ∀ x : ZMod P.q, x.val < 2 ^ P.q.size := fun x =>
    (ZMod.val_lt x).trans (Nat.lt_size_self P.q)
  have hmat : (encMatrixResidues (matrixResidues pk.1)).length ≤
      P.k * (2 * (P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)) + 1) := by
    refine length_encList_of_le encPolyVecResidues (by simp [matrixResidues]) fun v hv => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hv
    refine length_encPolyVecResidues_le (by simp [polyVecResidues]) fun p hp => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨by simp [polyResidues], fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp hx; exact hlt _⟩
  have hvec : (encPolyVecResidues (polyVecResidues pk.2)).length ≤
      P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1) := by
    refine length_encPolyVecResidues_le (by simp [polyVecResidues]) fun p hp => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨by simp [polyResidues], fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp hx; exact hlt _⟩
  change (encProd encMatrixResidues encPolyVecResidues
    (matrixResidues pk.1, polyVecResidues pk.2)).length ≤ kpkePkLen P
  have hp : (encProd encMatrixResidues encPolyVecResidues
      (matrixResidues pk.1, polyVecResidues pk.2)).length =
      2 * (encMatrixResidues (matrixResidues pk.1)).length + 1 +
        (encPolyVecResidues (polyVecResidues pk.2)).length := by
    enc_len
  rw [hp]; dsimp only [kpkePkLen]; omega

/-- Every ciphertext in the support of `encodeCiphertext` (and hence `encDetWord`) has bit length
at most `ctLength P`. -/
theorem length_encodeCiphertext_le {P : Params} (ct : Ciphertext P) :
    (encodeCiphertext ct).length ≤ ctLength P := by
  have hlt₁ : ∀ p ∈ polyVecResidues ct.1,
      p.length ≤ P.n ∧ ∀ x ∈ p, x < 2 ^ P.du := fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨by simp [polyResidues], fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hx
      simpa using ZMod.val_lt (ct.1 i j)⟩
  have hc₁ : (encPolyVecResidues (polyVecResidues ct.1)).length ≤
      P.k * (2 * (P.n * (2 * P.du + 1)) + 1) :=
    length_encPolyVecResidues_le (by simp [polyVecResidues]) hlt₁
  have hc₂ : (encList encNat (polyResidues ct.2)).length ≤ P.n * (2 * P.dv + 1) :=
    length_encList_encNat_le (by simp [polyResidues]) fun x hx => by
      obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hx
      simpa using ZMod.val_lt (ct.2 j)
  change (encProd encPolyVecResidues (encList encNat)
    (polyVecResidues ct.1, polyResidues ct.2)).length ≤ ctLength P
  have hp : (encProd encPolyVecResidues (encList encNat)
      (polyVecResidues ct.1, polyResidues ct.2)).length =
      2 * (encPolyVecResidues (polyVecResidues ct.1)).length + 1 +
        (encList encNat (polyResidues ct.2)).length := by
    enc_len
  rw [hp]; dsimp only [ctLength]; omega

/-- Every public key produced by `keyGenWord P prec` has bit length at most `kpkePkLen P`. -/
theorem length_pk_of_mem_support_keyGenWord (P : Params) [NeZero P.q] (prec : ℕ)
    {pk sk : List Bool} (h : (pk, sk) ∈ (ProbComp.eval (keyGenWord P prec)).support) :
    pk.length ≤ kpkePkLen P := by
  rw [eval_keyGenWord] at h
  obtain ⟨A, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨s, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  obtain ⟨e, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  change (pk, sk) ∈ (PMF.pure _).support at h
  rw [PMF.mem_support_pure_iff] at h
  obtain rfl := congrArg Prod.fst h
  exact length_encodePublicKey_le _

/-- Every public key produced by `keyWords P (matrixResidues A) sBits eBits` has bit length at
most `kpkePkLen P`. -/
theorem length_keyWords_fst_le (P : Params) [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) (sBits eBits : List Bool) :
    (keyWords P (matrixResidues A) sBits eBits).1.length ≤ kpkePkLen P := by
  have hs_lt (bits : List Bool) : ∀ p ∈ cbdVecResidues P.k P.n P.q P.η₁ bits,
      p.length ≤ P.n ∧ ∀ x ∈ p, x < 2 ^ P.q.size := fun p hp => by
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp [cbdResidues, BitString.listRows], fun x hx => by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      have hpos : (0 : ℤ) < P.q := Nat.cast_pos.mpr (NeZero.pos P.q)
      have hnn : (0 : ℤ) ≤ cbdValue P.η₁ y % P.q := Int.emod_nonneg _ hpos.ne'
      exact ((Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos _ hpos)).trans (Nat.lt_size_self P.q)⟩
  have hpk_res : (publicKeyResidues P (matrixResidues A)
      (cbdVecResidues P.k P.n P.q P.η₁ sBits) (cbdVecResidues P.k P.n P.q P.η₁ eBits)).length ≤
        P.k ∧
      ∀ p ∈ publicKeyResidues P (matrixResidues A)
        (cbdVecResidues P.k P.n P.q P.η₁ sBits) (cbdVecResidues P.k P.n P.q P.η₁ eBits),
        p.length ≤ P.n ∧ ∀ x ∈ p, x < 2 ^ P.q.size := by
    refine ⟨by simp [publicKeyResidues], fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' : i < P.k := List.mem_range.mp hi
    have hei : (cbdVecResidues P.k P.n P.q P.η₁ eBits).length = P.k := by
      simp [cbdVecResidues, BitString.listRows]
    have hi'' : i < (cbdVecResidues P.k P.n P.q P.η₁ eBits).length := by omega
    have he_len : ((cbdVecResidues P.k P.n P.q P.η₁ eBits).getD i []).length ≤ P.n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'', Option.getD_some]
      exact (hs_lt eBits _ (List.getElem_mem hi'')).1
    refine ⟨?_, fun x hx => ?_⟩
    · simp only [addResidues, List.length_map, List.length_zip]
      exact (min_le_right _ _).trans he_len
    · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hx
      exact (Nat.mod_lt _ (NeZero.pos P.q)).trans (Nat.lt_size_self P.q)
  have hmat : (encMatrixResidues (matrixResidues A)).length ≤
      P.k * (2 * (P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)) + 1) := by
    refine length_encList_of_le encPolyVecResidues (by simp [matrixResidues]) fun v hv => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hv
    refine length_encPolyVecResidues_le (by simp [polyVecResidues]) fun p hp => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hp
    exact ⟨by simp [polyResidues], fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp hx
      exact (ZMod.val_lt _).trans (Nat.lt_size_self P.q)⟩
  have hvec := length_encPolyVecResidues_le hpk_res.1 hpk_res.2
  change (encProd encMatrixResidues encPolyVecResidues _).length ≤ kpkePkLen P
  have hp : (encProd encMatrixResidues encPolyVecResidues
      (matrixResidues A, publicKeyResidues P (matrixResidues A)
        (cbdVecResidues P.k P.n P.q P.η₁ sBits)
        (cbdVecResidues P.k P.n P.q P.η₁ eBits))).length =
      2 * (encMatrixResidues (matrixResidues A)).length + 1 +
        (encPolyVecResidues (publicKeyResidues P (matrixResidues A)
          (cbdVecResidues P.k P.n P.q P.η₁ sBits)
          (cbdVecResidues P.k P.n P.q P.η₁ eBits))).length := by enc_len
  rw [hp]; dsimp only [kpkePkLen]; omega

private theorem length_pk_keyWords_sampleMatrixResidues (P : Params) [NeZero P.q] (prec : ℕ)
    {matrix : List (List (List ℕ))}
    (hmem : matrix ∈ (ProbComp.eval (sampleMatrixResidues P prec)).support)
    (sBits eBits : List Bool) :
    (keyWords P matrix sBits eBits).1.length ≤ kpkePkLen P := by
  let L := P.k * (P.n * (2 * P.η₁))
  have hzero : List.replicate L false ∈ (ProbComp.eval (BitString.sampleList L)).support := by
    rw [BitString.eval_sampleList, BitString.uniformList, PMF.mem_support_map_iff]
    exact ⟨fun _ => false, by simp, by simp [List.ofFn_const]⟩
  have hkw : keyWords P matrix (List.replicate L false) (List.replicate L false) ∈
      (ProbComp.eval (keyGenWord P prec)).support := by
    rw [keyGenWord, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨matrix, hmem, ?_⟩
    simp only [L, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff]
    exact ⟨_, hzero, _, hzero, rfl⟩
  rw [eval_keyGenWord] at hkw
  obtain ⟨A, -, hkw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkw
  obtain ⟨s, -, hkw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkw
  obtain ⟨e, -, hkw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hkw
  change keyWords P matrix (List.replicate L false) (List.replicate L false) ∈
      (PMF.pure _).support at hkw
  rw [PMF.mem_support_pure_iff] at hkw
  have hpk : (keyWords P matrix (List.replicate L false) (List.replicate L false)).1 =
      encodePublicKey (P := P) (moduleLWEKeyGen A s e) := congrArg Prod.fst hkw
  have hmat : matrix = matrixResidues A := by
    change encPublicKeyResidues (matrix, _) = encPublicKeyResidues (matrixResidues A, _) at hpk
    exact (Prod.mk.inj (encPublicKeyResidues.injective hpk)).1
  exact hmat ▸ length_keyWords_fst_le P A sBits eBits

/-! ### Guarded word-level Module-LWE distinguishers and concrete timing -/

private noncomputable def mlweWordTailAux (P : ℕ → Params) (A : Encryption.WordAdversary) (b : Bool)
    (ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool))
    (p : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) : ProbComp Bool :=
  if (kpke P).IsMessagePair p.1.1.1 p.1.2 p.2.msg₀ p.2.msg₁ then do
    let ct ← ctOf p.1.1 (if b then p.2.msg₁ else p.2.msg₀)
    if ct.length ≤ ctLength (P p.1.1.1) then
      A.guess p.1.1.1 p.2.state ct
    else
      pure false
  else
    pure false

private def mlweSampleDecoder : Decoder (encProd encBits (encList encNat)) :=
  Decoder.pair Decoder.bits (Decoder.list Decoder.nat)

private def keySamplePublicKey (P : Params) (sample : List Bool) : List Bool :=
  let dec := mlweSampleDecoder.decode sample
  encPublicKeyResidues
    (ModuleLWE.entryResidues P.k P.k P.n ((Decoder.list (Decoder.list Decoder.nat)).decode dec.1),
      ModuleLWE.chunkResidues P.k P.n dec.2)

private def extendedSamplePublicKey (P : Params) (sample : List Bool) : List Bool :=
  let dec := mlweSampleDecoder.decode sample
  let rows := ModuleLWE.entryResidues (P.k + 1) P.k P.n
    ((Decoder.list (Decoder.list Decoder.nat)).decode dec.1)
  encPublicKeyResidues
    ((List.range P.k).map fun i => (List.range P.k).map fun j => (rows.getD (j + 1) []).getD i [],
      rows.getD 0 [])

private def extendedSampleCiphertext (P : Params) (sample m : List Bool) : List Bool :=
  let dec := mlweSampleDecoder.decode sample
  let flat := ModuleLWE.chunkResidues (P.k + 1) P.n dec.2
  encCiphertextResidues
    ((List.range P.k).map fun i => compressResidues P.q P.du (flat.getD (i + 1) []),
      compressResidues P.q P.dv (addResidues P.q (flat.getD 0 []) (messageResidues P.n P.q m)))

private theorem keySamplePublicKey_encodeSample {P : Params}
    (M : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q))
    (t : Fin P.k → Fin P.n → ZMod P.q) :
    keySamplePublicKey P (ModuleLWE.encodeSample (M, t)) = encodePublicKey (M, t) := by
  simp only [keySamplePublicKey, ModuleLWE.encodeSample, mlweSampleDecoder,
    Decoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  rfl

private theorem extendedSamplePublicKey_encodeSample {P : Params}
    (M : Matrix (Fin (P.k + 1)) (Fin P.k) (Fin P.n → ZMod P.q))
    (w : Fin (P.k + 1) → Fin P.n → ZMod P.q) :
    extendedSamplePublicKey P (ModuleLWE.encodeSample (M, w)) =
      encodePublicKey (unextendPublicKeyMatrix M) := by
  simp only [extendedSamplePublicKey, ModuleLWE.encodeSample, mlweSampleDecoder,
    Decoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix, encodePublicKey,
    unextendPublicKeyMatrix]
  congr 1; congr 1
  · refine List.ext_getElem (by simp [matrixResidues]) fun i h₁ _ => ?_
    have hi : i < P.k := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range, matrixResidues, List.getElem_ofFn,
      polyVecResidues]
    refine List.ext_getElem (by simp) fun j h₂ _ => ?_
    have hj : j < P.k := by simpa using h₂
    simp [hj, hi, Matrix.transpose_apply]
  · simp [polyVecResidues]

private theorem extendedSampleCiphertext_encodeSample {P : Params} [NeZero P.q]
    (M : Matrix (Fin (P.k + 1)) (Fin P.k) (Fin P.n → ZMod P.q))
    (w : Fin (P.k + 1) → Fin P.n → ZMod P.q) (m : List Bool) :
    extendedSampleCiphertext P (ModuleLWE.encodeSample (M, w)) m =
      encodeCiphertext (compressCiphertext P
        (unextendCiphertext w + (0, messagePoly P fun i => m.getD i false))) := by
  simp only [extendedSampleCiphertext, ModuleLWE.encodeSample, mlweSampleDecoder,
    Decoder.decode_enc, ModuleLWE.chunkResidues_flattenPolyVec, encodeCiphertext,
    compressCiphertext, unextendCiphertext]
  congr 1; congr 1
  · refine List.ext_getElem (by simp [polyVecResidues]) fun i h₁ _ => ?_
    have hi : i < P.k := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range, polyVecResidues, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.succ_lt_succ hi, ↓reduceDIte,
      Option.getD_some, Pi.add_apply, Prod.fst_add, Pi.zero_apply,
      add_zero, compressResidues_polyResidues]
    rfl
  · have h0 : w ⟨0, Nat.zero_lt_succ P.k⟩ = w 0 := rfl
    simp only [polyVecResidues, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Nat.zero_lt_succ,
      ↓reduceDIte, Option.getD_some, h0, Prod.snd_add, messageResidues_eq,
      addResidues_polyResidues, compressResidues_polyResidues]

private theorem computableInPolyTime_kpkePkLen {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams) :
    ComputableInPolyTime (fun x => kpkePkLen (P x)) input encUnary := by
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hqs : ComputableInPolyTime (fun x => (P x).q.size) input encUnary :=
    ComputableInPolyTime.binary_size.comp (by fun_prop)
  unfold kpkePkLen
  fun_prop

private theorem computableInPolyTime_keySamplePublicKey {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams)
    {s : α → List Bool} (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => keySamplePublicKey (P a) (s a)) input encBits := by
  dsimp only [keySamplePublicKey]
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have hdec := mlweSampleDecoder.computableInPolyTime.comp hs
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec.fst'
  exact ((ComputableInPolyTime.entryResidues hk hk hn hrows).prod
    (ComputableInPolyTime.chunkResidues hk hn hdec.snd')).encoding_comp
      (output := encPublicKeyResidues)

private theorem computableInPolyTime_extendedSamplePublicKey {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams)
    {s : α → List Bool} (hs : ComputableInPolyTime s input encBits) :
    ComputableInPolyTime (fun a => extendedSamplePublicKey (P a) (s a)) input encBits := by
  dsimp only [extendedSamplePublicKey]
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have hk1 : ComputableInPolyTime (fun x => (P x).k + 1) input encUnary := by fun_prop
  have hdec := mlweSampleDecoder.computableInPolyTime.comp hs
  have hrows := ComputableInPolyTime.entryResidues hk1 hk hn
    ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec.fst')
  let entry (x : α) (i j : ℕ) :=
    ((ModuleLWE.entryResidues ((P x).k + 1) (P x).k (P x).n
      ((Decoder.list (Decoder.list Decoder.nat)).decode
        (mlweSampleDecoder.decode (s x)).1)).getD (j + 1) []).getD i []
  have hentry : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => entry p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput (hrows.comp (by fun_prop)) (by fun_prop) [])
      (by fun_prop) []
  have hmat : ComputableInPolyTime
      (fun x => (List.range (P x).k).map fun i => (List.range (P x).k).map (entry x i))
      input encMatrixResidues :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
      (ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (hk.comp (by fun_prop)))
        hentry)
  exact (hmat.prod (ComputableInPolyTime.listGetDWithInput hrows
    (ComputableInPolyTime.const 0) [])).encoding_comp (output := encPublicKeyResidues)

private theorem computableInPolyTime_extendedSampleCiphertext {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams)
    {s m : α → List Bool} (hs : ComputableInPolyTime s input encBits)
    (hm : ComputableInPolyTime m input encBits) :
    ComputableInPolyTime (fun a => extendedSampleCiphertext (P a) (s a) (m a)) input encBits := by
  dsimp only [extendedSampleCiphertext]
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hq : ComputableInPolyTime (fun x => (P x).q) input encNat := by fun_prop
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have hk1 : ComputableInPolyTime (fun x => (P x).k + 1) input encUnary := by fun_prop
  have hdu : ComputableInPolyTime (fun x => (P x).du) input encUnary := by fun_prop
  have hdv : ComputableInPolyTime (fun x => (P x).dv) input encUnary := by fun_prop
  have hflat := ComputableInPolyTime.chunkResidues hk1 hn
    (mlweSampleDecoder.computableInPolyTime.comp hs).snd'
  have hc1 : ComputableInPolyTime (fun a => (List.range (P a).k).map fun i =>
      compressResidues (P a).q (P a).du ((ModuleLWE.chunkResidues ((P a).k + 1) (P a).n
        (mlweSampleDecoder.decode (s a)).2).getD (i + 1) [])) input encPolyVecResidues :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hk)
      (ComputableInPolyTime.compressResidues (hq.comp (by fun_prop)) (hdu.comp (by fun_prop))
        (ComputableInPolyTime.listGetDWithInput (hflat.comp (by fun_prop)) (by fun_prop) []))
  have hc2 : ComputableInPolyTime (fun a => compressResidues (P a).q (P a).dv
      (addResidues (P a).q ((ModuleLWE.chunkResidues ((P a).k + 1) (P a).n
        (mlweSampleDecoder.decode (s a)).2).getD 0 [])
        (messageResidues (P a).n (P a).q (m a)))) input (encList encNat) :=
    ComputableInPolyTime.compressResidues hq hdv
      (ComputableInPolyTime.addResidues hq
        (ComputableInPolyTime.listGetDWithInput hflat (ComputableInPolyTime.const 0) [])
        (ComputableInPolyTime.messageResidues hn hq hm))
  exact (hc1.prod hc2).encoding_comp (output := encCiphertextResidues)

private noncomputable def concreteWordAdversary (P : ℕ → Params) (A : Encryption.WordAdversary)
    (κ : ℕ) : CpaAdversary (P κ) (Option (List Bool)) where
  choose pk := do
    let pkW := encodePublicKey pk
    let choice ← A.choose κ pkW
    let pair : MessagePair (Fin (P κ).n → Bool) :=
      ⟨fun i => (Encryption.ChoiceOut.msg₀ choice).getD i false,
       fun i => (Encryption.ChoiceOut.msg₁ choice).getD i false⟩
    if (kpke P).IsMessagePair κ pkW (Encryption.ChoiceOut.msg₀ choice)
        (Encryption.ChoiceOut.msg₁ choice) then
      return (pair, some (Encryption.ChoiceOut.state choice))
    else
      return (pair, none)
  guess st ct := match st with
    | some s => A.guess κ s (encodeCiphertext ct)
    | none => pure false

private noncomputable def concreteKeyReduction (P : ℕ → Params) (A : Encryption.WordAdversary)
    (b : Bool) : Crypto.Distinguisher := fun κ w =>
  let pk := keySamplePublicKey (P κ) w
  if pk.length ≤ kpkePkLen (P κ) then do
    let choice ← A.choose κ pk
    mlweWordTailAux P A b (fun x msg => do
      let coins ← BitString.sampleList (coinLength (P x.1))
      return encDetWord (P x.1) (keySamplePublicKey (P x.1) x.2) msg coins)
      (((κ, w), pk), choice)
  else
    pure false

private noncomputable def concreteCiphertextReduction (P : ℕ → Params)
    (A : Encryption.WordAdversary) (b : Bool) : Crypto.Distinguisher := fun κ w =>
  let pk := extendedSamplePublicKey (P κ) w
  if pk.length ≤ kpkePkLen (P κ) then do
    let choice ← A.choose κ pk
    mlweWordTailAux P A b (fun x msg => pure (extendedSampleCiphertext (P x.1) x.2 msg))
      (((κ, w), pk), choice)
  else
    pure false

private theorem eval_concreteKeyReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ)
    (M : Matrix (Fin (P κ).k) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q))
    (t : Fin (P κ).k → Fin (P κ).n → ZMod (P κ).q) :
    ProbComp.eval (concreteKeyReduction P A b κ (ModuleLWE.encodeSample (M, t))) =
      ProbComp.eval (mlweKeyReduction (P κ) (concreteWordAdversary P A κ) b M t) := by
  have hpk : (encodePublicKey (M, t)).length ≤ kpkePkLen (P κ) := length_encodePublicKey_le _
  simp only [concreteKeyReduction, mlweKeyReduction, concreteWordAdversary,
    keySamplePublicKey_encodeSample, hpk, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey (M, t))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
  · simp only [mlweWordTailAux, hv, ↓reduceIte, keySamplePublicKey_encodeSample,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
    have hdet (msg : List Bool) :
        ((ProbComp.eval (BitString.sampleList (coinLength (P κ)))).bind fun a =>
          PMF.pure (encDetWord (P κ) (encodePublicKey (M, t)) msg a)) =
        (ProbComp.eval (sampleCoins (P κ))).map fun coins =>
          encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins) :=
      (PMF.bind_pure_comp (encDetWord (P κ) (encodePublicKey (M, t)) msg)
        (ProbComp.eval (BitString.sampleList (coinLength (P κ))))).trans
        (by
          simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure_comp,
            Function.comp_def] using eval_encDetWord_sampleList (P κ) (M, t) msg)
    cases b
    · simp only [MessagePair.select_false, Bool.false_eq_true, ↓reduceIte]
      rw [hdet, PMF.bind_map]
      refine congrArg _ (funext fun coins => ?_)
      simp only [Function.comp_apply, length_encodeCiphertext_le, ↓reduceIte]
    · simp only [MessagePair.select_true, ↓reduceIte]
      rw [hdet, PMF.bind_map]
      refine congrArg _ (funext fun coins => ?_)
      simp only [Function.comp_apply, length_encodeCiphertext_le, ↓reduceIte]
  · simp [mlweWordTailAux, hv, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]

private theorem eval_concreteCiphertextReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ)
    (M : Matrix (Fin ((P κ).k + 1)) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q))
    (w : Fin ((P κ).k + 1) → Fin (P κ).n → ZMod (P κ).q) :
    ProbComp.eval (concreteCiphertextReduction P A b κ (ModuleLWE.encodeSample (M, w))) =
      ProbComp.eval (mlweReduction (P κ) (concreteWordAdversary P A κ) b M w) := by
  have hpk : (encodePublicKey (unextendPublicKeyMatrix M)).length ≤ kpkePkLen (P κ) :=
    length_encodePublicKey_le _
  simp only [concreteCiphertextReduction, mlweReduction, concreteWordAdversary,
    extendedSamplePublicKey_encodeSample, hpk, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey (unextendPublicKeyMatrix M))
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
  · simp only [mlweWordTailAux, hv, ↓reduceIte, extendedSampleCiphertext_encodeSample,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      length_encodeCiphertext_le, ↓reduceIte]
    cases b <;> rfl
  · simp [mlweWordTailAux, hv, ProbComp.eval_pure, PMF.pure_bind]

private theorem cpaExperiment_concreteWordAdversary_eq (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (κ : ℕ) (b : Bool) :
    let test (pk : List Bool) : Game := ProbComp.eval do
      let choice ← A.choose κ pk
      if (kpke P).IsMessagePair κ pk (Encryption.ChoiceOut.msg₀ choice)
          (Encryption.ChoiceOut.msg₁ choice) then
        let coins ← BitString.sampleList (coinLength (P κ))
        A.guess κ (Encryption.ChoiceOut.state choice)
          (encDetWord (P κ) pk (if b then Encryption.ChoiceOut.msg₁ choice
            else Encryption.ChoiceOut.msg₀ choice) coins)
      else pure false
    ProbComp.eval ((Protocols.ExplicitCoinPKE.toPKE
        (toExplicitCoinPKE (P κ))).cpaExperiment (fun _ _ _ => true)
        (concreteWordAdversary P A κ) b) =
      ((ProbComp.eval (keyGen (P κ))).map fun keys => encodePublicKey keys.1).bind test := by
  intro test
  rw [PKE.eval_cpaExperiment, Game.withSetup, PMF.bind_map, PMF.bind_map]
  refine congrArg _ (funext fun keys => ?_)
  simp only [Function.comp_apply, eval_lrExperiment, ite_true, concreteWordAdversary,
    Protocols.ExplicitCoinPKE.toPKE, Protocols.ExplicitCoinPKE.encrypt, toExplicitCoinPKE,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, test]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey keys.1)
      (Encryption.ChoiceOut.msg₀ choice) (Encryption.ChoiceOut.msg₁ choice)
  · have hmsg (msg : List Bool) :
        ((ProbComp.eval (sampleCoins (P κ))).bind fun a => ProbComp.eval (A.guess κ
          (Encryption.ChoiceOut.state choice)
          (encodeCiphertext (encrypt (P κ) keys.1 (fun i => msg.getD i false) a)))) =
        ProbComp.eval (do
          let coins ← BitString.sampleList (coinLength (P κ))
          A.guess κ (Encryption.ChoiceOut.state choice)
            (encDetWord (P κ) (encodePublicKey keys.1) msg coins)) := by
      have hrew :
          ((ProbComp.eval (sampleCoins (P κ))).bind fun a =>
            ProbComp.eval (A.guess κ (Encryption.ChoiceOut.state choice)
              (encodeCiphertext (encrypt (P κ) keys.1 (fun i => msg.getD i false) a)))) =
          ((ProbComp.eval (sampleCoins (P κ))).map (fun coins =>
            encodeCiphertext (encrypt (P κ) keys.1 (fun i => msg.getD i false) coins))).bind
            (fun ct => ProbComp.eval (A.guess κ (Encryption.ChoiceOut.state choice) ct)) :=
        (PMF.bind_map (ProbComp.eval (sampleCoins (P κ)))
          (fun coins => encodeCiphertext (encrypt (P κ) keys.1 (fun i => msg.getD i false) coins))
          (fun ct => ProbComp.eval (A.guess κ (Encryption.ChoiceOut.state choice) ct))).symm
      rw [hrew, ← eval_encDetWord_sampleList (P κ) keys.1 msg]
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    cases b
    · simpa only [hv, ↓reduceIte, Bool.false_eq_true, MessagePair.select_false,
        ProbComp.eval_pure, PMF.pure_bind] using hmsg (Encryption.ChoiceOut.msg₀ choice)
    · simpa only [hv, ↓reduceIte, MessagePair.select_true, ProbComp.eval_pure,
        PMF.pure_bind] using hmsg (Encryption.ChoiceOut.msg₁ choice)
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_const]

private theorem advantage_gameOn_cpa_bit_le (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (κ : ℕ) (b : Bool) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
        (kpke P).encrypt A b κ))
      (ProbComp.eval ((Protocols.ExplicitCoinPKE.toPKE (toExplicitCoinPKE (P κ))).cpaExperiment
        (fun _ _ _ => true) (concreteWordAdversary P A κ) b)) ≤
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ := by
  let test (pk : List Bool) : Game := ProbComp.eval do
    let choice ← A.choose κ pk
    if (kpke P).IsMessagePair κ pk (Encryption.ChoiceOut.msg₀ choice)
        (Encryption.ChoiceOut.msg₁ choice) then
      let coins ← BitString.sampleList (coinLength (P κ))
      A.guess κ (Encryption.ChoiceOut.state choice)
        (encDetWord (P κ) pk (if b then Encryption.ChoiceOut.msg₁ choice
          else Encryption.ChoiceOut.msg₀ choice) coins)
    else pure false
  have h1 : ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
      (kpke P).encrypt A b κ) = ((ProbComp.eval (keyGenWord (P κ) κ)).map Prod.fst).bind test := by
    simp only [Encryption.gameOn, Protocols.FujisakiOkamoto.WordPKE.encrypt, ProbComp.eval_bind,
      PMF.bind_map, show (kpke P).keyGen κ = keyGenWord (P κ) κ from rfl, test]
    refine congrArg _ (funext fun keys => congrArg _ (funext fun choice => ?_))
    by_cases hv : (kpke P).IsMessagePair κ keys.1 (Encryption.ChoiceOut.msg₀ choice)
        (Encryption.ChoiceOut.msg₁ choice)
    · simp only [hv, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
        PMF.pure_bind]
      cases b <;> rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  have h2 := cpaExperiment_concreteWordAdversary_eq P A κ b
  have hcl : CloseTo ((ProbComp.eval (keyGen (P κ))).map fun keys => encodePublicKey keys.1)
      ((ProbComp.eval (keyGenWord (P κ) κ)).map Prod.fst)
      ↑(((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ) := by
    simpa [ENNReal.coe_div (by positivity : (2 ^ κ : ℝ≥0) ≠ 0)] using closeTo_keyGenWord (P κ) κ
  rw [h1, h2, Game.advantage_comm]
  exact Game.closeTo_iff_forall_advantage_bind_le.mp hcl test

private theorem advantage_gameOn_concrete_le (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (κ : ℕ) :
    Encryption.advantage (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
        (kpke P).encrypt A) κ ≤
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
        ((ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (mlweKeyReduction (P κ) (concreteWordAdversary P A κ) false) +
          ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
            (mlweReduction (P κ) (concreteWordAdversary P A κ) false)) +
         (ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (mlweKeyReduction (P κ) (concreteWordAdversary P A κ) true) +
          ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
            (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
            (mlweReduction (P κ) (concreteWordAdversary P A κ) true))) +
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ := by
  let g0 := ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
    (kpke P).encrypt A false κ)
  let g1 := ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
    (kpke P).encrypt A true κ)
  let e0 := ProbComp.eval ((Protocols.ExplicitCoinPKE.toPKE
    (toExplicitCoinPKE (P κ))).cpaExperiment (fun _ _ _ => true)
    (concreteWordAdversary P A κ) false)
  let e1 := ProbComp.eval ((Protocols.ExplicitCoinPKE.toPKE
    (toExplicitCoinPKE (P κ))).cpaExperiment (fun _ _ _ => true)
    (concreteWordAdversary P A κ) true)
  have h0 : Game.advantage g0 e0 ≤ ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ :=
    advantage_gameOn_cpa_bit_le P A κ false
  have h1 : Game.advantage e1 g1 ≤ ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ := by
    rw [Game.advantage_comm]
    exact advantage_gameOn_cpa_bit_le P A κ true
  have htri : Encryption.advantage (Encryption.gameOn (kpke P).IsMessagePair (kpke P).keyGen
      (kpke P).encrypt A) κ ≤
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
        (toExplicitCoinPKE (P κ)).cpaAdvantage (concreteWordAdversary P A κ) +
      ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ := by
    have ht12 := (Game.advantage_triangle g0 e0 g1).trans
      (add_le_add le_rfl (Game.advantage_triangle e0 e1 g1))
    calc Game.advantage g0 g1
        ≤ ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
            (Game.advantage e0 e1 + ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ) :=
          ht12.trans (add_le_add h0 (add_le_add le_rfl h1))
      _ = ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
            (toExplicitCoinPKE (P κ)).cpaAdvantage (concreteWordAdversary P A κ) +
            ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ := by
          rw [add_assoc]; rfl
  exact htri.trans (add_le_add
    (add_le_add le_rfl (cpaAdvantage_le (P κ) (concreteWordAdversary P A κ))) le_rfl)

private def boolNotTM : Turing.MultiTapeTM 0 Bool Unit :=
  Turing.MultiTapeTM.ofTr () fun _ sym _ =>
    { inputTape := 0, workTapes := Fin.elim0, output := some (!(sym.getD false)), state := none }

private theorem boolNot_timeAndSpace :
    ComputableInTimeAndSpace Bool.not encBool encBool (fun _ => 1) (fun _ => 0) := by
  refine ⟨0, Unit, inferInstance, boolNotTM, fun b => ?_⟩
  have h1 : boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1 =
      { boolNotTM.initCfg (encBool b) with state := none, output := encBool (!b) } := by
    change boolNotTM.step (boolNotTM.initCfg (encBool b)) = _
    have hsym : (boolNotTM.initCfg (encBool b)).inputSymbol = some b := by
      rw [Turing.Cfg.inputSymbol_eq_inputAt]
      cases b <;> rfl
    rw [Turing.MultiTapeTM.step_of_state
      (show (boolNotTM.initCfg (encBool b)).state = some () from rfl)]
    rw [hsym]
    simp only [boolNotTM, Turing.MultiTapeTM.tr_ofTr]
    cases b <;> tm_step [encBool_apply]
  have hhalt : (boolNotTM.runFrom (boolNotTM.initCfg (encBool b)) 1).Halted := by
    rw [h1]
  have htime : boolNotTM.RunsInTime (encBool b) 1 :=
    Turing.MultiTapeTM.runsInTime_iff_halted.mpr hhalt
  exact ⟨⟨1, hhalt, by rw [h1]⟩, htime, by simp⟩

private theorem encChoiceOut_state_length_le_bits (c : Encryption.ChoiceOut (List Bool)) :
    (Encryption.ChoiceOut.state c).length ≤ (Encryption.encChoiceOut encBits c).length := by
  simp only [Encryption.encChoiceOut, Encryption.ChoiceOut.state, encProd_apply,
    List.length_append, length_delimit, encBits_apply]
  omega

private theorem encChoiceOut_msg₀_length_le_bits (c : Encryption.ChoiceOut (List Bool)) :
    (Encryption.ChoiceOut.msg₀ c).length ≤ (Encryption.encChoiceOut encBits c).length := by
  simp only [Encryption.encChoiceOut, Encryption.ChoiceOut.msg₀, Encryption.ChoiceOut.msgs,
    encProd_apply, List.length_append, length_delimit, encBits_apply]
  omega

private theorem encChoiceOut_msg₁_length_le_bits (c : Encryption.ChoiceOut (List Bool)) :
    (Encryption.ChoiceOut.msg₁ c).length ≤ (Encryption.encChoiceOut encBits c).length := by
  simp only [Encryption.encChoiceOut, Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.msgs,
    encProd_apply, List.length_append, length_delimit, encBits_apply]
  omega

private theorem mul_pow_le_scale {B e D d x K c : ℕ} (hB : 1 ≤ B) (heD : e * d ≤ D)
    (hx : x ≤ K * B ^ e) : c * x ^ d ≤ c * K ^ d * B ^ D := by
  calc c * x ^ d ≤ c * (K * B ^ e) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hx d)
    _ = c * K ^ d * B ^ (e * d) := by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc]
    _ ≤ c * K ^ d * B ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB heD)

private theorem mul_pow_le_lin {B D d x K c : ℕ} (hB : 1 ≤ B) (hd : d ≤ D)
    (hx : x ≤ K * B) : c * x ^ d ≤ c * K ^ d * B ^ D :=
  mul_pow_le_scale (e := 1) hB (by simpa using hd) (by simpa using hx)

private theorem tailAux_Ic_le (cE dE cM dM κ lw lpk lch t2M : ℕ) :
    let I0 := 4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3
    let B := κ + lw + lpk + lch + t2M + 1
    let e := 1 + max dM dE
    2 * I0 + 1 + (2 * (cM * (I0 + 1) ^ dM) + cE * (κ + lw + lch + 2) ^ dE + 4) + 1 ≤
      (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) * B ^ e := by
  intro I0 B e
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hBe : B ≤ B ^ e := Nat.le_self_pow (by dsimp only [e]; omega) B
  have hI0 : I0 + 1 ≤ 11 * B := by dsimp only [I0, B]; omega
  have hM : cM * (I0 + 1) ^ dM ≤ cM * 11 ^ dM * B ^ e :=
    mul_pow_le_lin hB (by dsimp only [e]; omega) hI0
  have hE : cE * (κ + lw + lch + 2) ^ dE ≤ cE * 4 ^ dE * B ^ e :=
    mul_pow_le_lin hB (by dsimp only [e]; omega) (by dsimp only [B]; omega)
  have hlin : 2 * I0 + 6 ≤ 30 * B ^ e :=
    (by dsimp only [I0, B]; omega : _ ≤ 30 * B).trans (Nat.mul_le_mul_left 30 hBe)
  calc _ = (2 * I0 + 6) + 2 * (cM * (I0 + 1) ^ dM) + cE * (κ + lw + lch + 2) ^ dE := by ring
    _ ≤ 30 * B ^ e + 2 * (cM * 11 ^ dM * B ^ e) + cE * 4 ^ dE * B ^ e :=
        add_le_add (add_le_add hlin (Nat.mul_le_mul_left 2 hM)) hE
    _ = _ := by ring

private theorem tailAux_arith (cE dE cV dV cM dM cG dG cL dL κ lw lpk lch t2M : ℕ) :
    let I0 := 4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3
    let ctB := 2 * (cM * (I0 + 1) ^ dM) + cE * (κ + lw + lch + 2) ^ dE + 4
    let Ic := 2 * I0 + 1 + ctB
    26 * I0 + 4 * (cV * (I0 + 1) ^ dV) +
      (8 * ctB +
        (16 * (cL * (Ic + 1) ^ dL) + 8 * Ic + 32 * (cG * (Ic + 1) ^ dG) + 16 * t2M + 212)) + 29 ≤
      (2000 + 8 * cV * 11 ^ dV + 48 * cM * 11 ^ dM + 24 * cE * 4 ^ dE +
        16 * cL * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dL +
        32 * cG * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dG) *
        (κ + lw + lpk + lch + t2M + 1) ^
          (1 + max dV ((1 + max dM dE) * max dL (max dG 1))) := by
  let B := κ + lw + lpk + lch + t2M + 1
  let e := 1 + max dM dE
  let D := 1 + max dV (e * max dL (max dG 1))
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hI0 : 4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1 ≤ 11 * B := by dsimp only [B]; omega
  have heD : e ≤ D :=
    le_trans (Nat.le_mul_of_pos_right e (by omega : 0 < max dL (max dG 1)))
      (le_trans (le_max_right _ _) (Nat.le_add_left _ _))
  have hV : cV * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dV ≤ cV * 11 ^ dV * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) hI0
  have hM : cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM ≤ cM * 11 ^ dM * B ^ D :=
    mul_pow_le_lin hB (le_trans (by dsimp only [e]; omega) heD) hI0
  have hE : cE * (κ + lw + lch + 2) ^ dE ≤ cE * 4 ^ dE * B ^ D :=
    mul_pow_le_lin hB (le_trans (by dsimp only [e]; omega) heD) (by dsimp only [B]; omega)
  have hIc := tailAux_Ic_le cE dE cM dM κ lw lpk lch t2M
  have hL : cL * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 1 +
      (2 * (cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM) +
        cE * (κ + lw + lch + 2) ^ dE + 4) + 1) ^ dL ≤
      cL * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dL * B ^ D :=
    mul_pow_le_scale hB (le_trans (Nat.mul_le_mul_left e (le_max_left _ _))
      (le_trans (le_max_right _ _) (Nat.le_add_left _ _))) hIc
  have hG : cG * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 1 +
      (2 * (cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM) +
        cE * (κ + lw + lch + 2) ^ dE + 4) + 1) ^ dG ≤
      cG * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dG * B ^ D :=
    mul_pow_le_scale hB
      (le_trans (Nat.mul_le_mul_left e (le_trans (le_max_left _ _) (le_max_right _ _)))
        (le_trans (le_max_right _ _) (Nat.le_add_left _ _))) hIc
  have hB1 : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hlin : 26 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 8 * 4 +
      (8 * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 5) + 16 * t2M + 212) + 29 ≤
      2000 * B ^ D :=
    (by dsimp only [B]; omega : _ ≤ 2000 * B).trans (Nat.mul_le_mul_left 2000 hB1)
  have hV8 := (Nat.mul_le_mul_left 4 hV).trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8))
  have hM32 := (Nat.mul_le_mul_left 32 hM).trans (Nat.mul_le_mul_right _ (by decide : 32 ≤ 48))
  have hE16 := (Nat.mul_le_mul_left 16 hE).trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 24))
  have hL16 := Nat.mul_le_mul_left 16 hL
  have hG32 := Nat.mul_le_mul_left 32 hG
  dsimp only
  calc _ = (26 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 8 * 4 +
        (8 * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 5) + 16 * t2M + 212) + 29) +
      4 * (cV * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dV) +
      32 * (cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM) +
      16 * (cE * (κ + lw + lch + 2) ^ dE) +
      16 * (cL * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 1 +
        (2 * (cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM) +
          cE * (κ + lw + lch + 2) ^ dE + 4) + 1) ^ dL) +
      32 * (cG * (2 * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3) + 1 +
        (2 * (cM * (4 * (2 * κ + 1 + lw) + 2 * lpk + lch + 3 + 1) ^ dM) +
          cE * (κ + lw + lch + 2) ^ dE + 4) + 1) ^ dG) := by ring
    _ ≤ 2000 * B ^ D + 8 * (cV * 11 ^ dV * B ^ D) + 48 * (cM * 11 ^ dM * B ^ D) +
        24 * (cE * 4 ^ dE * B ^ D) +
        16 * (cL * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dL * B ^ D) +
        32 * (cG * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dG * B ^ D) :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hlin hV8) hM32) hE16) hL16)
          hG32
    _ = _ := by ring

private theorem computesInTimeOn_mlweWordTailAux_plumbing
    {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ∃ cV dV cM dM cG dG cL dL : ℕ,
      let J := encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)
      ComputableInTimeAndSpace
        (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) =>
          (kpke P).IsMessagePair y.1.1.1 y.1.2 y.2.msg₀ y.2.msg₁)
        J encBool (fun a => cV * ((J a).length + 1) ^ dV)
        (fun a => cV * ((J a).length + 1) ^ dV) ∧
      ComputableInTimeAndSpace
        (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) =>
          (y.1.1, if b then y.2.msg₁ else y.2.msg₀))
        J (encProd (encProd encUnary encBits) encBits) (fun a => cM * ((J a).length + 1) ^ dM)
        (fun a => cM * ((J a).length + 1) ^ dM) ∧
      ComputableInTimeAndSpace
        (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) ×
            List Bool =>
          (z.1.1.1.1, z.1.2.state, z.2.take (ctLength (P z.1.1.1.1))))
        (encProd J encBits) Encryption.encGuessInput
        (fun a => cG * (((encProd J encBits) a).length + 1) ^ dG)
        (fun a => cG * (((encProd J encBits) a).length + 1) ^ dG) ∧
      ComputableInTimeAndSpace
        (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) ×
            List Bool =>
          decide (z.2.length ≤ ctLength (P z.1.1.1.1)))
        (encProd J encBits) encBool
        (fun a => cL * (((encProd J encBits) a).length + 1) ^ dL)
        (fun a => cL * (((encProd J encBits) a).length + 1) ^ dL) := by
  let J := encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits)
  have hP0 := hP.comp (by polytime :
    ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) => y.1.1.1)
      J encUnary)
  have hvalid : ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) =>
        (kpke P).IsMessagePair y.1.1.1 y.1.2 (Encryption.ChoiceOut.msg₀ y.2)
          (Encryption.ChoiceOut.msg₁ y.2)) J encBool := by
    simp only [Protocols.FujisakiOkamoto.WordPKE.IsMessagePair, kpke]
    fun_prop
  have hm : ComputableInPolyTime
      (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) =>
        (y.1.1, if b then Encryption.ChoiceOut.msg₁ y.2 else Encryption.ChoiceOut.msg₀ y.2))
      J (encProd (encProd encUnary encBits) encBits) := by
    cases b <;> dsimp only [J] <;> fun_prop
  have hct : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        ctLength (P z.1.1.1.1)) (encProd J encBits) encUnary := by
    have := hP.comp (by polytime :
      ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
          z.1.1.1.1) (encProd J encBits) encUnary)
    unfold ctLength; fun_prop
  have hg : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        (z.1.1.1.1, Encryption.ChoiceOut.state z.1.2, z.2.take (ctLength (P z.1.1.1.1))))
      (encProd J encBits) Encryption.encGuessInput :=
    (by polytime : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        z.1.1.1.1) (encProd J encBits) encUnary).prod
      ((by polytime : ComputableInPolyTime
        (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
          Encryption.ChoiceOut.state z.1.2) (encProd J encBits) encBits).prod
        (ComputableInPolyTime.bitsTakeWithInput (by polytime) hct))
  have hl : ComputableInPolyTime
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        decide (z.2.length ≤ ctLength (P z.1.1.1.1))) (encProd J encBits) encBool := by
    have heq : (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) ×
        List Bool => decide (z.2.length ≤ ctLength (P z.1.1.1.1))) =
        (fun z => decide (z.2.length - ctLength (P z.1.1.1.1) = 0)) :=
      funext fun z => decide_eq_decide.mpr Nat.sub_eq_zero_iff_le.symm
    rw [heq]; fun_prop
  obtain ⟨cV, dV, hV⟩ := computableInPolyTime_exists_timeAndSpace hvalid
  obtain ⟨cM, dM, hM⟩ := computableInPolyTime_exists_timeAndSpace hm
  obtain ⟨cG, dG, hG⟩ := computableInPolyTime_exists_timeAndSpace hg
  obtain ⟨cL, dL, hL⟩ := computableInPolyTime_exists_timeAndSpace hl
  exact ⟨cV, dV, cM, dM, cG, dG, cL, dL, hV, hM, hG, hL⟩

private theorem computesInTimeOn_mlweWordTailAux_branch {P : ℕ → Params}
    {cG dG cL dL : ℕ} (adversary : Encryption.WordAdversary) (κ : ℕ) (r : ℕ × ℕ)
    (T₂ : ℕ → ℕ → ℕ → ℕ)
    (hT₂ : ∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLength (P κ), T₂ κ l₁ l₂ ≤ r.2)
    (hguess : ComputesInTimeOn Encryption.encGuessInput encBool
      (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => adversary.guess p.1 p.2.1 p.2.2))
    (hG : ComputableInTimeAndSpace
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        (z.1.1.1.1, Encryption.ChoiceOut.state z.1.2, z.2.take (ctLength (P z.1.1.1.1))))
      (encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits)
      Encryption.encGuessInput
      (fun a => cG * (((encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits) a).length + 1) ^ dG)
      (fun a => cG * (((encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits) a).length + 1) ^ dG))
    (hL : ComputableInTimeAndSpace
      (fun z : (((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        decide (z.2.length ≤ ctLength (P z.1.1.1.1)))
      (encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits)
      encBool
      (fun a => cL * (((encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits) a).length + 1) ^ dL)
      (fun a => cL * (((encProd (encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) encBits) a).length + 1) ^ dL)) :
    let J := encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits)
    ComputesInTimeOn (encProd J encBits) encBool
      (fun q => 4 * (cL * (((encProd J encBits) q).length + 1) ^ dL) +
        2 * (encProd J encBits q).length +
        8 * (cG * (((encProd J encBits) q).length + 1) ^ dG) +
        4 * (if q.1.1.1.1 = κ ∧ (Encryption.encChoiceOut encBits q.1.2).length ≤ r.1
          then r.2 else Encryption.mono2D (T₂ q.1.1.1.1)
            (Encryption.encChoiceOut encBits q.1.2).length (ctLength (P q.1.1.1.1))) + 45)
      (fun q => if q.2.length ≤ ctLength (P q.1.1.1.1) then
        adversary.guess q.1.1.1.1 (Encryption.ChoiceOut.state q.1.2) q.2 else pure false) := by
  let J := encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits)
  let t2M (p : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) : ℕ :=
    if p.1.1.1 = κ ∧ (Encryption.encChoiceOut encBits p.2).length ≤ r.1
      then r.2 else Encryption.mono2D (T₂ p.1.1.1) (Encryption.encChoiceOut encBits p.2).length
        (ctLength (P p.1.1.1))
  have hGuess : ComputesInTimeOn (encProd J encBits) encBool
      (fun q => 2 * (cG * (((encProd J encBits) q).length + 1) ^ dG) + t2M q.1 + 4)
      (fun q => adversary.guess q.1.1.1.1 (Encryption.ChoiceOut.state q.1.2)
        (q.2.take (ctLength (P q.1.1.1.1)))) :=
    (hguess.preprocess hG).mono fun q => by
      have hst := encChoiceOut_state_length_le_bits q.1.2
      have htk : (q.2.take (ctLength (P q.1.1.1.1))).length ≤ ctLength (P q.1.1.1.1) :=
        List.length_take_le _ _
      have ht2 : T₂ q.1.1.1.1 (Encryption.ChoiceOut.state q.1.2).length
          (q.2.take (ctLength (P q.1.1.1.1))).length ≤ t2M q.1 := by
        dsimp only [t2M]
        by_cases hκ : q.1.1.1.1 = κ ∧ (Encryption.encChoiceOut encBits q.1.2).length ≤ r.1
        · rcases hκ with ⟨rfl, hch⟩
          simp only [hch, and_self, ite_true]
          exact hT₂ _ (hst.trans hch) _ htk
        · simp only [hκ, ite_false]
          exact (Encryption.le_mono2D (T₂ q.1.1.1.1) _ _).trans
            (Encryption.mono2D_mono (T₂ q.1.1.1.1) hst htk)
      exact Nat.add_le_add_right (Nat.add_le_add_left ht2 _) 4
  exact ((Encryption.computesInTimeOn_condFalse hL hGuess boolNot_timeAndSpace).mono
    (fun q => by dsimp only [J, t2M]; omega)).congr fun q => by
      by_cases hq : q.2.length ≤ ctLength (P q.1.1.1.1)
      · simp [hq, List.take_of_length_le hq]
      · simp [hq]

private theorem computesInTimeOn_mlweWordTailAux_enc (b : Bool)
    {ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool)} {cE dE cM dM : ℕ}
    (hctOf : ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q => cE * (q.1.1 + q.1.2.length + q.2.length + 2) ^ dE)
      (fun q => ctOf q.1 q.2))
    (hM : ComputableInTimeAndSpace
      (fun y : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool) =>
        (y.1.1, if b then Encryption.ChoiceOut.msg₁ y.2 else Encryption.ChoiceOut.msg₀ y.2))
      (encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits))
      (encProd (encProd encUnary encBits) encBits)
      (fun a => cM * (((encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) a).length + 1) ^ dM)
      (fun a => cM * (((encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) a).length + 1) ^ dM)) :
    ComputesInTimeOn
      (encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits))
      encBits
      (fun p => 2 * (cM * (((encProd (encProd (encProd encUnary encBits) encBits)
        (Encryption.encChoiceOut encBits)) p).length + 1) ^ dM) +
        cE * (p.1.1.1 + p.1.1.2.length + (Encryption.encChoiceOut encBits p.2).length + 2) ^ dE + 4)
      (fun p => ctOf p.1.1
        (if b then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2)) := by
  refine (hctOf.preprocess hM).mono fun p => ?_
  have hm :
      (if b then Encryption.ChoiceOut.msg₁ p.2 else Encryption.ChoiceOut.msg₀ p.2).length ≤
        (Encryption.encChoiceOut encBits p.2).length := by
    cases b
    · exact encChoiceOut_msg₀_length_le_bits _
    · exact encChoiceOut_msg₁_length_le_bits _
  gcongr

private theorem computesInTimeOn_mlweWordTailAux {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool)
    {ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool)} {cE dE : ℕ}
    (hctOf : ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q => cE * (q.1.1 + q.1.2.length + q.2.length + 2) ^ dE)
      (fun q => ctOf q.1 q.2)) :
    ∃ cT dT : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (adversary : Encryption.WordAdversary)
        (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLength (P κ), T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length)
          (fun p => adversary.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn
          (encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits))
          encBool
          (fun p =>
            let chL := (Encryption.encChoiceOut encBits p.2).length
            let t2M := if p.1.1.1 = κ ∧ chL ≤ r.1
              then r.2 else Encryption.mono2D (T₂ p.1.1.1) chL (ctLength (P p.1.1.1))
            cT * (p.1.1.1 + p.1.1.2.length + p.1.2.length + chL + t2M + 1) ^ dT)
          (mlweWordTailAux P adversary b ctOf) := by
  let J := encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits)
  obtain ⟨cV, dV, cM, dM, cG, dG, cL, dL, hV, hM, hG, hL⟩ :=
    computesInTimeOn_mlweWordTailAux_plumbing hP b
  refine ⟨2000 + 8 * cV * 11 ^ dV + 48 * cM * 11 ^ dM + 24 * cE * 4 ^ dE +
      16 * cL * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dL +
      32 * cG * (30 + 2 * cM * 11 ^ dM + cE * 4 ^ dE) ^ dG,
    1 + max dV ((1 + max dM dE) * max dL (max dG 1)),
    fun κ r adversary T₂ hT₂ hguess => ?_⟩
  let t2M (p : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool)) : ℕ :=
    if p.1.1.1 = κ ∧ (Encryption.encChoiceOut encBits p.2).length ≤ r.1
      then r.2 else Encryption.mono2D (T₂ p.1.1.1) (Encryption.encChoiceOut encBits p.2).length
        (ctLength (P p.1.1.1))
  have hEnc := computesInTimeOn_mlweWordTailAux_enc b hctOf hM
  have hBranch := computesInTimeOn_mlweWordTailAux_branch adversary κ r T₂ hT₂ hguess hG hL
  have hTrue := Encryption.computesInTimeOn_bind_with
    (second := fun (p : ((ℕ × List Bool) × List Bool) × Encryption.ChoiceOut (List Bool))
        (ct : List Bool) =>
      if ct.length ≤ ctLength (P p.1.1.1)
      then adversary.guess p.1.1.1 (Encryption.ChoiceOut.state p.2) ct
      else pure false)
    hEnc hBranch
    (t₂' := fun p =>
      let ctB := 2 * (cM * ((J p).length + 1) ^ dM) +
        cE * (p.1.1.1 + p.1.1.2.length + (Encryption.encChoiceOut encBits p.2).length + 2) ^ dE + 4
      let Ic := 2 * (J p).length + 1 + ctB
      4 * (cL * (Ic + 1) ^ dL) + 2 * Ic + 8 * (cG * (Ic + 1) ^ dG) + 4 * t2M p + 45)
    fun p ct hct => by
      have hlen : (encProd J encBits (p, ct)).length = 2 * (J p).length + 1 + ct.length := by
        dsimp only [J]
        enc_len
      have hctLen := hEnc.length_le p hct
      simp only [encBits_apply] at hctLen
      rw [hlen]
      dsimp only [J, t2M]
      gcongr
  refine ((Encryption.computesInTimeOn_condFalse hV hTrue boolNot_timeAndSpace).mono
      fun p => ?_).congr
    fun p => by
      by_cases hv : (kpke P).IsMessagePair p.1.1.1 p.1.2
          (Encryption.ChoiceOut.msg₀ p.2) (Encryption.ChoiceOut.msg₁ p.2) <;>
        simp [mlweWordTailAux, hv]
  have hJ : (J p).length = 4 * (2 * p.1.1.1 + 1 + p.1.1.2.length) + 2 * p.1.2.length +
      (Encryption.encChoiceOut encBits p.2).length + 3 := by dsimp only [J]; enc_len
  dsimp only [J] at hJ ⊢
  rw [hJ]
  have harith := tailAux_arith cE dE cV dV cM dM cG dG cL dL p.1.1.1 p.1.1.2.length p.1.2.length
    (Encryption.encChoiceOut encBits p.2).length (t2M p)
  exact le_trans (by ring_nf; omega) harith

private theorem mlweWordReduction_body_arith (cPK dPK cM dM cT dT lenE x1 x2l pkLen t1M t2M : ℕ)
    (hlenE : lenE = 2 * x1 + 1 + x2l) :
    let B := x1 + x2l + pkLen + t1M + t2M + 1
    let D := max 1 (max dT (max dPK (max 1 dPK * dM)))
    let chB := 2 * (cPK * (lenE + 1) ^ dPK) + t1M + 4
    2 * (6 * lenE + 2 * chB + cM * (2 * lenE + 1 + chB + 1) ^ dM + 8) + cT * B ^ dT + 4 ≤
      (80 + 8 * cPK * 2 ^ dPK + 2 * cM * (4 * cPK * 2 ^ dPK + 10) ^ dM + cT) * B ^ D := by
  intro B D chB
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hE : lenE + 1 ≤ 2 * B := by dsimp only [B]; omega
  have hM1 : cPK * (lenE + 1) ^ dPK ≤ cPK * 2 ^ dPK * B ^ D :=
    mul_pow_le_lin hB
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hE
  have hM' : cPK * (lenE + 1) ^ dPK ≤ cPK * 2 ^ dPK * B ^ max 1 dPK :=
    mul_pow_le_lin hB (le_max_right 1 dPK) hE
  have hB1 := Nat.le_self_pow (by omega : max 1 dPK ≠ 0) B
  have hchB : 2 * lenE + 1 + chB + 1 ≤ (4 * cPK * 2 ^ dPK + 10) * B ^ max 1 dPK := by
    dsimp only [chB]
    have h4 : 6 + 2 * lenE + t1M ≤ 10 * B := by dsimp only [B]; omega
    have h10 : 6 + 2 * lenE + t1M ≤ 10 * B ^ max 1 dPK := h4.trans (Nat.mul_le_mul_left 10 hB1)
    calc 2 * lenE + 1 + (2 * (cPK * (lenE + 1) ^ dPK) + t1M + 4) + 1
        = (6 + 2 * lenE + t1M) + 2 * (cPK * (lenE + 1) ^ dPK) := by ring
      _ ≤ 10 * B ^ max 1 dPK + 2 * (cPK * 2 ^ dPK * B ^ max 1 dPK) :=
          add_le_add h10 (Nat.mul_le_mul_left 2 hM')
      _ ≤ (4 * cPK * 2 ^ dPK + 10) * B ^ max 1 dPK := by
          rw [Nat.add_mul]
          have h2 : 2 * (cPK * 2 ^ dPK * B ^ max 1 dPK) ≤ 4 * cPK * 2 ^ dPK * B ^ max 1 dPK := by
            rw [← mul_assoc, ← mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          omega
  have htf : cM * (2 * lenE + 1 + chB + 1) ^ dM ≤ cM * (4 * cPK * 2 ^ dPK + 10) ^ dM * B ^ D :=
    mul_pow_le_scale hB
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hchB
  have hT1 : cT * B ^ dT ≤ cT * B ^ D :=
    Nat.mul_le_mul_left cT (Nat.pow_le_pow_right hB (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hlin : 12 * lenE + 4 * t1M + 36 ≤ 80 * B ^ D :=
    (by dsimp only [B]; omega : _ ≤ 80 * B).trans (Nat.mul_le_mul_left 80 hBD)
  dsimp only [chB] at htf ⊢
  calc 2 * (6 * lenE + 2 * (2 * (cPK * (lenE + 1) ^ dPK) + t1M + 4) +
        cM * (2 * lenE + 1 + (2 * (cPK * (lenE + 1) ^ dPK) + t1M + 4) + 1) ^ dM + 8) +
        cT * B ^ dT + 4
      = (12 * lenE + 4 * t1M + 36) + 8 * (cPK * (lenE + 1) ^ dPK) +
          2 * (cM * (2 * lenE + 1 + (2 * (cPK * (lenE + 1) ^ dPK) + t1M + 4) + 1) ^ dM) +
          cT * B ^ dT := by ring
    _ ≤ 80 * B ^ D + 8 * (cPK * 2 ^ dPK * B ^ D) +
          2 * (cM * (4 * cPK * 2 ^ dPK + 10) ^ dM * B ^ D) + cT * B ^ D :=
        add_le_add (add_le_add (add_le_add hlin (Nat.mul_le_mul_left 8 hM1))
          (Nat.mul_le_mul_left 2 htf)) hT1
    _ = _ := by ring

private theorem computesInTimeOn_mlweWordReduction_body_map {P : ℕ → Params}
    {cPK dPK cM dM cT dT : ℕ} {pkT : ℕ × List Bool → List Bool}
    (hMT : ComputableInTimeAndSpace (fun q : (ℕ × List Bool) × Encryption.ChoiceOut (List Bool) =>
        ((q.1, pkT q.1), q.2))
      (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits))
      (encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits))
      (fun q => cM * (((encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBits)) q).length + 1) ^ dM)
      (fun q => cM * (((encProd (encProd encUnary encBits)
        (Encryption.encChoiceOut encBits)) q).length + 1) ^ dM))
    {κ : ℕ} {r : ℕ × ℕ} {A : Encryption.WordAdversary} {b : Bool}
    {ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool)}
    {T₁ : ℕ → ℕ → ℕ} {T₂ : ℕ → ℕ → ℕ → ℕ}
    (hpkT : ∀ x, (pkT x).length ≤ kpkePkLen (P x.1))
    (hT₁ : ∀ l ≤ kpkePkLen (P κ), T₁ κ l ≤ r.1)
    (hChoose : ComputesInTimeOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
      (fun p => T₁ p.1 p.2.length) (fun p => A.choose p.1 p.2))
    (hChPre : ComputesInTimeOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
      (fun x => 2 * (cPK * ((encProd encUnary encBits x).length + 1) ^ dPK) +
        (if x.1 = κ then r.1
          else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0) + 4)
      (fun x => A.choose x.1 (pkT x)))
    (hTail : ComputesInTimeOn
      (encProd (encProd (encProd encUnary encBits) encBits) (Encryption.encChoiceOut encBits))
      encBool
      (fun p =>
        let chL := (Encryption.encChoiceOut encBits p.2).length
        let t2M := if p.1.1.1 = κ ∧ chL ≤ r.1
          then r.2 else Encryption.mono2D (T₂ p.1.1.1) chL (ctLength (P p.1.1.1))
        cT * (p.1.1.1 + p.1.1.2.length + p.1.2.length + chL + t2M + 1) ^ dT)
      (mlweWordTailAux P A b ctOf)) :
    ComputesInTimeOn (encProd encUnary encBits) encBool
      (fun x =>
        let t1M := if x.1 = κ then r.1
          else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0
        let t2M := if x.1 = κ then r.2
          else Encryption.mono2D (T₂ x.1) t1M (ctLength (P x.1))
        (80 + 8 * cPK * 2 ^ dPK + 2 * cM * (4 * cPK * 2 ^ dPK + 10) ^ dM + cT) *
          (x.1 + x.2.length + kpkePkLen (P x.1) + t1M + t2M + 1) ^
            (max 1 (max dT (max dPK (max 1 dPK * dM)))))
      (fun x => do
        let choice ← A.choose x.1 (pkT x)
        mlweWordTailAux P A b ctOf ((x, pkT x), choice)) := by
  let E := encProd encUnary encBits
  let Ch := Encryption.encChoiceOut encBits
  let t1M (x : ℕ × List Bool) := if x.1 = κ then r.1
    else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0
  let t2M (x : ℕ × List Bool) := if x.1 = κ then r.2
    else Encryption.mono2D (T₂ x.1) (t1M x) (ctLength (P x.1))
  let chB (x : ℕ × List Bool) := 2 * (cPK * ((E x).length + 1) ^ dPK) + t1M x + 4
  have hMap := Encryption.computesInTimeOn_map_with (f := fun x ch => ((x, pkT x), ch))
    hChPre hMT (tf' := fun x => cM * (2 * (E x).length + 1 + chB x + 1) ^ dM)
    fun x ch hch => by
      have hlen : (encProd E Ch (x, ch)).length = 2 * (E x).length + 1 + (Ch ch).length := by
        dsimp only [E, Ch]
        enc_len
      have hcL := hChPre.length_le x hch
      rw [hlen]
      gcongr
  have hBind := hMap.bind hTail
    (t₂' := fun x => cT * (x.1 + x.2.length + kpkePkLen (P x.1) + t1M x + t2M x + 1) ^ dT)
    fun x q hq => by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
      obtain ⟨ch, hch, rfl⟩ := hq
      have hch1 : (Ch ch).length ≤ T₁ x.1 (pkT x).length := hChoose.length_le (x.1, pkT x) hch
      have hchT : (Ch ch).length ≤ t1M x := by
        dsimp only [t1M]
        by_cases hκ : x.1 = κ
        · rw [hκ] at hch1
          simp only [hκ, ite_true]
          exact hch1.trans (hT₁ _ (hκ ▸ hpkT x))
        · simp only [hκ, ite_false]
          exact hch1.trans ((Encryption.le_mono2D (fun l _ => T₁ x.1 l) _ _).trans
            (Encryption.mono2D_mono (fun l _ => T₁ x.1 l) (hpkT x) le_rfl))
      have hpkx := hpkT x
      have ht2x : (if x.1 = κ ∧ (Ch ch).length ≤ r.1 then r.2
          else Encryption.mono2D (T₂ x.1) (Ch ch).length (ctLength (P x.1))) ≤ t2M x := by
        dsimp only [t2M]
        by_cases hκ : x.1 = κ
        · have hcR : (Ch ch).length ≤ r.1 := by simpa [t1M, hκ] using hchT
          simp [hκ, hcR]
        · simp only [hκ, false_and, ite_false]
          exact Encryption.mono2D_mono _ hchT le_rfl
      dsimp only [Ch] at hchT ht2x ⊢
      gcongr
  refine (hBind.mono fun x => ?_).congr fun x => by
    simp only [map_eq_pure_bind, bind_assoc, pure_bind]
  have hElen : (E x).length = 2 * x.1 + 1 + x.2.length := by
    dsimp only [E]
    enc_len
  exact mlweWordReduction_body_arith cPK dPK cM dM cT dT (E x).length x.1 x.2.length
    (kpkePkLen (P x.1)) (t1M x) (t2M x) hElen

private theorem mlweWordReduction_body_choose {P : ℕ → Params} {E : ℕ × List Bool ↪ List Bool}
    (hE : E = encProd encUnary encBits)
    (pkOf : Params → List Bool → List Bool)
    {cPK dPK : ℕ}
    (hPKT : ComputableInTimeAndSpace
      (fun x : ℕ × List Bool => (x.1, (pkOf (P x.1) x.2).take (kpkePkLen (P x.1)))) E E
      (fun x => cPK * ((E x).length + 1) ^ dPK)
      (fun x => cPK * ((E x).length + 1) ^ dPK))
    (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary) (T₁ : ℕ → ℕ → ℕ)
    (hT₁ : ∀ l ≤ kpkePkLen (P κ), T₁ κ l ≤ r.1)
    (hChoose : ComputesInTimeOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
      (fun p => T₁ p.1 p.2.length) (fun p => A.choose p.1 p.2)) :
    let pkT (x : ℕ × List Bool) := (pkOf (P x.1) x.2).take (kpkePkLen (P x.1))
    let t1M (x : ℕ × List Bool) := if x.1 = κ then r.1
      else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0
    ComputesInTimeOn E (Encryption.encChoiceOut encBits)
      (fun x => 2 * (cPK * ((E x).length + 1) ^ dPK) + t1M x + 4)
      (fun x => A.choose x.1 (pkT x)) := by
  subst hE
  intro pkT t1M
  refine (hChoose.preprocess hPKT).mono fun x => ?_
  have hpkT : (pkT x).length ≤ kpkePkLen (P x.1) := List.length_take_le _ _
  have ht1 : T₁ x.1 (pkT x).length ≤ t1M x := by
    dsimp only [t1M]
    split_ifs with hκ
    · rw [hκ]; exact hT₁ _ (hκ ▸ hpkT)
    · exact (Encryption.le_mono2D (fun l _ => T₁ x.1 l) _ _).trans
        (Encryption.mono2D_mono (fun l _ => T₁ x.1 l) hpkT le_rfl)
  exact Nat.add_le_add_right (Nat.add_le_add_left ht1 _) 4

private theorem mlweWordReduction_body_cond {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (pkOf : Params → List Bool → List Bool)
    (hpk : ComputableInPolyTime (fun x : ℕ × List Bool => pkOf (P x.1) x.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun x : ℕ × List Bool =>
      decide ((pkOf (P x.1) x.2).length ≤ kpkePkLen (P x.1)))
      (encProd encUnary encBits) encBool := by
  have hpkLen : ComputableInPolyTime (fun x : ℕ × List Bool => kpkePkLen (P x.1))
      (encProd encUnary encBits) encUnary :=
    computableInPolyTime_kpkePkLen (hP.comp (by polytime))
  have h1 : ComputableInPolyTime (fun x : ℕ × List Bool => (pkOf (P x.1) x.2).length)
      (encProd encUnary encBits) encUnary :=
    (ComputableInPolyTime.length encBool).comp hpk
  rw [show (fun x : ℕ × List Bool => decide ((pkOf (P x.1) x.2).length ≤ kpkePkLen (P x.1))) =
      (fun x => decide ((pkOf (P x.1) x.2).length - kpkePkLen (P x.1) = 0)) from
    funext fun x => decide_eq_decide.mpr Nat.sub_eq_zero_iff_le.symm]
  fun_prop

private theorem computesInTimeOn_mlweWordReduction_body {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool)
    (pkOf : Params → List Bool → List Bool)
    (hpk : ComputableInPolyTime (fun x : ℕ × List Bool => pkOf (P x.1) x.2)
      (encProd encUnary encBits) encBits)
    (ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool)) {cE dE : ℕ}
    (hctOf : ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q => cE * (q.1.1 + q.1.2.length + q.2.length + 2) ^ dE)
      (fun q => ctOf q.1 q.2)) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary) (T₁ : ℕ → ℕ → ℕ)
        (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l ≤ kpkePkLen (P κ), T₁ κ l ≤ r.1) →
        ComputesInTimeOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
          (fun p => T₁ p.1 p.2.length) (fun p => A.choose p.1 p.2) →
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLength (P κ), T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => A.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn (encProd encUnary encBits) encBool
          (fun x =>
            let t1M := if x.1 = κ then r.1
              else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0
            let t2M := if x.1 = κ then r.2
              else Encryption.mono2D (T₂ x.1) t1M (ctLength (P x.1))
            C * (x.1 + x.2.length + kpkePkLen (P x.1) + t1M + t2M + 1) ^ D)
          (fun x =>
            let pk := pkOf (P x.1) x.2
            if pk.length ≤ kpkePkLen (P x.1) then do
              let choice ← A.choose x.1 pk
              mlweWordTailAux P A b ctOf ((x, pk), choice)
            else pure false) := by
  let E := encProd encUnary encBits
  let pkT (x : ℕ × List Bool) := (pkOf (P x.1) x.2).take (kpkePkLen (P x.1))
  let J := encProd (encProd E encBits) (Encryption.encChoiceOut encBits)
  have hpkLen : ComputableInPolyTime (fun x : ℕ × List Bool => kpkePkLen (P x.1)) E encUnary :=
    computableInPolyTime_kpkePkLen (hP.comp (by polytime))
  have hpkT_poly : ComputableInPolyTime pkT E encBits :=
    ComputableInPolyTime.bitsTakeWithInput hpk hpkLen
  have hKP : ComputableInPolyTime (fun x : ℕ × List Bool => (x.1, pkT x)) E E :=
    (by polytime : ComputableInPolyTime (fun x : ℕ × List Bool => x.1) E encUnary).prod hpkT_poly
  have hMapT_poly : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × Encryption.ChoiceOut (List Bool) => ((q.1, pkT q.1), q.2))
      (encProd E (Encryption.encChoiceOut encBits)) J :=
    ((by polytime :
        ComputableInPolyTime (fun q : (ℕ × List Bool) × Encryption.ChoiceOut (List Bool) => q.1)
          (encProd E (Encryption.encChoiceOut encBits)) E).prod
      (hpkT_poly.comp (by polytime))).prod (by polytime)
  obtain ⟨cL, dL, hLT⟩ :=
    computableInPolyTime_exists_timeAndSpace (mlweWordReduction_body_cond hP pkOf hpk)
  obtain ⟨cPK, dPK, hPKT⟩ := computableInPolyTime_exists_timeAndSpace hKP
  obtain ⟨cM, dM, hMT⟩ := computableInPolyTime_exists_timeAndSpace hMapT_poly
  obtain ⟨cT, dT, hTail⟩ := computesInTimeOn_mlweWordTailAux hP b hctOf
  let C_map := 80 + 8 * cPK * 2 ^ dPK + 2 * cM * (4 * cPK * 2 ^ dPK + 10) ^ dM + cT
  let D_map := max 1 (max dT (max dPK (max 1 dPK * dM)))
  refine ⟨4 * cL * 2 ^ dL + 4 * C_map + 35, max dL D_map,
      fun κ r A T₁ T₂ hT₁ hChoose hT₂ hGuess => ?_⟩
  let t1M (x : ℕ × List Bool) := if x.1 = κ then r.1
    else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0
  have hChPre := mlweWordReduction_body_choose (rfl : E = encProd encUnary encBits) pkOf hPKT κ r
    A T₁ hT₁ hChoose
  have hBodyMap := computesInTimeOn_mlweWordReduction_body_map hMT
    (fun x => List.length_take_le _ _) hT₁ hChoose hChPre (hTail κ r A T₂ hT₂ hGuess)
  refine ((Encryption.computesInTimeOn_condFalse hLT hBodyMap boolNot_timeAndSpace).mono
    fun x => ?_).congr fun x => by
    dsimp only
    by_cases hle : (pkOf (P x.1) x.2).length ≤ kpkePkLen (P x.1)
    · simp [hle, pkT, List.take_of_length_le hle]
    · simp [hle]
  let B := x.1 + x.2.length + kpkePkLen (P x.1) + t1M x +
    (if x.1 = κ then r.2 else Encryption.mono2D (T₂ x.1) (t1M x) (ctLength (P x.1))) + 1
  let D := max dL D_map
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hE : (E x).length + 1 ≤ 2 * B := by dsimp only [E, B]; enc_len
  have hL1 : cL * ((E x).length + 1) ^ dL ≤ cL * 2 ^ dL * B ^ D :=
    mul_pow_le_lin hB (le_max_left _ _) hE
  have hM1 : C_map * B ^ D_map ≤ C_map * B ^ D :=
    Nat.mul_le_mul_left C_map (Nat.pow_le_pow_right hB (le_max_right _ _))
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D, D_map]; omega) B
  have hlin : 2 * (E x).length + 29 ≤ 35 * B ^ D :=
    (by dsimp only [B]; omega : _ ≤ 35 * B).trans (Nat.mul_le_mul_left 35 hBD)
  dsimp only [t1M] at hL1 hM1 hlin ⊢
  calc _ = (2 * (E x).length + 29) + 4 * (cL * ((E x).length + 1) ^ dL) +
        4 * (C_map * B ^ D_map) := by ring
    _ ≤ 35 * B ^ D + 4 * (cL * 2 ^ dL * B ^ D) + 4 * (C_map * B ^ D) :=
        add_le_add (add_le_add hlin (Nat.mul_le_mul_left 4 hL1)) (Nat.mul_le_mul_left 4 hM1)
    _ = _ := by ring

private theorem withinTimeUpTo_mlweWordReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) (sampleLen : ℕ → ℕ)
    (pkOf : Params → List Bool → List Bool)
    (hpk : ComputableInPolyTime (fun x : ℕ × List Bool => pkOf (P x.1) x.2)
      (encProd encUnary encBits) encBits)
    (ctOf : ℕ × List Bool → List Bool → ProbComp (List Bool))
    (hct : IsPPTOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun p : (ℕ × List Bool) × List Bool => ctOf p.1 p.2)) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        Game.WithinTimeUpTo encBool sampleLen κ
          (C * (κ + sampleLen κ + kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D)
          (fun k w =>
            let pk := pkOf (P k) w
            if pk.length ≤ kpkePkLen (P k) then do
              let choice ← A.choose k pk
              mlweWordTailAux P A b ctOf (((k, w), pk), choice)
            else pure false) := by
  obtain ⟨tE, htE, hEnc⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hct
  obtain ⟨cE, dE, htEL⟩ := htE.exists_le
  have hEnc' : ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBits
      (fun q => cE * 5 ^ dE * (q.1.1 + q.1.2.length + q.2.length + 2) ^ dE)
      (fun q => ctOf q.1 q.2) :=
    hEnc.mono fun q => by
      have hlen : (encProd (encProd encUnary encBits) encBits q).length + 1 ≤
          5 * (q.1.1 + q.1.2.length + q.2.length + 2) := by enc_len
      exact (htEL q).trans (calc
        cE * _ ^ dE ≤ cE * (5 * (q.1.1 + q.1.2.length + q.2.length + 2)) ^ dE :=
          Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hlen dE)
        _ = cE * 5 ^ dE * (q.1.1 + q.1.2.length + q.2.length + 2) ^ dE := by
          rw [Nat.mul_pow, mul_assoc])
  obtain ⟨C, D, hBody⟩ := computesInTimeOn_mlweWordReduction_body hP b pkOf hpk ctOf hEnc'
  refine ⟨C, D, fun κ r A hA => ?_⟩
  rcases hA with ⟨⟨T₁, hT₁, hChoose⟩, ⟨T₂, hT₂, hGuess⟩⟩
  have hComp := hBody κ r A T₁ T₂ hT₁ hChoose hT₂ hGuess
  let t1M_k (k : ℕ) := if k = κ then r.1
    else Encryption.mono2D (fun l _ => T₁ k l) (kpkePkLen (P k)) 0
  let t2M_k (k : ℕ) := if k = κ then r.2
    else Encryption.mono2D (T₂ k) (t1M_k k) (ctLength (P k))
  let T (k lw : ℕ) : ℕ := C * (k + lw + kpkePkLen (P k) + t1M_k k + t2M_k k + 1) ^ D
  refine ⟨T, fun lw hlw => ?_, hComp.mono fun x => ?_⟩
  · dsimp only [T, t1M_k, t2M_k]
    simp only [ite_true]
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)
  · have hlen : x.2.length ≤ (encProd encUnary encBits x).length := by enc_len
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by dsimp only [T, t1M_k, t2M_k]; omega) D)

private theorem withinTimeUpTo_concreteKeyReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        Game.WithinTimeUpTo encBool (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q) κ
          (C * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D)
          (concreteKeyReduction P A b) := by
  let E1 := encProd (encProd encUnary encBits) encBits
  have hL : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => coinLength (P p.1.1))
      E1 encUnary := by
    have := hP.comp ((ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encProd encUnary encBits) encBits))
    unfold coinLength; fun_prop
  have hcb : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        encDetWord (P p.1.1.1) (keySamplePublicKey (P p.1.1.1) p.1.1.2) p.1.2 p.2)
      (encProd E1 encBits) encBits := by
    have hP2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => P p.1.1.1)
        (encProd E1 encBits) encParams :=
      hP.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        ((ComputableInPolyTime.fst (encProd encUnary encBits) encBits).comp
          (ComputableInPolyTime.fst E1 encBits)))
    have hpk2 : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
          keySamplePublicKey (P p.1.1.1) p.1.1.2) (encProd E1 encBits) encBits :=
      computableInPolyTime_keySamplePublicKey hP2
        ((ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.fst (encProd encUnary encBits) encBits).comp
            (ComputableInPolyTime.fst E1 encBits)))
    exact ComputableInPolyTime.encDetWord hP2 hpk2
      ((ComputableInPolyTime.snd (encProd encUnary encBits) encBits).comp
        (ComputableInPolyTime.fst E1 encBits))
      (ComputableInPolyTime.snd E1 encBits)
  have hct : IsPPTOn E1 encBits (fun p : (ℕ × List Bool) × List Bool => do
      let coins ← BitString.sampleList (coinLength (P p.1.1))
      return encDetWord (P p.1.1) (keySamplePublicKey (P p.1.1) p.1.2) p.2 coins) := by
    simpa [bind_pure_comp, Function.comp_def] using IsPPTOn.of_seeded hL hcb
  exact withinTimeUpTo_mlweWordReduction hP b
    (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q) keySamplePublicKey
    (computableInPolyTime_keySamplePublicKey
      (hP.comp (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.snd encUnary encBits))
    (fun x msg => do
      let coins ← BitString.sampleList (coinLength (P x.1))
      return encDetWord (P x.1) (keySamplePublicKey (P x.1) x.2) msg coins) hct

private theorem withinTimeUpTo_concreteCiphertextReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        Game.WithinTimeUpTo encBool
          (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q) κ
          (C * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D)
          (concreteCiphertextReduction P A b) :=
  withinTimeUpTo_mlweWordReduction hP b
    (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q) extendedSamplePublicKey
    (computableInPolyTime_extendedSamplePublicKey
      (hP.comp (ComputableInPolyTime.fst encUnary encBits))
      (ComputableInPolyTime.snd encUnary encBits))
    (fun x msg => pure (extendedSampleCiphertext (P x.1) x.2 msg))
    (computableInPolyTime_extendedSampleCiphertext
      (hP.comp ((ComputableInPolyTime.fst encUnary encBits).comp
        (ComputableInPolyTime.fst (encProd encUnary encBits) encBits)))
      ((ComputableInPolyTime.snd encUnary encBits).comp
        (ComputableInPolyTime.fst (encProd encUnary encBits) encBits))
      (ComputableInPolyTime.snd (encProd encUnary encBits) encBits)).isPPTOn

/-! ### Concrete IND-CPA of ideal-coin K-PKE -/

private theorem withinTimeUpTo_mono {β : Type} {output : β ↪ List Bool}
    {auxLen : ℕ → ℕ} {n t₁ t₂ : ℕ} {adv : ℕ → List Bool → ProbComp β}
    (h : Game.WithinTimeUpTo output auxLen n t₁ adv) (hle : t₁ ≤ t₂) :
    Game.WithinTimeUpTo output auxLen n t₂ adv := by
  obtain ⟨T, hT, hComp⟩ := h
  exact ⟨T, fun m hm => (hT m hm).trans hle, hComp⟩

private theorem withinOracleTime_mono {Operation β : Type} [DecidableEq Operation]
    {output : β ↪ List Bool} {n t₁ t₂ : ℕ} {adv : ℕ → List Bool → WordOracleComp Operation β}
    (h : Game.WithinOracleTime output n t₁ adv) (hle : t₁ ≤ t₂) :
    Game.WithinOracleTime output n t₂ adv := by
  obtain ⟨T, hT, hComp⟩ := h
  exact ⟨T, fun m hm => (hT m hm).trans hle, hComp⟩

private theorem keyReduction_adv_le {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {ε_key : ℕ → ℕ → ℝ≥0}
    (hkey : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q))
      ε_key)
    {C0 D0 C1 D1 : ℕ}
    (hk0 : ∀ κ r A, Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A → Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q) κ
        (C0 * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
          kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D0) (concreteKeyReduction P A false))
    (hk1 : ∀ κ r A, Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A → Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q) κ
        (C1 * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
          kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D1) (concreteKeyReduction P A true))
    (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary)
    (hA : Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A) (b : Bool) :
    ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (mlweKeyReduction (P κ) (concreteWordAdversary P A κ) b) ≤
    ε_key κ (max C0 C1 * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
      kpkePkLen (P κ) + r.1 + r.2 + 1) ^ max D0 D1) := by
  have heq : ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (mlweKeyReduction (P κ) (concreteWordAdversary P A κ) b) =
      Game.advantage
        (distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ)
          (concreteKeyReduction P A b κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ)
          (concreteKeyReduction P A b κ)) := by
    rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [ModuleLWE.advantage, ModuleLWE.realGame, ModuleLWE.randomGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.eval_randomExperiment,
      ModuleLWE.Distinguisher.ofWords, eval_concreteKeyReduction, eval_sampleVecCBD]
  rw [heq]
  cases b
  · exact hkey κ _ _ (withinTimeUpTo_mono (hk0 κ r A hA) (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
  · exact hkey κ _ _ (withinTimeUpTo_mono (hk1 κ r A hA) (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

private theorem ciphertextReduction_adv_le {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {ε_ct : ℕ → ℕ → ℝ≥0}
    (hct : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q))
      ε_ct)
    {C0 D0 C1 D1 : ℕ}
    (hc0 : ∀ κ r A, Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A → Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q) κ
        (C0 * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
          kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D0) (concreteCiphertextReduction P A false))
    (hc1 : ∀ κ r A, Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A → Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q) κ
        (C1 * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
          kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D1) (concreteCiphertextReduction P A true))
    (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary)
    (hA : Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
      (fun k => ctLength (P k)) κ r A) (b : Bool) :
    ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
      (mlweReduction (P κ) (concreteWordAdversary P A κ) b) ≤
    ε_ct κ (max C0 C1 * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
      kpkePkLen (P κ) + r.1 + r.2 + 1) ^ max D0 D1) := by
  have heq : ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
      (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
      (mlweReduction (P κ) (concreteWordAdversary P A κ) b) =
      Game.advantage
        (distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ)
          (concreteCiphertextReduction P A b κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1)
          (fun k => (P k).k) (fun k => (P k).n) (fun k => (P k).q) κ)
          (concreteCiphertextReduction P A b κ)) := by
    rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [ModuleLWE.advantage, ModuleLWE.realGame, ModuleLWE.randomGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.eval_randomExperiment,
      ModuleLWE.Distinguisher.ofWords, eval_concreteCiphertextReduction, eval_sampleVecCBD]
  rw [heq]
  cases b
  · exact hct κ _ _ (withinTimeUpTo_mono (hc0 κ r A hA) (Nat.mul_le_mul (le_max_left _ _)
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))))
  · exact hct κ _ _ (withinTimeUpTo_mono (hc1 κ r A hA) (Nat.mul_le_mul (le_max_right _ _)
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))))

/-- **Concrete `(t, ε)` IND-CPA security of ideal-coin K-PKE (`kpke P`)** via
`Game.IndistinguishableWithin`, against concrete `WithinTimeUpTo` decision Module-LWE at shapes
`k × k` (`ε_key`) and `(k + 1) × k` (`ε_ct`). -/
theorem indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin {P : ℕ → Params}
    [∀ κ, NeZero (P κ).q] {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hkey : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q))
      ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q))
      ε_ct) :
    ∃ C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair
            (kpke P).keyGen (kpke P).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair
            (kpke P).keyGen (kpke P).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)))
        (fun κ r =>
          let t_key := C_key * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D_ct
          ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
            (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) +
          ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ) := by
  obtain ⟨Ck0, Dk0, hk0⟩ := withinTimeUpTo_concreteKeyReduction hP false
  obtain ⟨Ck1, Dk1, hk1⟩ := withinTimeUpTo_concreteKeyReduction hP true
  obtain ⟨Cc0, Dc0, hc0⟩ := withinTimeUpTo_concreteCiphertextReduction hP false
  obtain ⟨Cc1, Dc1, hc1⟩ := withinTimeUpTo_concreteCiphertextReduction hP true
  refine ⟨max Ck0 Ck1, max Dk0 Dk1, max Cc0 Cc1, max Dc0 Dc1, fun κ r A hA => ?_⟩
  have hk0' := keyReduction_adv_le hkey hk0 hk1 κ r A hA false
  have hk1' := keyReduction_adv_le hkey hk0 hk1 κ r A hA true
  have hc0' := ciphertextReduction_adv_le hct hc0 hc1 κ r A hA false
  have hc1' := ciphertextReduction_adv_le hct hc0 hc1 κ r A hA true
  refine (advantage_gameOn_concrete_le P A κ).trans ?_
  have hk0'' := hk0'; have hk1'' := hk1'
  have hc0'' := hc0'; have hc1'' := hc1'
  refine (add_le_add (add_le_add le_rfl (add_le_add (add_le_add hk0'' hc0'')
    (add_le_add hk1'' hc1''))) le_rfl).trans_eq ?_
  push_cast; ring

/-! ### Joint `(t, q)` bounds for the PRF reductions and PRF-expanded K-PKE -/

private def concreteQueryNoiseStep (P : Params) (width : ℕ → ℕ) (state : ℕ × List Bool) :
    WordOracleComp Unit (ℕ × List Bool) :=
  (fun reply => (state.1 + 1, state.2 ++ reply)) <$>
    (List.take (width state.1) <$> ProbOracleComp.query ((), nonceWord P state.1))

private def concreteQueryNoise (P : Params) (count : ℕ) (width : ℕ → ℕ) :
    WordOracleComp Unit (List Bool) :=
  Prod.snd <$> OracleComp.iterate count (concreteQueryNoiseStep P width) (0, [])

private theorem isQueryBounded_concreteQueryNoise (P : Params) (count : ℕ) (width : ℕ → ℕ) :
    (concreteQueryNoise P count width).IsQueryBounded count := by
  have hstep : ∀ st : ℕ × List Bool,
      ProbOracleComp.IsQueryBounded (concreteQueryNoiseStep P width st) 1 := fun st => by
    unfold concreteQueryNoiseStep
    have hq : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), nonceWord P st.1)) 1 :=
      ProbOracleComp.IsQueryBounded.query _
    have htake : ProbOracleComp.IsQueryBounded
        (List.take (width st.1) <$> ProbOracleComp.query
          (spec := fun _ : Unit × List Bool => List Bool) ((), nonceWord P st.1)) 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr hq
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr htake
  have hloop : ∀ m (st : ℕ × List Bool),
      ProbOracleComp.IsQueryBounded
        (OracleComp.iterate m (concreteQueryNoiseStep P width) st) m := by
    intro m
    induction m with
    | zero => intro st; exact OracleComp.IsCostBounded.pure _ 0
    | succ m ih =>
      intro st
      rw [OracleComp.iterate_succ]
      simpa only [] using (ih st).bind fun x => hstep x
  unfold concreteQueryNoise
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hloop count (0, []))

private theorem run_concreteQueryNoise (P : Params) (count : ℕ) (width : ℕ → ℕ)
    (oracle : List Bool → List Bool) :
    (concreteQueryNoise P count width).run (fun request => pure (oracle request.2)) =
      pure ((List.range count).flatMap fun N => (oracle (nonceWord P N)).take (width N)) := by
  have hloop (m : ℕ) :
      ProbOracleComp.run (OracleComp.iterate m (concreteQueryNoiseStep P width) (0, []))
        (fun request => pure (oracle request.2)) =
        pure (m, (List.range m).flatMap fun N => (oracle (nonceWord P N)).take (width N)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [OracleComp.iterate_succ, ProbOracleComp.run_bind, ih, pure_bind]
      simp [concreteQueryNoiseStep, List.range_succ, List.flatMap_append]
  simp only [concreteQueryNoise, ProbOracleComp.run_map, hloop, map_pure]

private theorem run_concreteQueryNoise_prfOracle (P : Params)
    (F : List Bool → List Bool → List Bool) (key : List Bool) (count : ℕ) (width : ℕ → ℕ) :
    (concreteQueryNoise P count width).run
        (fun request => pure (prfOracle F (nonceLen P) key request.2)) =
      pure (expandNoise P F key count width) := by
  rw [run_concreteQueryNoise]
  simp [expandNoise, prfOracle]

private theorem isOraclePPTOn_concreteQueryNoise {α : Type} {input : α ↪ List Bool}
    {P : α → Params} {count : α → ℕ} {width : α → ℕ → ℕ} {bound : α → ℕ}
    (hP : ComputableInPolyTime P input encParams)
    (hcount : ComputableInPolyTime count input encUnary)
    (hwidth : ComputableInPolyTime (fun p : α × ℕ => width p.1 p.2)
      (encProd input encUnary) encUnary)
    (hbound : ComputableInPolyTime bound input encUnary) (hle : ∀ a N, width a N ≤ bound a) :
    IsOraclePPTOn input encBits (fun a => concreteQueryNoise (P a) (count a) (width a)) := by
  unfold concreteQueryNoise
  let S := encProd encUnary encBits
  have hstep : IsOraclePPTOn (encProd input S) S
      (fun pair : α × (ℕ × List Bool) =>
        concreteQueryNoiseStep (P pair.1) (width pair.1) pair.2) := by
    unfold concreteQueryNoiseStep
    exact (IsOraclePPTOn.query_take ()
      (ComputableInPolyTime.nonceWord (hP.comp (ComputableInPolyTime.fst input S))
        (by fun_prop : ComputableInPolyTime (fun pair : α × (ℕ × List Bool) => pair.2.1)
          (encProd input S) encUnary))
      (hwidth.comp (g := fun pair : α × (ℕ × List Bool) => (pair.1, pair.2.1))
        (by fun_prop))).map_with
      (by fun_prop : ComputableInPolyTime
        (fun p : (α × (ℕ × List Bool)) × List Bool => (p.1.2.1 + 1, p.1.2.2 ++ p.2))
        (encProd (encProd input S) encBits) S)
  refine (IsOraclePPTOn.iterateWith_of_bounded_growth hcount (.const (0, [])) hstep
    (((PolyBounded.const 2).mul hbound.polyBounded).add (.const 4)) fun a ⟨N, acc⟩ next hnext =>
      ?_).map (ComputableInPolyTime.snd encUnary encBits)
  obtain ⟨reply, hreply, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
  obtain ⟨raw, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hreply
  have htake : (List.take (width a N) raw).length ≤ bound a :=
    (List.length_take ..).trans_le ((min_le_left _ _).trans (hle a N))
  simp only [length_encProd, encUnary_apply, List.length_replicate, encBits_apply,
    List.length_append]
  omega

private theorem queryNoise_retained_arith (cF dF cQ dQ cM dM lenE x1 B0 : ℕ)
    (hE : lenE + 1 ≤ 2 * B0) (hx1 : x1 + 1 ≤ B0) :
    let D := max 1 (max dF (max dQ (max 1 dQ * dM)))
    2 * (3 * lenE + 2 + (2 * (cF * (lenE + 1) ^ dF) + cQ * (x1 + 1) ^ dQ + 4)) +
      cM * (2 * lenE + 1 + cQ * (x1 + 1) ^ dQ + 1) ^ dM + 4 ≤
      (28 + 4 * cF * 2 ^ dF + 2 * cQ + cM * (4 + cQ) ^ dM) * B0 ^ D := by
  intro D
  have hB : 1 ≤ B0 := by omega
  have hF : cF * (lenE + 1) ^ dF ≤ cF * 2 ^ dF * B0 ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) hE
  have hQ : cQ * (x1 + 1) ^ dQ ≤ cQ * 1 ^ dQ * B0 ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by simpa using hx1)
  have hB1 := Nat.le_self_pow (by omega : max 1 dQ ≠ 0) B0
  have hQm : cQ * (x1 + 1) ^ dQ ≤ cQ * 1 ^ dQ * B0 ^ max 1 dQ :=
    mul_pow_le_lin hB (le_max_right 1 dQ) (by simpa using hx1)
  have hE2 : 2 * lenE + 2 ≤ 4 * B0 ^ max 1 dQ :=
    (Nat.mul_le_mul_left 2 hE).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_left 4 hB1)
  have harg : 2 * lenE + 1 + cQ * (x1 + 1) ^ dQ + 1 ≤ (4 + cQ) * B0 ^ max 1 dQ := by
    calc _ = (2 * lenE + 2) + cQ * (x1 + 1) ^ dQ := by ring
      _ ≤ 4 * B0 ^ max 1 dQ + cQ * 1 ^ dQ * B0 ^ max 1 dQ := add_le_add hE2 hQm
      _ = (4 + cQ) * B0 ^ max 1 dQ := by simp [one_pow]; ring
  have hM : cM * (2 * lenE + 1 + cQ * (x1 + 1) ^ dQ + 1) ^ dM ≤ cM * (4 + cQ) ^ dM * B0 ^ D :=
    mul_pow_le_scale hB
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) harg
  have hBD : B0 ≤ B0 ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B0
  have hlin : 2 * (3 * lenE + 2 + 4) + 4 ≤ 28 * B0 ^ D := by omega
  calc _ = (2 * (3 * lenE + 2 + 4) + 4) + 4 * (cF * (lenE + 1) ^ dF) + 2 * (cQ * (x1 + 1) ^ dQ) +
        cM * (2 * lenE + 1 + cQ * (x1 + 1) ^ dQ + 1) ^ dM := by ring
    _ ≤ 28 * B0 ^ D + 4 * (cF * 2 ^ dF * B0 ^ D) + 2 * (cQ * 1 ^ dQ * B0 ^ D) +
        cM * (4 + cQ) ^ dM * B0 ^ D :=
        add_le_add (add_le_add (add_le_add hlin (Nat.mul_le_mul_left 4 hF))
          (Nat.mul_le_mul_left 2 hQ)) hM
    _ = _ := by simp [one_pow]; ring

private theorem queryNoise_retained {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams)
    (count : ℕ → ℕ) (hcount : ComputableInPolyTime count encUnary encUnary)
    (width : ℕ → ℕ → ℕ)
    (hwidth : ComputableInPolyTime (fun p : ℕ × ℕ => width p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (bound : ℕ → ℕ) (hbound : ComputableInPolyTime bound encUnary encUnary)
    (hle : ∀ a N, width a N ≤ bound a)
    {σ : Type} (frame : σ ↪ List Bool) :
    ∃ c d : ℕ,
      ComputesOracleInTimeOn (encProd encUnary frame) (encProd frame encBits)
        (fun x => c * (x.1 + (frame x.2).length + 1) ^ d)
        (fun x => (fun bits => (x.2, bits)) <$>
          concreteQueryNoise (P x.1) (count x.1) (width x.1)) := by
  have hQ : IsOraclePPTOn encUnary encBits
      (fun k => concreteQueryNoise (P k) (count k) (width k)) :=
    isOraclePPTOn_concreteQueryNoise hP hcount hwidth hbound hle
  obtain ⟨tQ, htQ, hcompQ⟩ := isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp hQ
  obtain ⟨cQ, dQ, hQL⟩ := htQ.exists_le
  obtain ⟨cF, dF, hFst⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.fst encUnary frame)
  obtain ⟨cM, dM, hPost⟩ := computableInPolyTime_exists_timeAndSpace
    (by polytime : ComputableInPolyTime (fun p : (ℕ × σ) × List Bool => (p.1.2, p.2))
      (encProd (encProd encUnary frame) encBits) (encProd frame encBits))
  have hQ2 := Encryption.computesOracleInTimeOn_keep_input (hcompQ.preprocess hFst)
  have hQ3 : ComputesOracleInTimeOn (encProd encUnary frame) (encProd frame encBits)
      (fun x => 2 * (3 * (encProd encUnary frame x).length + 2 +
          (2 * (cF * ((encProd encUnary frame x).length + 1) ^ dF) + cQ * (x.1 + 1) ^ dQ + 4)) +
        cM * (2 * (encProd encUnary frame x).length + 1 + cQ * (x.1 + 1) ^ dQ + 1) ^ dM + 4)
      (fun x => (fun bits => (x.2, bits)) <$>
        concreteQueryNoise (P x.1) (count x.1) (width x.1)) := by
    refine ((hQ2.map hPost (tf' := fun x =>
        cM * (2 * (encProd encUnary frame x).length + 1 + cQ * (x.1 + 1) ^ dQ + 1) ^ dM)
      fun x State oracle s s' z hz => ?_).mono fun x => ?_).congr fun x _ _ _ => by
        simp [ProbOracleComp.runWith_map]
    · rw [ProbOracleComp.runWith_map] at hz
      obtain ⟨⟨bits, sOut⟩, hbits, hzEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hlen : (encProd (encProd encUnary frame) encBits z).length =
          2 * (encProd encUnary frame x).length + 1 + bits.length := by
        rw [(Prod.mk.inj hzEq).1.symm]; enc_len
      have hzL : bits.length ≤ cQ * (x.1 + 1) ^ dQ := by
        have h1 := hcompQ.length_le x.1 oracle s _ hbits
        have h2 : (encBits bits).length = bits.length := by enc_len
        have h3 : tQ x.1 ≤ cQ * (x.1 + 1) ^ dQ := by simpa [encUnary_apply] using hQL x.1
        omega
      rw [hlen]; gcongr
    · have htQ1 : tQ x.1 ≤ cQ * (x.1 + 1) ^ dQ := by simpa [encUnary_apply] using hQL x.1
      gcongr
  refine ⟨28 + 4 * cF * 2 ^ dF + 2 * cQ + cM * (4 + cQ) ^ dM,
      max 1 (max dF (max dQ (max 1 dQ * dM))), hQ3.mono fun x => ?_⟩
  exact queryNoise_retained_arith cF dF cQ dQ cM dM (encProd encUnary frame x).length x.1
    (x.1 + (frame x.2).length + 1) (by enc_len) (by omega)

private theorem encPRF_yes_step {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ∃ c d : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary) (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLength (P κ), T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => A.guess p.1 p.2.1 p.2.2) →
        ComputesInTimeOn
          (encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits)) encBits)
          encBool
          (fun z =>
            let chL := (Encryption.encChoiceOut encBits z.1.2).length
            let t2M := if z.1.1.1 = κ ∧ chL ≤ r.1
              then r.2 else Encryption.mono2D (T₂ z.1.1.1) chL (ctLength (P z.1.1.1))
            c * ((encProd (encProd (encProd encUnary encBits)
              (Encryption.encChoiceOut encBits)) encBits z).length + 1) ^ d + t2M + 1)
          (fun z => A.guess z.1.1.1 (Encryption.ChoiceOut.state z.1.2)
            (encDetWord (P z.1.1.1) z.1.1.2
              (if b then Encryption.ChoiceOut.msg₁ z.1.2
               else Encryption.ChoiceOut.msg₀ z.1.2) z.2)) := by
  let Z := encProd (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits)) encBits
  have hDet : ComputableInPolyTime
      (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
        (z.1.1.1, Encryption.ChoiceOut.state z.1.2, encDetWord (P z.1.1.1) z.1.1.2
          (if b then Encryption.ChoiceOut.msg₁ z.1.2
           else Encryption.ChoiceOut.msg₀ z.1.2) z.2)) Z Encryption.encGuessInput := by
    have hkZ : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool => z.1.1.1)
        Z encUnary := by dsimp only [Z]; fun_prop
    have hpkZ : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool => z.1.1.2)
        Z encBits := by dsimp only [Z]; fun_prop
    have hstZ : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
          Encryption.ChoiceOut.state z.1.2) Z encBits := by dsimp only [Z]; fun_prop
    have hcoinZ : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool => z.2)
        Z encBits := by dsimp only [Z]; fun_prop
    have hPz := hP.comp hkZ
    have hm : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × Encryption.ChoiceOut (List Bool)) × List Bool =>
          if b then Encryption.ChoiceOut.msg₁ z.1.2 else Encryption.ChoiceOut.msg₀ z.1.2)
        Z encBits := by
      dsimp only [Z]; cases b <;> fun_prop
    exact hkZ.prod (hstZ.prod (ComputableInPolyTime.encDetWord hPz hpkZ hm hcoinZ))
  obtain ⟨cD, dD, hDT⟩ := computableInPolyTime_exists_timeAndSpace hDet
  refine ⟨2 * cD + 5, dD, fun κ r A T₂ hT₂ hGuess => ?_⟩
  refine (hGuess.preprocess hDT).mono fun z => ?_
  have hst := encChoiceOut_state_length_le_bits z.1.2
  have hct : (encDetWord (P z.1.1.1) z.1.1.2 (if b then Encryption.ChoiceOut.msg₁ z.1.2
      else Encryption.ChoiceOut.msg₀ z.1.2) z.2).length ≤
      ctLength (P z.1.1.1) := length_encDetWord_le ..
  have hpow1 : 1 ≤ ((Z z).length + 1) ^ dD := Nat.one_le_pow dD _ (by omega)
  by_cases hκ : z.1.1.1 = κ ∧ (Encryption.encChoiceOut encBits z.1.2).length ≤ r.1
  · rcases hκ with ⟨rfl, hch⟩
    simp only [hch, and_self, ite_true]
    have hT := hT₂ _ (hst.trans hch) _ hct
    dsimp only [Z] at hpow1 ⊢
    rw [Nat.add_mul, mul_assoc]
    omega
  · simp only [hκ, ite_false]
    have hm := (Encryption.le_mono2D (T₂ z.1.1.1) _ _).trans
      (Encryption.mono2D_mono (T₂ z.1.1.1) hst hct)
    dsimp only [Z] at hpow1 ⊢
    rw [Nat.add_mul, mul_assoc]
    omega


private noncomputable def concreteKeyPRFReduction (P : ℕ → Params)
    (F : List Bool → List Bool → List Bool) (A : Encryption.WordAdversary) (b : Bool) :
    OracleDistinguisher := fun κ _ => do
  let matrix ← ProbOracleComp.sample (sampleMatrixResidues (P κ) κ)
  let bits ← concreteQueryNoise (P κ) (2 * (P κ).k) fun _ => (P κ).n * (2 * (P κ).η₁)
  let L := (P κ).k * ((P κ).n * (2 * (P κ).η₁))
  let pk := (keyWords (P κ) matrix (bits.take L) (bits.drop L)).1
  ProbOracleComp.sample do
    if pk.length ≤ kpkePkLen (P κ) then
      let choice ← A.choose κ pk
      mlweWordTailAux P A b (fun x msg => do
        let r ← BitString.sampleList x.1
        return encDetWord (P x.1) x.2 msg (encNoise (P x.1) F r)) (((κ, pk), pk), choice)
    else pure false

private theorem eval_concreteKeyPRF_tail_eq {P : ℕ → Params} {F : List Bool → List Bool → List Bool}
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) {pk : List Bool}
    (hpk : pk.length ≤ kpkePkLen (P κ)) :
    ProbComp.eval (if pk.length ≤ kpkePkLen (P κ) then do
        let choice ← A.choose κ pk
        mlweWordTailAux P A b (fun x msg => do
          let r ← BitString.sampleList x.1
          return encDetWord (P x.1) x.2 msg (encNoise (P x.1) F r)) (((κ, pk), pk), choice)
      else pure false) =
    (ProbComp.eval (A.choose κ pk)).bind fun choice =>
      ProbComp.eval (if (kpke P).IsMessagePair κ pk (Encryption.ChoiceOut.msg₀ choice)
          (Encryption.ChoiceOut.msg₁ choice) then
        (do
          let r ← BitString.sampleList κ
          pure (encDetWord (P κ) pk
            (if b then Encryption.ChoiceOut.msg₁ choice else Encryption.ChoiceOut.msg₀ choice)
            (encNoise (P κ) F r))) >>= fun ciphertext =>
          A.guess κ (Encryption.ChoiceOut.state choice) ciphertext
      else pure false) := by
  simp only [hpk, ↓reduceIte, ProbComp.eval_bind]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ pk (Encryption.ChoiceOut.msg₀ choice)
      (Encryption.ChoiceOut.msg₁ choice)
  · simp only [mlweWordTailAux, hv, ↓reduceIte, ProbComp.eval_bind, PMF.bind_bind,
      ProbComp.eval_pure, PMF.pure_bind]
    refine congrArg _ (funext fun r => ?_)
    have hct : (encDetWord (P κ) pk (if b then Encryption.ChoiceOut.msg₁ choice
        else Encryption.ChoiceOut.msg₀ choice) (encNoise (P κ) F r)).length ≤
        ctLength (P κ) := length_encDetWord_le ..
    simp only [hct, ↓reduceIte]
  · simp only [mlweWordTailAux, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

private theorem uniformOfFintype_map_concreteCounterWords (P : Params) {count : ℕ}
    (hcount : count ≤ 2 * P.k + 1) (width : ℕ → ℕ)
    (hwidth : ∀ N < count, width N ≤ prfLen P) :
    (PMF.uniformOfFintype (BitString (nonceLen P) → BitString (prfLen P))).map
        (fun table => (List.range count).flatMap fun N =>
          (randomFunctionOracle (nonceLen P) table (nonceWord P N)).take (width N)) =
      BitString.uniformList (∑ N ∈ Finset.range count, width N) := by
  have hinj : Function.Injective fun i : Fin count =>
      BitString.ofList (nonceLen P) (nonceWord P i) := fun i j h => by
    refine Fin.ext (nonceWord_injOn P (Set.mem_Iic.mpr (by omega))
      (Set.mem_Iic.mpr (by omega)) ?_)
    rw [← BitString.ofFn_ofList (length_nonceWord P i),
      ← BitString.ofFn_ofList (length_nonceWord P j)]
    exact congrArg List.ofFn h
  have hread := BitString.uniformOfFintype_map_readPrefixes ⟨_, hinj⟩
    (fun i : Fin count => width i) fun i => hwidth i i.isLt
  rw [Fin.sum_univ_eq_sum_range (fun i => width i)] at hread
  rw [← hread]
  congr 1
  funext table
  rw [List.flatMap_def]
  congr 1
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
  simp [randomFunctionOracle, length_nonceWord]

private theorem eval_prfRealGame_concreteKeyPRFReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (F : List Bool → List Bool → List Bool) (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval (prfRealGame (fun κ => nonceLen (P κ)) F
        (concreteKeyPRFReduction P F A b) κ) =
      ProbComp.eval (prfRealGame (fun κ => nonceLen (P κ)) F (keyPRFReduction P F A b) κ) := by
  rw [eval_prfRealGame_keyPRFReduction]
  simp only [prfRealGame, concreteKeyPRFReduction, Encryption.gameOn,
    Protocols.FujisakiOkamoto.WordPKE.encrypt,
    show (kpkePRF P F).keyGen κ = keyGenPRFWord (P κ) F κ from rfl,
    show (kpkePRF P F).coinLen κ = κ from rfl,
    show (kpkePRF P F).encDet κ =
      (fun pk m r => encDetWord (P κ) pk m (encNoise (P κ) F r)) from rfl,
    show (kpkePRF P F).IsMessagePair = (kpke P).IsMessagePair from rfl,
    keyGenPRFWord, keyNoise, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    run_concreteQueryNoise_prfOracle, pure_bind, ProbComp.eval_bind, PMF.bind_bind,
    ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _
    fun matrix hmat => congrArg _ (funext fun seed => ?_)
  exact eval_concreteKeyPRF_tail_eq (F := F) A b κ
    (length_pk_keyWords_sampleMatrixResidues (P κ) κ hmat _ _)

private theorem eval_prfIdealGame_concreteKeyPRFReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (F : List Bool → List Bool → List Bool) (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval (prfIdealGame (fun κ => nonceLen (P κ)) (fun κ => prfLen (P κ))
        (concreteKeyPRFReduction P F A b) κ) =
      ProbComp.eval (prfIdealGame (fun κ => nonceLen (P κ)) (fun κ => prfLen (P κ))
        (keyPRFReduction P F A b) κ) := by
  rw [eval_prfIdealGame_keyPRFReduction]
  set L := (P κ).k * ((P κ).n * (2 * (P κ).η₁))
  have htable := uniformOfFintype_map_concreteCounterWords (P κ) (count := 2 * (P κ).k)
    (by omega) (fun _ => (P κ).n * (2 * (P κ).η₁)) fun _ _ =>
      Nat.mul_le_mul_left (P κ).n (Nat.mul_le_mul_left 2 (Nat.le_max_left (P κ).η₁ (P κ).η₂))
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    show 2 * (P κ).k * ((P κ).n * (2 * (P κ).η₁)) = L + L by simp only [L]; ring] at htable
  simp only [prfIdealGame, concreteKeyPRFReduction, Encryption.gameOn,
    Protocols.FujisakiOkamoto.WordPKE.encrypt,
    show (kpke P).keyGen κ = keyGenWord (P κ) κ from rfl,
    show (kpkePRF P F).coinLen κ = κ from rfl,
    show (kpkePRF P F).encDet κ =
      (fun pk m r => encDetWord (P κ) pk m (encNoise (P κ) F r)) from rfl,
    show (kpkePRF P F).IsMessagePair = (kpke P).IsMessagePair from rfl,
    keyGenWord, ProbOracleComp.run_bind, ProbOracleComp.run_sample, run_concreteQueryNoise,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun matrix hmat => ?_
  rw [← BitString.uniformList_bind_split L L, ← htable, PMF.bind_map]
  refine congrArg _ (funext fun table => ?_)
  dsimp only [Function.comp_def]
  exact eval_concreteKeyPRF_tail_eq (F := F) A b κ
    (length_pk_keyWords_sampleMatrixResidues (P κ) κ hmat _ _)

private theorem afterKeyPRF_arith (cK dK cB dB κ lin pkLen r1 r2 : ℕ) :
    let B := κ + lin + pkLen + r1 + r2 + 1
    let D := max 1 (max dK (max 1 dK * dB))
    2 * (cK * (lin + 1) ^ dK) +
      cB * (κ + cK * (lin + 1) ^ dK + pkLen + r1 + r2 + 1) ^ dB + 4 ≤
      (2 * cK + cB * (cK + 2) ^ dB + 5) * B ^ D := by
  intro B D
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hK1 : cK * (lin + 1) ^ dK ≤ cK * 1 ^ dK * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp only [B]; omega)
  have hKm : cK * (lin + 1) ^ dK ≤ cK * 1 ^ dK * B ^ max 1 dK :=
    mul_pow_le_lin hB (le_max_right 1 dK) (by dsimp only [B]; omega)
  have hB1' := Nat.le_self_pow (by omega : max 1 dK ≠ 0) B
  have harg : κ + cK * (lin + 1) ^ dK + pkLen + r1 + r2 + 1 ≤ (cK + 2) * B ^ max 1 dK := by
    have hB2' : κ + pkLen + r1 + r2 + 1 ≤ 2 * B ^ max 1 dK :=
      (by dsimp only [B]; omega : _ ≤ 2 * B).trans (Nat.mul_le_mul_left 2 hB1')
    calc _ = (κ + pkLen + r1 + r2 + 1) + cK * (lin + 1) ^ dK := by ring
      _ ≤ 2 * B ^ max 1 dK + cK * 1 ^ dK * B ^ max 1 dK := add_le_add hB2' hKm
      _ = (cK + 2) * B ^ max 1 dK := by simp [one_pow]; ring
  have hB1 : cB * (κ + cK * (lin + 1) ^ dK + pkLen + r1 + r2 + 1) ^ dB ≤
      cB * (cK + 2) ^ dB * B ^ D :=
    mul_pow_le_scale hB (le_trans (le_max_right _ _) (le_max_right _ _)) harg
  have h4 : 4 ≤ 5 * B ^ D := by have := Nat.one_le_pow D B hB; omega
  calc _ ≤ 2 * (cK * 1 ^ dK * B ^ D) + cB * (cK + 2) ^ dB * B ^ D + 5 * B ^ D :=
        add_le_add (add_le_add (Nat.mul_le_mul_left 2 hK1) hB1) h4
    _ = _ := by simp [one_pow]; ring

private theorem afterKeyPRF_pkComp {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    let Z := encProd (encProd encUnary encMatrixResidues) encBits
    ComputableInPolyTime (fun z : (ℕ × List (List (List ℕ))) × List Bool =>
      (z.1.1, (keyWords (P z.1.1) z.1.2
        (z.2.take ((P z.1.1).k * ((P z.1.1).n * (2 * (P z.1.1).η₁))))
        (z.2.drop ((P z.1.1).k * ((P z.1.1).n * (2 * (P z.1.1).η₁))))).1))
      Z (encProd encUnary encBits) := by
  intro Z
  have hkZ : ComputableInPolyTime (fun z : (ℕ × List (List (List ℕ))) × List Bool => z.1.1)
      Z encUnary := by dsimp only [Z]; fun_prop
  have hmatZ : ComputableInPolyTime (fun z : (ℕ × List (List (List ℕ))) × List Bool => z.1.2)
      Z encMatrixResidues := by dsimp only [Z]; fun_prop
  have hbitsZ : ComputableInPolyTime (fun z : (ℕ × List (List (List ℕ))) × List Bool => z.2)
      Z encBits := by dsimp only [Z]; fun_prop
  have hLz : ComputableInPolyTime (fun z => (P z.1.1).k * ((P z.1.1).n * (2 * (P z.1.1).η₁)))
      Z encUnary := by dsimp only [Z]; fun_prop
  exact hkZ.prod ((ComputableInPolyTime.keyWords (hP.comp hkZ) hmatZ
    (ComputableInPolyTime.bitsTakeWithInput hbitsZ hLz)
    (ComputableInPolyTime.bitsDropWithInput hbitsZ hLz)).fst')

private theorem afterKeyPRF_encCt {P : ℕ → Params}
    {F : List Bool → List Bool → List Bool} (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ∃ c d : ℕ,
      ComputesInTimeOn (encProd (encProd encUnary encBits) encBits) encBits
        (fun q => c * (q.1.1 + q.1.2.length + q.2.length + 2) ^ d)
        (fun q => do
          let r ← BitString.sampleList q.1.1
          return encDetWord (P q.1.1) q.1.2 q.2 (encNoise (P q.1.1) F r)) := by
  let E1 := encProd (encProd encUnary encBits) encBits
  have hEnc : IsPPTOn E1 encBits (fun p : (ℕ × List Bool) × List Bool => do
      let r ← BitString.sampleList p.1.1
      return encDetWord (P p.1.1) p.1.2 p.2 (encNoise (P p.1.1) F r)) := by
    have hP2 := hP.comp (by dsimp only [E1]; polytime :
      ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool) × List Bool => z.1.1.1)
        (encProd E1 encBits) encUnary)
    have hcb : ComputableInPolyTime
        (fun z : ((ℕ × List Bool) × List Bool) × List Bool =>
          encDetWord (P z.1.1.1) z.1.1.2 z.1.2 (encNoise (P z.1.1.1) F z.2))
        (encProd E1 encBits) encBits :=
      ComputableInPolyTime.encDetWord hP2
        (by dsimp only [E1]; fun_prop) (by dsimp only [E1]; fun_prop)
        (ComputableInPolyTime.encNoise hP2 hF (by dsimp only [E1]; fun_prop))
    simpa [bind_pure_comp, Function.comp_def] using IsPPTOn.of_seeded
      (by dsimp only [E1]; fun_prop :
        ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E1 encUnary) hcb
  obtain ⟨tE, htE, hEncT⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hEnc
  obtain ⟨cE, dE, htEL⟩ := htE.exists_le
  refine ⟨cE * 5 ^ dE, dE, hEncT.mono fun q => (htEL q).trans ?_⟩
  have hlen : (E1 q).length + 1 ≤ 5 * (q.1.1 + q.1.2.length + q.2.length + 2) := by
    dsimp only [E1]
    enc_len
  rw [mul_assoc, ← Nat.mul_pow]
  exact Nat.mul_le_mul_left cE (Nat.pow_le_pow_left hlen dE)

private theorem afterKeyPRF_step {P : ℕ → Params}
    {F : List Bool → List Bool → List Bool} (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        ∃ T : ℕ → ℕ → ℕ,
          (∀ κ' lin, κ' = κ → T κ' lin ≤ C * (κ + lin + kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D) ∧
          (∀ κ' l1 l2, l1 ≤ l2 → T κ' l1 ≤ T κ' l2) ∧
          ComputesInTimeOn (encProd (encProd encUnary encMatrixResidues) encBits) encBool
            (fun z => T z.1.1 ((encProd (encProd encUnary encMatrixResidues) encBits z).length))
            (fun z => do
              let L := (P z.1.1).k * ((P z.1.1).n * (2 * (P z.1.1).η₁))
              let pk := (keyWords (P z.1.1) z.1.2 (z.2.take L) (z.2.drop L)).1
              if pk.length ≤ kpkePkLen (P z.1.1) then
                let choice ← A.choose z.1.1 pk
                mlweWordTailAux P A b (fun x msg => do
                  let r ← BitString.sampleList x.1
                  return encDetWord (P x.1) x.2 msg (encNoise (P x.1) F r))
                  (((z.1.1, pk), pk), choice)
              else pure false) := by
  let encCt : ℕ × List Bool → List Bool → ProbComp (List Bool) := fun x msg => do
    let r ← BitString.sampleList x.1
    return encDetWord (P x.1) x.2 msg (encNoise (P x.1) F r)
  obtain ⟨cE, dE, hEnc'⟩ := afterKeyPRF_encCt hP hF
  obtain ⟨cB, dB, hBody⟩ := computesInTimeOn_mlweWordReduction_body hP b (fun _ pk => pk)
    (ComputableInPolyTime.snd encUnary encBits) encCt hEnc'
  obtain ⟨cK, dK, hKT⟩ := computableInPolyTime_exists_timeAndSpace (afterKeyPRF_pkComp hP)
  refine ⟨2 * cK + cB * (cK + 2) ^ dB + 5, max 1 (max dK (max 1 dK * dB)), fun κ r A hA => ?_⟩
  rcases hA with ⟨⟨T₁, hT₁, hChoose⟩, ⟨T₂, hT₂, hGuess⟩⟩
  let T (κ' lin : ℕ) :=
    let t1M := if κ' = κ then r.1
      else Encryption.mono2D (fun l _ => T₁ κ' l) (kpkePkLen (P κ')) 0
    let t2M := if κ' = κ then r.2 else Encryption.mono2D (T₂ κ') t1M (ctLength (P κ'))
    2 * (cK * (lin + 1) ^ dK) +
      cB * (κ' + cK * (lin + 1) ^ dK + kpkePkLen (P κ') + t1M + t2M + 1) ^ dB + 4
  refine ⟨T, ?_, ?_,
    ((hBody κ r A T₁ T₂ hT₁ hChoose hT₂ hGuess).preprocess hKT).mono fun z => ?_⟩
  · intro κ' lin hκ
    subst hκ
    dsimp only [T]
    simp only [ite_true]
    exact afterKeyPRF_arith cK dK cB dB κ' lin (kpkePkLen (P κ')) r.1 r.2
  · intro κ' l1 l2 hl
    dsimp only [T]
    gcongr
  · let L := (P z.1.1).k * ((P z.1.1).n * (2 * (P z.1.1).η₁))
    let pk := (keyWords (P z.1.1) z.1.2 (z.2.take L) (z.2.drop L)).1
    have hmem : (z.1.1, pk) ∈ (ProbComp.eval (pure (z.1.1, pk))).support := by simp
    have hsub := hKT.computesInTimeOn.length_le z hmem
    have hp : (encProd encUnary encBits (z.1.1, pk)).length = 2 * z.1.1 + 1 + pk.length := by
      enc_len
    dsimp only [T, L, pk] at hsub hp ⊢
    gcongr
    omega

private theorem keyPRF_prefix_arith (cF dF cM dM cQ dQ lenE p1 B : ℕ)
    (hE : lenE + 1 ≤ 2 * B) (hp1 : p1 + 1 ≤ B) (hB : 1 ≤ B) :
    let D := max 1 (max dF (max dM (max 1 dM * dQ)))
    2 * (cF * (lenE + 1) ^ dF) +
      (2 * (cM * (p1 + 1) ^ dM) + cQ * (p1 + cM * (p1 + 1) ^ dM + 1) ^ dQ + 4) + 4 ≤
      (2 * cF * 2 ^ dF + 2 * cM + cQ * (cM + 2) ^ dQ + 14) * B ^ D := by
  intro D
  have hF1 : cF * (lenE + 1) ^ dF ≤ cF * 2 ^ dF * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) hE
  have hM1 : cM * (p1 + 1) ^ dM ≤ cM * 1 ^ dM * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by simpa using hp1)
  have hB1 := Nat.le_self_pow (by omega : max 1 dM ≠ 0) B
  have hMm : cM * (p1 + 1) ^ dM ≤ cM * 1 ^ dM * B ^ max 1 dM :=
    mul_pow_le_lin hB (le_max_right 1 dM) (by simpa using hp1)
  have harg : p1 + cM * (p1 + 1) ^ dM + 1 ≤ (cM + 2) * B ^ max 1 dM := by
    calc _ = (p1 + 1) + cM * (p1 + 1) ^ dM := by ring
      _ ≤ 2 * B ^ max 1 dM + cM * 1 ^ dM * B ^ max 1 dM :=
          add_le_add ((by omega : p1 + 1 ≤ 2 * B).trans (Nat.mul_le_mul_left 2 hB1)) hMm
      _ = (cM + 2) * B ^ max 1 dM := by simp [one_pow]; ring
  have hQ1 : cQ * (p1 + cM * (p1 + 1) ^ dM + 1) ^ dQ ≤ cQ * (cM + 2) ^ dQ * B ^ D :=
    mul_pow_le_scale hB
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) harg
  have hlin : 8 ≤ 14 * B ^ D := by have := Nat.one_le_pow D B hB; omega
  calc _ = 8 + 2 * (cF * (lenE + 1) ^ dF) + 2 * (cM * (p1 + 1) ^ dM) +
        cQ * (p1 + cM * (p1 + 1) ^ dM + 1) ^ dQ := by ring
    _ ≤ 14 * B ^ D + 2 * (cF * 2 ^ dF * B ^ D) + 2 * (cM * 1 ^ dM * B ^ D) +
        cQ * (cM + 2) ^ dQ * B ^ D :=
        add_le_add (add_le_add (add_le_add hlin (Nat.mul_le_mul_left 2 hF1))
          (Nat.mul_le_mul_left 2 hM1)) hQ1
    _ = _ := by simp [one_pow]; ring

private theorem keyPRF_prefix_step {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ c d : ℕ,
      ComputesOracleInTimeOn (encProd encUnary encBits)
        (encProd (encProd encUnary encMatrixResidues) encBits)
        (fun p => c * (p.1 + p.2.length + 1) ^ d)
        (fun p => do
          let m ← ProbOracleComp.sample (sampleMatrixResidues (P p.1) p.1)
          (fun bits => ((p.1, m), bits)) <$>
            concreteQueryNoise (P p.1) (2 * (P p.1).k)
              (fun _ => (P p.1).n * (2 * (P p.1).η₁))) := by
  let Frm := encProd encUnary encMatrixResidues
  obtain ⟨tM0, htM0, hMT0'⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_sampleMatrixResidues.preprocess (hP.prod ComputableInPolyTime.id'))
  have hMat : IsPPTOn encUnary (encProd encUnary Frm) (fun κ =>
      (fun matrix => (κ, (κ, matrix))) <$> sampleMatrixResidues (P κ) κ) :=
    ((isPPTOn_iff_exists_polyBounded_computesInTimeOn.mpr
        ⟨_, (((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 2)).add htM0,
          Encryption.computesInTimeOn_keep_input hMT0'⟩).map
      (by fun_prop : ComputableInPolyTime (fun z : ℕ × List (List (List ℕ)) => (z.1, z))
        Frm (encProd encUnary Frm))).congr fun κ => by simp [ProbComp.eval_map]
  obtain ⟨tM, htM, hMT0⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hMat
  obtain ⟨cM, dM, htML⟩ := htM.exists_le
  have hMT : ComputesInTimeOn encUnary (encProd encUnary Frm)
      (fun κ => cM * (κ + 1) ^ dM) _ :=
    hMT0.mono fun κ => by simpa [encUnary_apply] using htML κ
  obtain ⟨cQ, dQ, hNoise⟩ := queryNoise_retained hP (fun k => 2 * (P k).k) (by fun_prop)
    (fun k _ => (P k).n * (2 * (P k).η₁)) (by fun_prop) (fun k => (P k).n * (2 * (P k).η₁))
    (by fun_prop) (fun _ _ => le_rfl) Frm
  have h12 : ComputesOracleInTimeOn encUnary (encProd Frm encBits)
      (fun κ => 2 * (cM * (κ + 1) ^ dM) + cQ * (κ + cM * (κ + 1) ^ dM + 1) ^ dQ + 4)
      (fun κ => do
        let m ← ProbOracleComp.sample (sampleMatrixResidues (P κ) κ)
        (fun bits => ((κ, m), bits)) <$>
          concreteQueryNoise (P κ) (2 * (P κ).k) (fun _ => (P κ).n * (2 * (P κ).η₁))) := by
    refine (ComputesOracleInTimeOn.bind_sample_left hMT hNoise
      (t₂' := fun κ => cQ * (κ + cM * (κ + 1) ^ dM + 1) ^ dQ)
      fun κ q hq => ?_).congr fun κ _ _ _ => by
        simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, ProbComp.eval_map,
          PMF.bind_map, ProbOracleComp.runWith_map]
        rfl
    have hlen := hMT.length_le κ hq
    have hqL : (encProd encUnary Frm q).length = 2 * q.1 + 1 + (Frm q.2).length := by enc_len
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
    obtain ⟨_, _, heq⟩ := hq
    rw [(Prod.mk.inj heq).1.symm]
    rw [hqL] at hlen
    exact Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ)
  obtain ⟨cF, dF, hFT⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.fst encUnary encBits)
  refine ⟨2 * cF * 2 ^ dF + 2 * cM + cQ * (cM + 2) ^ dQ + 14,
      max 1 (max dF (max dM (max 1 dM * dQ))), (h12.preprocess hFT).mono fun p => ?_⟩
  exact keyPRF_prefix_arith cF dF cM dM cQ dQ (encProd encUnary encBits p).length p.1
    (p.1 + p.2.length + 1) (by enc_len) (by omega) (by omega)

private theorem keyPRFReduction_arith (cPre dPre cA dA κ pkLen r1 r2 : ℕ) :
    let B := κ + pkLen + r1 + r2 + 1
    let D := max 1 (max dPre (max 1 dPre * dA))
    2 * (cPre * (κ + 0 + 1) ^ dPre) +
      cA * (κ + cPre * (κ + 0 + 1) ^ dPre + pkLen + r1 + r2 + 1) ^ dA + 4 ≤
      (2 * cPre + cA * (cPre + 2) ^ dA + 4) * B ^ D := by
  intro B D
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hQ1 : cPre * (κ + 0 + 1) ^ dPre ≤ cPre * 1 ^ dPre * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp only [B]; omega)
  have hq : cPre * (κ + 0 + 1) ^ dPre ≤ cPre * 1 ^ dPre * B ^ max 1 dPre :=
    mul_pow_le_lin hB (le_max_right 1 dPre) (by dsimp only [B]; omega)
  have hB1 := Nat.le_self_pow (by omega : max 1 dPre ≠ 0) B
  have harg : κ + cPre * (κ + 0 + 1) ^ dPre + pkLen + r1 + r2 + 1 ≤
      (cPre + 2) * B ^ max 1 dPre := by
    have hB2 : κ + pkLen + r1 + r2 + 1 ≤ 2 * B ^ max 1 dPre :=
      (by dsimp only [B]; omega : _ ≤ 2 * B).trans (Nat.mul_le_mul_left 2 hB1)
    calc _ = (κ + pkLen + r1 + r2 + 1) + cPre * (κ + 0 + 1) ^ dPre := by ring
      _ ≤ 2 * B ^ max 1 dPre + cPre * 1 ^ dPre * B ^ max 1 dPre := add_le_add hB2 hq
      _ = (cPre + 2) * B ^ max 1 dPre := by simp [one_pow]; ring
  have hT1 : cA * (κ + cPre * (κ + 0 + 1) ^ dPre + pkLen + r1 + r2 + 1) ^ dA ≤
      cA * (cPre + 2) ^ dA * B ^ D :=
    mul_pow_le_scale hB (le_trans (le_max_right _ _) (le_max_right _ _)) harg
  have h4 : 4 ≤ 4 * B ^ D := by have := Nat.one_le_pow D B hB; omega
  calc _ ≤ 2 * (cPre * 1 ^ dPre * B ^ D) + cA * (cPre + 2) ^ dA * B ^ D + 4 * B ^ D :=
        add_le_add (add_le_add (Nat.mul_le_mul_left 2 hQ1) hT1) h4
    _ = _ := by simp [one_pow]; ring

private theorem withinTimeAndQueries_keyPRFReduction_aux {P : ℕ → Params}
    {F : List Bool → List Bool → List Bool} (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        Game.WithinTimeAndQueries encBool κ
          (C * (κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1) ^ D, 2 * (P κ).k)
          (concreteKeyPRFReduction P F A b) := by
  obtain ⟨cPre, dPre, hPre⟩ := keyPRF_prefix_step hP
  obtain ⟨cA, dA, hAfter⟩ := afterKeyPRF_step (F := F) hP hF b
  refine ⟨2 * cPre + cA * (cPre + 2) ^ dA + 4,
      max 1 (max dPre (max 1 dPre * dA)), fun κ r A hA => ?_⟩
  obtain ⟨T, hT_bd, hT_mono, hT⟩ := hAfter κ r A hA
  refine ⟨⟨fun k lw => 2 * (cPre * (k + lw + 1) ^ dPre) +
      T k (cPre * (k + lw + 1) ^ dPre) + 4, ?_, ?_⟩, ?_⟩
  · intro lw hlw
    obtain rfl : lw = 0 := Nat.le_zero.mp hlw
    have hBd : T κ (cPre * (κ + 0 + 1) ^ dPre) ≤ _ := hT_bd κ _ rfl
    have harith := keyPRFReduction_arith cPre dPre cA dA κ (kpkePkLen (P κ)) r.1 r.2
    have hle : κ + kpkePkLen (P κ) + r.1 + r.2 + 1 ≤
        κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1 := by omega
    refine (add_le_add (add_le_add le_rfl hBd) le_rfl).trans (harith.trans ?_)
    dsimp only
    gcongr
  · have hBind := hPre.bind_sample_right hT
        (t₂' := fun p => T p.1 (cPre * (p.1 + p.2.length + 1) ^ dPre))
        fun p State oracle s s' q hq => by
      have hlen := hPre.length_le p oracle s s' hq
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample] at hq
      obtain ⟨⟨m, s1⟩, _, hq'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hq
      rw [ProbOracleComp.runWith_map] at hq'
      obtain ⟨z, _, heq2⟩ := (PMF.mem_support_map_iff _ _ _).mp hq'
      rw [(congrArg (fun x => x.1.1) (Prod.mk.inj heq2).1).symm]
      exact hT_mono _ _ _ hlen
    refine hBind.congr fun p State oracle s => ?_
    unfold concreteKeyPRFReduction
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample_bind,
      ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbComp.eval (sampleMatrixResidues (P p.1) p.1)))
      (funext fun matrix => ?_)
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, PMF.bind_map]
    refine congrArg (PMF.bind (ProbOracleComp.runWith oracle
        (concreteQueryNoise (P p.1) (2 * (P p.1).k)
          (fun _ => (P p.1).n * (2 * (P p.1).η₁))) s))
      (funext fun ⟨bits, s1⟩ => ?_)
    simp [Prod.map, ProbOracleComp.runWith_sample]
  · have hq : (concreteKeyPRFReduction P F A b κ []).IsQueryBounded (0 + (2 * (P κ).k + 0)) := by
      unfold concreteKeyPRFReduction
      exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun _ =>
        OracleComp.IsCostBounded.bind (isQueryBounded_concreteQueryNoise ..) fun _ =>
          ProbOracleComp.IsQueryBounded.sample _
    simpa using hq

private noncomputable def concreteEncPRFReduction (P : ℕ → Params)
    (A : Encryption.WordAdversary) (b : Bool) : OracleDistinguisher := fun κ _ => do
  let keys ← ProbOracleComp.sample (keyGenWord (P κ) κ)
  let choice ← ProbOracleComp.sample (A.choose κ keys.1)
  if (kpke P).IsMessagePair κ keys.1 (Encryption.ChoiceOut.msg₀ choice)
      (Encryption.ChoiceOut.msg₁ choice) then do
    let coins ← concreteQueryNoise (P κ) (2 * (P κ).k + 1) (encWidth (P κ))
    ProbOracleComp.sample (A.guess κ (Encryption.ChoiceOut.state choice)
      (encDetWord (P κ) keys.1 (if b then Encryption.ChoiceOut.msg₁ choice
        else Encryption.ChoiceOut.msg₀ choice) coins))
  else
    pure false

private theorem eval_prfRealGame_concreteEncPRFReduction (P : ℕ → Params)
    (F : List Bool → List Bool → List Bool) (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval (prfRealGame (fun κ => nonceLen (P κ)) F
        (concreteEncPRFReduction P A b) κ) =
      ProbComp.eval (prfRealGame (fun κ => nonceLen (P κ)) F (encPRFReduction P A b) κ) := by
  rw [eval_prfRealGame_encPRFReduction]
  simp only [prfRealGame, concreteEncPRFReduction, Encryption.gameOn,
    Protocols.FujisakiOkamoto.WordPKE.encrypt,
    show (kpke P).keyGen κ = keyGenWord (P κ) κ from rfl,
    show (kpkePRF P F).IsMessagePair = (kpke P).IsMessagePair from rfl,
    show (kpkePRF P F).coinLen κ = κ from rfl,
    show (kpkePRF P F).encDet κ =
      (fun pk m r => encDetWord (P κ) pk m (encNoise (P κ) F r)) from rfl,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    BitString.eval_sampleList]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun keys => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ keys.1 (Encryption.ChoiceOut.msg₀ choice)
      (Encryption.ChoiceOut.msg₁ choice)
  · simp only [hv, ↓reduceIte, ProbOracleComp.run_bind, run_concreteQueryNoise_prfOracle,
      pure_bind, ProbOracleComp.run_sample, ProbComp.eval_bind, PMF.bind_bind,
      ProbComp.eval_pure, PMF.pure_bind, BitString.eval_sampleList, encNoise]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.bind_const]

private theorem eval_prfIdealGame_concreteEncPRFReduction (P : ℕ → Params)
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    ProbComp.eval (prfIdealGame (fun κ => nonceLen (P κ)) (fun κ => prfLen (P κ))
        (concreteEncPRFReduction P A b) κ) =
      ProbComp.eval (prfIdealGame (fun κ => nonceLen (P κ)) (fun κ => prfLen (P κ))
        (encPRFReduction P A b) κ) := by
  rw [eval_prfIdealGame_encPRFReduction]
  have hread := uniformOfFintype_map_concreteCounterWords (P κ) (le_refl _) (encWidth (P κ))
    fun N _ => by
      unfold encWidth prfLen
      split_ifs
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_left _ _))
      · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right _ _))
  have hsum : ∑ N ∈ Finset.range (2 * (P κ).k + 1), encWidth (P κ) N = coinLength (P κ) := by
    have hw₁ (N) (hN : N ∈ Finset.range (P κ).k) :
        encWidth (P κ) N = (P κ).n * (2 * (P κ).η₁) := by
      have := Finset.mem_range.mp hN
      unfold encWidth; split_ifs; omega
    have hw₂ (N) (_ : N ∈ Finset.range (P κ).k) :
        encWidth (P κ) ((P κ).k + N) = (P κ).n * (2 * (P κ).η₂) := by
      unfold encWidth; split_ifs <;> omega
    have hlast : encWidth (P κ) (2 * (P κ).k) = (P κ).n * (2 * (P κ).η₂) := by
      unfold encWidth; split_ifs <;> omega
    rw [Finset.sum_range_succ, hlast, show 2 * (P κ).k = (P κ).k + (P κ).k by omega,
      Finset.sum_range_add, Finset.sum_congr rfl hw₁, Finset.sum_congr rfl hw₂, Finset.sum_const,
      Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul]
    rfl
  rw [hsum] at hread
  simp only [prfIdealGame, concreteEncPRFReduction, Encryption.gameOn,
    Protocols.FujisakiOkamoto.WordPKE.encrypt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun keys => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ keys.1 (Encryption.ChoiceOut.msg₀ choice)
      (Encryption.ChoiceOut.msg₁ choice)
  · simp only [hv, ↓reduceIte, ProbOracleComp.run_bind, run_concreteQueryNoise, pure_bind,
      ProbOracleComp.run_sample, BitString.eval_sampleList, pmf_norm]
    rw [show (kpke P).coinLen κ = coinLength (P κ) from rfl, ← hread, PMF.bind_map]
    rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure,
      PMF.bind_const]

private theorem encPRF_qPrep {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams) :
    let E2 := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
    ∃ cQ dQ : ℕ, ComputesOracleInTimeOn E2 (encProd E2 encBits)
      (fun y => cQ * ((E2 y).length + 1) ^ dQ)
      (fun y => (fun bits => (y, bits)) <$>
        concreteQueryNoise (P y.1.1) (2 * (P y.1.1).k + 1) (encWidth (P y.1.1))) := by
  intro E2
  obtain ⟨cQ, dQ, hQ⟩ := queryNoise_retained hP
    (fun k => 2 * (P k).k + 1) (by fun_prop) (fun k N => encWidth (P k) N)
    (ComputableInPolyTime.encWidth (hP.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary))
    (fun k => (P k).n * (2 * (P k).η₁) + (P k).n * (2 * (P k).η₂)) (by fun_prop)
    (fun k N => by unfold encWidth; split_ifs <;> omega) E2
  obtain ⟨cR, dR, hRT⟩ := computableInPolyTime_exists_timeAndSpace
    ((by polytime : ComputableInPolyTime (fun y => y.1.1) E2 encUnary).prod
      (ComputableInPolyTime.id' (encIn := E2)))
  refine ⟨2 * cR + cQ * 2 ^ dQ + 5, max 1 (max dR dQ), (hQ.preprocess hRT).mono fun y => ?_⟩
  let B := (E2 y).length + 1
  let D := max 1 (max dR dQ)
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hlen : y.1.1 ≤ (E2 y).length := by dsimp only [E2]; enc_len
  have hR : cR * B ^ dR ≤ cR * 1 ^ dR * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp only [B]; omega)
  have hQ' : cQ * (y.1.1 + (E2 y).length + 1) ^ dQ ≤ cQ * 2 ^ dQ * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_right _ _) (le_max_right _ _)) (by dsimp only [B]; omega)
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hlin : 4 ≤ 5 * B ^ D := by have := Nat.one_le_pow D B hB; omega
  calc _ = 4 + 2 * (cR * B ^ dR) + cQ * (y.1.1 + (E2 y).length + 1) ^ dQ := by
        dsimp only [B]; ring
    _ ≤ 5 * B ^ D + 2 * (cR * 1 ^ dR * B ^ D) + cQ * 2 ^ dQ * B ^ D :=
        add_le_add (add_le_add hlin (Nat.mul_le_mul_left 2 hR)) hQ'
    _ = _ := by simp [one_pow]; ring

private theorem encPRF_cond_step {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams)
    (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary) (T₂ : ℕ → ℕ → ℕ → ℕ),
        (∀ l₁ ≤ r.1, ∀ l₂ ≤ ctLength (P κ), T₂ κ l₁ l₂ ≤ r.2) →
        ComputesInTimeOn Encryption.encGuessInput encBool
          (fun p => T₂ p.1 p.2.1.length p.2.2.length) (fun p => A.guess p.1 p.2.1 p.2.2) →
        ComputesOracleInTimeOn
          (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits)) encBool
          (fun y =>
            let chL := (Encryption.encChoiceOut encBits y.2).length
            let t2M := if y.1.1 = κ ∧ chL ≤ r.1
              then r.2 else Encryption.mono2D (T₂ y.1.1) chL (ctLength (P y.1.1))
            C * ((encProd (encProd encUnary encBits)
              (Encryption.encChoiceOut encBits) y).length + 1) ^ D + t2M + 1)
          (fun y =>
            if (kpke P).IsMessagePair y.1.1 y.1.2 (Encryption.ChoiceOut.msg₀ y.2)
                (Encryption.ChoiceOut.msg₁ y.2) then do
              let coins ← concreteQueryNoise (P y.1.1) (2 * (P y.1.1).k + 1) (encWidth (P y.1.1))
              ProbOracleComp.sample (A.guess y.1.1 (Encryption.ChoiceOut.state y.2)
                (encDetWord (P y.1.1) y.1.2 (if b then Encryption.ChoiceOut.msg₁ y.2
                  else Encryption.ChoiceOut.msg₀ y.2) coins))
            else pure false) := by
  let E2 := encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
  obtain ⟨cQ, dQ, hQ⟩ := encPRF_qPrep hP
  obtain ⟨cY, dY, hYes⟩ := encPRF_yes_step hP b
  have hvalid : ComputableInPolyTime (fun y : (ℕ × List Bool) × Encryption.ChoiceOut (List Bool) =>
      (kpke P).IsMessagePair y.1.1 y.1.2 (Encryption.ChoiceOut.msg₀ y.2)
        (Encryption.ChoiceOut.msg₁ y.2)) E2 encBool := by
    simp only [Protocols.FujisakiOkamoto.WordPKE.IsMessagePair, kpke]
    have hP0 := hP.comp (by polytime :
      ComputableInPolyTime (fun y : (ℕ × List Bool) × Encryption.ChoiceOut (List Bool) => y.1.1)
        E2 encUnary)
    fun_prop
  obtain ⟨cV, dV, hVT⟩ := computableInPolyTime_exists_timeAndSpace hvalid
  refine ⟨cV + 2 * cQ + cY * (cQ + 1) ^ dY + 8, max 1 (max dV (max dQ (max 1 dQ * dY))),
      fun κ r A T₂ hT₂ hGuess => ?_⟩
  have hBind := hQ.bind_sample_right (hYes κ r A T₂ hT₂ hGuess)
    (t₂' := fun y =>
      let chL := (Encryption.encChoiceOut encBits y.2).length
      let t2M := if y.1.1 = κ ∧ chL ≤ r.1
        then r.2 else Encryption.mono2D (T₂ y.1.1) chL (ctLength (P y.1.1))
      cY * (cQ * ((E2 y).length + 1) ^ dQ + 1) ^ dY + t2M + 1)
    fun y State oracle s s' z hz => by
      have hlen := hQ.length_le y oracle s s' hz
      rw [ProbOracleComp.runWith_map] at hz
      obtain ⟨⟨w, sOut⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      rw [congrArg Prod.fst (Prod.mk.inj heq).1.symm]
      dsimp only [E2] at hlen ⊢
      gcongr
  refine (Encryption.computesOracleInTimeOn_condFalse hVT (hBind.congr fun y _ _ _ => by
      simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample])).mono fun y => ?_
  let S := (E2 y).length + 1
  let D := max 1 (max dV (max dQ (max 1 dQ * dY)))
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hV1 : cV * S ^ dV ≤ cV * S ^ D :=
    Nat.mul_le_mul_left cV (Nat.pow_le_pow_right hS (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hQ1 : cQ * S ^ dQ ≤ cQ * S ^ D :=
    Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hS
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hS1' := Nat.le_self_pow (by omega : max 1 dQ ≠ 0) S
  have hq : cQ * S ^ dQ ≤ cQ * S ^ max 1 dQ :=
    Nat.mul_le_mul_left cQ (Nat.pow_le_pow_right hS (le_max_right 1 dQ))
  have hY1 : cY * (cQ * S ^ dQ + 1) ^ dY ≤ cY * (cQ + 1) ^ dY * S ^ D :=
    mul_pow_le_scale hS
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by rw [Nat.add_mul]; omega : cQ * S ^ dQ + 1 ≤ (cQ + 1) * S ^ max 1 dQ)
  let t2M := if y.1.1 = κ ∧ (Encryption.encChoiceOut encBits y.2).length ≤ r.1 then r.2
    else Encryption.mono2D (T₂ y.1.1) (Encryption.encChoiceOut encBits y.2).length
      (ctLength (P y.1.1))
  have hS1 : S ≤ S ^ D := Nat.le_self_pow (by dsimp only [D]; omega) S
  have hlin : (E2 y).length + 7 ≤ 8 * S ^ D :=
    (by dsimp only [S]; omega : (E2 y).length + 7 ≤ 8 * S).trans (Nat.mul_le_mul_left 8 hS1)
  dsimp only at hV1 hQ1 hY1 ⊢
  calc cV * S ^ dV + (E2 y).length + 2 + (1 + (2 * (cQ * S ^ dQ) +
        (cY * (cQ * S ^ dQ + 1) ^ dY + t2M + 1) + 4))
      = cV * S ^ dV + 2 * (cQ * S ^ dQ) + cY * (cQ * S ^ dQ + 1) ^ dY +
          ((E2 y).length + 7) + (t2M + 1) := by dsimp only [S]; ring
    _ ≤ cV * S ^ D + 2 * (cQ * S ^ D) + cY * (cQ + 1) ^ dY * S ^ D + 8 * S ^ D + (t2M + 1) :=
        add_le_add (add_le_add (add_le_add (add_le_add hV1 (Nat.mul_le_mul_left 2 hQ1)) hY1) hlin)
          le_rfl
    _ = _ := by dsimp only [E2, S, D, t2M]; ring

private theorem encPRF_prefix_arith (cF dF cK dK cI dI lenE1 x1 B : ℕ)
    (hE1 : lenE1 + 1 ≤ 2 * B) (hx1 : x1 + 1 ≤ B) (hB : 1 ≤ B) (t1M : ℕ) (ht1le : t1M ≤ B) :
    let D := max 1 (max dF (max dK (max 1 dK * dI)))
    2 * (cF * (lenE1 + 1) ^ dF) +
      (2 * (cK * (x1 + 1) ^ dK) +
        (6 * (cK * (x1 + 1) ^ dK) + 2 * t1M +
          cI * (2 * (cK * (x1 + 1) ^ dK) + 1 + t1M + 1) ^ dI + 8) + 4) + 4 ≤
      (2 * cF * 2 ^ dF + 8 * cK + 18 + cI * (4 * cK + 6) ^ dI) * B ^ D := by
  intro D
  have hF1 : cF * (lenE1 + 1) ^ dF ≤ cF * 2 ^ dF * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) hE1
  have hK1 : cK * (x1 + 1) ^ dK ≤ cK * 1 ^ dK * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (by simpa using hx1)
  have hB1 := Nat.le_self_pow (by omega : max 1 dK ≠ 0) B
  have hKm : cK * (x1 + 1) ^ dK ≤ cK * 1 ^ dK * B ^ max 1 dK :=
    mul_pow_le_lin hB (le_max_right 1 dK) (by simpa using hx1)
  have harg : 2 * (cK * (x1 + 1) ^ dK) + 1 + t1M + 1 ≤ (4 * cK + 6) * B ^ max 1 dK := by
    have ht1 : t1M + 2 ≤ 6 * B ^ max 1 dK :=
      (by omega : t1M + 2 ≤ 6 * B).trans (Nat.mul_le_mul_left 6 hB1)
    calc _ = 2 * (cK * (x1 + 1) ^ dK) + (t1M + 2) := by ring
      _ ≤ 4 * (cK * 1 ^ dK * B ^ max 1 dK) + 6 * B ^ max 1 dK :=
          add_le_add (by omega) ht1
      _ = (4 * cK + 6) * B ^ max 1 dK := by simp [one_pow]; ring
  have hI1 : cI * (2 * (cK * (x1 + 1) ^ dK) + 1 + t1M + 1) ^ dI ≤
      cI * (4 * cK + 6) ^ dI * B ^ D :=
    mul_pow_le_scale hB
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) harg
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hlin' : 2 * t1M + 16 ≤ 18 * B ^ D := by omega
  calc _ = (2 * t1M + 16) + 2 * (cF * (lenE1 + 1) ^ dF) + 8 * (cK * (x1 + 1) ^ dK) +
        cI * (2 * (cK * (x1 + 1) ^ dK) + 1 + t1M + 1) ^ dI := by ring
    _ ≤ 18 * B ^ D + 2 * (cF * 2 ^ dF * B ^ D) + 8 * (cK * 1 ^ dK * B ^ D) +
        cI * (4 * cK + 6) ^ dI * B ^ D :=
        add_le_add (add_le_add (add_le_add hlin' (Nat.mul_le_mul_left 2 hF1))
          (Nat.mul_le_mul_left 8 hK1)) hI1
    _ = _ := by simp [one_pow]; ring

private theorem encPRF_prefix_step {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary) (T₁ : ℕ → ℕ → ℕ),
        (∀ l ≤ kpkePkLen (P κ), T₁ κ l ≤ r.1) →
        ComputesInTimeOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
          (fun p => T₁ p.1 p.2.length) (fun p => A.choose p.1 p.2) →
        ComputesInTimeOn (encProd encUnary encBits)
          (encProd (encProd encUnary encBits) (Encryption.encChoiceOut encBits))
          (fun x => C * (x.1 + x.2.length + kpkePkLen (P x.1) +
            (if x.1 = κ then r.1
              else Encryption.mono2D (fun l _ => T₁ x.1 l) (kpkePkLen (P x.1)) 0) + 1) ^ D)
          (fun x => do
            let keys ← keyGenWord (P x.1) x.1
            let choice ← A.choose x.1 keys.1
            return ((x.1, keys.1), choice)) := by
  let E1 := encProd encUnary encBits
  let Ch := Encryption.encChoiceOut encBits
  obtain ⟨tK0, htK0, hKT0'⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_keyGenWord.preprocess (hP.prod ComputableInPolyTime.id'))
  have hKG : IsPPTOn encUnary E1 (fun k => (fun keys => (k, keys.1)) <$> keyGenWord (P k) k) :=
    ((isPPTOn_iff_exists_polyBounded_computesInTimeOn.mpr
        ⟨_, (((PolyBounded.const 3).mul PolyBounded.self).add (PolyBounded.const 2)).add htK0,
          Encryption.computesInTimeOn_keep_input hKT0'⟩).map
      (by fun_prop : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => (z.1, z.2.1))
        (encProd encUnary (encProd encBits encBits)) E1)).congr fun k => by
      simp [ProbComp.eval_map]
  obtain ⟨tK, htK, hKT0⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp hKG
  obtain ⟨cK, dK, htKL⟩ := htK.exists_le
  have hKT : ComputesInTimeOn encUnary E1 (fun k => cK * (k + 1) ^ dK) _ :=
    hKT0.mono fun k => by simpa [encUnary_apply] using htKL k
  obtain ⟨cF, dF, hFT⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.fst encUnary encBits)
  obtain ⟨cI, dI, hId⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.id' (encIn := encProd E1 Ch))
  refine ⟨2 * cF * 2 ^ dF + 8 * cK + 18 + cI * (4 * cK + 6) ^ dI,
      max 1 (max dF (max dK (max 1 dK * dI))), fun κ r A T₁ hT₁ hChoose => ?_⟩
  let t1M (x1 : ℕ) := if x1 = κ then r.1
    else Encryption.mono2D (fun l _ => T₁ x1 l) (kpkePkLen (P x1)) 0
  have hChMap : ComputesInTimeOn E1 (encProd E1 Ch)
      (fun q => 6 * (E1 q).length + 2 * T₁ q.1 q.2.length +
        cI * (2 * (E1 q).length + 1 + T₁ q.1 q.2.length + 1) ^ dI + 8)
      (fun q => (fun c => (q, c)) <$> A.choose q.1 q.2) :=
    Encryption.computesInTimeOn_map_with hChoose hId
      (tf' := fun q => cI * (2 * (E1 q).length + 1 + T₁ q.1 q.2.length + 1) ^ dI)
      fun q c hc => by
        have hlen : (encProd E1 Ch (q, c)).length = 2 * (E1 q).length + 1 + (Ch c).length := by
          dsimp only [E1, Ch]; enc_len
        have hcL : (Ch c).length ≤ T₁ q.1 q.2.length := by
          dsimp only [Ch]; exact hChoose.length_le q hc
        rw [hlen]; gcongr
  have hBind := (hKT.bind hChMap (t₂' := fun k =>
      6 * (cK * (k + 1) ^ dK) + 2 * t1M k + cI * (2 * (cK * (k + 1) ^ dK) + 1 + t1M k + 1) ^ dI + 8)
    fun k q hq => by
      have hlen : (E1 q).length ≤ cK * (k + 1) ^ dK := by
        dsimp only [E1]; exact hKT.length_le k hq
      rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
      obtain ⟨keys, hkeys, rfl⟩ := hq
      have hpk := length_pk_of_mem_support_keyGenWord (P k) k hkeys
      have ht1 : T₁ k keys.1.length ≤ t1M k := by
        dsimp only [t1M]
        split_ifs with hκ
        · subst hκ; exact hT₁ _ hpk
        · exact (Encryption.le_mono2D (fun l _ => T₁ k l) _ _).trans
            (Encryption.mono2D_mono (fun l _ => T₁ k l) hpk le_rfl)
      gcongr).preprocess hFT
  refine (hBind.mono fun x => ?_).congr fun x => by simp [ProbComp.eval_bind, ProbComp.eval_map]
  exact encPRF_prefix_arith cF dF cK dK cI dI (E1 x).length x.1
    (x.1 + x.2.length + kpkePkLen (P x.1) + t1M x.1 + 1) (by dsimp only [E1]; enc_len) (by omega)
    (by omega) (t1M x.1) (by omega)

private theorem encPRFReduction_arith (cPre dPre cCond dCond κ pkLen ctLen r1 r2 : ℕ) :
    let B := κ + pkLen + ctLen + r1 + r2 + 1
    let D := max 1 (max dPre (max 1 dPre * dCond))
    let preB0 := cPre * (κ + 0 + pkLen + r1 + 1) ^ dPre
    2 * preB0 + (cCond * (preB0 + 1) ^ dCond + r2 + 1) + 4 ≤
      (2 * cPre + cCond * (cPre + 1) ^ dCond + 6) * B ^ D := by
  intro B D preB0
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hP1 : preB0 ≤ cPre * 1 ^ dPre * B ^ D :=
    mul_pow_le_lin hB (le_trans (le_max_left _ _) (le_max_right _ _)) (by dsimp only [B]; omega)
  have hPm : preB0 ≤ cPre * 1 ^ dPre * B ^ max 1 dPre :=
    mul_pow_le_lin hB (le_max_right 1 dPre) (by dsimp only [B]; omega)
  have hB1 := Nat.le_self_pow (by omega : max 1 dPre ≠ 0) B
  have hC1 : cCond * (preB0 + 1) ^ dCond ≤ cCond * (cPre + 1) ^ dCond * B ^ D :=
    mul_pow_le_scale hB (le_trans (le_max_right _ _) (le_max_right _ _))
      (by
        calc preB0 + 1 ≤ cPre * 1 ^ dPre * B ^ max 1 dPre + 1 := add_le_add hPm le_rfl
          _ ≤ cPre * 1 ^ dPre * B ^ max 1 dPre + B ^ max 1 dPre :=
              add_le_add le_rfl (Nat.one_le_pow (max 1 dPre) B hB)
          _ = (cPre + 1) * B ^ max 1 dPre := by simp [one_pow]; ring)
  have hBD : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hlin : r2 + 5 ≤ 6 * B ^ D := by dsimp only [B] at hBD ⊢; omega
  calc _ = (r2 + 5) + 2 * preB0 + cCond * (preB0 + 1) ^ dCond := by ring
    _ ≤ 6 * B ^ D + 2 * (cPre * 1 ^ dPre * B ^ D) + cCond * (cPre + 1) ^ dCond * B ^ D :=
        add_le_add (add_le_add hlin (Nat.mul_le_mul_left 2 hP1)) hC1
    _ = _ := by simp [one_pow]; ring

private theorem isQueryBounded_concreteEncPRFReduction {P : ℕ → Params}
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    (concreteEncPRFReduction P A b κ []).IsQueryBounded (2 * (P κ).k + 1) := by
  have hq : (concreteEncPRFReduction P A b κ []).IsQueryBounded
      (0 + (0 + ((2 * (P κ).k + 1) + 0))) := by
    unfold concreteEncPRFReduction
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun keys =>
      OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun choice => ?_
    by_cases hv : (kpke P).IsMessagePair κ keys.1 (Encryption.ChoiceOut.msg₀ choice)
        (Encryption.ChoiceOut.msg₁ choice)
    · simp only [hv, ↓reduceIte]
      exact OracleComp.IsCostBounded.bind (isQueryBounded_concreteQueryNoise ..) fun _ =>
        ProbOracleComp.IsQueryBounded.sample _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
  simpa using hq

private theorem withinTimeAndQueries_encPRFReduction_aux {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ∃ C D : ℕ,
      ∀ (κ : ℕ) (r : ℕ × ℕ) (A : Encryption.WordAdversary),
        Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)) κ r A →
        Game.WithinTimeAndQueries encBool κ
          (C * (κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1) ^ D, 2 * (P κ).k + 1)
          (concreteEncPRFReduction P A b) := by
  obtain ⟨cPre, dPre, hPre⟩ := encPRF_prefix_step hP
  obtain ⟨cCond, dCond, hCond⟩ := encPRF_cond_step hP b
  refine ⟨2 * cPre + cCond * (cPre + 1) ^ dCond + 6, max 1 (max dPre (max 1 dPre * dCond)),
      fun κ r A hA => ?_⟩
  rcases hA with ⟨⟨T₁, hT₁, hChoose⟩, ⟨T₂, hT₂, hGuess⟩⟩
  have h1 := hPre κ r A T₁ hT₁ hChoose
  have h2 := hCond κ r A T₂ hT₂ hGuess
  let t1M (x1 : ℕ) := if x1 = κ then r.1
    else Encryption.mono2D (fun l _ => T₁ x1 l) (kpkePkLen (P x1)) 0
  let t2M (x1 : ℕ) := if x1 = κ then r.2
    else Encryption.mono2D (T₂ x1) (t1M x1) (ctLength (P x1))
  let preB (p : ℕ × List Bool) :=
    cPre * (p.1 + p.2.length + kpkePkLen (P p.1) + t1M p.1 + 1) ^ dPre
  have hBind := (ComputesOracleInTimeOn.bind_sample_left h1 h2
      (t₂' := fun p => cCond * (preB p + 1) ^ dCond + t2M p.1 + 1)
      fun p y hy => by
        have hlen := h1.length_le p hy
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
          PMF.mem_support_pure_iff] at hy
        obtain ⟨keys, hkeys, ch, hch, rfl⟩ := hy
        have hpk := length_pk_of_mem_support_keyGenWord (P p.1) p.1 hkeys
        have hch1 := hChoose.length_le p.1 keys.1 hch
        have hchT : (Encryption.encChoiceOut encBits ch).length ≤ t1M p.1 := by
          dsimp only [t1M]
          by_cases hκ : p.1 = κ
          · rw [hκ] at hch1 hpk
            simpa [hκ] using hch1.trans (hT₁ _ hpk)
          · simp only [hκ, ite_false]
            exact hch1.trans
              ((Encryption.le_mono2D (fun l _ => T₁ p.1 l) _ _).trans
                (Encryption.mono2D_mono (fun l _ => T₁ p.1 l) hpk le_rfl))
        have ht2 : (if p.1 = κ ∧ (Encryption.encChoiceOut encBits ch).length ≤ r.1 then r.2
            else Encryption.mono2D (T₂ p.1) (Encryption.encChoiceOut encBits ch).length
              (ctLength (P p.1))) ≤ t2M p.1 := by
          dsimp only [t2M]
          by_cases hκ : p.1 = κ
          · simp only [t1M, hκ, ite_true] at hchT
            simp only [hκ, hchT, and_self, ite_true, le_rfl]
          · simp only [hκ, false_and, ite_false]
            exact Encryption.mono2D_mono _ hchT le_rfl
        dsimp only [preB]; gcongr).congr
      (program' := fun p => concreteEncPRFReduction P A b p.1 p.2)
      fun p _ _ _ => by
        simp only [concreteEncPRFReduction, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, pmf_norm, Function.comp_def]
  let T (k lw : ℕ) : ℕ :=
    2 * (cPre * (k + lw + kpkePkLen (P k) + t1M k + 1) ^ dPre) +
      (cCond * (cPre * (k + lw + kpkePkLen (P k) + t1M k + 1) ^ dPre + 1) ^ dCond + t2M k + 1) + 4
  refine ⟨⟨T, fun lw hlw => ?_, hBind.mono fun a => by
    have hlen : a.2.length ≤ (encProd encUnary encBits a).length := by enc_len
    dsimp only [T, preB, t1M, t2M]; gcongr⟩, isQueryBounded_concreteEncPRFReduction A b κ⟩
  obtain rfl : lw = 0 := Nat.le_zero.mp hlw
  simpa only [T, t1M, t2M, ite_true] using
    encPRFReduction_arith cPre dPre cCond dCond κ (kpkePkLen (P κ)) (ctLength (P κ)) r.1 r.2

/-! ### Joint concrete `(t, q, ε)` IND-CPA of PRF-expanded K-PKE -/

/-- **Concrete `(t, q, ε)` IND-CPA security of PRF-expanded K-PKE (`kpkePRF P F`)** against
concrete `WithinTimeAndQueries` PRF security `ε_prf` (with query bounds `2 * k` and `2 * k + 1`)
and concrete `WithinTimeUpTo` decision Module-LWE security `ε_key`, `ε_ct`. -/
theorem indCPAWithin_kpkePRF_of_concrete {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {F : List Bool → List Bool → List Bool} {ε_prf : ℕ → ℕ × ℕ → ℝ≥0} {ε_key ε_ct : ℕ → ℕ → ℝ≥0}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits)
    (hPRF : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame (fun k => nonceLen (P k)) F D κ))
      (fun D κ => ProbComp.eval
        (prfIdealGame (fun k => nonceLen (P k)) (fun k => prfLen (P k)) D κ))
      (Game.WithinTimeAndQueries encBool) ε_prf)
    (hkey : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool (fun k => mlweSampleLen (P k).k (P k).k (P k).n (P k).q))
      ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      (Game.WithinTimeUpTo encBool
        (fun k => mlweSampleLen ((P k).k + 1) (P k).k (P k).n (P k).q))
      ε_ct) :
    ∃ C_kprf D_kprf C_eprf D_eprf C_key D_key C_ct D_ct : ℕ,
      Game.IndistinguishableWithin
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (kpkePRF P F).IsMessagePair
            (kpkePRF P F).keyGen (kpkePRF P F).encrypt A false κ))
        (fun (A : Encryption.WordAdversary) κ =>
          ProbComp.eval (Encryption.gameOn (kpkePRF P F).IsMessagePair
            (kpkePRF P F).keyGen (kpkePRF P F).encrypt A true κ))
        (Encryption.AdversaryWithinTime encBits (fun k => kpkePkLen (P k))
          (fun k => ctLength (P k)))
        (fun κ r =>
          let B := κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1
          let t_kprf := C_kprf * B ^ D_kprf
          let t_eprf := C_eprf * B ^ D_eprf
          let t_key := C_key * (κ + mlweSampleLen (P κ).k (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D_key
          let t_ct := C_ct * (κ + mlweSampleLen ((P κ).k + 1) (P κ).k (P κ).n (P κ).q +
            kpkePkLen (P κ) + r.1 + r.2 + 1) ^ D_ct
          2 * ε_prf κ (t_kprf, 2 * (P κ).k) + 2 * ε_prf κ (t_eprf, 2 * (P κ).k + 1) +
            (((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
              (2 * ε_key κ t_key + 2 * ε_ct κ t_ct) +
              ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ)) := by
  obtain ⟨Ck0, Dk0, hk0⟩ := withinTimeAndQueries_keyPRFReduction_aux (F := F) hP hF false
  obtain ⟨Ck1, Dk1, hk1⟩ := withinTimeAndQueries_keyPRFReduction_aux (F := F) hP hF true
  obtain ⟨Ce0, De0, he0⟩ := withinTimeAndQueries_encPRFReduction_aux hP false
  obtain ⟨Ce1, De1, he1⟩ := withinTimeAndQueries_encPRFReduction_aux hP true
  obtain ⟨C_key, D_key, C_ct, D_ct, hIdeal⟩ :=
    indCPAWithin_kpkeIdealCoins_of_decisionModuleLWEWithin hP hkey hct
  refine ⟨max Ck0 Ck1, max Dk0 Dk1, max Ce0 Ce1, max De0 De1, C_key, D_key, C_ct, D_ct,
    fun κ r A hA => ?_⟩
  have hk_adv (b : Bool) : Game.advantage
      (ProbComp.eval (prfRealGame (fun k => nonceLen (P k)) F (keyPRFReduction P F A b) κ))
      (ProbComp.eval (prfIdealGame (fun k => nonceLen (P k)) (fun k => prfLen (P k))
        (keyPRFReduction P F A b) κ)) ≤
      ε_prf κ (max Ck0 Ck1 * (κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1) ^ max Dk0 Dk1,
        2 * (P κ).k) := by
    rw [← eval_prfRealGame_concreteKeyPRFReduction, ← eval_prfIdealGame_concreteKeyPRFReduction]
    cases b
    · have h0 := hk0 κ r A hA
      exact hPRF κ _ _ ⟨withinOracleTime_mono h0.1 (Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))), h0.2⟩
    · have h1 := hk1 κ r A hA
      exact hPRF κ _ _ ⟨withinOracleTime_mono h1.1 (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))), h1.2⟩
  have he_adv (b : Bool) : Game.advantage
      (ProbComp.eval (prfRealGame (fun k => nonceLen (P k)) F (encPRFReduction P A b) κ))
      (ProbComp.eval (prfIdealGame (fun k => nonceLen (P k)) (fun k => prfLen (P k))
        (encPRFReduction P A b) κ)) ≤
      ε_prf κ (max Ce0 Ce1 * (κ + kpkePkLen (P κ) + ctLength (P κ) + r.1 + r.2 + 1) ^ max De0 De1,
        2 * (P κ).k + 1) := by
    rw [← eval_prfRealGame_concreteEncPRFReduction, ← eval_prfIdealGame_concreteEncPRFReduction]
    cases b
    · have h0 := he0 κ r A hA
      exact hPRF κ _ _ ⟨withinOracleTime_mono h0.1 (Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))), h0.2⟩
    · have h1 := he1 κ r A hA
      exact hPRF κ _ _ ⟨withinOracleTime_mono h1.1 (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))), h1.2⟩
  dsimp only [Encryption.advantage]
  refine (advantage_gameOn_kpkePRF_le P F A κ).trans ?_
  have hk0' := hk_adv false; have hk1' := hk_adv true
  have he0' := he_adv false; have he1' := he_adv true
  have hi := hIdeal κ r A hA
  refine (add_le_add hk0' (add_le_add he0' (add_le_add hi (add_le_add he1' hk1')))).trans_eq ?_
  ring

end Cslib.Crypto.MLKEM
