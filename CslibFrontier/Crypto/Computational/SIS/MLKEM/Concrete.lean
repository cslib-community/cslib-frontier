/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Concrete
public import CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ExplicitBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Time.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Time.Capture
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Explicit halting-time, query-budget, and conditional reductions for ML-KEM K-PKE

Exports encoded bit-length upper bounds for Module-LWE samples and K-PKE public keys, word-level
Module-LWE reductions `concreteKeyReduction` and `concreteCiphertextReduction` sharing
`Encryption.wordDistinguisher`, explicit halting-time/query-budget certificates
(`ComputesInTime`, `ComputesOracleInTime`, `IsQueryBounded`) for both Module-LWE and PRF
reductions (`keyPRFReduction`, `encPRFReduction`), and caller-parameterized conditional
`Game.IndistinguishableWithin` transfer helpers.

## Model and scope (`#4088`, `#5285`, `#11120`)

* `MLKEM.indCPAWithin_kpkeIdealCoins_of_reduction_within` and
  `MLKEM.indCPAWithin_kpkePRF_of_reduction_within` are **conditional algebraic reduction
  steps—not standalone concrete computational security theorems**, with no encoded TM/Word-RAM
  running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`).
* Instantiating `WithinA`, `WithinKey`, `WithinCt`, or `WithinPRF` with unbounded-description
  computational classes (such as `IsPPT`, `IsOraclePPT`, `Game.WithinTime`,
  `Game.WithinOracleTime`, `Game.WithinTimeUpTo`, or `Game.WithinTimeAndQueries`) collapses
  computational security under pointwise `Game.IndistinguishableWithin`.
* For uniform asymptotic `INDCPA` security, see
  `MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith` in
  `CslibFrontier.Crypto.Computational.SIS.MLKEM.Asymptotic` and
  `MLKEM.indCPA_kpkePRF_of_decisionModuleLWEWith` in
  `CslibFrontier.Crypto.Computational.SIS.MLKEM.PRFSecurity`.

## Main definitions

* `Cslib.Crypto.MLKEM.mlweSampleLen`: bit-length upper bound on an encoded `m × d` decision
  Module-LWE sample over `ℤ_q[X]/(X^n + 1)`.
* `Cslib.Crypto.MLKEM.kpkePkLen`: bit-length upper bound on an encoded `kpke P` public-key word.
* `Cslib.Crypto.MLKEM.concreteKeyReduction`,
  `Cslib.Crypto.MLKEM.concreteCiphertextReduction`: word-level `(k × k)` and `((k + 1) × k)`
  Module-LWE distinguishers matching `keyReduction` and `ciphertextReduction` on encoded samples.

## Main results

* `Cslib.Crypto.MLKEM.length_encodeSample_le`, `Cslib.Crypto.MLKEM.length_encodePublicKey_le`,
  `Cslib.Crypto.MLKEM.length_encodeCiphertext_le`: encoded bit-length upper bounds.
* `Cslib.Crypto.MLKEM.exists_computesInTime_concreteKeyReduction`,
  `Cslib.Crypto.MLKEM.exists_computesInTime_concreteCiphertextReduction`: explicit halting-time
  bounds for the Module-LWE reductions.
* `Cslib.Crypto.MLKEM.indCPAWithin_kpkeIdealCoins_of_reduction_within`: caller-parameterized
  conditional IND-CPA transfer for ideal-coin K-PKE.
* `Cslib.Crypto.MLKEM.isQueryBounded_keyPRFReduction`,
  `Cslib.Crypto.MLKEM.exists_computesOracleInTime_keyPRFReduction`,
  `Cslib.Crypto.MLKEM.isQueryBounded_encPRFReduction`,
  `Cslib.Crypto.MLKEM.exists_computesOracleInTime_encPRFReduction`: query budgets (`2 * k` and
  `2 * k + 1`) and explicit halting oracle-time certificates for `keyPRFReduction` and
  `encPRFReduction`.
* `Cslib.Crypto.MLKEM.indCPAWithin_kpkePRF_of_reduction_within`: caller-parameterized conditional
  IND-CPA transfer for PRF-expanded K-PKE (`kpkePRF P F`).
-/

public section

namespace Cslib.Crypto.MLKEM

open Probability Turing.MultiTapeTM Encryption
open scoped NNReal

/-! ### Bit-length bounds for encoded Module-LWE samples and K-PKE keys -/

/-- Bit-length upper bound for an encoded `m × d` Module-LWE sample over `ℤ_q[X]/(X^n + 1)`. -/
@[expose] def mlweSampleLen (m d n q : ℕ) : ℕ :=
  2 * ((m * n) * (2 * ((d * n) * (2 * q.size + 1)) + 1)) + 1 + (m * n) * (2 * q.size + 1)

/-- Upper bound on the bit length of an encoded `kpke P` public key word. -/
@[expose] def kpkePkLen (P : Params) : ℕ :=
  2 * (P.k * (2 * (P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)) + 1)) + 1 +
    P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)

private theorem length_encPolyVecResidues_le {k n d : ℕ} {v : List (List ℕ)}
    (hlen : v.length ≤ k) (hrow : ∀ p ∈ v, p.length ≤ n ∧ ∀ x ∈ p, x < 2 ^ d) :
    (encPolyVecResidues v).length ≤ k * (2 * (n * (2 * d + 1)) + 1) :=
  length_encList_le_mul (encList encNat) hlen fun p hp =>
    length_encList_encNat_le (hrow p hp).1 (hrow p hp).2

private theorem length_encMatrixResidues_le {P : Params} [NeZero P.q]
    (A : Matrix (Fin P.k) (Fin P.k) (Fin P.n → ZMod P.q)) :
    (encMatrixResidues (matrixResidues A)).length ≤
      P.k * (2 * (P.k * (2 * (P.n * (2 * P.q.size + 1)) + 1)) + 1) := by
  refine length_encList_le_mul encPolyVecResidues (by simp [matrixResidues]) fun v hv => ?_
  obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hv
  refine length_encPolyVecResidues_le (by simp [polyVecResidues]) fun p hp => ?_
  obtain ⟨j, _, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨by simp [polyResidues], fun x hx => by
    obtain ⟨t, _, rfl⟩ := List.mem_ofFn.mp hx
    exact (ZMod.val_lt _).trans (Nat.lt_size_self P.q)⟩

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
    refine length_encList_le_mul (encList encNat) List.length_ofFn.le fun row hrow => ?_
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
  have hmat := length_encMatrixResidues_le pk.1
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
private theorem length_pk_of_mem_support_keyGenWord (P : Params) [NeZero P.q] (prec : ℕ)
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

private theorem length_keyWords_fst_le (P : Params) [NeZero P.q]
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
  have hmat := length_encMatrixResidues_le A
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

/-! ### Word-level Module-LWE distinguishers and explicit halting-time certificates -/

private theorem computableInPolyTime_kpkePkLen {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams) :
    ComputableInPolyTime (fun x => kpkePkLen (P x)) input encUnary := by
  have hk : ComputableInPolyTime (fun x => (P x).k) input encUnary := by fun_prop
  have hn : ComputableInPolyTime (fun x => (P x).n) input encUnary := by fun_prop
  have hqs : ComputableInPolyTime (fun x => (P x).q.size) input encUnary :=
    ComputableInPolyTime.binary_size.comp (by fun_prop)
  unfold kpkePkLen; fun_prop

private theorem computableInPolyTime_ctLength {α : Type} {input : α ↪ List Bool}
    {P : α → Params} (hP : ComputableInPolyTime P input encParams) :
    ComputableInPolyTime (fun x => ctLength (P x)) input encUnary := by
  unfold ctLength; fun_prop

private theorem computableInPolyTime_kpkeIsMessagePair {P : ℕ → Params} {α : Type}
    {input : α ↪ List Bool} (hP : ComputableInPolyTime P encUnary encParams)
    {kOf : α → ℕ} (hk : ComputableInPolyTime kOf input encUnary)
    {pk m₀ m₁ : α → List Bool}
    (hm₀ : ComputableInPolyTime m₀ input encBits)
    (hm₁ : ComputableInPolyTime m₁ input encBits) :
    ComputableInPolyTime
      (fun x => (kpke P).IsMessagePair (kOf x) (pk x) (m₀ x) (m₁ x)) input encBool := by
  simp only [Protocols.FujisakiOkamoto.WordPKE.IsMessagePair, kpke]
  have hP' := hP.comp hk
  fun_prop

/-- Word-level `(k × k)` Module-LWE reduction for ideal-coin `kpke`, matching `keyReduction` on
encoded Module-LWE samples while clamping malformed inputs to `kpkePkLen (P κ)`. -/
@[expose] noncomputable def concreteKeyReduction (P : ℕ → Params)
    (A : Encryption.WordAdversary) (b : Bool) : Crypto.Distinguisher :=
  wordDistinguisher (kpke P).IsMessagePair
    (fun κ w =>
      let pk := keySamplePublicKey (P κ) w
      if pk.length ≤ kpkePkLen (P κ) then pk else [])
    (fun κ _ pk msg => do
      let coins ← BitString.sampleList (coinLength (P κ))
      return encDetWord (P κ) pk msg coins)
    (some b) A

/-- Word-level `((k + 1) × k)` Module-LWE reduction for ideal-coin `kpke`, matching
`ciphertextReduction` on encoded Module-LWE samples while clamping malformed lengths. -/
@[expose] noncomputable def concreteCiphertextReduction (P : ℕ → Params)
    (A : Encryption.WordAdversary) (b : Bool) : Crypto.Distinguisher :=
  wordDistinguisher (kpke P).IsMessagePair
    (fun κ w =>
      let pk := extendedSamplePublicKey (P κ) w
      if pk.length ≤ kpkePkLen (P κ) then pk else [])
    (fun κ w _ msg =>
      let ct := extendedSampleCiphertext (P κ) w msg
      pure (if ct.length ≤ ctLength (P κ) then ct else []))
    (some b) A

/-- On encoded `(k × k)` Module-LWE samples `(M, t)`, `concreteKeyReduction` matches
`keyReduction` in distribution. -/
theorem eval_concreteKeyReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ)
    (M : Matrix (Fin (P κ).k) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q))
    (t : Fin (P κ).k → Fin (P κ).n → ZMod (P κ).q) :
    ProbComp.eval (concreteKeyReduction P A b κ (ModuleLWE.encodeSample (M, t))) =
      ProbComp.eval (keyReduction P A b κ M t) := by
  have hpk : (encodePublicKey (M, t)).length ≤ kpkePkLen (P κ) := length_encodePublicKey_le _
  simp only [concreteKeyReduction, wordDistinguisher, keyReduction, mlweKeyReduction, wordAdversary,
    keySamplePublicKey_encodeSample, hpk, ite_true, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey (M, t))
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · simp only [hv, ite_true, ProbComp.eval_bind, ProbComp.eval_pure]
    have hdet (msg : List Bool) :
        (ProbComp.eval (BitString.sampleList (coinLength (P κ)))).map
          (encDetWord (P κ) (encodePublicKey (M, t)) msg) =
        (ProbComp.eval (sampleCoins (P κ))).map fun coins =>
          encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins) := by
      simpa [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_pure_comp,
        Function.comp_def] using eval_encDetWord_sampleList (P κ) (M, t) msg
    have hbranch (msg : List Bool) :
        (ProbComp.eval (BitString.sampleList (coinLength (P κ))) >>= fun coins =>
            ProbComp.eval (A.guess κ (ChoiceOut.state choice)
              (encDetWord (P κ) (encodePublicKey (M, t)) msg coins))) =
          (ProbComp.eval (sampleCoins (P κ)) >>= fun coins =>
            ProbComp.eval (A.guess κ (ChoiceOut.state choice)
              (encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins)))) := by
      calc (ProbComp.eval (BitString.sampleList (coinLength (P κ)))).bind
            (fun coins => ProbComp.eval (A.guess κ (ChoiceOut.state choice)
              (encDetWord (P κ) (encodePublicKey (M, t)) msg coins)))
          = ((ProbComp.eval (BitString.sampleList (coinLength (P κ)))).map
              (encDetWord (P κ) (encodePublicKey (M, t)) msg)).bind
              (fun ct => ProbComp.eval (A.guess κ (ChoiceOut.state choice) ct)) :=
            (PMF.bind_map (ProbComp.eval (BitString.sampleList (coinLength (P κ))))
              (encDetWord (P κ) (encodePublicKey (M, t)) msg)
              (fun ct => ProbComp.eval (A.guess κ (ChoiceOut.state choice) ct))).symm
        _ = ((ProbComp.eval (sampleCoins (P κ))).map fun coins =>
              encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins)).bind
              (fun ct => ProbComp.eval (A.guess κ (ChoiceOut.state choice) ct)) := by
            rw [hdet msg]
        _ = (ProbComp.eval (sampleCoins (P κ))).bind fun coins =>
              ProbComp.eval (A.guess κ (ChoiceOut.state choice)
                (encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins))) :=
            PMF.bind_map (ProbComp.eval (sampleCoins (P κ)))
              (fun coins =>
                encodeCiphertext (encrypt (P κ) (M, t) (fun i => msg.getD i false) coins))
              (fun ct => ProbComp.eval (A.guess κ (ChoiceOut.state choice) ct))
    cases b <;> simpa [hv, MessagePair.select_false, MessagePair.select_true,
      length_encodeCiphertext_le] using hbranch _
  · simp only [hv, Bool.false_eq_true, ite_false, ProbComp.eval_pure, Function.comp_apply,
      PMF.bind_const]

/-- On encoded `((k + 1) × k)` Module-LWE samples `(M, w)`, `concreteCiphertextReduction` matches
`ciphertextReduction` in distribution. -/
theorem eval_concreteCiphertextReduction (P : ℕ → Params) [∀ κ, NeZero (P κ).q]
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ)
    (M : Matrix (Fin ((P κ).k + 1)) (Fin (P κ).k) (Fin (P κ).n → ZMod (P κ).q))
    (w : Fin ((P κ).k + 1) → Fin (P κ).n → ZMod (P κ).q) :
    ProbComp.eval (concreteCiphertextReduction P A b κ (ModuleLWE.encodeSample (M, w))) =
      ProbComp.eval (ciphertextReduction P A b κ M w) := by
  have hpk : (encodePublicKey (unextendPublicKeyMatrix M)).length ≤ kpkePkLen (P κ) :=
    length_encodePublicKey_le _
  simp only [concreteCiphertextReduction, wordDistinguisher, ciphertextReduction, mlweReduction,
    wordAdversary, extendedSamplePublicKey_encodeSample, hpk, ite_true, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map]
  refine congrArg _ (funext fun choice => ?_)
  by_cases hv : (kpke P).IsMessagePair κ (encodePublicKey (unextendPublicKeyMatrix M))
      (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
  · simp only [hv, ite_true, extendedSampleCiphertext_encodeSample, pure_bind,
      length_encodeCiphertext_le, Function.comp_apply]
    cases b <;> simp
  · simp only [hv, Bool.false_eq_true, ite_false, ProbComp.eval_pure, Function.comp_apply]

private theorem computableInPolyTime_clipPkLen {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams)
    {rawPk : Params → List Bool → List Bool}
    (hraw : ComputableInPolyTime (fun p : ℕ × List Bool => rawPk (P p.1) p.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      let pk := rawPk (P p.1) p.2
      if pk.length ≤ kpkePkLen (P p.1) then pk else [])
      (encProd encUnary encBits) encBits := by
  have hlen := ComputableInPolyTime.length_bits.comp hraw
  have hbound : ComputableInPolyTime (fun p : ℕ × List Bool => kpkePkLen (P p.1))
      (encProd encUnary encBits) encUnary :=
    computableInPolyTime_kpkePkLen (hP.comp (by fun_prop))
  have hdec : ComputableInPolyTime (fun p : ℕ × List Bool =>
      decide ((rawPk (P p.1) p.2).length ≤ kpkePkLen (P p.1)))
      (encProd encUnary encBits) encBool := by fun_prop
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hdec hraw
    (by fun_prop :
      ComputableInPolyTime (fun _ => ([] : List Bool)) (encProd encUnary encBits) encBits)

private theorem exists_computesInTime_concreteSampleReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams)
    {rawPk : Params → List Bool → List Bool}
    (hraw : ComputableInPolyTime (fun p : ℕ × List Bool => rawPk (P p.1) p.2)
      (encProd encUnary encBits) encBits)
    {ctOf : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool)}
    (hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2))
    (hctLen : ∀ κ word pk msg ct, ct ∈ (ProbComp.eval (ctOf κ word pk msg)).support →
      ct.length ≤ ctLength (P κ)) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (kpkePkLen (P κ))
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (Encryption.wordDistinguisher (kpke P).IsMessagePair
          (fun κ w =>
            let pk := rawPk (P κ) w
            if pk.length ≤ kpkePkLen (P κ) then pk else [])
          ctOf (some b) A) := by
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      (kpke P).IsMessagePair p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encBits) encBool :=
    computableInPolyTime_kpkeIsMessagePair hP (by fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨C, D, hword⟩ := exists_computesInTime_wordDistinguisher (encMsg := encBits)
    (valid := (kpke P).IsMessagePair)
    (pkOf := fun κ w =>
      let pk := rawPk (P κ) w
      if pk.length ≤ kpkePkLen (P κ) then pk else [])
    (ctOf := ctOf) (fun κ _ => kpkePkLen (P κ)) (fun κ _ => ctLength (P κ))
    hvalid (computableInPolyTime_clipPkLen hP hraw) hct
    (fun κ w => by dsimp; split_ifs with h <;> simp [h]) hctLen
  exact ⟨C, D, fun b A TC TG hTC hTG => hword (some b) A TC TG hTC hTG⟩

/-- Explicit halting-time reduction bound for `MLKEM.concreteKeyReduction`. The outer constants
`C, D` depend only on `P`—never on `b`, `A`, `TC`, or `TG`. -/
theorem exists_computesInTime_concreteKeyReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (kpkePkLen (P κ))
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (concreteKeyReduction P A b) := by
  let ctOf : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool) := fun κ _ pk msg => do
    let coins ← BitString.sampleList (coinLength (P κ))
    return encDetWord (P κ) pk msg coins
  have hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2) := by
    let E := encProd (encProd encUnary encBits) (encProd encBits encBits)
    have hP0 := hP.comp (by dsimp only [E]; fun_prop :
      ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool × List Bool => q.1.1) E encUnary)
    have hcoins : ComputableInPolyTime (fun q => coinLength (P q.1.1)) E encUnary := by
      unfold coinLength; fun_prop
    refine IsPPTOn.bind_with (isPPTOn_sampleList.preprocess hcoins) ?_
    have hP1 := hP.comp (by fun_prop :
      ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        z.1.1.1) (encProd E encBits) encUnary)
    exact (ComputableInPolyTime.encDetWord hP1 (by fun_prop) (by fun_prop)
      (by fun_prop)).isPPTOn
  exact exists_computesInTime_concreteSampleReduction hP
    (ComputableInPolyTime.keySamplePublicKey (hP.comp (by fun_prop)) (by fun_prop)) hct
    fun κ _ pk msg ct hc => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hc
      obtain ⟨_, _, rfl⟩ := hc
      exact length_encDetWord_le ..

/-- Explicit halting-time reduction bound for `MLKEM.concreteCiphertextReduction`. The outer
constants `C, D` depend only on `P`—never on `b`, `A`, `TC`, or `TG`. -/
theorem exists_computesInTime_concreteCiphertextReduction {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (kpkePkLen (P κ))
          C * (κ + wordLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (concreteCiphertextReduction P A b) := by
  let ctOf : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool) := fun κ w _ msg =>
    let ct := extendedSampleCiphertext (P κ) w msg
    pure (if ct.length ≤ ctLength (P κ) then ct else [])
  have hct : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool × List Bool =>
      let ct := extendedSampleCiphertext (P q.1.1) q.1.2 q.2.2
      if ct.length ≤ ctLength (P q.1.1) then ct else [])
      (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits := by
    have hext : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool × List Bool =>
          extendedSampleCiphertext (P q.1.1) q.1.2 q.2.2)
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits :=
      ComputableInPolyTime.extendedSampleCiphertext (hP.comp (by fun_prop))
        (by fun_prop) (by fun_prop)
    have hlen := ComputableInPolyTime.length_bits.comp hext
    have hbound : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × List Bool × List Bool => ctLength (P q.1.1))
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) encUnary :=
      computableInPolyTime_ctLength (hP.comp (by fun_prop))
    have hdec : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool × List Bool =>
        decide ((extendedSampleCiphertext (P q.1.1) q.1.2 q.2.2).length ≤
          ctLength (P q.1.1)))
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBool := by fun_prop
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hdec hext
      (by fun_prop : ComputableInPolyTime (fun _ => ([] : List Bool))
        (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits)
  exact exists_computesInTime_concreteSampleReduction hP
    (ComputableInPolyTime.extendedSamplePublicKey (hP.comp (by fun_prop)) (by fun_prop))
    hct.isPPTOn fun κ w _ msg ct hc => by
      simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
      rcases hc with rfl
      split_ifs with h <;> simp [h]

private theorem moduleLWE_concrete_adv_le {ResourceL : Type*}
    {m d n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise₁ : (κ : ℕ) → ProbComp (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {noise₂ : (κ : ℕ) → ProbComp (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    {WithinL : ℕ → ResourceL → Crypto.Distinguisher → Prop} {ε : ℕ → ResourceL → ℝ≥0}
    (hEns : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble m d n q
          (fun k => ProbComp.eval (noise₁ k)) (fun k => ProbComp.eval (noise₂ k)) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ) (W κ))
      WithinL ε)
    {concRed : Crypto.Distinguisher} {targetRed : ModuleLWE.Distinguisher m d n q}
    (κ : ℕ) (r : ResourceL)
    (heval : ∀ M v, ProbComp.eval (concRed κ (ModuleLWE.encodeSample (M, v))) =
      ProbComp.eval (targetRed κ M v))
    (hw : WithinL κ r concRed) :
    ModuleLWE.advantage (ProbComp.eval (noise₁ κ)) (ProbComp.eval (noise₂ κ)) (targetRed κ) ≤
      ε κ r := by
  have heq : ModuleLWE.advantage (ProbComp.eval (noise₁ κ)) (ProbComp.eval (noise₂ κ))
      (targetRed κ) =
      Game.advantage
        (distinguishingGame (ModuleLWE.realEnsemble m d n q
          (fun k => ProbComp.eval (noise₁ k)) (fun k => ProbComp.eval (noise₂ k)) κ)
          (concRed κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble m d n q κ) (concRed κ)) := by
    rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble]
    simp only [ModuleLWE.advantage, ModuleLWE.realGame, ModuleLWE.randomGame,
      ModuleLWE.eval_realExperiment, ModuleLWE.eval_randomExperiment,
      ModuleLWE.Distinguisher.ofWords, heval]
  exact heq ▸ hEns κ r concRed hw

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`): lifts
concrete `(k × k)` and `((k + 1) × k)` decision Module-LWE indistinguishability within
`(WithinKey, WithinCt)` to ideal-coin K-PKE (`kpke P`) IND-CPA indistinguishability within
`WithinA` given caller-supplied reduction admissibility `(hwithinKey, hwithinCt)`.
Instantiating `WithinA`, `WithinKey`, or `WithinCt` with unbounded-description computational
classes (`IsPPT`, `IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`,
`Game.WithinTimeAndQueries`) collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem indCPAWithin_kpkeIdealCoins_of_reduction_within
    {ResourceA ResourceKey ResourceCt : Type*} {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {WithinA : ℕ → ResourceA → Encryption.WordAdversary → Prop}
    {WithinKey : ℕ → ResourceKey → Crypto.Distinguisher → Prop}
    {WithinCt : ℕ → ResourceCt → Crypto.Distinguisher → Prop}
    (mapKey : ℕ → ResourceA → ResourceKey) (mapCt : ℕ → ResourceA → ResourceCt)
    {ε_key : ℕ → ResourceKey → ℝ≥0} {ε_ct : ℕ → ResourceCt → ℝ≥0}
    (hwithinKey : ∀ κ r A b, WithinA κ r A →
      WithinKey κ (mapKey κ r) (concreteKeyReduction P A b))
    (hwithinCt : ∀ κ r A b, WithinA κ r A →
      WithinCt κ (mapCt κ r) (concreteCiphertextReduction P A b))
    (hkey : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      WithinKey ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      WithinCt ε_ct) :
    Game.IndistinguishableWithin
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair
          (kpke P).keyGen (kpke P).encrypt A false κ))
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (kpke P).IsMessagePair
          (kpke P).keyGen (kpke P).encrypt A true κ))
      WithinA (fun κ r =>
        ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
          (2 * ε_key κ (mapKey κ r) + 2 * ε_ct κ (mapCt κ r)) +
          ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ) := by
  simp only [← eval_sampleVecCBD] at hkey hct
  intro κ r A hA
  have hk_adv (b : Bool) :
      ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
        (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
        (keyReduction P A b κ) ≤ ε_key κ (mapKey κ r) :=
    moduleLWE_concrete_adv_le hkey κ (mapKey κ r) (eval_concreteKeyReduction P A b κ)
      (hwithinKey κ r A b hA)
  have hc_adv (b : Bool) :
      ModuleLWE.advantage (ProbComp.eval (sampleVecCBD (P κ).k (P κ).n (P κ).q (P κ).η₁))
        (ProbComp.eval (sampleVecCBD ((P κ).k + 1) (P κ).n (P κ).q (P κ).η₂))
        (ciphertextReduction P A b κ) ≤ ε_ct κ (mapCt κ r) :=
    moduleLWE_concrete_adv_le hct κ (mapCt κ r) (eval_concreteCiphertextReduction P A b κ)
      (hwithinCt κ r A b hA)
  refine (advantage_gameOn_le P A κ).trans ?_
  have hk0' := hk_adv false; have hk1' := hk_adv true
  have hc0' := hc_adv false; have hc1' := hc_adv true
  refine (add_le_add (add_le_add le_rfl (add_le_add (add_le_add hk0' hc0')
    (add_le_add hk1' hc1'))) le_rfl).trans_eq ?_
  push_cast; ring

/-! ### Query budgets and explicit oracle-time certificates for `kpkePRF` -/

private theorem isQueryBounded_queryNoise (P : Params) (count : ℕ) (width : ℕ → ℕ) :
    (queryNoise P count width).IsQueryBounded count := by
  have hstep : ∀ st : ℕ × List Bool,
      ProbOracleComp.IsQueryBounded (queryNoiseStep P width st) 1 := fun st => by
    unfold queryNoiseStep
    have hq : ProbOracleComp.IsQueryBounded
        (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), nonceWord P st.1)) 1 :=
      ProbOracleComp.IsQueryBounded.query _
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr hq)
  have hloop : ∀ m (st : ℕ × List Bool),
      ProbOracleComp.IsQueryBounded (OracleComp.iterate m (queryNoiseStep P width) st) m := by
    intro m
    induction m with
    | zero => intro st; exact OracleComp.IsCostBounded.pure _ 0
    | succ m ih =>
      intro st
      rw [OracleComp.iterate_succ]
      simpa only [] using (ih st).bind fun x => hstep x
  unfold queryNoise
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (hloop count (0, []))

private theorem queryNoise_post_arith {c cL d dL dT read : ℕ} :
    let B := read + 1
    let D := max 1 (max d (max 1 dL * dT))
    c * (read + (read + 1) ^ d + (2 * read + cL * (read + 1) ^ dL + 2) ^ dT + 1) ≤
      c * (2 + (cL + 2) ^ dT) * B ^ D := by
  intro B D
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hB1 : read + 1 ≤ B ^ D := by
    have hp : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
    dsimp only [B] at hp ⊢; omega
  have hd : (read + 1) ^ d ≤ B ^ D := Nat.pow_le_pow_right hB (by dsimp only [D]; omega)
  have hbase : 2 * read + cL * (read + 1) ^ dL + 2 ≤ (cL + 2) * B ^ max 1 dL := by
    have hp1 : 2 * read + 2 ≤ 2 * B ^ max 1 dL := by
      have hp := Nat.le_self_pow (by omega : max 1 dL ≠ 0) B
      dsimp only [B] at hp ⊢; omega
    have hBL : cL * (read + 1) ^ dL ≤ cL * B ^ max 1 dL :=
      Nat.mul_le_mul_left cL (Nat.pow_le_pow_right hB (le_max_right 1 dL))
    calc 2 * read + cL * (read + 1) ^ dL + 2 = (2 * read + 2) + cL * (read + 1) ^ dL := by ring
      _ ≤ 2 * B ^ max 1 dL + cL * B ^ max 1 dL := by omega
      _ = (cL + 2) * B ^ max 1 dL := by ring
  have hfin : (2 * read + cL * (read + 1) ^ dL + 2) ^ dT ≤ (cL + 2) ^ dT * B ^ D := by
    simpa only [one_mul] using mul_pow_le_scale (c := 1) (d := dT) (D := D) hB
      (by dsimp only [D]; omega) hbase
  calc c * (read + (read + 1) ^ d + (2 * read + cL * (read + 1) ^ dL + 2) ^ dT + 1)
      ≤ c * (B ^ D + B ^ D + (cL + 2) ^ dT * B ^ D) :=
        Nat.mul_le_mul_left c (by omega)
    _ = c * (2 + (cL + 2) ^ dT) * B ^ D := by ring

private theorem computesOracleInTimeOn_queryNoise_post {P : ℕ → Params}
    {α δ : Type} {input : α ↪ List Bool} {output : δ ↪ List Bool}
    (kOf : α → ℕ) (count : ℕ → ℕ) (width : ℕ → ℕ → ℕ) (bound : ℕ → ℕ)
    (post : α × List Bool → δ)
    (hP : ComputableInPolyTime P encUnary encParams)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hwidth : ComputableInPolyTime (fun p : ℕ × ℕ => width p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (hle : ∀ k N, width k N ≤ bound k)
    (hkO : ComputableInO kOf input encUnary
      (fun a => (input a).length) (fun a => (input a).length))
    (hkLe : ∀ a, kOf a ≤ (input a).length)
    (hpost : ComputableInPolyTime post (encProd input encBits) output) :
    ∃ C D : ℕ, ComputesOracleInTimeOn input output (fun a => C * ((input a).length + 1) ^ D)
      (fun a => (fun bits => post (a, bits)) <$>
        queryNoise (P (kOf a)) (count (kOf a)) (width (kOf a))) := by
  have hp : IsOraclePPTOn encUnary encBits (fun k => queryNoise (P k) (count k) (width k)) :=
    isOraclePPTOn_queryNoise hP hcount hwidth hbound hle
  obtain ⟨cL, dL, hlenQ⟩ := hp.length_le
  obtain ⟨cT, dT, hTS⟩ := computableInPolyTime_exists_timeAndSpace hpost
  have hlenPost : ∀ a, (output (post a)).length ≤
      cT * ((encProd input encBits a).length + 1) ^ dT := fun a =>
    hTS.computesInTimeOn.length_le a (by simp)
  have hpostO : ComputableInO post (encProd input encBits) output
      (fun x => ((encProd input encBits x).length + 1) ^ dT)
      (fun x => ((encProd input encBits x).length + 1) ^ dT) :=
    ComputableInO.of_bounds hTS cT
      (fun _ => Nat.mul_le_mul_left cT (Nat.le_succ _))
      (fun _ => Nat.mul_le_mul_left cT (Nat.le_succ _))
      (fun a => (hlenPost a).trans (Nat.mul_le_mul_left cT (Nat.le_succ _)))
  have hkeep : ComputableInO (fun a => delimit (input a)) input encBits
      (fun a => (input a).length) (fun a => (input a).length) :=
    ((ComputableInO.id' (encMid := input)).of_enc_eq (fun _ => rfl)).delimit'
  obtain ⟨c, d, hO⟩ := hp.exists_time_map_with_retained hkO hkeep hpostO
    (finish := fun a => (2 * (input a).length + cL * ((input a).length + 1) ^ dL + 2) ^ dT)
    fun a State oracle s z hz => by
      have hzL : z.1.length ≤ cL * ((input a).length + 1) ^ dL := by
        have h0 := hlenQ (kOf a) State oracle s z.2 z.1 hz
        have h1 : (encUnary (kOf a)).length = kOf a := by enc_len
        have h2 : (encBits z.1).length = z.1.length := by enc_len
        rw [h1, h2] at h0
        exact h0.trans (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hkLe a) 1) dL))
      have hlenP : (encProd input encBits (a, z.1)).length ≤
          2 * (input a).length + z.1.length + 1 := by enc_len
      exact Nat.pow_le_pow_left (by omega) dT
  refine ⟨c * (2 + (cL + 2) ^ dT), max 1 (max d (max 1 dL * dT)), hO.mono fun a => ?_⟩
  have hkB : (encUnary (kOf a)).length + 1 ≤ (input a).length + 1 := by
    have : (encUnary (kOf a)).length = kOf a := by enc_len
    rw [this]; exact Nat.add_le_add_right (hkLe a) 1
  have hkPow : ((encUnary (kOf a)).length + 1) ^ d ≤ ((input a).length + 1) ^ d :=
    Nat.pow_le_pow_left hkB d
  have h1 := queryNoise_post_arith (c := c) (cL := cL) (d := d) (dL := dL) (dT := dT)
    (read := (input a).length)
  exact (Nat.mul_le_mul_left c (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hkPow)
    le_rfl) le_rfl)).trans h1

private theorem exists_computesInTime_afterKeyPRF {P : ℕ → Params}
    {F : List Bool → List Bool → List Bool} (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesInTime encBool
        (fun κ pkLen =>
          let M := mono2D TC κ pkLen
          C * (κ + pkLen + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (afterKeyPRF P F A b) := by
  let ctOf : ℕ → List Bool → List Bool → List Bool → ProbComp (List Bool) := fun κ _ pk msg => do
    let r ← BitString.sampleList κ
    return encDetWord (P κ) pk msg (encNoise (P κ) F r)
  have hvalid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool × List Bool =>
      (kpke P).IsMessagePair p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encBits) encBool :=
    computableInPolyTime_kpkeIsMessagePair hP (by fun_prop) (by fun_prop) (by fun_prop)
  have hct : IsPPTOn (encProd (encProd encUnary encBits) (encProd encBits encBits)) encBits
      (fun q => ctOf q.1.1 q.1.2 q.2.1 q.2.2) := by
    let E := encProd (encProd encUnary encBits) (encProd encBits encBits)
    refine IsPPTOn.bind_with (isPPTOn_sampleList.preprocess (by fun_prop :
      ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool × List Bool => q.1.1)
        E encUnary)) ?_
    have hP1 := hP.comp (by fun_prop :
      ComputableInPolyTime (fun z : ((ℕ × List Bool) × List Bool × List Bool) × List Bool =>
        z.1.1.1) (encProd E encBits) encUnary)
    exact (ComputableInPolyTime.encDetWord hP1 (by fun_prop) (by fun_prop)
      (ComputableInPolyTime.encNoise hP1 hF (by fun_prop))).isPPTOn
  obtain ⟨C, D, hword⟩ := exists_computesInTime_wordDistinguisher (encMsg := encBits)
    (valid := (kpke P).IsMessagePair) (pkOf := fun _ pk => pk) (ctOf := ctOf)
    (fun _ pkLen => pkLen) (fun κ _ => ctLength (P κ))
    hvalid (by fun_prop) hct (fun _ _ => le_rfl)
    fun κ _ pk msg ct hc => by
      simp only [ctOf, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hc
      obtain ⟨_, _, rfl⟩ := hc
      exact length_encDetWord_le ..
  refine ⟨C, D, fun b A TC TG hTC hTG => (hword (some b) A TC TG hTC hTG).congr fun κ pk => ?_⟩
  simp only [wordDistinguisher, afterKeyPRF, ctOf, ProbComp.eval_bind]
  congr 1; funext ch
  split_ifs <;> simp

/-- Exact query budget `2 * (P κ).k` for `MLKEM.keyPRFReduction`. -/
theorem isQueryBounded_keyPRFReduction {P : ℕ → Params}
    (F : List Bool → List Bool → List Bool) (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    (keyPRFReduction P F A b κ []).IsQueryBounded (2 * (P κ).k) := by
  have hq : (keyPRFReduction P F A b κ []).IsQueryBounded (0 + (2 * (P κ).k + 0)) := by
    unfold keyPRFReduction
    exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun _ =>
      OracleComp.IsCostBounded.bind (isQueryBounded_queryNoise ..) fun _ =>
        ProbOracleComp.IsQueryBounded.sample _
  simpa using hq

private theorem keyPRF_mat_step {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams) :
    let Frm := encProd encUnary encMatrixResidues
    ∃ cM dM : ℕ, ComputesInTimeOn encUnary Frm (fun κ => cM * (κ + 1) ^ dM)
      (fun κ => (fun m => (κ, m)) <$> sampleMatrixResidues (P κ) κ) := by
  intro Frm
  obtain ⟨tM0, htM0, hMT0'⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_sampleMatrixResidues.preprocess (hP.prod ComputableInPolyTime.id'))
  obtain ⟨cM0, dM0, hM0⟩ := htM0.exists_le
  obtain ⟨cK, hkeep⟩ := ComputesInTimeOn.keep_input (input := encUnary)
  refine ⟨cK * 2 + cM0, max 1 dM0, (hkeep hMT0').mono fun κ => ?_⟩
  have h1 : 1 ≤ κ + 1 := Nat.succ_pos κ
  have hk : (encUnary κ).length + 1 ≤ 2 * (κ + 1) := by enc_len
  have hck := Nat.mul_le_mul_left cK hk
  have hm : tM0 κ ≤ cM0 * (κ + 1) ^ dM0 := by simpa [encUnary_apply] using hM0 κ
  have hB1 : cK * 2 * (κ + 1) ≤ cK * 2 * (κ + 1) ^ max 1 dM0 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) (κ + 1))
  have hBm : cM0 * (κ + 1) ^ dM0 ≤ cM0 * (κ + 1) ^ max 1 dM0 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (le_max_right 1 dM0))
  calc cK * ((encUnary κ).length + 1) + tM0 κ
      ≤ cK * (2 * (κ + 1)) + cM0 * (κ + 1) ^ dM0 := by omega
    _ = cK * 2 * (κ + 1) + cM0 * (κ + 1) ^ dM0 := by ring
    _ ≤ cK * 2 * (κ + 1) ^ max 1 dM0 + cM0 * (κ + 1) ^ max 1 dM0 := by omega
    _ = (cK * 2 + cM0) * (κ + 1) ^ max 1 dM0 := by ring

private theorem keyPRF_prefix_arith {cF dF cM dM cQ dQ lenX x1 x2l : ℕ}
    (hx : lenX + 1 ≤ 2 * (x1 + x2l + 1)) :
    let B := x1 + x2l + 1
    let D := max 1 (max dF (max dM (max 1 dM * dQ)))
    2 * (cF * (lenX + 1) ^ dF) +
        (2 * (cM * (x1 + 1) ^ dM) + cQ * (x1 + cM * (x1 + 1) ^ dM + 1) ^ dQ + 4) + 4 ≤
      (2 * cF * 2 ^ dF + 2 * cM + cQ * (cM + 2) ^ dQ + 8) * B ^ D := by
  intro B D
  have hB : 1 ≤ B := by dsimp only [B]; omega
  have hx1 : x1 + 1 ≤ B := by dsimp only [B]; omega
  have hcf := mul_pow_le_lin (c := 2 * cF) (d := dF) (D := D) hB (by dsimp only [D]; omega) hx
  have hcm : 2 * cM * (x1 + 1) ^ dM ≤ 2 * cM * B ^ D :=
    Nat.mul_le_mul_left (2 * cM)
      ((Nat.pow_le_pow_left hx1 dM).trans (Nat.pow_le_pow_right hB (by dsimp only [D]; omega)))
  have hqArg : x1 + cM * (x1 + 1) ^ dM + 1 ≤ (cM + 2) * B ^ max 1 dM := by
    have hpow := Nat.le_self_pow (by omega : max 1 dM ≠ 0) B
    have hpow2 : cM * (x1 + 1) ^ dM ≤ cM * B ^ max 1 dM := Nat.mul_le_mul_left cM
      ((Nat.pow_le_pow_left hx1 dM).trans (Nat.pow_le_pow_right hB (le_max_right 1 dM)))
    calc x1 + cM * (x1 + 1) ^ dM + 1 = (x1 + 1) + cM * (x1 + 1) ^ dM := by ring
      _ ≤ B + cM * B ^ max 1 dM := Nat.add_le_add hx1 hpow2
      _ ≤ 2 * B ^ max 1 dM + cM * B ^ max 1 dM := by omega
      _ = (cM + 2) * B ^ max 1 dM := by ring
  have hqB := mul_pow_le_scale (c := cQ) (d := dQ) (D := D) hB (by dsimp only [D]; omega) hqArg
  have h8 : 8 ≤ 8 * B ^ D := by simpa using Nat.mul_le_mul_left 8 (Nat.one_le_pow D _ hB)
  have hm1 : 2 * (cF * (lenX + 1) ^ dF) = 2 * cF * (lenX + 1) ^ dF := by ring
  have hm2 : 2 * (cM * (x1 + 1) ^ dM) = 2 * cM * (x1 + 1) ^ dM := by ring
  calc 2 * (cF * (lenX + 1) ^ dF) +
        (2 * (cM * (x1 + 1) ^ dM) + cQ * (x1 + cM * (x1 + 1) ^ dM + 1) ^ dQ + 4) + 4
      ≤ 2 * cF * 2 ^ dF * B ^ D + 2 * cM * B ^ D + cQ * (cM + 2) ^ dQ * B ^ D +
          8 * B ^ D := by omega
    _ = (2 * cF * 2 ^ dF + 2 * cM + cQ * (cM + 2) ^ dQ + 8) * B ^ D := by ring

private theorem keyPRF_prefix_step {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ComputesOracleInTimeOn (encProd encUnary encBits) (encProd encUnary encBits)
      (fun x => C * (x.1 + x.2.length + 1) ^ D)
      (fun x => do
        let m ← ProbOracleComp.sample (sampleMatrixResidues (P x.1) x.1)
        let bits ← queryNoise (P x.1) (2 * (P x.1).k) fun _ => (P x.1).n * (2 * (P x.1).η₁)
        let L := (P x.1).k * ((P x.1).n * (2 * (P x.1).η₁))
        pure (x.1, (keyWords (P x.1) m (bits.take L) (bits.drop L)).1)) := by
  let Frm := encProd encUnary encMatrixResidues
  obtain ⟨cM, dM, hMat⟩ := keyPRF_mat_step hP
  let post : (ℕ × List (List (List ℕ))) × List Bool → ℕ × List Bool := fun (z, bits) =>
    let L := (P z.1).k * ((P z.1).n * (2 * (P z.1).η₁))
    (z.1, (keyWords (P z.1) z.2 (bits.take L) (bits.drop L)).1)
  have hpost : ComputableInPolyTime post (encProd Frm encBits) (encProd encUnary encBits) := by
    have hk : ComputableInPolyTime (fun p : (ℕ × List (List (List ℕ))) × List Bool => p.1.1)
        (encProd Frm encBits) encUnary := by dsimp only [Frm]; fun_prop
    have hm : ComputableInPolyTime (fun p : (ℕ × List (List (List ℕ))) × List Bool => p.1.2)
        (encProd Frm encBits) encMatrixResidues := by dsimp only [Frm]; fun_prop
    have hb : ComputableInPolyTime (fun p : (ℕ × List (List (List ℕ))) × List Bool => p.2)
        (encProd Frm encBits) encBits := by dsimp only [Frm]; fun_prop
    have hL : ComputableInPolyTime (fun p : (ℕ × List (List (List ℕ))) × List Bool =>
        (P p.1.1).k * ((P p.1.1).n * (2 * (P p.1.1).η₁))) (encProd Frm encBits) encUnary := by
      fun_prop
    exact hk.prod ((ComputableInPolyTime.keyWords (hP.comp hk) hm
      (ComputableInPolyTime.bitsTakeWithInput hb hL)
      (ComputableInPolyTime.bitsDropWithInput hb hL)).fst')
  obtain ⟨cQ, dQ, hNoise⟩ := computesOracleInTimeOn_queryNoise_post
    (fun z : ℕ × List (List (List ℕ)) => z.1) (fun k => 2 * (P k).k)
    (fun k _ => (P k).n * (2 * (P k).η₁)) (fun k => (P k).n * (2 * (P k).η₁)) post
    hP (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ => le_rfl)
    (by dsimp only [Frm]
        exact (ComputableInO.id' (encMid := encProd encUnary encMatrixResidues)).fst')
    (fun z => by dsimp only [Frm]; enc_len)
    hpost
  have hbind := hNoise.bind_sample_left hMat
    (t₂' := fun κ => cQ * (κ + cM * (κ + 1) ^ dM + 1) ^ dQ)
    fun κ z hz => by
      have hlen : (Frm z).length ≤ cM * (κ + 1) ^ dM := hMat.length_le κ hz
      exact Nat.mul_le_mul_left cQ (Nat.pow_le_pow_left (by omega) dQ)
  obtain ⟨cF, dF, hFT⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.fst encUnary encBits)
  let D := max 1 (max dF (max dM (max 1 dM * dQ)))
  refine ⟨2 * cF * 2 ^ dF + 2 * cM + cQ * (cM + 2) ^ dQ + 8, D,
    (((hbind.preprocess hFT).mono fun x =>
      keyPRF_prefix_arith (x2l := x.2.length) (by enc_len)).congr fun x _ _ _ => ?_)⟩
  simp [post, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]

/-- Explicit halting oracle-time certificate for `MLKEM.keyPRFReduction`. The outer constants
`C, D` depend only on `(P, F)`—never on `b`, `A`, `TC`, or `TG`. -/
theorem exists_computesOracleInTime_keyPRFReduction {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {F : List Bool → List Bool → List Bool}
    (hP : ComputableInPolyTime P encUnary encParams)
    (hF : ComputableInPolyTime (fun pair : List Bool × List Bool => F pair.1 pair.2)
      (encProd encBits encBits) encBits) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (kpkePkLen (P κ))
          C * (κ + wordLen + kpkePkLen (P κ) + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (keyPRFReduction P F A b) := by
  obtain ⟨cPre, dPre, hPre⟩ := keyPRF_prefix_step hP
  obtain ⟨cTail, dTail, hTail⟩ := exists_computesInTime_afterKeyPRF (F := F) hP hF
  refine ⟨2 * cPre + cTail + 4, max dPre dTail, fun b A TC TG hTC hTG => ?_⟩
  let M : ℕ → ℕ := fun κ => mono2D TC κ (kpkePkLen (P κ))
  let B : ℕ × List Bool → ℕ := fun p => p.1 + p.2.length + kpkePkLen (P p.1) + M p.1 + 1
  have hbind : ComputesOracleInTimeOn (encProd encUnary encBits) encBool _
      (fun p => keyPRFReduction P F A b p.1 p.2) :=
    (hPre.bind_sample_right (hTail b A TC TG hTC hTG).on
      (t₂' := fun p =>
        cTail * B p ^ dTail +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4))
      fun p State oracle s s' y hy => by
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample] at hy
        obtain ⟨⟨m, s₁⟩, hm, hy'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy
        obtain ⟨m', hm', heq1⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq1
        rw [ProbOracleComp.runWith_bind] at hy'
        obtain ⟨⟨bits, s₂⟩, _, hy''⟩ := (PMF.mem_support_bind_iff _ _ _).mp hy'
        rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hy''
        obtain ⟨rfl, _⟩ := Prod.mk.inj hy''
        let pk := (keyWords (P p.1) m'
          (bits.take ((P p.1).k * ((P p.1).n * (2 * (P p.1).η₁))))
          (bits.drop ((P p.1).k * ((P p.1).n * (2 * (P p.1).η₁))))).1
        have hpk : pk.length ≤ kpkePkLen (P p.1) :=
          length_pk_keyWords_sampleMatrixResidues (P p.1) p.1 hm' _ _
        have hM : mono2D TC p.1 pk.length ≤ M p.1 := mono2D_mono TC le_rfl hpk
        have hG : mono2D (fun _ => TG) 0
            (2 * p.1 + 2 * mono2D TC p.1 pk.length + ctLength (P p.1) + 4) ≤
            mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) :=
          mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) (by omega)
        have hpow : (p.1 + pk.length + mono2D TC p.1 pk.length + 1) ^ dTail ≤ B p ^ dTail :=
          Nat.pow_le_pow_left (by dsimp only [B]; omega) dTail
        exact add_le_add (Nat.mul_le_mul_left cTail hpow)
          (Nat.mul_le_mul_left 8 hG)).congr fun p _ _ _ => by
          simp [keyPRFReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample]
  refine hbind.mono fun p => ?_
  have h1 : 1 ≤ B p := by dsimp only [B]; omega
  have hpPre := Nat.mul_le_mul_left (2 * cPre) (Nat.pow_le_pow_left
    (show p.1 + p.2.length + 1 ≤ B p by dsimp only [B]; omega) dPre |>.trans
    (Nat.pow_le_pow_right h1 (le_max_left dPre dTail)))
  have hpTail := Nat.mul_le_mul_left cTail (Nat.pow_le_pow_right h1 (le_max_right dPre dTail))
  have h4 := Nat.mul_le_mul_left 4 (Nat.one_le_pow (max dPre dTail) _ h1)
  calc 2 * (cPre * (p.1 + p.2.length + 1) ^ dPre) +
        (cTail * B p ^ dTail +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4)) + 4
      ≤ (2 * cPre) * B p ^ max dPre dTail + cTail * B p ^ max dPre dTail +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) +
          4 * B p ^ max dPre dTail := by
        rw [show 2 * (cPre * (p.1 + p.2.length + 1) ^ dPre) =
          2 * cPre * (p.1 + p.2.length + 1) ^ dPre by ring]
        omega
    _ = (2 * cPre + cTail + 4) * B p ^ max dPre dTail +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) := by ring

/-- Exact query budget `2 * (P κ).k + 1` for `MLKEM.encPRFReduction`. -/
theorem isQueryBounded_encPRFReduction {P : ℕ → Params}
    (A : Encryption.WordAdversary) (b : Bool) (κ : ℕ) :
    (encPRFReduction P A b κ []).IsQueryBounded (2 * (P κ).k + 1) := by
  have hq : (encPRFReduction P A b κ []).IsQueryBounded (0 + (0 + ((2 * (P κ).k + 1) + 0))) := by
    unfold encPRFReduction
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun keys =>
      OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) fun choice => ?_
    by_cases hv : (kpke P).IsMessagePair κ keys.1 (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice)
    · simp only [hv, ite_true]
      exact OracleComp.IsCostBounded.bind (isQueryBounded_queryNoise ..) fun _ =>
        ProbOracleComp.IsQueryBounded.sample _
    · simp only [hv, Bool.false_eq_true, ite_false]
      exact OracleComp.IsCostBounded.pure _ _
  simpa using hq

private theorem encPRF_cond_arith {cV dV cQ dQ lenE G : ℕ} :
    let L := lenE + 1
    let D := max 1 (max dV dQ)
    4 * (cV * L ^ dV) + 2 * lenE + 4 * (2 * (cQ * L ^ dQ) + G + 4) + 29 ≤
      (4 * cV + 2 + 8 * cQ + 45) * L ^ D + 4 * G := by
  intro L D
  have h1 : 1 ≤ L := Nat.succ_pos _
  have hVD : L ^ dV ≤ L ^ D := Nat.pow_le_pow_right h1 (by dsimp only [D]; omega)
  have hQD : L ^ dQ ≤ L ^ D := Nat.pow_le_pow_right h1 (by dsimp only [D]; omega)
  have hV : 4 * (cV * L ^ dV) ≤ 4 * cV * L ^ D := by
    calc 4 * (cV * L ^ dV) = 4 * cV * L ^ dV := by ring
      _ ≤ 4 * cV * L ^ D := Nat.mul_le_mul_left (4 * cV) hVD
  have hE : 2 * lenE ≤ 2 * L ^ D := by
    have h1D : L ≤ L ^ D := Nat.le_self_pow (by dsimp only [D]; omega) L
    exact (Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans (Nat.mul_le_mul_left 2 h1D)
  have hQ' : 8 * (cQ * L ^ dQ) ≤ 8 * cQ * L ^ D := by
    calc 8 * (cQ * L ^ dQ) = 8 * cQ * L ^ dQ := by ring
      _ ≤ 8 * cQ * L ^ D := Nat.mul_le_mul_left (8 * cQ) hQD
  have h45 : 45 ≤ 45 * L ^ D := by
    have := Nat.one_le_pow D _ h1
    omega
  calc 4 * (cV * L ^ dV) + 2 * lenE + 4 * (2 * (cQ * L ^ dQ) + G + 4) + 29
      = 4 * (cV * L ^ dV) + 2 * lenE + 8 * (cQ * L ^ dQ) + 45 + 4 * G := by ring
    _ ≤ 4 * cV * L ^ D + 2 * L ^ D + 8 * cQ * L ^ D + 45 * L ^ D + 4 * G := by omega
    _ = (4 * cV + 2 + 8 * cQ + 45) * L ^ D + 4 * G := by ring

private theorem encPRF_cond_guessLen_le {P : ℕ → Params} (b : Bool)
    {y : (ℕ × List Bool) × ChoiceOut (List Bool)} {coins : List Bool} :
    (encGuessInput (y.1.1, ChoiceOut.state y.2, encDetWord (P y.1.1) y.1.2
      (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins)).length ≤
      2 * y.1.1 + 2 * (encChoiceOut encBits y.2).length + ctLength (P y.1.1) + 4 := by
  have hct : (encDetWord (P y.1.1) y.1.2
      (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins).length ≤
      ctLength (P y.1.1) := length_encDetWord_le ..
  have hlen : (encGuessInput (y.1.1, ChoiceOut.state y.2, encDetWord (P y.1.1) y.1.2
      (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins)).length ≤
      2 * y.1.1 + 2 * (encChoiceOut encBits y.2).length +
        (encDetWord (P y.1.1) y.1.2
          (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins).length + 4 := by
    simp only [ChoiceOut.state]
    enc_len [encChoiceOut]
  omega

private theorem encPRF_cond_post_poly {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) (b : Bool) :
    ComputableInPolyTime
      (fun w : ((ℕ × List Bool) × ChoiceOut (List Bool)) × List Bool =>
        (w.1.1.1, (ChoiceOut.state w.1.2, encDetWord (P w.1.1.1) w.1.1.2
          (if b then ChoiceOut.msg₁ w.1.2 else ChoiceOut.msg₀ w.1.2) w.2)))
      (encProd (encProd (encProd encUnary encBits) (encChoiceOut encBits)) encBits)
      encGuessInput := by
  let E2 := encProd (encProd encUnary encBits) (encChoiceOut encBits)
  have hk : ComputableInPolyTime (fun z : ((ℕ × List Bool) × ChoiceOut (List Bool)) × List Bool =>
      z.1.1.1) (encProd E2 encBits) encUnary := by
    dsimp only [E2]
    fun_prop
  have hst : ComputableInPolyTime (fun z : ((ℕ × List Bool) × ChoiceOut (List Bool)) ×
      List Bool => ChoiceOut.state z.1.2) (encProd E2 encBits) encBits := by
    dsimp only [E2]
    fun_prop
  have hm : ComputableInPolyTime (fun z : ((ℕ × List Bool) × ChoiceOut (List Bool)) × List Bool =>
      if b then ChoiceOut.msg₁ z.1.2 else ChoiceOut.msg₀ z.1.2)
      (encProd E2 encBits) encBits := by
    cases b <;> dsimp only [E2] <;> fun_prop
  exact hk.prod (hst.prod (ComputableInPolyTime.encDetWord (hP.comp hk)
    (by dsimp only [E2]; fun_prop) hm (by dsimp only [E2]; fun_prop)))

private theorem encPRF_cond_step {P : ℕ → Params} (hP : ComputableInPolyTime P encUnary encParams)
    (b : Bool) :
    ∃ C D : ℕ, ∀ (A : Encryption.WordAdversary) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTimeOn (encProd (encProd encUnary encBits) (encChoiceOut encBits)) encBool
        (fun y =>
          C * ((encProd (encProd encUnary encBits) (encChoiceOut encBits) y).length + 1) ^ D +
            4 * mono2D (fun _ => TG) 0 (2 * y.1.1 + 2 * (encChoiceOut encBits y.2).length +
              ctLength (P y.1.1) + 4))
        (fun y =>
          if (kpke P).IsMessagePair y.1.1 y.1.2 (ChoiceOut.msg₀ y.2) (ChoiceOut.msg₁ y.2) then do
            let coins ← queryNoise (P y.1.1) (2 * (P y.1.1).k + 1) (encWidth (P y.1.1))
            ProbOracleComp.sample (A.guess y.1.1 (ChoiceOut.state y.2) (encDetWord (P y.1.1) y.1.2
              (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins))
          else pure false) := by
  let E2 := encProd (encProd encUnary encBits) (encChoiceOut encBits)
  let post : ((ℕ × List Bool) × ChoiceOut (List Bool)) × List Bool → ℕ × List Bool × List Bool :=
    fun (y, coins) =>
      (y.1.1, (ChoiceOut.state y.2, encDetWord (P y.1.1) y.1.2
        (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins))
  have hpost : ComputableInPolyTime post (encProd E2 encBits) encGuessInput :=
    encPRF_cond_post_poly hP b
  obtain ⟨cQ, dQ, hQ⟩ := computesOracleInTimeOn_queryNoise_post
    (fun y : (ℕ × List Bool) × ChoiceOut (List Bool) => y.1.1) (fun k => 2 * (P k).k + 1)
    (fun k N => encWidth (P k) N) (fun k => (P k).n * (2 * (P k).η₁) + (P k).n * (2 * (P k).η₂))
    post hP (by fun_prop)
    (ComputableInPolyTime.encWidth (hP.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.snd encUnary encUnary)) (by fun_prop)
    (fun k N => by unfold encWidth; split_ifs <;> omega) (by dsimp only [E2]; fun_prop)
    (fun y => by dsimp only [E2]; enc_len)
    hpost
  have hvalid : ComputableInPolyTime (fun y : (ℕ × List Bool) × ChoiceOut (List Bool) =>
      (kpke P).IsMessagePair y.1.1 y.1.2 (ChoiceOut.msg₀ y.2) (ChoiceOut.msg₁ y.2)) E2 encBool :=
    computableInPolyTime_kpkeIsMessagePair hP (by dsimp only [E2]; fun_prop)
      (by dsimp only [E2]; fun_prop) (by dsimp only [E2]; fun_prop)
  obtain ⟨cV, dV, hVT⟩ := computableInPolyTime_exists_timeAndSpace hvalid
  refine ⟨4 * cV + 2 + 8 * cQ + 45, max 1 (max dV dQ), fun A TG hTG => ?_⟩
  have hBind := hQ.bind_sample_right hTG
    (t₂' := fun y =>
      mono2D (fun _ => TG) 0 (2 * y.1.1 + 2 * (encChoiceOut encBits y.2).length +
        ctLength (P y.1.1) + 4))
    fun y State oracle s s' z hz => by
      rw [ProbOracleComp.runWith_map] at hz
      obtain ⟨⟨coins, _⟩, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact (le_mono2D (fun _ => TG) 0 _).trans
        (mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) (encPRF_cond_guessLen_le (P := P) b))
  exact (ComputesOracleInTimeOn.condFalse hVT (hBind.congr fun y _ _ _ => by
      simp [post, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample])).mono fun _ =>
    encPRF_cond_arith

private theorem encPRF_cond_unif {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TG : ℕ → ℕ),
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTimeOn (encProd (encProd encUnary encBits) (encChoiceOut encBits)) encBool
        (fun y =>
          C * ((encProd (encProd encUnary encBits) (encChoiceOut encBits) y).length + 1) ^ D +
            4 * mono2D (fun _ => TG) 0 (2 * y.1.1 + 2 * (encChoiceOut encBits y.2).length +
              ctLength (P y.1.1) + 4))
        (fun y =>
          if (kpke P).IsMessagePair y.1.1 y.1.2 (ChoiceOut.msg₀ y.2) (ChoiceOut.msg₁ y.2) then do
            let coins ← queryNoise (P y.1.1) (2 * (P y.1.1).k + 1) (encWidth (P y.1.1))
            ProbOracleComp.sample (A.guess y.1.1 (ChoiceOut.state y.2) (encDetWord (P y.1.1) y.1.2
              (if b then ChoiceOut.msg₁ y.2 else ChoiceOut.msg₀ y.2) coins))
          else pure false) := by
  obtain ⟨c0, d0, h0⟩ := encPRF_cond_step hP false
  obtain ⟨c1, d1, h1⟩ := encPRF_cond_step hP true
  refine ⟨max c0 c1, max d0 d1, fun b A TG hTG => ?_⟩
  cases b
  · exact (h0 A TG hTG).mono fun _ => by gcongr <;> exact le_max_left _ _
  · exact (h1 A TG hTG).mono fun _ => by gcongr <;> exact le_max_right _ _

private theorem encPRF_prefix_kg_arith {cK cK0 dK0 cm dm κ lenOut : ℕ}
    (hlen : lenOut ≤ cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0) :
    let cM := cK * 2 + cK0
    let dM := max 1 dK0
    let D := max dM (dM * dm)
    2 * (cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0) + cm * (lenOut + 1) ^ dm + 4 ≤
      (2 * cM + cm * (cM + 1) ^ dm + 4) * (κ + 1) ^ D := by
  intro cM dM D
  have h1 : 1 ≤ κ + 1 := Nat.succ_pos κ
  have hle : lenOut + 1 ≤ (cM + 1) * (κ + 1) ^ dM := by
    have hkPow : κ + 1 ≤ (κ + 1) ^ dM := Nat.le_self_pow (by dsimp only [dM]; omega) _
    have hk1 : cK * (2 * (κ + 1)) ≤ cK * 2 * (κ + 1) ^ dM := by
      calc cK * (2 * (κ + 1)) = cK * 2 * (κ + 1) := by ring
        _ ≤ cK * 2 * (κ + 1) ^ dM := Nat.mul_le_mul_left (cK * 2) hkPow
    have hdK : cK0 * (κ + 1) ^ dK0 ≤ cK0 * (κ + 1) ^ dM :=
      Nat.mul_le_mul_left cK0 (Nat.pow_le_pow_right h1 (le_max_right 1 dK0))
    have h1pow : 1 ≤ (κ + 1) ^ dM := Nat.one_le_pow dM _ h1
    calc lenOut + 1 ≤ cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0 + 1 := by omega
      _ ≤ cK * 2 * (κ + 1) ^ dM + cK0 * (κ + 1) ^ dM + (κ + 1) ^ dM := by omega
      _ = (cM + 1) * (κ + 1) ^ dM := by dsimp only [cM]; ring
  have h12 : cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0 ≤ cM * (κ + 1) ^ D := by
    have hkPow : κ + 1 ≤ (κ + 1) ^ D := Nat.le_self_pow (by dsimp only [D, dM]; omega) _
    have hk1 : cK * (2 * (κ + 1)) ≤ cK * 2 * (κ + 1) ^ D := by
      calc cK * (2 * (κ + 1)) = cK * 2 * (κ + 1) := by ring
        _ ≤ cK * 2 * (κ + 1) ^ D := Nat.mul_le_mul_left (cK * 2) hkPow
    have hdK : cK0 * (κ + 1) ^ dK0 ≤ cK0 * (κ + 1) ^ D :=
      Nat.mul_le_mul_left cK0
        (Nat.pow_le_pow_right h1 (le_trans (le_max_right 1 dK0) (le_max_left dM _)))
    calc cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0
        ≤ cK * 2 * (κ + 1) ^ D + cK0 * (κ + 1) ^ D := by omega
      _ = cM * (κ + 1) ^ D := by dsimp only [cM]; ring
  have hcm := mul_pow_le_scale (c := cm) (d := dm) (D := D) h1 (le_max_right dM _) hle
  have h4 : 4 ≤ 4 * (κ + 1) ^ D := by simpa using Nat.mul_le_mul_left 4 (Nat.one_le_pow D _ h1)
  calc 2 * (cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0) + cm * (lenOut + 1) ^ dm + 4
      ≤ 2 * (cM * (κ + 1) ^ D) + cm * (cM + 1) ^ dm * (κ + 1) ^ D + 4 * (κ + 1) ^ D := by omega
    _ = (2 * cM + cm * (cM + 1) ^ dm + 4) * (κ + 1) ^ D := by ring

private theorem encPRF_prefix_bind_arith {cKG dKG cmap cid did lenPk pkLen M κ : ℕ}
    (hpk : pkLen ≤ lenPk) :
    let B := κ + lenPk + M + 1
    let D := max 1 (max dKG did)
    2 * (cKG * (κ + 1) ^ dKG) +
        (cmap * (2 * κ + pkLen + 2) + 2 * M +
          cid * (2 * (2 * κ + pkLen + 1) + 1 + M + 1) ^ did + 4) + 4 ≤
      (2 * cKG + cmap * 2 + 2 + cid * 6 ^ did + 8) * B ^ D := by
  intro B D
  have h1 : 1 ≤ B := by dsimp only [B]; omega
  have hkg : 2 * (cKG * (κ + 1) ^ dKG) ≤ 2 * cKG * B ^ D := by
    have hm := mul_pow_le_lin (c := 2 * cKG) (d := dKG) (D := D) h1 (by dsimp only [D]; omega)
      (show κ + 1 ≤ 1 * B by dsimp only [B]; omega)
    simpa only [one_pow, mul_one, ← Nat.mul_assoc] using hm
  have harg : 2 * (2 * κ + pkLen + 1) + 1 + M + 1 ≤ 6 * B := by dsimp only [B]; omega
  have hcid := mul_pow_le_lin (c := cid) (d := did) (D := D) h1 (by dsimp only [D]; omega) harg
  have hpow : B ≤ B ^ D := Nat.le_self_pow (by dsimp only [D]; omega) B
  have hcm : cmap * (2 * κ + pkLen + 2) ≤ cmap * 2 * B ^ D := by
    have h2 : 2 * κ + pkLen + 2 ≤ 2 * B := by dsimp only [B]; omega
    calc cmap * (2 * κ + pkLen + 2) ≤ cmap * (2 * B) := Nat.mul_le_mul_left cmap h2
      _ = cmap * 2 * B := by ring
      _ ≤ cmap * 2 * B ^ D := Nat.mul_le_mul_left (cmap * 2) hpow
  have hM : 2 * M ≤ 2 * B ^ D :=
    (Nat.mul_le_mul_left 2 (by dsimp only [B]; omega)).trans (Nat.mul_le_mul_left 2 hpow)
  have h8 : 8 ≤ 8 * B ^ D := by simpa using Nat.mul_le_mul_left 8 (Nat.one_le_pow D _ h1)
  calc 2 * (cKG * (κ + 1) ^ dKG) +
        (cmap * (2 * κ + pkLen + 2) + 2 * M +
          cid * (2 * (2 * κ + pkLen + 1) + 1 + M + 1) ^ did + 4) + 4
      = 2 * (cKG * (κ + 1) ^ dKG) + cmap * (2 * κ + pkLen + 2) + 2 * M +
          cid * (2 * (2 * κ + pkLen + 1) + 1 + M + 1) ^ did + 8 := by ring
    _ ≤ 2 * cKG * B ^ D + cmap * 2 * B ^ D + 2 * B ^ D + cid * 6 ^ did * B ^ D +
          8 * B ^ D := by omega
    _ = (2 * cKG + cmap * 2 + 2 + cid * 6 ^ did + 8) * B ^ D := by ring

private theorem encPRF_keygen_step {P : ℕ → Params}
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ cKG dKG : ℕ, ComputesInTimeOn encUnary (encProd encUnary encBits)
      (fun κ => cKG * (κ + 1) ^ dKG)
      (fun κ => (fun keys => (κ, keys.1)) <$> keyGenWord (P κ) κ) := by
  let E1 := encProd encUnary encBits
  obtain ⟨tK0, htK0, hKT0'⟩ := isPPTOn_iff_exists_polyBounded_computesInTimeOn.mp
    (isPPTOn_keyGenWord.preprocess (hP.prod ComputableInPolyTime.id'))
  obtain ⟨cK0, dK0, hK0⟩ := htK0.exists_le
  obtain ⟨cK, hkeep⟩ := ComputesInTimeOn.keep_input (input := encUnary)
  have hMap : ComputableInPolyTime (fun z : ℕ × (List Bool × List Bool) => (z.1, z.2.1))
      (encProd encUnary (encProd encBits encBits)) E1 := by dsimp only [E1]; fun_prop
  obtain ⟨cm, dm, hmComp⟩ := computableInPolyTime_exists_timeAndSpace hMap
  let cM := cK * 2 + cK0
  let dM := max 1 dK0
  refine ⟨2 * cM + cm * (cM + 1) ^ dm + 4, max dM (dM * dm), ?_⟩
  refine (((hkeep hKT0').map hmComp
    (tf' := fun κ => cm * ((cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0) + 1) ^ dm)
    fun κ z hz => ?_).mono fun κ => ?_).congr fun κ => by simp [ProbComp.eval_map]
  · have hL := (hkeep hKT0').length_le κ (by simpa [ProbComp.eval_map] using hz)
    have hk1 : (encUnary κ).length + 1 ≤ 2 * (κ + 1) := by enc_len
    have hck := Nat.mul_le_mul_left cK hk1
    have hm1 : tK0 κ ≤ cK0 * (κ + 1) ^ dK0 := by simpa [encUnary_apply] using hK0 κ
    exact Nat.mul_le_mul_left cm (Nat.pow_le_pow_left (by omega) dm)
  · have hk1 : (encUnary κ).length + 1 ≤ 2 * (κ + 1) := by enc_len
    have hck := Nat.mul_le_mul_left cK hk1
    have hm1 : tK0 κ ≤ cK0 * (κ + 1) ^ dK0 := by simpa [encUnary_apply] using hK0 κ
    have h0 : 2 * (cK * ((encUnary κ).length + 1) + tK0 κ) ≤
        2 * (cK * (2 * (κ + 1)) + cK0 * (κ + 1) ^ dK0) := by omega
    exact (add_le_add (add_le_add h0 le_rfl) le_rfl).trans (encPRF_prefix_kg_arith le_rfl)

private theorem encPRF_prefix_chMap :
    ∃ cmap cid did : ℕ, ∀ (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn (encProd encUnary encBits)
        (encProd (encProd encUnary encBits) (encChoiceOut encBits))
        (fun q => cmap * (2 * q.1 + q.2.length + 2) + 2 * TC q.1 q.2.length +
          cid * (2 * (2 * q.1 + q.2.length + 1) + 1 + TC q.1 q.2.length + 1) ^ did + 4)
        (fun q => (fun ch => (q, ch)) <$> A.choose q.1 q.2) := by
  let E1 := encProd encUnary encBits
  let Ch := encChoiceOut encBits
  obtain ⟨cid, did, hidComp⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.id' (encIn := encProd E1 Ch))
  obtain ⟨cmap, hmap⟩ := ComputesInTimeOn.map_with (input := E1)
  refine ⟨cmap, cid, did, fun A TC hTC => ?_⟩
  refine (hmap hTC.on hidComp (tf' := fun q =>
      cid * (2 * (2 * q.1 + q.2.length + 1) + 1 + TC q.1 q.2.length + 1) ^ did)
    fun q ch hch => ?_).mono fun q => ?_
  · have hcL : (Ch ch).length ≤ TC q.1 q.2.length := hTC.length_le q.1 q.2 hch
    have hqL : (E1 q).length ≤ 2 * q.1 + q.2.length + 1 := by
      dsimp only [E1]
      enc_len
    have hlen : (encProd E1 Ch (q, ch)).length = 2 * (E1 q).length + 1 + (Ch ch).length := by
      dsimp only [E1, Ch]
      enc_len
    rw [hlen]
    gcongr
  · have hqL : (E1 q).length ≤ 2 * q.1 + q.2.length + 1 := by
      dsimp only [E1]
      enc_len
    have hmul : cmap * ((E1 q).length + 1) ≤ cmap * (2 * q.1 + q.2.length + 2) :=
      Nat.mul_le_mul_left cmap (by omega)
    omega

private theorem encPRF_prefix_step {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ∀ (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn (encProd encUnary encBits)
        (encProd (encProd encUnary encBits) (encChoiceOut encBits))
        (fun x => C * (x.1 + x.2.length + kpkePkLen (P x.1) +
          mono2D TC x.1 (kpkePkLen (P x.1)) + 1) ^ D)
        (fun x => do
          let keys ← keyGenWord (P x.1) x.1
          let choice ← A.choose x.1 keys.1
          return ((x.1, keys.1), choice)) := by
  let E1 := encProd encUnary encBits
  let Ch := encChoiceOut encBits
  obtain ⟨cKG, dKG, hKG⟩ := encPRF_keygen_step hP
  obtain ⟨cF, dF, hFT⟩ := computableInPolyTime_exists_timeAndSpace
    (ComputableInPolyTime.fst encUnary encBits)
  obtain ⟨cmap, cid, did, hChMap⟩ := encPRF_prefix_chMap
  let C1 := 2 * cKG + cmap * 2 + 2 + cid * 6 ^ did + 8
  let D1 := max 1 (max dKG did)
  refine ⟨2 * cF * 2 ^ dF + C1 + 4, max 1 (max dF D1), fun A TC hTC => ?_⟩
  have hBind : ComputesInTimeOn encUnary (encProd E1 Ch)
      (fun κ => C1 * (κ + kpkePkLen (P κ) + mono2D TC κ (kpkePkLen (P κ)) + 1) ^ D1)
      (fun κ => do
        let keys ← keyGenWord (P κ) κ
        let choice ← A.choose κ keys.1
        return ((κ, keys.1), choice)) := by
    refine (hKG.bind (hChMap A TC hTC) (t₂' := fun κ =>
        cmap * (2 * κ + kpkePkLen (P κ) + 2) + 2 * mono2D TC κ (kpkePkLen (P κ)) +
          cid * (2 * (2 * κ + kpkePkLen (P κ) + 1) + 1 + mono2D TC κ (kpkePkLen (P κ)) + 1) ^
            did + 4)
      fun κ q hq => ?_).mono (fun κ => encPRF_prefix_bind_arith le_rfl) |>.congr fun κ => by
        simp [ProbComp.eval_bind, ProbComp.eval_map]
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hq
    obtain ⟨keys, hkeys, rfl⟩ := hq
    have hpk := length_pk_of_mem_support_keyGenWord (P κ) κ hkeys
    have hTC' := (le_mono2D TC κ keys.1.length).trans (mono2D_mono TC le_rfl hpk)
    gcongr
  refine (hBind.preprocess hFT).mono fun x => ?_
  let B := x.1 + x.2.length + kpkePkLen (P x.1) + mono2D TC x.1 (kpkePkLen (P x.1)) + 1
  have h1 : 1 ≤ B := by dsimp only [B]; omega
  have hEx : (E1 x).length + 1 ≤ 2 * B := by dsimp only [E1, B]; enc_len
  have hf := mul_pow_le_lin (c := 2 * cF) (d := dF) (D := max 1 (max dF D1)) h1 (by omega) hEx
  have hb := Nat.mul_le_mul_left C1 ((Nat.pow_le_pow_left
    (show x.1 + kpkePkLen (P x.1) + mono2D TC x.1 (kpkePkLen (P x.1)) + 1 ≤ B by
      dsimp only [B]; omega) D1).trans (Nat.pow_le_pow_right h1 (le_trans (le_max_right dF D1)
      (le_max_right 1 _))))
  have h4 := Nat.mul_le_mul_left 4 (Nat.one_le_pow (max 1 (max dF D1)) _ h1)
  rw [show 2 * (cF * ((E1 x).length + 1) ^ dF) = 2 * cF * ((E1 x).length + 1) ^ dF by ring]
  calc 2 * cF * ((E1 x).length + 1) ^ dF +
        C1 * (x.1 + kpkePkLen (P x.1) + mono2D TC x.1 (kpkePkLen (P x.1)) + 1) ^ D1 + 4
      ≤ 2 * cF * 2 ^ dF * B ^ max 1 (max dF D1) + C1 * B ^ max 1 (max dF D1) +
          4 * B ^ max 1 (max dF D1) := by omega
    _ = (2 * cF * 2 ^ dF + C1 + 4) * B ^ max 1 (max dF D1) := by ring

/-- Explicit halting oracle-time certificate for `MLKEM.encPRFReduction`. The outer constants
`C, D` depend only on `P`—never on `b`, `A`, `TC`, or `TG`. -/
theorem exists_computesOracleInTime_encPRFReduction {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    (hP : ComputableInPolyTime P encUnary encParams) :
    ∃ C D : ℕ, ∀ (b : Bool) (A : Encryption.WordAdversary) (TC : ℕ → ℕ → ℕ) (TG : ℕ → ℕ),
      ComputesInTime (encChoiceOut encBits) TC A.choose →
      ComputesInTimeOn encGuessInput encBool (fun p => TG (encGuessInput p).length)
        (fun ⟨κ, st, ct⟩ => A.guess κ st ct) →
      ComputesOracleInTime encBool
        (fun κ wordLen =>
          let M := mono2D TC κ (kpkePkLen (P κ))
          C * (κ + wordLen + kpkePkLen (P κ) + M + 1) ^ D +
            8 * mono2D (fun _ => TG) 0 (2 * κ + 2 * M + ctLength (P κ) + 4))
        (encPRFReduction P A b) := by
  obtain ⟨cPre, dPre, hPre⟩ := encPRF_prefix_step hP
  obtain ⟨cCond, dCond, hCond⟩ := encPRF_cond_unif hP
  refine ⟨2 * cPre + cCond * 6 ^ dCond + 4, max dPre dCond, fun b A TC TG hTC hTG => ?_⟩
  let M : ℕ → ℕ := fun κ => mono2D TC κ (kpkePkLen (P κ))
  let B : ℕ × List Bool → ℕ := fun p => p.1 + p.2.length + kpkePkLen (P p.1) + M p.1 + 1
  have hBind : ComputesOracleInTimeOn (encProd encUnary encBits) encBool _
      (fun p => encPRFReduction P A b p.1 p.2) := ((hCond b A TG hTG).bind_sample_left
      (hPre A TC hTC)
    (t₂' := fun p => cCond * 6 ^ dCond * B p ^ dCond +
      8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4))
    fun p y hy => by
      simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff] at hy
      obtain ⟨keys, hkeys, ch, hch, rfl⟩ := hy
      have hpk := length_pk_of_mem_support_keyGenWord (P p.1) p.1 hkeys
      have hcL : (encChoiceOut encBits ch).length ≤ M p.1 :=
        (hTC.length_le p.1 keys.1 hch).trans
          ((le_mono2D TC p.1 _).trans (mono2D_mono TC le_rfl hpk))
      have hchEq : (encChoiceOut encBits ch).length =
          2 * (2 * ch.1.1.length + 1 + ch.1.2.length) + 1 + ch.2.length := by
        dsimp only [encChoiceOut]; enc_len
      have hyL : (encProd (encProd encUnary encBits) (encChoiceOut encBits)
          ((p.1, keys.1), ch)).length + 1 ≤ 6 * B p := by dsimp only [B]; enc_len
      have hC := mul_pow_le_lin (c := cCond) (d := dCond) (D := dCond)
        (show 1 ≤ B p by dsimp only [B]; omega) le_rfl hyL
      have hG : 4 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * (encChoiceOut encBits ch).length +
          ctLength (P p.1) + 4) ≤
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) :=
        Nat.mul_le_mul (by omega) (mono2D_mono (fun _ => TG) (le_rfl : 0 ≤ 0) (by omega))
      exact add_le_add hC hG).congr fun p _ _ _ => by
        simp [encPRFReduction, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
          PMF.bind_map]
  refine hBind.mono fun p => ?_
  have h1 : 1 ≤ B p := by dsimp only [B]; omega
  have hPreB := Nat.mul_le_mul_left (2 * cPre) (Nat.pow_le_pow_right h1 (le_max_left dPre dCond))
  have hCondPow := Nat.mul_le_mul_left (cCond * 6 ^ dCond)
    (Nat.pow_le_pow_right h1 (le_max_right dPre dCond))
  have h4 := Nat.mul_le_mul_left 4 (Nat.one_le_pow (max dPre dCond) _ h1)
  rw [show 2 * (cPre * B p ^ dPre) = 2 * cPre * B p ^ dPre by ring]
  calc 2 * cPre * B p ^ dPre + (cCond * 6 ^ dCond * B p ^ dCond +
        8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4)) + 4
      ≤ 2 * cPre * B p ^ max dPre dCond + cCond * 6 ^ dCond * B p ^ max dPre dCond +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) +
          4 * B p ^ max dPre dCond := by omega
    _ = (2 * cPre + cCond * 6 ^ dCond + 4) * B p ^ max dPre dCond +
          8 * mono2D (fun _ => TG) 0 (2 * p.1 + 2 * M p.1 + ctLength (P p.1) + 4) := by ring

/-- Conditional algebraic reduction step—not the cited endpoint—with no encoded TM/Word-RAM
running-time or `#5285` description-size certificate (`#4088`, `#5285`, `#5293`, `#11120`): lifts
concrete PRF indistinguishability within `WithinPRF` and decision Module-LWE indistinguishability
within `(WithinKey, WithinCt)` to `kpkePRF P F` IND-CPA indistinguishability within `WithinA`
given caller-supplied reduction admissibility `(hwithinKeyPRF, hwithinEncPRF, hwithinKey,
hwithinCt)`. Instantiating any `Within*` predicate with unbounded-description computational classes
(`IsPPT`, `IsOraclePPT`, `Game.WithinTime`, `Game.WithinOracleTime`, `Game.WithinTimeUpTo`,
`Game.WithinTimeAndQueries`) collapses computational security under pointwise
`Game.IndistinguishableWithin`. -/
theorem indCPAWithin_kpkePRF_of_reduction_within
    {ResourceA ResourcePRF ResourceKey ResourceCt : Type*} {P : ℕ → Params} [∀ κ, NeZero (P κ).q]
    {F : List Bool → List Bool → List Bool}
    {WithinA : ℕ → ResourceA → Encryption.WordAdversary → Prop}
    {WithinPRF : ℕ → ResourcePRF → OracleDistinguisher → Prop}
    {WithinKey : ℕ → ResourceKey → Crypto.Distinguisher → Prop}
    {WithinCt : ℕ → ResourceCt → Crypto.Distinguisher → Prop}
    (mapKeyPRF mapEncPRF : ℕ → ResourceA → ResourcePRF)
    (mapKey : ℕ → ResourceA → ResourceKey) (mapCt : ℕ → ResourceA → ResourceCt)
    {ε_prf : ℕ → ResourcePRF → ℝ≥0}
    {ε_key : ℕ → ResourceKey → ℝ≥0} {ε_ct : ℕ → ResourceCt → ℝ≥0}
    (hwithinKeyPRF : ∀ κ r A b, WithinA κ r A →
      WithinPRF κ (mapKeyPRF κ r) (keyPRFReduction P F A b))
    (hwithinEncPRF : ∀ κ r A b, WithinA κ r A →
      WithinPRF κ (mapEncPRF κ r) (encPRFReduction P A b))
    (hwithinKey : ∀ κ r A b, WithinA κ r A →
      WithinKey κ (mapKey κ r) (concreteKeyReduction P A b))
    (hwithinCt : ∀ κ r A b, WithinA κ r A →
      WithinCt κ (mapCt κ r) (concreteCiphertextReduction P A b))
    (hPRF : Game.IndistinguishableWithin
      (fun D κ => ProbComp.eval (prfRealGame (fun k => nonceLen (P k)) F D κ))
      (fun D κ => ProbComp.eval
        (prfIdealGame (fun k => nonceLen (P k)) (fun k => prfLen (P k)) D κ))
      WithinPRF ε_prf)
    (hkey : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      WithinKey ε_key)
    (hct : Game.IndistinguishableWithin
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.realEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q)
          (fun k => cbdLaw (P k).k (P k).n (P k).q (P k).η₁)
          (fun k => cbdLaw ((P k).k + 1) (P k).n (P k).q (P k).η₂) κ) (W κ))
      (fun (W : Crypto.Distinguisher) κ =>
        distinguishingGame (ModuleLWE.uniformEnsemble (fun k => (P k).k + 1) (fun k => (P k).k)
          (fun k => (P k).n) (fun k => (P k).q) κ) (W κ))
      WithinCt ε_ct) :
    Game.IndistinguishableWithin
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (kpkePRF P F).IsMessagePair
          (kpkePRF P F).keyGen (kpkePRF P F).encrypt A false κ))
      (fun (A : Encryption.WordAdversary) κ =>
        ProbComp.eval (Encryption.gameOn (kpkePRF P F).IsMessagePair
          (kpkePRF P F).keyGen (kpkePRF P F).encrypt A true κ))
      WithinA (fun κ r =>
        2 * ε_prf κ (mapKeyPRF κ r) + 2 * ε_prf κ (mapEncPRF κ r) +
          (((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ +
            (2 * ε_key κ (mapKey κ r) + 2 * ε_ct κ (mapCt κ r)) +
            ((P κ).k * (P κ).k * (P κ).n : ℝ≥0) / 2 ^ κ)) := by
  have hIdeal := indCPAWithin_kpkeIdealCoins_of_reduction_within mapKey mapCt hwithinKey
    hwithinCt hkey hct
  intro κ r A hA
  have hk_adv (b : Bool) := hPRF κ (mapKeyPRF κ r) (keyPRFReduction P F A b)
    (hwithinKeyPRF κ r A b hA)
  have he_adv (b : Bool) := hPRF κ (mapEncPRF κ r) (encPRFReduction P A b)
    (hwithinEncPRF κ r A b hA)
  dsimp only [Encryption.advantage]
  refine (advantage_gameOn_kpkePRF_le P F A κ).trans ?_
  have hi := hIdeal κ r A hA
  refine (add_le_add (hk_adv false) (add_le_add (he_adv false) (add_le_add hi
    (add_le_add (he_adv true) (hk_adv true))))).trans_eq ?_
  ring

end Cslib.Crypto.MLKEM
