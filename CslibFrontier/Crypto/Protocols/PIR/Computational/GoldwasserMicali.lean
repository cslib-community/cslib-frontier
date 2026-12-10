/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import CslibFrontier.Foundations.Data.BitString.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.Nat.Size

/-!
# Fixed-Shape Goldwasser–Micali Single-Server cPIR (Step Toward Kushilevitz–Ostrovsky 1997)

Fixed-shape 2D matrix and `d`-dimensional recursive single-server computational Private Information
Retrieval (cPIR) protocols over the Goldwasser–Micali XOR-homomorphic public-key encryption scheme,
as a step toward [KushilevitzOstrovsky1997] Sections 3.1–3.2 (tracked under #12909; see also
[KatzLindell2020], Section 15.4.4).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.boolDot`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat`: plaintext Boolean inner product and
  homomorphic XOR dot product over Goldwasser–Micali ciphertexts modulo `N`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound`: fixed-shape 2D matrix single-server
  cPIR protocol on an `r × c` Boolean database and its explicit wire-length bound.
* `Cslib.Crypto.Protocols.PIR.Computational.multiOneHotBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct`,
  `Cslib.Crypto.Protocols.PIR.Computational.flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound`: fixed-shape `d`-dimensional
  recursive single-server cPIR protocol on an `s ^ d`-bit hypercube database with zero-overhead
  `L ^ d`-bit answer serialization and its explicit wire-length bound.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat_eq_ciphertext`,
  `Cslib.Crypto.Protocols.PIR.Computational.decryptNat_gmHomDotNat_oneHot`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_gmHomDotNat`: homomorphic XOR
  dot-product invariant, exact selection under one-hot encrypted indicator vectors, and
  polynomial-time computability.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixCPIR_textbook`: perfect
  correctness (for `keyGen` and `blumKeyGen`) and `1 / 2 ^ n`-statistical correctness (for
  `textbookKeyGen`) of `gmMatrixCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_textbook`: adaptive
  chosen-index computational privacy (and hence `IsCompPrivate` via
  `SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`) of `gmMatrixCPIR` from
  `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_sq`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_itpir_communication`: explicit
  `O(B (r + c))` full framed wire-length bounds for `gmMatrixCPIR`, strictly sublinear (`< r * r`)
  for `r ≥ 8 * B + 4` and strictly below every single-server IT-PIR scheme on `Fin r × Fin r`.
* `Cslib.Crypto.Protocols.PIR.Computational.length_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct_gmRecAnswer`: exact `L ^ d` answer
  length, serialization round-trip, and inductive algebraic correctness of the `d`-dimensional
  recursive protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmRecursiveCPIR_textbook`: perfect and
  `1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_textbook`:
  adaptive chosen-index computational privacy of `gmRecursiveCPIR` from `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_pow`,
  `Cslib.Crypto.Protocols.PIR.Computational.exists_gmRecursiveWireBound_lt`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_itpir_communication`: explicit
  `O(d s B + (2 B) ^ d)` full framed wire-length bounds for `gmRecursiveCPIR`, strictly sublinear
  (`< s ^ d`) for every `d ≥ 2` and sufficiently large `s`, and strictly below every single-server
  IT-PIR scheme on `Fin d → Fin s`.

## Scope and modeling boundaries

* **Efficiency vs. security (#12909)**: Mirroring `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` (and hence `gmMatrixCPIR` and `gmRecursiveCPIR`) does not bundle client/server
  polynomial-time efficiency certificates for `query`, `answer`, or `reconstruct`. Computational
  privacy holds against uniform strict-PPT adversaries, and all wire functions are explicit
  bitstring algorithms. Pure arithmetic `O(N ^ (1 / m))` bounds on `gmRecursiveWireBound` live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali.Asymptotics`; growing
  `SingleServerCPIRFamily` schemes with honest-party efficiency certificates are tracked as
  follow-up layers under #12909.
* **Fixed database shape vs. security parameter (#12909)**: The database dimensions `(r, c)` and
  `(d, s)` are fixed outside the security parameter `n : ℕ`. Under `hsize : n ≤ d.p.size ∧
  n ≤ d.q.size`, `sizeBound n` grows with `n`, so for any fixed `(r, c)` or `(d, s)` the wire bound
  exceeds the database size as `n → ∞`; strict sublinearity and IT-PIR separation hold pointwise at
  any target security parameter `n₀` once database dimensions exceed the explicit threshold
  (`r ≥ 8 * B + 4` for 2D matrix, `(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)` for
  `d`-dimensional recursive). Growing families that achieve simultaneous asymptotic privacy,
  efficiency, and sublinear communication are tracked under #12909.
* **Modulus generator & QR assumption (#5293, #5578)**: Privacy theorems are parameterized by a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc` under
  `QuadraticResiduosityHard` (native prime-pair generation is tracked in #5293 §3, and the
  `[KatzLindell2020]` locator for `QuadraticResiduosityHard` remains unverified under #5578).

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Sections 3.1–3.2 (exact internal theorem numbering not verified against proceedings
  PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part A: Homomorphic XOR Dot-Product Core -/

/-- Plaintext Boolean inner product (XOR of pairwise ANDs) of two bit lists. -/
@[expose] def boolDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | b :: bs, e :: es => (b && e) ^^ boolDot bs es

/-- Homomorphic XOR dot product of a plaintext bit list `bits` against a list of
Goldwasser–Micali ciphertexts `cts` modulo `N`, multiplying those `cts[j]` with `bits[j] = true`
starting from `1 % N`. -/
@[expose] def gmHomDotNat (N : ℕ) : List Bool → List ℕ → ℕ
  | [], _ => 1 % N
  | _, [] => 1 % N
  | b :: bs, c :: cs =>
    let rest := gmHomDotNat N bs cs
    if b then GoldwasserMicali.mulCiphertextsNat N c rest else rest

/-- Every output of `gmHomDotNat N` is strictly less than `N` whenever `0 < N`. -/
theorem gmHomDotNat_lt {N : ℕ} (hN : 0 < N) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts < N := by
  induction bits generalizing cts with
  | nil => exact Nat.mod_lt 1 hN
  | cons b bs ih =>
    cases cts with
    | nil => exact Nat.mod_lt 1 hN
    | cons c cs =>
      simp only [gmHomDotNat]
      cases b
      · exact ih cs
      · exact Nat.mod_lt _ hN

private def gmHomDotFold (N : ℕ) (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc bc => if bc.1 then bc.2 * acc % N else acc) (1 % N)

private theorem gmHomDotNat_eq_gmHomDotFold (N : ℕ) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts = gmHomDotFold N (bits.zip cts).reverse := by
  rw [gmHomDotFold, List.foldl_reverse]
  induction bits generalizing cts with
  | nil => rfl
  | cons b bs ih =>
    cases cts with
    | nil => rfl
    | cons c cs =>
      simp only [gmHomDotNat, List.zip_cons_cons, List.foldr_cons, ih cs,
        GoldwasserMicali.mulCiphertextsNat]

/-- `gmHomDotNat` is polynomial-time on binary modulus `N`, Boolean list `bits`, and binary
ciphertext list `cts`. -/
@[fun_prop]
theorem computableInPolyTime_gmHomDotNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {bits : γ → List Bool} {cts : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hbits : ComputableInPolyTime bits encIn (encList encBool))
    (hcts : ComputableInPolyTime cts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => gmHomDotNat (N x) (bits x) (cts x)) encIn encNat := by
  let E := encProd encNat (encList (encProd encBool encNat))
  have hstep : ComputableInPolyTime
      (fun (((m, acc), (b, c)) : (ℕ × ℕ) × (Bool × ℕ)) => if b then c * acc % m else acc)
      (encProd (encProd encNat encNat) (encProd encBool encNat)) encNat := by
    realize_ppt
  have hfold : ComputableInPolyTime (fun p : ℕ × List (Bool × ℕ) => gmHomDotFold p.1 p.2) E
      encNat := by
    have h := ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := E)
      (encL := encList (encProd encBool encNat)) (encB := encNat)
      (par := fun p : ℕ × List (Bool × ℕ) => p.1) (list := fun p => p.2)
      (init := fun p => 1 % p.1)
      (step := fun m acc bc => if bc.1 then bc.2 * acc % m else acc)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep (growth := fun p => (E p).length)
      .self (fun p acc bc hbc => by
        have hmem := SizedListEncoding.length_elem_le (encA := encProd encBool encNat)
          (encL := encList (encProd encBool encNat)) p.2 bc hbc
        have hpair : (encNat bc.2).length ≤ (encProd encBool encNat bc).length := by enc_len
        have hlist : (encList (encProd encBool encNat) p.2).length ≤ (E p).length := by enc_len [E]
        split_ifs
        · simp only [encNat_apply, Nat.size_eq_bits_len] at hpair ⊢
          have h1 : (bc.2 * acc % p.1).size ≤ (bc.2 * acc).size :=
            Nat.size_le_size (Nat.mod_le _ _)
          have h2 := Nat.size_mul_le bc.2 acc
          omega
        · omega)
    simpa only [gmHomDotFold] using h
  have hzip : ComputableInPolyTime (fun x => ((bits x).zip (cts x)).reverse) encIn
      (encList (encProd encBool encNat)) :=
    (ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zip encBool encNat).comp (hbits.prod hcts))
  simpa only [Function.comp_def, ← gmHomDotNat_eq_gmHomDotFold] using hfold.comp (hN.prod hzip)

private theorem ciphertext_false_one {N : ℕ} (hN : N ≠ 0) (z : ℕ) :
    GoldwasserMicali.ciphertext N z false 1 = 1 % N := by
  simp [GoldwasserMicali.ciphertext, powMod_of_ne_zero hN]

/-- **Homomorphic XOR dot-product invariant**: under a valid `KeyDesc` `k`, if `cts` encrypts the
bit list `es` entrywise with coprime randomness, then `gmHomDotNat k.modulus bits cts` is a valid
Goldwasser–Micali encryption of `boolDot bits es` with coprime randomness. -/
theorem gmHomDotNat_eq_ciphertext (k : GoldwasserMicali.KeyDesc) (bits es : List Bool)
    (cts : List ℕ) (hlen : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < es.length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[j]'(hlen.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es[j] r) :
    ∃ rF : ℕ, rF.Coprime k.modulus ∧
      gmHomDotNat k.modulus bits cts =
        GoldwasserMicali.ciphertext k.modulus k.z (boolDot bits es) rF := by
  have hN : k.modulus ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one k.one_lt_modulus)
  induction es generalizing bits cts with
  | nil =>
    cases cts with
    | nil =>
      refine ⟨1, Nat.coprime_one_left _, ?_⟩
      cases bits <;> simp [gmHomDotNat, boolDot, ciphertext_false_one hN]
    | cons _ _ => simp at hlen
  | cons e es' ih =>
    cases cts with
    | nil => simp at hlen
    | cons c cs =>
      cases bits with
      | nil =>
        exact ⟨1, Nat.coprime_one_left _, by simp [gmHomDotNat, boolDot, ciphertext_false_one hN]⟩
      | cons b bs =>
        have hlen' : cs.length = es'.length := by simpa using hlen
        have hcts' : ∀ (j : ℕ) (hj : j < es'.length),
            ∃ r : ℕ, r.Coprime k.modulus ∧
              cs[j]'(hlen'.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es'[j] r :=
          fun j hj => by simpa using hcts (j + 1) (Nat.succ_lt_succ hj)
        obtain ⟨rRest, hrRest, hrest⟩ := ih bs cs hlen' hcts'
        obtain ⟨r0, hr0, hc0⟩ := hcts 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hc0
        cases b with
        | false =>
          exact ⟨rRest, hrRest, by simpa [gmHomDotNat, boolDot] using hrest⟩
        | true =>
          let zFactor := if e && boolDot bs es' then k.z else 1
          refine ⟨zFactor * r0 * rRest, ?_, ?_⟩
          · have hzF : zFactor.Coprime k.modulus := by
              dsimp only [zFactor]
              split_ifs
              · exact k.coprime_z
              · exact Nat.coprime_one_left _
            exact (hzF.mul_left hr0).mul_left hrRest
          · simp only [gmHomDotNat, boolDot, Bool.true_and, hc0, hrest]
            exact GoldwasserMicali.mulCiphertextsNat_ciphertext hN k.z e (boolDot bs es') r0 rRest

private theorem boolDot_replicate_false (bits : List Bool) (n : ℕ) :
    boolDot bits (List.replicate n false) = false := by
  induction n generalizing bits with
  | zero => cases bits <;> rfl
  | succ n ih =>
    cases bits with
    | nil => rfl
    | cons b bs => simp [List.replicate_succ, boolDot, ih]

private theorem oneHotBits_succ_zero (c : ℕ) :
    oneHotBits (c + 1) 0 = true :: List.replicate c false := by
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [getElem_oneHotBits]
  cases j <;> simp

private theorem oneHotBits_succ_succ (c : ℕ) (j : Fin c) :
    oneHotBits (c + 1) j.succ = false :: oneHotBits c j := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [getElem_oneHotBits]
  cases i <;> simp [getElem_oneHotBits]

/-- Plaintext Boolean inner product against a one-hot vector selects entry `j`. -/
theorem boolDot_oneHotBits {c : ℕ} {bits : List Bool} (hbits : bits.length = c) (j : Fin c) :
    boolDot bits (oneHotBits c j) = bits[j.val]'(hbits.symm ▸ j.isLt) := by
  induction c generalizing bits with
  | zero => exact j.elim0
  | succ c ih =>
    cases bits with
    | nil => simp at hbits
    | cons b bs =>
      have hbs : bs.length = c := by simpa using hbits
      refine Fin.cases ?_ ?_ j
      · simp [oneHotBits_succ_zero, boolDot, boolDot_replicate_false]
      · intro j'
        simp [oneHotBits_succ_succ, boolDot, ih hbs j']

/-- **Homomorphic selection via one-hot Goldwasser–Micali query**: decrypting
`gmHomDotNat k.modulus bits cts` recovers `bits[j]` whenever `cts` encrypts `oneHotBits c j`
under `k`. -/
theorem decryptNat_gmHomDotNat_oneHot (k : GoldwasserMicali.KeyDesc) {c : ℕ}
    {bits : List Bool} (hbits : bits.length = c) (j : Fin c) {cts : List ℕ}
    (hlen : cts.length = c)
    (hcts : ∀ (idx : ℕ) (hidx : idx < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c j)[idx]'(by simp [hidx])) r) :
    GoldwasserMicali.decryptNat k.p k.q (gmHomDotNat k.modulus bits cts) =
      bits[j.val]'(hbits.symm ▸ j.isLt) := by
  have hlen' : cts.length = (oneHotBits c j).length := by simp [hlen]
  have hcts' : ∀ (idx : ℕ) (hidx : idx < (oneHotBits c j).length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen'.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z (oneHotBits c j)[idx] r :=
    fun idx hidx => hcts idx (by simpa using hidx)
  obtain ⟨rF, hrF, heq⟩ := gmHomDotNat_eq_ciphertext k bits (oneHotBits c j) cts hlen' hcts'
  rw [heq, k.decryptNat_ciphertext hrF, boolDot_oneHotBits hbits j]

/-! #### Internal Support & Correctness Helpers -/

private theorem support_encryptWord_spec {n N z : ℕ} {es : List Bool} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ∃ ctList : List (List Bool),
      ct = encList encBits ctList ∧
      List.Forall₂
        (fun b w => ∃ r : ℕ, r.Coprime N ∧ w = encNat (GoldwasserMicali.ciphertext N z b r))
        es ctList := by
  simp only [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] at hct
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hct
  obtain ⟨ctList, hctList, rfl⟩ := hct
  refine ⟨ctList, rfl, ?_⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  exact hctList.imp fun _ _ h => GoldwasserMicali.exists_of_mem_support_encrypt rfl h

private theorem mul_lt_two_pow_double {p q B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) :
    p * q < 2 ^ (2 * B) := by
  calc p * q < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
    _ = 2 ^ (2 * B) := by rw [two_mul, pow_add]

private theorem eval_run_eq_pure_of_keyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.keyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect := by
  refine SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i b hb => ?_
  rw [SingleServerCPIR.run_eq, hquery] at hb
  supp_cases hb with ⟨rq, hrq, rfl⟩
  obtain ⟨keys, hkeys, ct, hct, rfl⟩ := hrq
  obtain ⟨k, hkeq⟩ := GoldwasserMicali.exists_of_mem_support_keyGen hkeys
  rw [hkeq] at hct ⊢
  exact hdet n x i k hct

private theorem eval_run_eq_pure_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect := by
  refine SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i b hb => ?_
  rw [SingleServerCPIR.run_eq, hquery] at hb
  supp_cases hb with ⟨rq, hrq, rfl⟩
  obtain ⟨keys, hkeys, ct, hct, rfl⟩ := hrq
  supp_cases hkeys [GoldwasserMicali.blumKeyGen] with ⟨d, hd, rfl⟩
  exact hdet n x i (GoldwasserMicali.KeyDesc.ofBlum d (hblum n d hd)) hct

private theorem isStatCorrect_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsStatCorrect (fun n => 1 / 2 ^ n) := by
  intro n x i
  have hrun : ProbComp.eval (P.run n x i) =
      ProbComp.eval (do
        let keys ← GoldwasserMicali.textbookKeyGen gen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
        return P.reconstruct n i keys.2
          (P.answer n x (encProd encBits encBits (keys.1, ct)))) := by
    simp [SingleServerCPIR.run_eq, hquery, pmf_norm]
  rw [hrun, ProbComp.eval_bind, closeTo_pure_iff]
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ k : GoldwasserMicali.KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add
    (ProbComp.eval (GoldwasserMicali.textbookKeyGen gen n))
    (fun keys => ProbComp.eval (do
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return P.reconstruct n i keys.2
        (P.answer n x (encProd encBits encBits (keys.1, ct)))))
    bad {x i}ᶜ 0 ?_).trans ?_
  · intro keys _ hnotbad
    obtain ⟨k, hkeq⟩ := not_not.mp hnotbad
    obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
    rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro out
    by_cases hm : out ∈ ({x i}ᶜ : Set Bool)
    · rw [Set.indicator_of_mem hm, PMF.apply_eq_zero_iff]
      intro hout
      supp_cases hout with ⟨ct, hct, hout_eq⟩
      rw [hpk] at hct
      exact hm (by rw [hout_eq, hsk, hpk, hdet n x i k hct]; rfl)
    · exact Set.indicator_of_notMem hm _
  · rw [add_zero]
    exact GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n

private theorem length_encryptWord_le {n N z B : ℕ} {es ct : List Bool}
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ct.length ≤ es.length * (4 * B + 1) := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  have hmul4 : 2 * (2 * B) + 1 = 4 * B + 1 := by omega
  have hmem : ∀ w ∈ ctList, (encBits w).length ≤ 2 * B := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨r, _, hweq⟩ := by
      simpa only [List.get_eq_getElem] using
        (List.forall₂_iff_get.mp hfor).2 j (hfor.length_eq.symm ▸ hj) hj
    rw [encBits_apply, hweq]
    exact length_encNat_le_of_lt_two_pow (lt_trans (Nat.mod_lt _ hN_pos) hN_lt)
  simpa [hfor.length_eq.symm, hmul4] using length_encList_le encBits ctList hmem

private theorem hasCommBound_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, 0 < N → N < 2 ^ (2 * sizeBound n) →
      (encProd encNat encNat (N, z)).length ≤ 6 * sizeBound n + 1 →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  rw [hquery] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, ct, hct, rfl, rfl⟩
  supp_cases hkeys [GoldwasserMicali.blumKeyGen] with ⟨d, hd, rfl⟩
  obtain ⟨hp, hq⟩ := hupper n d hd
  exact hwire n x i (d.p * d.q) (d.p * d.q - 1) (lt_trans Nat.zero_lt_one d.one_lt_mul)
    (mul_lt_two_pow_double hp hq) (GoldwasserMicali.length_blumPublicKey_le hp hq) hct

private theorem hasCommBound_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, 0 < N → N < 2 ^ (2 * sizeBound n) →
      (encProd encNat encNat (N, z)).length ≤ 6 * sizeBound n + 1 →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  rw [hquery] at hsupp
  supp_cases hsupp with ⟨keys, hkeys, ct, hct, rfl, rfl⟩
  obtain ⟨d, hd, z_p, z_q, hkeq⟩ := GoldwasserMicali.exists_of_mem_support_textbookKeyGen hkeys
  rw [hkeq] at hct ⊢
  obtain ⟨hp, hq⟩ := hupper n d hd
  exact hwire n x i (d.p * d.q) (crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q))
    (lt_trans Nat.zero_lt_one d.one_lt_mul) (mul_lt_two_pow_double hp hq)
    (GoldwasserMicali.length_textbookPublicKey_le
      (lt_trans Nat.zero_lt_two d.two_lt_p) (lt_trans Nat.zero_lt_two d.two_lt_q) hp hq z_p z_q) hct

/-! ### Part B: Fixed-Shape 2D Matrix Single-Server cPIR -/

/-- Fixed-shape 2D matrix single-server cPIR over an `r × c` Boolean database (step toward
[KushilevitzOstrovsky1997], Section 3.1, tracked under #12909; fixed dimensions outside `n`, no
bundled honest-party efficiency certificates), parameterized by a Goldwasser–Micali key generator
`keyGen`.
- `query n (_, j*)`: sample `(pk, sk) ← keyGen n`, encrypt `oneHotBits c j*` with
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: unpack modulus `N` and `c` ciphertexts from `q`, evaluate `gmHomDotNat` on every
  row `a : Fin r`, and return the framed list of `r` ciphertexts.
- `reconstruct _ (i*, _) sk ans`: decrypt the `i*`-th answer ciphertext under `sk`. -/
@[expose] noncomputable def gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let cts := (frames (dropDelimited q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (gmHomDotNat N (List.ofFn fun j : Fin c => x (a, j)) cts))
  reconstruct _ idx sk ans :=
    GoldwasserMicali.decrypt sk ((frames ans).getD idx.1.val [])

/-- Explicit wire-length bound for `gmMatrixCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + (r + c) * (4 * B + 1)` bits (framed public key plus `c` upload and `r` download
framed ciphertexts). -/
@[expose] def gmMatrixWireBound (r c B : ℕ) : ℕ :=
  (12 * B + 3) + (r + c) * (4 * B + 1)

private theorem gmMatrixCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (oneHotBits c idx.2))).support) :
    (gmMatrixCPIR keyGen r c).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  have hlen_list : ctList.length = c := by simpa using hfor.length_eq.symm
  have hcts_len : ((frames (encList encBits ctList)).map ofBits).length = c := by
    simp [frames_encList, hlen_list]
  have hcts_enc : ∀ (j : ℕ) (hj : j < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        ((frames (encList encBits ctList)).map ofBits)[j]'(by simpa [hcts_len] using hj) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c idx.2)[j]'(by simp [hj])) r := by
    intro j hj
    obtain ⟨r, hr, hct_j⟩ := by
      simpa only [List.get_eq_getElem] using
        (List.forall₂_iff_get.mp hfor).2 j (by simp [hj]) (by omega)
    exact ⟨r, hr, by simp [frames_encList, hct_j]⟩
  simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    ofBits_encNat, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_ofFn, idx.1.isLt, dite_true, Option.map_some, Option.getD_some,
    GoldwasserMicali.decrypt_encProd]
  have hrow_len : (List.ofFn fun j : Fin c => x (idx.1, j)).length = c := List.length_ofFn
  have hdec := decryptNat_gmHomDotNat_oneHot k hrow_len idx.2 hcts_len hcts_enc
  simpa [frames_encList] using hdec

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.keyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmMatrixCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- The server query of `gmMatrixCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((gmMatrixCPIR keyGen r c).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (oneHotBits c idx.2)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmMatrixCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578; no honest-party efficiency
certificate): holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool` without any
prime-size upper bound. -/
theorem isChosenIndexPrivate_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size upper
bound, #5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c)

private theorem gmMatrixCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (oneHotBits c idx.2))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmMatrixCPIR keyGen r c).answer n x q).length ≤ gmMatrixWireBound r c B := by
  have hct_len : ct.length ≤ c * (4 * B + 1) := by
    simpa [length_oneHotBits] using length_encryptWord_le hN_pos hN_lt hct
  have hmul4 : 2 * (2 * B) + 1 = 4 * B + 1 := by omega
  have hans_len :
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤
        r * (4 * B + 1) := by
    simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
      ofBits_encNat]
    have hmem : ∀ w ∈ List.ofFn (fun a : Fin r =>
        encNat (gmHomDotNat N (List.ofFn fun j : Fin c => x (a, j)) ((frames ct).map ofBits))),
        (encBits w).length ≤ 2 * B := by
      intro w hw
      rw [List.mem_ofFn] at hw
      obtain ⟨a, rfl⟩ := hw
      exact length_encNat_le_of_lt_two_pow (lt_trans (gmHomDotNat_lt hN_pos _ _) hN_lt)
    simpa [List.length_ofFn, hmul4] using length_encList_le encBits _ hmem
  have hq_len :
      (encProd encBits encBits (encProd encNat encNat (N, z), ct)).length =
        2 * (encProd encNat encNat (N, z)).length + 1 + ct.length := by
    enc_len
  dsimp only
  rw [hq_len, gmMatrixWireBound]
  have hadd : (r + c) * (4 * B + 1) = r * (4 * B + 1) + c * (4 * B + 1) := Nat.add_mul ..
  omega

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `blumKeyGen`**: when prime
sizes are at most `sizeBound n`, total query plus answer wire length is at most
`gmMatrixWireBound r c (sizeBound n) = (12 * B + 3) + (r + c) * (4 * B + 1)`. -/
theorem hasCommBound_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `textbookKeyGen`**: holds
for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Sublinearity of 2D matrix wire communication**: for any prime bit-length cap `B` and square
matrix side `r ≥ 8 * B + 4`, total wire communication `gmMatrixWireBound r r B` is strictly less
than the database size `r * r`. -/
theorem gmMatrixWireBound_lt_sq {r B : ℕ} (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < r * r := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape 2D GM matrix
step toward #12909): for any prime bit-length cap `B` and square matrix side `r ≥ 8 * B + 4`, the
wire bound `gmMatrixWireBound r r B` is strictly less than `Protocols.PIR.communication S Q A` for
every perfectly correct and perfectly private single-server IT-PIR scheme on `Fin r × Fin r`. -/
theorem gmMatrixWireBound_lt_itpir_communication {r B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin r) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin r × Fin r) = r * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  exact (gmMatrixWireBound_lt_sq hr).trans_le (hcard ▸ P.card_le_communication hcorr hpriv)

/-! ### Part C: Kushilevitz–Ostrovsky Section 3.2 — `d`-Dimensional Recursive cPIR -/

/-- Concatenated `d`-fold one-hot Boolean indicator vector of length `d * s` for a
`d`-dimensional hypercube index `idx : Fin d → Fin s`. -/
@[expose] def multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) : List Bool :=
  (List.finRange d).flatMap (fun k => oneHotBits s (idx k))

/-- Length of `multiOneHotBits idx` is `d * s`. -/
@[simp] theorem length_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) :
    (multiOneHotBits idx).length = d * s := by
  simp [multiOneHotBits, List.length_flatMap]

private theorem multiOneHotBits_succ {d s : ℕ} (idx : Fin (d + 1) → Fin s) :
    multiOneHotBits idx = oneHotBits s (idx 0) ++ multiOneHotBits (Fin.tail idx) := by
  simp [multiOneHotBits, List.finRange_succ, List.flatMap_map, Fin.tail]

/-- Indexing into `multiOneHotBits idx` at block `k : Fin d` and offset `j : Fin s`. -/
theorem getElem_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) (k : Fin d) (j : Fin s)
    (h : k.val * s + j.val < (multiOneHotBits idx).length) :
    (multiOneHotBits idx)[k.val * s + j.val] = decide (j = idx k) := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    revert h
    refine Fin.cases ?_ ?_ k
    · intro _
      simp only [Fin.val_zero, zero_mul, zero_add]
      have hlen : j.val < (oneHotBits s (idx 0)).length := by simp
      simp only [multiOneHotBits_succ, List.getElem_append_left hlen, getElem_oneHotBits,
        Fin.ext_iff]
    · intro k' h
      have hlen0 : (oneHotBits s (idx 0)).length = s := length_oneHotBits s (idx 0)
      have hge : (oneHotBits s (idx 0)).length ≤ k'.succ.val * s + j.val := by
        rw [hlen0, Fin.val_succ, Nat.succ_mul]
        omega
      have hsub : k'.succ.val * s + j.val - (oneHotBits s (idx 0)).length =
          k'.val * s + j.val := by
        rw [hlen0, Fin.val_succ, Nat.succ_mul]
        omega
      have hlt' : k'.val * s + j.val < (multiOneHotBits (Fin.tail idx)).length := by
        rw [length_multiOneHotBits]
        have hk' := k'.isLt
        have hj := j.isLt
        nlinarith
      calc (multiOneHotBits idx)[k'.succ.val * s + j.val]
          = (oneHotBits s (idx 0) ++ multiOneHotBits (Fin.tail idx))[
              k'.succ.val * s + j.val]'(by rwa [← multiOneHotBits_succ]) := by
            simp only [multiOneHotBits_succ]
        _ = (multiOneHotBits (Fin.tail idx))[
              k'.succ.val * s + j.val - (oneHotBits s (idx 0)).length]'(by
                rw [hsub]; exact hlt') := List.getElem_append_right hge
        _ = (multiOneHotBits (Fin.tail idx))[k'.val * s + j.val]'hlt' := by simp only [hsub]
        _ = decide (j = Fin.tail idx k') := ih (Fin.tail idx) k' hlt'
        _ = decide (j = idx k'.succ) := rfl

/-- Inductive server answer computation for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR
over an `s ^ d`-bit hypercube database `x : (Fin d → Fin s) → Bool`, modulus `N`, ciphertext
bit-width `L`, and per-coordinate encrypted indicator lists `q : Fin d → List ℕ`. -/
@[expose] def gmRecAnswer (N L s : ℕ) :
    (d : ℕ) → ((Fin d → Fin s) → Bool) → (Fin d → List ℕ) → ((Fin d → Fin L) → Bool)
  | 0, x, _ => fun _ => x Fin.elim0
  | d + 1, x, q =>
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    let recAns : Fin L → (Fin d → Fin L) → Bool :=
      fun ℓ => gmRecAnswer N L s d (fun tail => (ct tail).testBit ℓ.val) (Fin.tail q)
    fun f => recAns (f 0) (Fin.tail f)

/-- Inductive client reconstruction for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR using
secret primes `(p, q)` and ciphertext bit-width `L`. -/
@[expose] def gmRecReconstruct (p q L : ℕ) :
    (d : ℕ) → ((Fin d → Fin L) → Bool) → Bool
  | 0, ans => ans Fin.elim0
  | d + 1, ans =>
    GoldwasserMicali.decryptNat p q
      (BitString.lsbValue (List.ofFn fun ℓ : Fin L =>
        gmRecReconstruct p q L d (fun g => ans (Fin.cons ℓ g))))

/-- Serialize a `d`-dimensional answer function `(Fin d → Fin L) → Bool` into a raw bit string of
exact length `L ^ d` (zero framing overhead). -/
@[expose] def flattenAnswer (L : ℕ) : (d : ℕ) → ((Fin d → Fin L) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | d + 1, f =>
    (List.finRange L).flatMap (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))

/-- Deserialize a raw bit string of length `L ^ d` back into `(Fin d → Fin L) → Bool`. -/
@[expose] def unflattenAnswer (L : ℕ) : (d : ℕ) → List Bool → (Fin d → Fin L) → Bool
  | 0, bs, _ => bs.headD false
  | d + 1, bs, f =>
    unflattenAnswer L d ((bs.drop ((f 0).val * L ^ d)).take (L ^ d)) (Fin.tail f)

/-- `flattenAnswer L d f` has exact length `L ^ d`. -/
@[simp] theorem length_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool), (flattenAnswer L d f).length = L ^ d
  | 0, _ => by simp [flattenAnswer]
  | d + 1, f => by
    simp only [flattenAnswer, List.length_flatMap, length_flattenAnswer L d,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [pow_succ']

private theorem take_drop_flatMap_finRange {α : Type*} {L k : ℕ}
    (g : Fin L → List α) (hlen : ∀ i : Fin L, (g i).length = k) (i : Fin L) :
    (((List.finRange L).flatMap g).drop (i.val * k)).take k = g i := by
  induction L with
  | zero => exact i.elim0
  | succ L ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, zero_mul, List.drop_zero]
      exact List.take_left' (hlen 0)
    · intro j
      have hmul : j.succ.val * k = (g 0).length + j.val * k := by
        rw [hlen 0, Fin.val_succ, Nat.add_mul, one_mul, Nat.add_comm]
      rw [hmul, ← List.drop_drop, List.drop_left' rfl]
      exact ih (fun m => g m.succ) (fun m => hlen m.succ) j

/-- Exact round-trip serialization: `unflattenAnswer L d (flattenAnswer L d f) = f`. -/
@[simp] theorem unflattenAnswer_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool),
      unflattenAnswer L d (flattenAnswer L d f) = f
  | 0, f => by
    funext x
    simp [unflattenAnswer, flattenAnswer, Subsingleton.elim x Fin.elim0]
  | d + 1, f => by
    funext x
    simp only [unflattenAnswer, flattenAnswer]
    rw [take_drop_flatMap_finRange
      (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))
      (fun ℓ => length_flattenAnswer L d _) (x 0)]
    rw [unflattenAnswer_flattenAnswer L d]
    exact congrArg f (Fin.cons_self_tail x)

/-- **Inductive algebraic correctness of Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR**:
for any valid `KeyDesc` `k` with `k.modulus ≤ 2 ^ L`, if each coordinate query `q m` encrypts
`oneHotBits s (idx m)` under `k`, then `gmRecReconstruct` recovers `x idx` from `gmRecAnswer`. -/
theorem gmRecReconstruct_gmRecAnswer (k : GoldwasserMicali.KeyDesc) {L s : ℕ}
    (hL : k.modulus ≤ 2 ^ L) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (q : Fin d → List ℕ) (idx : Fin d → Fin s)
      (hq_len : ∀ m : Fin d, (q m).length = s),
      (∀ (m : Fin d) (j : ℕ) (hj : j < s),
        ∃ r : ℕ, r.Coprime k.modulus ∧
          (q m)[j]'(hq_len m ▸ hj) =
            GoldwasserMicali.ciphertext k.modulus k.z
              ((oneHotBits s (idx m))[j]'(by simp [hj])) r) →
      gmRecReconstruct k.p k.q L d (gmRecAnswer k.modulus L s d x q) = x idx
  | 0, x, _, idx, _, _ => by
    simp [gmRecReconstruct, gmRecAnswer, Subsingleton.elim idx Fin.elim0]
  | d + 1, x, q, idx, hq_len, hq_enc => by
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat k.modulus (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    have hrec : ∀ ℓ : Fin L,
        gmRecReconstruct k.p k.q L d
          (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
          (ct (Fin.tail idx)).testBit ℓ.val := by
      intro ℓ
      have harg : (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
          gmRecAnswer k.modulus L s d (fun tail => (ct tail).testBit ℓ.val) (Fin.tail q) := by
        funext g
        simp [gmRecAnswer, ct]
      rw [harg]
      exact gmRecReconstruct_gmRecAnswer k hL d (fun tail => (ct tail).testBit ℓ.val)
        (Fin.tail q) (Fin.tail idx) (fun m => hq_len m.succ) (fun m j hj => hq_enc m.succ j hj)
    have hct_lt : ct (Fin.tail idx) < 2 ^ L :=
      lt_of_lt_of_le (gmHomDotNat_lt (lt_trans Nat.zero_lt_one k.one_lt_modulus) _ _) hL
    simp only [gmRecReconstruct, hrec, ← BitString.lowBits_eq_ofFn,
      BitString.lsbValue_lowBits hct_lt]
    have hbits_len : (List.ofFn fun j : Fin s => x (Fin.cons j (Fin.tail idx))).length = s :=
      List.length_ofFn
    have hdec := decryptNat_gmHomDotNat_oneHot k hbits_len (idx 0) (hq_len 0) (hq_enc 0)
    simpa [ct, Fin.cons_self_tail] using hdec

/-- Fixed-shape `d`-dimensional recursive single-server cPIR over an `s ^ d`-bit hypercube database
`x : (Fin d → Fin s) → Bool` (step toward [KushilevitzOstrovsky1997], Section 3.2, tracked under
#12909; fixed dimensions outside `n`, no bundled honest-party efficiency certificates),
parameterized by a Goldwasser–Micali key generator `keyGen`.
- `query n idx`: sample `(pk, sk) ← keyGen n`, encrypt `multiOneHotBits idx` (length `d * s`) via
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: extract modulus `N`, set `L := N.size`, split the `d * s` ciphertexts into `d`
  blocks of length `s`, run `gmRecAnswer N L s d`, and flatten to `L ^ d` bits.
- `reconstruct _ _ sk ans`: extract `(p, q)` from `sk`, set `L := (p * q).size`, unflatten `ans`,
  and run `gmRecReconstruct p q L d`. -/
@[expose] noncomputable def gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s : ℕ) :
    SingleServerCPIR (Fin d → Fin s) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (multiOneHotBits idx)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let L := N.size
    let cts := (frames (dropDelimited q)).map ofBits
    let blocks : Fin d → List ℕ := fun m => (cts.drop (m.val * s)).take s
    flattenAnswer L d (gmRecAnswer N L s d x blocks)
  reconstruct _ _ sk ans :=
    let p := ofBits (undelimit sk)
    let q := ofBits (dropDelimited sk)
    let L := (p * q).size
    gmRecReconstruct p q L d (unflattenAnswer L d ans)

/-- Explicit wire-length bound for `gmRecursiveCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d` bits (framed public key, `d * s` upload
ciphertexts, and `(2 * B) ^ d` raw download bits). -/
@[expose] def gmRecursiveWireBound (d s B : ℕ) : ℕ :=
  (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d

private theorem gmRecursiveCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (multiOneHotBits idx))).support) :
    (gmRecursiveCPIR keyGen d s).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  let cts : List ℕ := (frames (encList encBits ctList)).map ofBits
  have hlen_list : ctList.length = d * s := by simpa using hfor.length_eq.symm
  have hcts_len : cts.length = d * s := by simp [cts, frames_encList, hlen_list]
  have hmul : ∀ m : Fin d, m.val * s + s ≤ d * s := fun m => by
    simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right s m.isLt
  have hblock_len : ∀ m : Fin d, ((cts.drop (m.val * s)).take s).length = s := fun m => by
    have := hmul m; simp only [List.length_take, List.length_drop, hcts_len]; omega
  have hblock_enc : ∀ (m : Fin d) (j : ℕ) (hj : j < s),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        ((cts.drop (m.val * s)).take s)[j]'(by rw [hblock_len m]; exact hj) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits s (idx m))[j]'(by simp [hj])) r := by
    intro m j hj
    have hpos_ds : m.val * s + j < d * s := by have := hmul m; omega
    have hpos_m : m.val * s + j < (multiOneHotBits idx).length := by simp [hpos_ds]
    obtain ⟨r, hr, hct_pos⟩ := by
      simpa only [List.get_eq_getElem] using
        (List.forall₂_iff_get.mp hfor).2 (m.val * s + j) hpos_m (by omega)
    refine ⟨r, hr, ?_⟩
    have hbit : (multiOneHotBits idx)[m.val * s + j]'hpos_m =
        (oneHotBits s (idx m))[j]'(by simp [hj]) := by
      rw [getElem_multiOneHotBits idx m ⟨j, hj⟩ hpos_m, getElem_oneHotBits]
      simp [Fin.ext_iff]
    rw [← hbit]
    simp [cts, frames_encList, hct_pos]
  dsimp only [gmRecursiveCPIR]
  have hN : ofBits (undelimit (undelimit (encProd encBits encBits
      (encProd encNat encNat (k.modulus, k.z), encList encBits ctList)))) = k.modulus := by
    simp only [undelimit_encProd, encBits_apply, ofBits_encNat]
  have hp : ofBits (undelimit (encProd encNat encNat (k.p, k.q))) = k.p := by
    simp only [undelimit_encProd, ofBits_encNat]
  have hq : ofBits (dropDelimited (encProd encNat encNat (k.p, k.q))) = k.q := by
    simp only [dropDelimited_encProd, ofBits_encNat]
  have hcts_eq : (frames (dropDelimited (encProd encBits encBits
      (encProd encNat encNat (k.modulus, k.z), encList encBits ctList)))).map ofBits = cts := by
    simp only [dropDelimited_encProd, encBits_apply, cts]
  rw [hN, hp, hq, hcts_eq]
  change gmRecReconstruct k.p k.q k.modulus.size d
    (unflattenAnswer k.modulus.size d
      (flattenAnswer k.modulus.size d
        (gmRecAnswer k.modulus k.modulus.size s d x
          fun m => (cts.drop (m.val * s)).take s))) = x idx
  rw [unflattenAnswer_flattenAnswer]
  exact gmRecReconstruct_gmRecAnswer k (le_of_lt (Nat.size_le.mp le_rfl)) d x
    (fun m => (cts.drop (m.val * s)).take s) idx hblock_len hblock_enc

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.blumKeyGen`** whenever
`gen` draws Blum moduli. -/
theorem isCorrect_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmRecursiveCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- The server query of `gmRecursiveCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ) (idx : Fin d → Fin s) :
    ProbComp.eval ((gmRecursiveCPIR keyGen d s).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (multiOneHotBits idx)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmRecursiveCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2; parameterized
by a modulus generator `gen` under `QuadraticResiduosityHard` with no prime-size upper bound,
#5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2;
parameterized by a modulus generator `gen` under `QuadraticResiduosityHard` with no Blum
restriction or prime-size upper bound, #5293 §3 / #5578; no honest-party efficiency certificate).
-/
theorem isChosenIndexPrivate_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s)

private theorem gmRecursiveCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (multiOneHotBits idx))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmRecursiveCPIR keyGen d s).answer n x q).length ≤ gmRecursiveWireBound d s B := by
  have hct_len : ct.length ≤ d * s * (4 * B + 1) := by
    simpa [length_multiOneHotBits] using length_encryptWord_le hN_pos hN_lt hct
  have hans_len :
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤
        (2 * B) ^ d := by
    simp only [gmRecursiveCPIR, undelimit_encProd, encBits_apply, ofBits_encNat,
      length_flattenAnswer]
    exact Nat.pow_le_pow_left (Nat.size_le.mpr hN_lt) d
  have hq_len :
      (encProd encBits encBits (encProd encNat encNat (N, z), ct)).length =
        2 * (encProd encNat encNat (N, z)).length + 1 + ct.length := by
    enc_len
  dsimp only
  rw [hq_len, gmRecursiveWireBound]
  omega

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `blumKeyGen`**: when
prime sizes are at most `sizeBound n`, total wire length is at most
`gmRecursiveWireBound d s (sizeBound n) = (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d`. -/
theorem hasCommBound_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `textbookKeyGen`**:
holds for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hN hlt hpk x idx hct

/-- Sublinearity of the `d`-dimensional recursive wire bound: for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the total wire length
`gmRecursiveWireBound d s B` is strictly less than the hypercube database size `s ^ d`. -/
theorem gmRecursiveWireBound_lt_pow {d s B : ℕ} (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < s ^ d := by
  have hs_pos : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    subst hs0
    rw [zero_pow (by omega)] at hs
    omega
  have hd_eq : d = (d - 1) + 1 := by omega
  have hpow : s ^ d = s ^ (d - 1) * s := by
    conv_lhs => rw [hd_eq, pow_succ]
  have h1 : 12 * B + 3 ≤ (12 * B + 3) * s := Nat.le_mul_of_pos_right _ hs_pos
  have h2 : (2 * B) ^ d ≤ (2 * B) ^ d * s := Nat.le_mul_of_pos_right _ hs_pos
  have h3 : d * s * (4 * B + 1) = d * (4 * B + 1) * s := by ac_rfl
  have hle : gmRecursiveWireBound d s B ≤
      ((12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d) * s := by
    simp only [gmRecursiveWireBound]
    rw [Nat.add_mul, Nat.add_mul, h3]
    omega
  rw [hpow]
  exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hs hs_pos)

/-- Explicit threshold for sublinear `O(d * B * s)` recursive wire bounds (step toward #12909):
for every `d ≥ 2` and prime bit-length cap `B`, there exists `S₀` such that for all `s ≥ S₀`,
`gmRecursiveWireBound d s B < s ^ d` and `gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s`.
-/
theorem exists_gmRecursiveWireBound_lt {d : ℕ} (hd : 2 ≤ d) (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, gmRecursiveWireBound d s B < s ^ d ∧
      gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s := by
  refine ⟨(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d + 1, fun s hs => ⟨?_, ?_⟩⟩
  · have hs_pos : 1 ≤ s := by omega
    have hs_le_pow : s ≤ s ^ (d - 1) :=
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ (d - 1) := Nat.pow_le_pow_right hs_pos (by omega)
    exact gmRecursiveWireBound_lt_pow hd (lt_of_lt_of_le (by omega) hs_le_pow)
  · have h3 : d * s * (4 * B + 1) = d * (4 * B + 1) * s := by ac_rfl
    rw [gmRecursiveWireBound, h3, Nat.add_mul, one_mul]
    generalize d * (4 * B + 1) * s = Y at *
    generalize (2 * B) ^ d = X at *
    omega

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape
`d`-dimensional recursive GM step toward #12909): for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the wire bound
`gmRecursiveWireBound d s B` is strictly less than `Protocols.PIR.communication S Q A` for every
perfectly correct and perfectly private single-server IT-PIR scheme over `Fin d → Fin s`. -/
theorem gmRecursiveWireBound_lt_itpir_communication {d s B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin d → Fin s) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < Protocols.PIR.communication S Q A := by
  have hcard : Fintype.card (Fin d → Fin s) = s ^ d := by
    simp [Fintype.card_fin]
  exact (gmRecursiveWireBound_lt_pow hd hs).trans_le
    (hcard ▸ P.card_le_communication hcorr hpriv)

end Cslib.Crypto.Protocols.PIR.Computational
