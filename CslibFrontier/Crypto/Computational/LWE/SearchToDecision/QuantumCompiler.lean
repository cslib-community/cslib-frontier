/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DeferredRoundsHadamard
public import CslibFrontier.Crypto.Computational.LWE.QuantumOracleWire
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.WorstCase

import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BlockFold
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Quantum Circuit Compilers for Prime-Modulus LWE Search-to-Decision

Circuit-compilation layer supporting
`CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Quantum` (an independent, unregistered
rule-2 intermediate step toward `#23186` after `[Regev2009]`, Section 4, Lemmas 4.1 and 4.2,
pp. 30-31, May 2, 2009 author PDF).

Without duplicating any Hoeffding or total-variation proofs from `SearchToDecision.WorstCase`, this
module compiles:

1. Any `UniformOracleCircuitFamily` distinguisher (against the all-zero XOR oracle) into a
   fixed-width `ZeroCoinBoolCircuit` acting on fixed-width packed LWE samples
   (`exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily`).
2. `amplifyDistinguisherWord` over any `ZeroCoinBoolCircuit` distinguisher into another
   `ZeroCoinBoolCircuit` (`exists_zeroCoinBoolCircuit_amplify`).
3. `reduceSearchToDecisionWord` over any `ZeroCoinBoolCircuit` distinguisher into a zero-coin
   `QuantumLWESolverCircuit` (`exists_quantumLWESolverCircuit_reduceSearchToDecision`).
4. Any zero-coin `QuantumLWESolverCircuit` at grid depth `g = 0` into a fixed-width
   `UniformCircuitFamily` matching `quantumTorusLWESolverPMF` identically
   (`exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`).

## Main definitions

* `Cslib.Crypto.PrimeLWE.samplesToRows`, `Cslib.Crypto.PrimeLWE.rowsToSamples`: bijection between
  `(a, b)` sample lists and `[b, a_0, ..., a_{n-1}]` matrix row lists.
* `Cslib.Crypto.PrimeLWE.ZeroCoinBoolCircuit`: fixed-width uniform quantum circuit family with
  zero external classical coins and a 1-bit Boolean measurement readout (`evalPMF`).

## Main results

* `Cslib.Crypto.PrimeLWE.exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily`: length-unrolled
  deferred-measurement compilation of a `UniformOracleCircuitFamily` on fixed-width LWE samples.
* `Cslib.Crypto.PrimeLWE.exists_zeroCoinBoolCircuit_amplify`: Hadamard-coin deferred-measurement
  realization of `amplifyDistinguisherWord`.
* `Cslib.Crypto.PrimeLWE.exists_quantumLWESolverCircuit_reduceSearchToDecision`: Hadamard-coin
  deferred-measurement realization of `reduceSearchToDecisionWord` as a zero-coin
  `QuantumLWESolverCircuit`.
* `Cslib.Crypto.PrimeLWE.exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver`: compiles any
  zero-coin `QuantumLWESolverCircuit` (at depth `g = 0`) into a fixed-width `UniformCircuitFamily`
  matching `quantumTorusLWESolverPMF`.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  author's version of May 2, 2009 (`https://cims.nyu.edu/~regev/papers/qcrypto.pdf`), Section 4,
  Lemmas 4.1 and 4.2 (pp. 30-31).
* [M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum
  Information*][NielsenChuang2010], Section 4.4 (Principle of deferred measurement).
-/

public section

namespace Cslib.Crypto.PrimeLWE

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Cslib.ProbComp
open Cslib.Quantum Cslib.Quantum.GateCode Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped BigOperators ENNReal NNReal _root_.Matrix

attribute [local irreducible] encIntBin encNat encUnary

/-! ### 1. Row/Sample Conversion and `ZeroCoinBoolCircuit` -/

/-- Convert `(a, b)` sample pairs into `[b, a_0, ..., a_{n-1}]` matrix rows matching `encMatrix`. -/
@[expose] def samplesToRows (samples : List (List ℕ × ℕ)) : List (List ℕ) :=
  samples.map fun p => p.2 :: p.1

/-- Convert `[b, a_0, ..., a_{n-1}]` matrix rows into `(a, b)` sample pairs matching
`packTorusSamplesFixed`. -/
@[expose] def rowsToSamples (rows : List (List ℕ)) : List (List ℕ × ℕ) :=
  rows.map fun r => (r.drop 1, r.getD 0 0)

private theorem samplesToRows_rowsToSamples {n : ℕ} {rows : List (List ℕ)}
    (hrows : ∀ r ∈ rows, r.length = n + 1) :
    samplesToRows (rowsToSamples rows) = rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have hr := hrows r List.mem_cons_self
    cases r with
    | nil => simp at hr
    | cons b a =>
      simp only [rowsToSamples, samplesToRows, List.map_cons, List.drop_succ_cons, List.drop_zero,
        List.getD_cons_zero, List.cons.injEq, true_and]
      exact ih fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr')

private theorem rowsToSamples_bounds {n q m : ℕ} {rows : List (List ℕ)}
    (hlen : rows.length = m) (hrows : ∀ r ∈ rows, r.length = n + 1 ∧ ∀ x ∈ r, x < q) :
    (rowsToSamples rows).length = m ∧
      ∀ p ∈ rowsToSamples rows, p.1.length = n ∧ (∀ x ∈ p.1, x < q) ∧ p.2 < q * 2 ^ 0 := by
  refine ⟨by simp [rowsToSamples, hlen], fun p hp => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
  obtain ⟨hl, hlt⟩ := hrows r hr
  cases r with
  | nil => simp at hl
  | cons b a =>
    refine ⟨by simpa using hl, fun x hx => hlt x (List.mem_cons_of_mem b hx), ?_⟩
    simpa only [List.getD_cons_zero, pow_zero, mul_one] using hlt b List.mem_cons_self

/-- Named binary encoding of row-major natural-number LWE sample matrices. -/
abbrev encNatRows : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Named encoding of deferred-round preparation inputs `((κ, i), bs)`. -/
abbrev encRoundPrepInput : (ℕ × ℕ) × List Bool ↪ List Bool :=
  encProd (encProd encUnary encUnary) encBits

/-- Named encoding of trial-sampler inputs `(κ, (k, raw))`. -/
abbrev encTrialInput : ℕ × ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encProd encUnary encBits)

/-- Named encoding of security-parameterized Boolean trial-result vectors `(κ, res)`. -/
abbrev encTrialResults : ℕ × List Bool ↪ List Bool :=
  encProd encUnary (encList encBool)

private theorem computableInPolyTime_samplesToRows :
    ComputableInPolyTime samplesToRows encLWESamples encNatRows := by
  realize_ppt [samplesToRows]

/-- Upper bound on the `encodeNatRows` length of any unpacked `m`-sample `g = 0` LWE matrix. -/
@[expose] def maxEncMatrixLen (n m q : ℕ) : ℕ :=
  m * (2 * (2 * ((n + 1) * (lweModBits q + 1)) + (n + 1)) + 1)

/-- Every unpacked fixed-width `g = 0` sample block has `encodeNatRows` bit length at most
`maxEncMatrixLen n m q`. -/
theorem length_encodeNatRows_unpack_le (n q m : ℕ) (raw : List Bool) :
    (encodeNatRows (samplesToRows (unpackTorusSamplesFixed n q 0 m raw))).length ≤
      maxEncMatrixLen n m q := by
  have hrow_len (r : List ℕ) (hr : r ∈ samplesToRows (unpackTorusSamplesFixed n q 0 m raw)) :
      (encList encIntBin (r.map Int.ofNat)).length ≤
        2 * ((n + 1) * (lweModBits q + 1)) + (n + 1) := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hp
    have hplen : (unpackTorusSampleFixed n q 0 w).1.length = n := by
      simp [unpackTorusSampleFixed, BitString.unpackFixedWidth, BitString.listRows]
    have hlt : ∀ x ∈ (unpackTorusSampleFixed n q 0 w).2 :: (unpackTorusSampleFixed n q 0 w).1,
        (encIntBin (x : ℤ)).length ≤ lweModBits q + 1 := fun x hx => by
      rw [length_encIntBin, Int.natAbs_natCast]
      refine Nat.add_le_add_right (Nat.size_le.mpr ?_) 1
      rcases List.mem_cons.mp hx with rfl | hx1
      · simpa only [unpackTorusSampleFixed, Nat.add_zero] using
          (ofBits_lt_two_pow ((w.drop (lweSecretBitLen n q)).take
            (lweModBits q))).trans_le
            (Nat.pow_le_pow_right zero_lt_two (List.length_take_le _ _))
      · obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp hx1
        have hbl : bs.length = lweModBits q := by
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hbs
          simp [BitString.listRow]
        exact (ofBits_lt_two_pow bs).trans_le (by rw [hbl])
    rw [Cslib.Encoding.length_encList, List.length_map, List.length_cons, hplen, List.map_map]
    have hs := Cslib.Tactic.CircuitBound.sum_map_le_length_mul
      (l := (unpackTorusSampleFixed n q 0 w).2 :: (unpackTorusSampleFixed n q 0 w).1)
      (f := fun x => (encIntBin (x : ℤ)).length) (B := lweModBits q + 1) hlt
    simp only [List.length_cons, hplen, Function.comp_def, Int.ofNat_eq_natCast] at hs ⊢
    omega
  rw [encodeNatRows, Cslib.Encoding.length_encList, List.length_map, List.map_map]
  have houter := Cslib.Tactic.CircuitBound.sum_map_le_length_mul
    (l := samplesToRows (unpackTorusSamplesFixed n q 0 m raw))
    (f := fun r => (encList encIntBin (r.map Int.ofNat)).length)
    (B := 2 * ((n + 1) * (lweModBits q + 1)) + (n + 1)) hrow_len
  have hlen_rows : (samplesToRows (unpackTorusSamplesFixed n q 0 m raw)).length = m := by
    simp [samplesToRows, unpackTorusSamplesFixed, BitString.listRows]
  simp only [Function.comp_def, hlen_rows] at houter ⊢
  rw [maxEncMatrixLen, Nat.mul_add, mul_one, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  omega

/-- Fixed-width uniform `{H, NOT, CNOT, Toffoli}` Boolean quantum circuit family with zero external
classical coins, taking `inLen κ` input bits and reading out the single bit at `outOff κ`. -/
structure ZeroCoinBoolCircuit (inLen : ℕ → ℕ) where
  /-- Register width (in qubits) at security parameter `κ`. -/
  width : ℕ → ℕ
  /-- Zero-based output wire offset carrying the single Boolean decision bit. -/
  outOff : ℕ → ℕ
  /-- Uniform gate list over `{H, NOT, CNOT, Toffoli}` at security parameter `κ`. -/
  gates : ℕ → List GateCode
  hwidth : ComputableInPolyTime width encUnary encUnary
  houtOff : ComputableInPolyTime outOff encUnary encUnary
  hgates : ComputableInPolyTime gates encUnary (encList encGateCode)
  hout_le : ∀ κ, outOff κ + 1 ≤ width κ
  hwellFormed : ∀ κ, ∀ g ∈ gates κ, g.WellFormed (width κ)

/-- Boolean measurement law of a `ZeroCoinBoolCircuit` on an input bitstring `raw`. -/
@[expose] noncomputable def ZeroCoinBoolCircuit.evalPMF {inLen : ℕ → ℕ}
    (O : ZeroCoinBoolCircuit inLen) (κ : ℕ) (raw : List Bool) : PMF Bool :=
  (Circuit.measure (Circuit.ofCodes (O.width κ) (O.gates κ))
    (inputState (O.width κ) raw)).map fun y => ((List.ofFn y).drop (O.outOff κ)).headD false

private theorem headD_drop_ofFn_eq {w off : ℕ} (h : off + 1 ≤ w) (y : Fin w → Bool) :
    ((List.ofFn y).drop off).headD false = y ⟨off, by omega⟩ := by
  have h0 : 0 < ((List.ofFn y).drop off).length := by simp; omega
  rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_eq_getElem h0, Option.getD_some,
    List.getElem_drop, List.getElem_ofFn]
  exact congrArg y (Fin.ext (Nat.add_zero off))

private theorem headD_take_one (bs : List Bool) : (bs.take 1).headD false = bs.headD false := by
  cases bs <;> rfl

private theorem headD_ofList_one (bs : List Bool) :
    (List.ofFn (BitString.ofList 1 bs)).headD false = bs.headD false := by
  cases bs <;> rfl

/-- Polynomial-time certificates for the length-unrolled pre- and post-processing maps lowering a
`UniformOracleCircuitFamily` on fixed-width packed LWE matrices. -/
theorem computableInPolyTime_lowerOracle_prepPost {n q m : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (F : UniformOracleCircuitFamily) :
    let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (m κ)
    let rW (κ ℓ : ℕ) : ℕ := (F.description κ ℓ).width + 1
    let wordOf (κ : ℕ) (raw : List Bool) : List Bool :=
      encodeNatRows (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (m κ) raw))
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool =>
        encProd encUnary encBits (p.1.1, wordOf p.1.1 (p.2.take (inLen p.1.1))))
      encRoundPrepInput encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool =>
        let ℓ := (wordOf p.1 (p.2.take (inLen p.1))).length
        [(p.2.drop (deferredRoundOffset (inLen p.1) (rW p.1) ℓ +
          lowerOracleOutOff (F.description p.1 ℓ))).headD false])
      (encProd encUnary encBits) encBits := by
  intro inLen rW wordOf
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hm
  obtain ⟨hrW, -, hloOut⟩ := computableInPolyTime_lowerOracle_pair F
  have hwordOf : ComputableInPolyTime (fun p : ℕ × List Bool => wordOf p.1 p.2)
      (encProd encUnary encBits) encBits :=
    computableInPolyTime_encodeNatRows (computableInPolyTime_samplesToRows.comp
      (computableInPolyTime_unpackTorusSamplesFixed (hn.comp (fst _ _)) (hq.comp (fst _ _))
        (const 0) (hm.comp (fst _ _)) (snd _ _)))
  refine ⟨?_, ?_⟩
  · have hκ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    exact (hκ.prod (hwordOf.comp
      (hκ.prod (bitsTakeWithInput (snd _ _) (hinLen.comp hκ))))).encoding_comp
  · have hκ := fst encUnary encBits
    have hℓ : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (wordOf p.1 (p.2.take (inLen p.1))).length) (encProd encUnary encBits) encUnary := by
      have _ := hwordOf.comp (hκ.prod (bitsTakeWithInput (snd encUnary encBits) (hinLen.comp hκ)))
      polytime
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : ℕ × List Bool) ℓ => rW p.1 ℓ) (hinLen.comp hκ)
      ((hrW.comp ((hκ.comp (fst (encProd encUnary encBits) encUnary)).prod
        (snd (encProd encUnary encBits) encUnary))).of_enc_eq fun _ => rfl) hℓ
    have hbit : ComputableInPolyTime (fun p : ℕ × List Bool =>
        ((p.2.drop (deferredRoundOffset (inLen p.1) (rW p.1)
          (wordOf p.1 (p.2.take (inLen p.1))).length +
          lowerOracleOutOff (F.description p.1 (wordOf p.1 (p.2.take (inLen p.1))).length))).headD
          false)) (encProd encUnary encBits) encBool := by
      have _ := bitsDropWithInput (snd encUnary encBits)
        (unary_add' hoff (hloOut.comp (hκ.prod hℓ)))
      polytime
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hbit

/-- Compile any `UniformOracleCircuitFamily` (evaluated against the all-zero XOR oracle on zero
quantum input) into a fixed-width `ZeroCoinBoolCircuit` acting on packed `m κ`-sample matrices. -/
theorem exists_zeroCoinBoolCircuit_of_uniformOracleCircuitFamily {n q m : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime m encUnary encUnary) (F : UniformOracleCircuitFamily) :
    ∃ O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)),
      ∀ (κ : ℕ) (rows : List (List ℕ)),
        rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
        O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
          (F.output κ (encodeNatRows rows) (fun _ _ => false) (ket fun _ => false)
            (norm_ket _)).map (fun output => output.headD false) := by
  let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (m κ)
  let K (κ : ℕ) : ℕ := maxEncMatrixLen (n κ) (m κ) (q κ) + 1
  let rW (κ ℓ : ℕ) : ℕ := (F.description κ ℓ).width + 1
  let wordOf (κ : ℕ) (raw : List Bool) : List Bool :=
    encodeNatRows (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (m κ) raw))
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hm
  have hK : ComputableInPolyTime K encUnary encUnary := by
    have _ := computableInPolyTime_lweModBits hq
    realize_ppt [K, maxEncMatrixLen]
  obtain ⟨hrW, hrOrc, -⟩ := computableInPolyTime_lowerOracle_pair F
  obtain ⟨hprepFn, hpostFn⟩ := computableInPolyTime_lowerOracle_prepPost hn hq hm F
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, _, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_eval
      (prepFn := fun κ _ bs => encProd encUnary encBits (κ, wordOf κ (bs.take (inLen κ))))
      (postFn := fun κ bs =>
        let ℓ := (wordOf κ (bs.take (inLen κ))).length
        [(bs.drop (deferredRoundOffset (inLen κ) (rW κ) ℓ +
          lowerOracleOutOff (F.description κ ℓ))).headD false])
      hinLen hK hrW hrOrc (const 1) hprepFn hpostFn
      (fun κ ℓ _ => wellFormed_lowerOracleGates (F.wellFormed κ ℓ))
  refine ⟨⟨wU, outOff, gU, hwU, houtOff, hgU, hout_le, hwf⟩, fun κ rows hlen hrows => ?_⟩
  obtain ⟨hs_len, hs_b⟩ := rowsToSamples_bounds hlen hrows
  set raw := packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)
  have hword_eq : wordOf κ raw = encodeNatRows rows := by
    simp only [wordOf, raw, unpackTorusSamplesFixed_packTorusSamplesFixed hs_len hs_b,
      samplesToRows_rowsToSamples (fun r hr => (hrows r hr).1)]
  have hℓ_lt : (encodeNatRows rows).length < K κ :=
    Nat.lt_succ_of_le (hword_eq ▸ length_encodeNatRows_unpack_le (n κ) (q κ) (m κ) raw)
  have hstep := heval κ 1 (fun ℓ => lowerOracleOutOff (F.description κ ℓ))
    (fun bs => bs.headD false) (fun bs => bs.headD false) headD_take_one headD_ofList_one
    (fun ℓ _ => by have := lowerOracleOutOff_lt (F.description κ ℓ); omega)
    raw (length_packTorusSamplesFixed ..)
    (fun _ => encProd encUnary encBits (κ, encodeNatRows rows))
    (fun _ _ bs htake => by dsimp only [inLen]; rw [htake, hword_eq]; rfl)
    (fun resps => resps.getD (encodeNatRows rows).length false)
    (fun bs htake => by
      dsimp only [inLen]
      rw [htake, hword_eq]
      simp only [List.headD_cons, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hℓ_lt, Option.map_some, Option.getD_some]
      rfl)
  rw [ZeroCoinBoolCircuit.evalPMF, hstep, foldlM_append_eq_map_piFin, PMF.map_comp,
    Probability.PMF.piFin_eq_pi]
  have hget : (fun v : Fin (K κ) → Bool => (List.ofFn v).getD (encodeNatRows rows).length false) =
      fun v => v ⟨(encodeNatRows rows).length, hℓ_lt⟩ := funext fun v => by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hℓ_lt), List.getElem_ofFn]
  change (PMF.pi _).map (fun x => (List.ofFn x).getD (encodeNatRows rows).length false) = _
  rw [hget, Probability.PMF.pi_map_eval, zeroOracleHeadBit_eq_lowerOracle F κ (encodeNatRows rows)]
  exact congrArg (PMF.map · _) (funext fun y => headD_drop_ofFn_eq
    (by have := lowerOracleOutOff_lt (F.description κ (encodeNatRows rows).length)
        dsimp only
        omega) y)

/-! ### 2. Shared Hadamard-Coin Trial Compiler -/

private theorem take_drop_of_take_add_eq {a b : ℕ} {bs x y : List Bool}
    (hx : x.length = a) (h : bs.take (a + b) = x ++ y) :
    bs.take a = x ∧ (bs.drop a).take b = y := by
  have h1 := congrArg (List.take a) h
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right a b), List.take_left' hx] at h1
  have h2 := congrArg (List.drop a) h
  rw [List.drop_take, List.drop_left' hx, Nat.add_sub_cancel_left] at h2
  exact ⟨h1, h2⟩

/-- Pre-processing map for Hadamard-coin trial compilation, feeding trial `i`'s sampled rows into
`O`'s packed torus-LWE input register. -/
@[expose] def hadamardTrialPrep (n m q M_in K bPre : ℕ → ℕ)
    (evalPre : (ℕ × ℕ × List Bool) → List Bool → List (List ℕ)) (κ i : ℕ) (bs : List Bool) :
    List Bool :=
  let inLen := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ)
  packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
    (rowsToSamples (evalPre (κ, (i, bs.take inLen))
      (BitString.listBlock (bPre κ) ((bs.drop inLen).take (K κ * bPre κ)) i)))

/-- Post-processing map for Hadamard-coin trial compilation, collecting the `K κ` trial answer bits
and applying `postProc`. -/
@[expose] def hadamardTrialPost {n m q : ℕ → ℕ} (M_in K bPre : ℕ → ℕ)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    (postProc : ℕ → List Bool → List Bool) (κ : ℕ) (bs : List Bool) : List Bool :=
  let pref := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) + K κ * bPre κ
  postProc κ ((List.range (K κ)).map fun j =>
    (bs.drop (deferredRoundOffset pref (fun _ => O.width κ) j + O.outOff κ)).headD false)

/-- Polynomial-time certificates for the per-round input preparation and classical post-processing
maps of `exists_hadamardTrialCircuit`. -/
theorem computableInPolyTime_hadamardTrial_prepPost {n m q M_in K bPre : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hM_in : ComputableInPolyTime M_in encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (hbPre : ComputableInPolyTime bPre encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {evalPre : (ℕ × ℕ × List Bool) → List Bool → List (List ℕ)}
    (hevalPre : ComputableInPolyTime (fun x : (ℕ × ℕ × List Bool) × List Bool => evalPre x.1 x.2)
      (encProd encTrialInput encBits) encNatRows)
    {postProc : ℕ → List Bool → List Bool}
    (hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      encTrialResults encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => hadamardTrialPrep n m q M_in K bPre evalPre p.1.1 p.1.2 p.2)
      encRoundPrepInput encBits ∧
    ComputableInPolyTime
      (fun p : ℕ × List Bool => hadamardTrialPost M_in K bPre O postProc p.1 p.2)
      (encProd encUnary encBits) encBits := by
  let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ)
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hM_in
  refine ⟨?_, ?_⟩
  · have hκ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hi := (snd encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hcs := bitsTakeWithInput (bitsDropWithInput (snd _ _) (hinLen.comp hκ))
      (unary_mul' (hK.comp hκ) (hbPre.comp hκ))
    have hc := bitsTakeWithInput (bitsDropWithInput hcs (unary_mul' hi (hbPre.comp hκ)))
      (hbPre.comp hκ)
    have hr2s : ComputableInPolyTime rowsToSamples (encList (encList encNat)) encLWESamples := by
      realize_ppt [rowsToSamples]
    exact computableInPolyTime_packTorusSamplesFixed (hn.comp hκ) (hq.comp hκ) (const 0)
      (hm.comp hκ) (hr2s.comp (hevalPre.comp ((hκ.prod
        (hi.prod (bitsTakeWithInput (snd _ _) (hinLen.comp hκ)))).prod hc)))
  · have hκ := fst encUnary encBits
    have hpref := unary_add' (hinLen.comp hκ) (unary_mul' (hK.comp hκ) (hbPre.comp hκ))
    have h1 := fst (encProd encUnary encBits) encUnary
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : (ℕ × List Bool) × ℕ) _ => O.width p.1.1) (hpref.comp h1)
      ((O.hwidth.comp (hκ.comp (h1.comp (fst (encProd (encProd encUnary encBits) encUnary)
        encUnary)))).of_enc_eq fun _ => rfl) (snd (encProd encUnary encBits) encUnary)
    have hres_bits : ComputableInPolyTime (fun p : ℕ × List Bool =>
        (List.range (K p.1)).map fun j =>
          (p.2.drop (deferredRoundOffset (inLen p.1 + K p.1 * bPre p.1)
            (fun _ => O.width p.1) j + O.outOff p.1)).headD false)
        (encProd encUnary encBits) (encList encBool) := by
      refine mapWithInput (unary_range' (hK.comp hκ)) ?_
      have _ := bitsDropWithInput ((snd encUnary encBits).comp h1)
        (unary_add' hoff (O.houtOff.comp (hκ.comp h1)))
      polytime
    exact hpostProc.comp (hκ.prod hres_bits)

/-- Shared Hadamard-coin deferred-measurement compiler for `K κ` independent `ProbComp` trial-row
samplers queried against a fixed-width `ZeroCoinBoolCircuit` `O` followed by classical
post-processing `postProc`. Used by both `amplifyDistinguisherWord` and
`reduceSearchToDecisionWord`. -/
theorem exists_hadamardTrialCircuit {n m q M_in K outLen : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hM_in : ComputableInPolyTime M_in encUnary encUnary)
    (hK : ComputableInPolyTime K encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows)))
    {trialPre : ℕ → List Bool → ℕ → ProbComp (List (List ℕ))}
    (htrial : IsPPTOn encTrialInput encNatRows fun x => trialPre x.1 x.2.2 x.2.1)
    {postProc : ℕ → List Bool → List Bool}
    (hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      encTrialResults encBits) :
    ∃ (wU outOff : ℕ → ℕ) (gU : ℕ → List GateCode),
      ComputableInPolyTime wU encUnary encUnary ∧
      ComputableInPolyTime outOff encUnary encUnary ∧
      ComputableInPolyTime gU encUnary (encList encGateCode) ∧
      (∀ κ, torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) ≤ wU κ) ∧
      (∀ κ, outOff κ + outLen κ ≤ wU κ) ∧
      (∀ κ, ∀ g ∈ gU κ, g.WellFormed (wU κ)) ∧
      ∀ {ρ : Type} (κ : ℕ) (decodeOut : List Bool → ρ),
        (∀ bs, decodeOut (List.ofFn (BitString.ofList (outLen κ) bs)) = decodeOut bs) →
        ∀ (raw : List Bool), raw.length = torusSamplesBitLen (n κ) (q κ) 0 (M_in κ) →
          (∀ k < K κ, ∀ blk ∈ (ProbComp.eval (trialPre κ raw k)).support,
            blk.length = m κ ∧ ∀ r ∈ blk, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
          (Circuit.measure (Circuit.ofCodes (wU κ) (gU κ)) (inputState (wU κ) raw)).map
              (fun bits => decodeOut ((List.ofFn bits).drop (outOff κ))) =
            (PMF.piFin fun k : Fin (K κ) =>
              (ProbComp.eval (trialPre κ raw k.val)).bind fun blk =>
                ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
              decodeOut (postProc κ (List.ofFn v)) := by
  obtain ⟨cP, dP, evalPre, hevalPre, -, hlawPre⟩ := htrial.exists_total_seeded_evaluator
  let inLen (κ : ℕ) : ℕ := torusSamplesBitLen (n κ) (q κ) 0 (M_in κ)
  let bPre (κ : ℕ) : ℕ := cP * (2 * κ + 2 * K κ + inLen κ + 4) ^ dP
  have hinLen := computableInPolyTime_torusSamplesBitLen hn hq (const 0) hM_in
  have hbPre : ComputableInPolyTime bPre encUnary encUnary := by realize_ppt [bPre]
  obtain ⟨hprepFn, hpostFn⟩ := computableInPolyTime_hadamardTrial_prepPost hn hm hq hM_in hK hbPre
    O hevalPre hpostProc
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hpref_out, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_hadamard_eval (K := K) (rW := fun κ _ => O.width κ)
      (rOrc := fun κ _ => O.gates κ) hinLen (unary_mul' hK hbPre) hK
      (O.hwidth.comp (fst encUnary encUnary)) (O.hgates.comp (fst encUnary encUnary))
      houtLen hprepFn hpostFn (fun κ _ _ => O.hwellFormed κ)
  refine ⟨wU, outOff, gU, hwU, houtOff, hgU,
    fun κ => (Nat.le_add_right _ _).trans
      ((hpref_out κ).trans (Nat.le_of_add_right_le (hout_le κ))),
    hout_le, hwf, fun κ decO hdO raw hraw_len hbounds => ?_⟩
  have hstep := heval κ 1 (fun _ => O.outOff κ) (fun bs => bs.headD false) decO headD_take_one hdO
    (fun _ _ => O.hout_le κ) raw hraw_len
    (fun coins i => packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
      (rowsToSamples (evalPre (κ, (i, raw)) (BitString.listBlock (bPre κ) coins i))))
    (fun coins _ _ _ bs htake => by
      obtain ⟨h1, h2⟩ := take_drop_of_take_add_eq hraw_len htake
      simp only [hadamardTrialPrep, h1, h2]
      rfl)
    (fun _ res => decO (postProc κ res)) (fun _ _ _ _ => rfl)
  have hfold := bind_uniformList_mul_foldlM (K κ) (bPre κ) ([] : List Bool) (fun _ _ => True)
    trivial
    (fun idx acc blk =>
      (O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ)
        (rowsToSamples (evalPre (κ, (idx, raw)) blk)))).map fun b => acc ++ [b])
    (fun idx acc =>
      ((ProbComp.eval (trialPre κ raw idx)).bind fun blk =>
        ProbComp.eval (D κ (encodeNatRows blk))).map fun b => acc ++ [b])
    (fun _ _ _ _ _ _ _ _ => trivial)
    (fun idx hidx acc _ => by
      have hlaw := hlawPre (κ, (idx, raw)) (bPre κ) (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left (by
        simp only [encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
          List.length_replicate, hraw_len, inLen]
        omega) dP))
      rw [PMF.map_bind, hlaw, PMF.bind_map]
      refine bind_congr_on_support _ _ _ fun blk hblk => ?_
      have hblk' : evalPre (κ, (idx, raw)) blk ∈ (ProbComp.eval (trialPre κ raw idx)).support := by
        rw [hlaw, PMF.mem_support_map_iff]
        exact ⟨blk, hblk, rfl⟩
      obtain ⟨hbl, hbb⟩ := hbounds idx hidx _ hblk'
      simp only [Function.comp_apply, hOD κ _ hbl hbb])
  simp only [ZeroCoinBoolCircuit.evalPMF] at hfold
  rw [hstep, ← PMF.map_bind, hfold, foldlM_append_eq_map_piFin, PMF.map_comp]
  rfl

/-! ### 3. Lifting `amplifyDistinguisherWord` and `reduceSearchToDecisionWord` -/

private theorem unflattenRows_sampleModNat_bounds {n m q width : ℕ} [NeZero q]
    {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (do
      let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
      return unflattenRows m (n + 1) flat)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hblk
  obtain ⟨flat, hflat, hblk'⟩ := hblk
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hblk'
  subst hblk'
  rw [ProbComp.eval_replicate_iid, PMF.mem_support_map_iff] at hflat
  obtain ⟨v, hv, rfl⟩ := hflat
  have hv' : ∀ j : Fin (m * (n + 1)),
      v j ∈ (ProbComp.eval (ProbComp.sampleModNat width q)).support :=
    (Probability.PMF.mem_support_iid_iff _ _).mp hv
  refine ⟨by simp [unflattenRows], fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have hle : i * (n + 1) + (n + 1) ≤ m * (n + 1) :=
    (Nat.add_one_mul i (n + 1)).symm ▸ Nat.mul_le_mul_right (n + 1) (List.mem_range.mp hi)
  refine ⟨by rw [List.length_take, List.length_drop, List.length_ofFn]; omega, fun x hx => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hmem := hv' j
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hmem
  obtain ⟨w, -, hw⟩ := hmem
  rw [← hw]
  exact Nat.mod_lt _ (NeZero.pos q)

private theorem isPPTOn_uniformRowsPre {n m q width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encList (encList encNat)) (fun x => do
      let flat ← OracleComp.replicate (m x.1 * (n x.1 + 1))
        (ProbComp.sampleModNat (width x.1) (q x.1))
      return unflattenRows (m x.1) (n x.1 + 1) flat) := by
  let eIn := encProd encUnary (encProd encUnary encBits)
  have hκ := fst encUnary (encProd encUnary encBits)
  have hrep := (isPPTOn_sampleModNat (hwidth.comp hκ) (hq.comp hκ)).replicate
    (unary_mul' (hm.comp hκ) (unary_add' (hn.comp hκ) (const 1)))
  have h1 := fst eIn (encList encNat)
  have hunf : ComputableInPolyTime (fun p : (ℕ × (ℕ × List Bool)) × List ℕ =>
      unflattenRows (m p.1.1) (n p.1.1 + 1) p.2) (encProd eIn (encList encNat))
      (encList (encList encNat)) := by
    have _ := hm.comp (hκ.comp h1)
    have _ := hn.comp (hκ.comp h1)
    realize_ppt [unflattenRows]
  exact hrep.bind_with hunf.isPPTOn

private theorem pi_split_sum {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂] [Finite α]
    (p₁ : ι₁ → PMF α) (p₂ : ι₂ → PMF α) :
    (PMF.pi (Sum.elim p₁ p₂)) =
      (PMF.pi p₁).bind fun x₁ => (PMF.pi p₂).map fun x₂ => Sum.elim x₁ x₂ := by
  classical
  let _ := Fintype.ofFinite α
  ext v
  rw [PMF.bind_apply, tsum_fintype]
  have hrec : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := funext fun s => by cases s <;> rfl
  rw [Finset.sum_eq_single (v ∘ Sum.inl) (fun x₁ _ hne => by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun x₂ => by
        rw [ite_eq_right fun h => hne (funext fun i => (congrFun h (Sum.inl i)).symm)], mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim),
    PMF.map_apply, tsum_fintype, Finset.sum_eq_single (v ∘ Sum.inr) (fun x₂ _ hne => by
      rw [ite_eq_right fun h => hne (funext fun i => (congrFun h (Sum.inr i)).symm)])
      (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left hrec.symm, PMF.pi_apply, PMF.pi_apply,
    PMF.pi_apply, Fintype.prod_sum_type]
  rfl

/-- Trial-row sampler for `amplifyDistinguisherWord`: returns the `k`-th `m`-row slice of `rows`
for `k < N`, and draws a fresh approximate-uniform `m × (n + 1)` block otherwise. -/
@[expose] noncomputable def ampTrialRowsPre (n m q N width : ℕ)
    (rows : List (List ℕ)) (k : ℕ) : ProbComp (List (List ℕ)) :=
  if k < N then pure ((rows.drop (k * m)).take m)
  else do
    let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
    return unflattenRows m (n + 1) flat

private theorem ampTrialRowsPre_bounds {n m q N width : ℕ} [NeZero q]
    {rows : List (List ℕ)} (hlen : rows.length = N * m)
    (hrows : ∀ r ∈ rows, r.length = n + 1 ∧ ∀ x ∈ r, x < q) {k : ℕ}
    {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (ampTrialRowsPre n m q N width rows k)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  unfold ampTrialRowsPre at hblk
  split_ifs at hblk with hlt
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hblk
    subst hblk
    have hle : k * m + m ≤ N * m := (Nat.add_one_mul k m).symm ▸ Nat.mul_le_mul_right m hlt
    exact ⟨by rw [List.length_take, List.length_drop, hlen]; omega,
      fun r hr => hrows r (List.mem_of_mem_drop (List.mem_of_mem_take hr))⟩
  · exact unflattenRows_sampleModNat_bounds hblk

private theorem isPPTOn_ampTrialRowsPre {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encList (encList encNat))
      (fun x => ampTrialRowsPre (n x.1) (m x.1) (q x.1) (N x.1) (width x.1)
        (samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0 (N x.1 * m x.1) x.2.2))
        x.2.1) := by
  have hκ := fst encUnary (encProd encUnary encBits)
  have hk := (fst encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  have hraw := (snd encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  have hrows := computableInPolyTime_samplesToRows.comp
    (computableInPolyTime_unpackTorusSamplesFixed (hn.comp hκ) (hq.comp hκ)
      (const 0) (unary_mul' (hN.comp hκ) (hm.comp hκ)) hraw)
  exact IsPPTOn.ite (unary_lt' hk (hN.comp hκ))
    (listTakeWithInput (listDropWithInput hrows (unary_mul' hk (hm.comp hκ))) (hm.comp hκ)).isPPTOn
    (isPPTOn_uniformRowsPre hn hm hq hwidth)

private def twoMulEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun := Sum.elim (fun t => ⟨t.val, by omega⟩) (fun t => ⟨N + t.val, by omega⟩)
  invFun := fun k => if hk : k.val < N then Sum.inl ⟨k.val, hk⟩
    else Sum.inr ⟨k.val - N, by omega⟩
  left_inv := fun s => by cases s with
    | inl t => simp [t.isLt]
    | inr t => simp [Nat.not_lt.mpr (Nat.le_add_right N t.val)]
  right_inv := fun k => by
    dsimp only
    split_ifs with hk
    · ext
      rfl
    · ext
      dsimp
      omega

private theorem piFin_two_mul_eq (N : ℕ) (stepL : ℕ → PMF Bool) :
    (PMF.piFin fun k : Fin (2 * N) => stepL k.val) =
      (PMF.pi fun t : Fin N => stepL t.val).bind fun xIn =>
        (PMF.pi fun t : Fin N => stepL (N + t.val)).map fun xU =>
          (Equiv.piCongrLeft (fun _ => Bool) (twoMulEquiv N)) (Sum.elim xIn xU) := by
  let e := twoMulEquiv N
  rw [Probability.PMF.piFin_eq_pi]
  have h1 := Probability.PMF.pi_map_piCongrLeft_symm (fun k : Fin (2 * N) => stepL k.val) e
  have hsel : (fun s : Fin N ⊕ Fin N => stepL (e s).val) =
      Sum.elim (fun t : Fin N => stepL t.val) (fun t : Fin N => stepL (N + t.val)) :=
    funext fun s => by cases s <;> rfl
  rw [hsel, pi_split_sum] at h1
  have hback := congrArg (PMF.map (Equiv.piCongrLeft (fun _ => Bool) e)) h1
  simp only [PMF.map_comp, PMF.map_bind] at hback
  have hid : (Equiv.piCongrLeft (fun _ => Bool) e) ∘
      (Equiv.piCongrLeft (fun _ => Bool) e).symm = id :=
    funext fun v => Equiv.apply_symm_apply _ v
  rw [hid, PMF.map_id] at hback
  simpa only [Function.comp_def] using hback

/-- Exact product-law decomposition of `amplifyDistinguisherWord` into `2 * N` independent
trial queries (first `N` input slices, then `N` fresh uniform blocks). -/
theorem eval_amplifyDistinguisherWord_eq_piFin {n m q N width C : ℕ}
    (κ : ℕ) (D : ℕ → List Bool → ProbComp Bool)
    (P : Matrix (Fin (N * m)) (Fin (n + 1)) (ZMod q)) :
    let rows := decodeZModRows q (encMatrix (N * m) (n + 1) q P)
    ProbComp.eval (amplifyDistinguisherWord κ n m q N width C D
        (encMatrix (N * m) (n + 1) q P)) =
      (PMF.piFin fun k : Fin (2 * N) =>
        (ProbComp.eval (ampTrialRowsPre n m q N width rows k.val)).bind fun blk =>
          ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
        decide (N ≤ 2 * C * countDist (((List.ofFn v).take N).count true)
          (((List.ofFn v).drop N).count true)) := by
  intro rows
  let stepL (k : ℕ) : PMF Bool :=
    (ProbComp.eval (ampTrialRowsPre n m q N width rows k)).bind fun blk =>
      ProbComp.eval (D κ (encodeNatRows blk))
  rw [piFin_two_mul_eq N stepL, PMF.map_bind]
  unfold amplifyDistinguisherWord
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_mapM_range,
    Probability.PMF.piFin_eq_pi, PMF.bind_map, ProbComp.eval_countTrue]
  have h1 (t : Fin N) : stepL t.val = ProbComp.eval (D κ (encodeNatRows
      ((rows.drop (t.val * m)).take m))) := by simp [stepL, ampTrialRowsPre, t.isLt]
  have h2 (t : Fin N) : stepL (N + t.val) = ProbComp.eval (uniformTrialWord κ m n q width D) := by
    simp [stepL, ampTrialRowsPre, uniformTrialWord, Function.comp_def]
  simp_rw [h1, h2]
  refine congrArg _ (funext fun xIn => ?_)
  rw [PMF.map_comp]
  change (PMF.pi _).map _ = _
  refine congrArg (PMF.map · _) (funext fun xU => ?_)
  have htk : (List.ofFn ((Equiv.piCongrLeft (fun _ => Bool) (twoMulEquiv N))
      (Sum.elim xIn xU))).take N = List.ofFn xIn :=
    List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega) fun i hi _ => by
      have hiN : i < N := by simp only [List.length_take, List.length_ofFn] at hi; omega
      simp only [List.getElem_take, List.getElem_ofFn]
      have hk : (⟨i, by omega⟩ : Fin (2 * N)) = twoMulEquiv N (Sum.inl ⟨i, hiN⟩) := rfl
      rw [hk, Equiv.piCongrLeft_apply_apply]
      rfl
  have hdr : (List.ofFn ((Equiv.piCongrLeft (fun _ => Bool) (twoMulEquiv N))
      (Sum.elim xIn xU))).drop N = List.ofFn xU :=
    List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]; omega) fun i hi _ => by
      have hiN : i < N := by simp only [List.length_drop, List.length_ofFn] at hi; omega
      simp only [List.getElem_drop, List.getElem_ofFn]
      have hk : (⟨N + i, by omega⟩ : Fin (2 * N)) = twoMulEquiv N (Sum.inr ⟨i, hiN⟩) := rfl
      rw [hk, Equiv.piCongrLeft_apply_apply]
      rfl
  simp only [Function.comp_apply, htk, hdr, list_count_ofFn_true, sum_toNat_eq_trueCount]

/-- Lift `amplifyDistinguisherWord` over any `ZeroCoinBoolCircuit` distinguisher `O` (matching a
`ProbComp Bool` distinguisher `D`) to a `ZeroCoinBoolCircuit` on `N κ * m κ` packed samples. -/
theorem exists_zeroCoinBoolCircuit_amplify {n m q N width C : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows))) :
    ∃ O_amp : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (N κ * m κ)),
      ∀ (κ : ℕ) (rows : List (List ℕ)),
        rows.length = N κ * m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
        O_amp.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) (rowsToSamples rows)) =
          ProbComp.eval (amplifyDistinguisherWord κ (n κ) (m κ) (q κ) (N κ) (width κ) (C κ) D
            (encodeNatRows rows)) := by
  have hq_bin := unary_to_binary.comp' hq
  let postProc (κ : ℕ) (res : List Bool) : List Bool :=
    [decide (N κ ≤ 2 * C κ * countDist ((res.take (N κ)).count true) ((res.drop (N κ)).count true))]
  have hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      (encProd encUnary (encList encBool)) encBits := by
    have hκ := fst encUnary (encList encBool)
    have hres := snd encUnary (encList encBool)
    have hcIn := countWithInput (listTakeWithInput hres (hN.comp hκ)) (const true)
    have hcU := countWithInput (listDropWithInput hres (hN.comp hκ)) (const true)
    have hdec := unary_le' (hN.comp hκ) (unary_mul' (unary_mul' (const 2) (hC.comp hκ))
      (ite_decide (unary_lt' hcIn hcU) (unary_sub' hcU hcIn) (unary_sub' hcIn hcU)))
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hdec
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, _, hout_le, hwf, heval⟩ :=
    exists_hadamardTrialCircuit (trialPre := fun κ raw k =>
      ampTrialRowsPre (n κ) (m κ) (q κ) (N κ) (width κ)
        (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) raw)) k)
      hn hm hq_bin (unary_mul' hN hm) (unary_mul' (const 2) hN) (const 1)
      O hOD (isPPTOn_ampTrialRowsPre hn hm hq_bin hN hwidth) hpostProc
  refine ⟨⟨wU, outOff, gU, hwU, houtOff, hgU, hout_le, hwf⟩, fun κ rows hlen hrows => ?_⟩
  let P : Matrix (Fin (N κ * m κ)) (Fin (n κ + 1)) (ZMod (q κ)) :=
    fun i c => (((rows.getD i.val []).getD c.val 0 : ℕ) : ZMod (q κ))
  have hrows_enc : encodeNatRows rows = encMatrix (N κ * m κ) (n κ + 1) (q κ) P :=
    encodeNatRows_eq_encMatrix rows P hlen hrows fun _ _ => rfl
  have hrows_dec : decodeZModRows (q κ) (encMatrix (N κ * m κ) (n κ + 1) (q κ) P) = rows := by
    rw [decodeZModRows_encMatrix]
    refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
    have hi' : i < rows.length := hlen.symm ▸ (by simpa using hi)
    obtain ⟨hrl, hrlt⟩ := hrows rows[i] (List.getElem_mem hi')
    simp only [List.getElem_ofFn, P]
    refine List.ext_getElem (by simp [hrl]) fun c hc _ => ?_
    have hc' : c < rows[i].length := hrl.symm ▸ (by simpa using hc)
    simp only [List.getElem_ofFn, List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hc',
      ZMod.val_natCast_of_lt (hrlt _ (List.getElem_mem hc'))]
  obtain ⟨hs_len, hs_b⟩ := rowsToSamples_bounds hlen hrows
  set raw := packTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) (rowsToSamples rows)
  have hunp : samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (N κ * m κ) raw) = rows := by
    rw [unpackTorusSamplesFixed_packTorusSamplesFixed hs_len hs_b,
      samplesToRows_rowsToSamples (fun r hr => (hrows r hr).1)]
  rw [ZeroCoinBoolCircuit.evalPMF, hrows_enc,
    heval κ (fun bs => bs.headD false) headD_ofList_one raw (length_packTorusSamplesFixed ..)
      (fun _ _ _ hblk => ampTrialRowsPre_bounds hlen hrows (hunp ▸ hblk)),
    eval_amplifyDistinguisherWord_eq_piFin κ D P]
  simp only [hrows_dec, hunp, postProc, List.headD_cons]

/-- One trial-row sampler for `reduceSearchToDecisionWord`: uniform samples on indices `k < N`
and `shiftRerandomizeRows` on coordinate-guess indices `k ≥ N`. -/
@[expose] noncomputable def searchTrialRowsPre (n m q N width : ℕ)
    (rows : List (List ℕ)) (k : ℕ) : ProbComp (List (List ℕ)) :=
  if k < N then do
    let flat ← OracleComp.replicate (m * (n + 1)) (ProbComp.sampleModNat width q)
    return unflattenRows m (n + 1) flat
  else do
    let idx := k - N
    let jg := idx / N
    let j := jg / q
    let g := jg % q
    let block := (rows.drop (idx * m)).take m
    let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
    let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
    return shiftRerandomizeRows n m q j g block s' r

/-- Support bounds for `searchTrialRowsPre`: every output matrix has `m` rows of length `n + 1`
with entries strictly less than `q`. -/
theorem searchTrialRowsPre_bounds {n m q N width : ℕ} [NeZero q]
    (rows : List (List ℕ)) (k : ℕ) {blk : List (List ℕ)}
    (hblk : blk ∈ (ProbComp.eval (searchTrialRowsPre n m q N width rows k)).support) :
    blk.length = m ∧ ∀ r ∈ blk, r.length = n + 1 ∧ ∀ x ∈ r, x < q := by
  unfold searchTrialRowsPre at hblk
  split_ifs at hblk
  · exact unflattenRows_sampleModNat_bounds hblk
  · rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hblk
    obtain ⟨s', _, hblk'⟩ := hblk
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hblk'
    obtain ⟨r, _, hblk''⟩ := hblk'
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hblk''
    subst hblk''
    refine ⟨by simp [shiftRerandomizeRows], fun row hrow => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx1
    · exact Nat.mod_lt _ (NeZero.pos q)
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx1
      split_ifs <;> exact Nat.mod_lt _ (NeZero.pos q)

/-- Polynomial-time randomized sampler certificate for `searchTrialRowsPre` over unpacked
fixed-width packed LWE matrices. -/
theorem isPPTOn_searchTrialRowsPre {n m q N width : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn encTrialInput encNatRows
      (fun x => searchTrialRowsPre (n x.1) (m x.1) (q x.1) (N x.1) (width x.1)
        (samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0
          (searchSamples (n x.1) (q x.1) (N x.1) (m x.1)) x.2.2)) x.2.1) := by
  let eIn := encProd encUnary (encProd encUnary encBits)
  have hq_bin := unary_to_binary.comp' hq
  have hκ := fst encUnary (encProd encUnary encBits)
  have hk := (fst encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  have hraw := (snd encUnary encBits).comp (snd encUnary (encProd encUnary encBits))
  have hM := computableInPolyTime_searchSamples hn hq hN hm
  have hright : IsPPTOn eIn (encList (encList encNat)) (fun x => do
      let idx := x.2.1 - N x.1
      let jg := idx / N x.1
      let block := ((samplesToRows (unpackTorusSamplesFixed (n x.1) (q x.1) 0
        (searchSamples (n x.1) (q x.1) (N x.1) (m x.1)) x.2.2)).drop (idx * m x.1)).take (m x.1)
      let s' ← OracleComp.replicate (n x.1) (ProbComp.sampleModNat (width x.1) (q x.1))
      let r ← OracleComp.replicate (m x.1) (ProbComp.sampleModNat (width x.1) (q x.1))
      return shiftRerandomizeRows (n x.1) (m x.1) (q x.1)
        (jg / q x.1) (jg % q x.1) block s' r) := by
    have hs1 := fst eIn (encList encNat)
    have hr1 := fst (encProd eIn (encList encNat)) (encList encNat)
    have hra := hs1.comp hr1
    have hrows := computableInPolyTime_samplesToRows.comp
      (computableInPolyTime_unpackTorusSamplesFixed (hn.comp hκ) (hq_bin.comp hκ)
        (const 0) (hM.comp hκ) hraw)
    have hidx := unary_sub' hk (hN.comp hκ)
    have hjg := unary_div' hidx (hN.comp hκ)
    have hblk := listTakeWithInput (listDropWithInput hrows (unary_mul' hidx (hm.comp hκ)))
      (hm.comp hκ)
    have hsRep := (isPPTOn_sampleModNat (hwidth.comp hκ) (hq_bin.comp hκ)).replicate (hn.comp hκ)
    have hrRep := (isPPTOn_sampleModNat (hwidth.comp (hκ.comp hs1))
      (hq_bin.comp (hκ.comp hs1))).replicate (hm.comp (hκ.comp hs1))
    exact hsRep.bind_with (hrRep.bind_with
      (computableInPolyTime_shiftRerandomizeRows (hn.comp (hκ.comp hra)) (hm.comp (hκ.comp hra))
        (hq_bin.comp (hκ.comp hra)) (unary_div' (hjg.comp hra) (hq.comp (hκ.comp hra)))
        (unary_to_binary.comp' (unary_mod' (hjg.comp hra) (hq.comp (hκ.comp hra))))
        (hblk.comp hra) ((snd eIn (encList encNat)).comp hr1) (snd _ _)).isPPTOn)
  exact IsPPTOn.ite (unary_lt' hk (hN.comp hκ)) (isPPTOn_uniformRowsPre hn hm hq_bin hwidth) hright

/-- Coordinate-wise `argmaxGuess` post-processing for `reduceSearchToDecisionWord` over the
flattened `(n * q + 1) * N` trial outcomes. -/
@[expose] def searchSelectGuesses (n q N : ℕ) (res : List Bool) : List ℕ :=
  let cU := (res.take N).count true
  (List.range n).map fun j =>
    let counts := (List.range q).map fun g =>
      ((res.drop (N + (j * q + g) * N)).take N).count true
    argmaxGuess q cU counts

/-- Equivalence flattening the uniform baseline (`Fin N`) and coordinate-guess trials
(`Fin n × Fin q × Fin N`) into `Fin ((n * q + 1) * N)`. -/
@[expose] def searchSlotEquiv (n q N : ℕ) (hq : 0 < q) (hN : 0 < N) :
    Fin N ⊕ (Fin n × (Fin q × Fin N)) ≃ Fin ((n * q + 1) * N) where
  toFun := Sum.elim (fun t => ⟨t.val, by
      have h1 : N ≤ (n * q + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
      omega⟩)
    (fun ⟨j, g, t⟩ => ⟨N + ((j.val * q + g.val) * N + t.val), by
      have hjg : j.val * q + g.val < n * q :=
        (Nat.add_lt_add_left g.isLt _).trans_le
          ((Nat.add_one_mul j.val q).symm ▸ Nat.mul_le_mul_right q j.isLt)
      have h1 : (j.val * q + g.val) * N + t.val < n * q * N :=
        (Nat.add_lt_add_left t.isLt _).trans_le
          ((Nat.add_one_mul _ N).symm ▸ Nat.mul_le_mul_right N hjg)
      rw [Nat.add_one_mul]
      omega⟩)
  invFun := fun k =>
    if hk : k.val < N then Sum.inl ⟨k.val, hk⟩
    else
      let idx := k.val - N
      have hidx : idx < n * q * N := by
        have hk_lt : (k : ℕ) < n * q * N + N := by simpa only [Nat.add_one_mul] using k.isLt
        omega
      have hjg : idx / N < n * q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      Sum.inr (⟨(idx / N) / q, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hjg)⟩,
        ⟨(idx / N) % q, Nat.mod_lt _ hq⟩, ⟨idx % N, Nat.mod_lt _ hN⟩)
  left_inv := fun s => by
    rcases s with t | ⟨j, g, t⟩
    · simp [t.isLt]
    · have hdiv : ((j.val * q + g.val) * N + t.val) / N = j.val * q + g.val := by
        rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt t.isLt, add_zero]
      have hmod : ((j.val * q + g.val) * N + t.val) % N = t.val := by
        rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
      have hj : (j.val * q + g.val) / q = j.val := by
        rw [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt g.isLt, add_zero]
      have hg : (j.val * q + g.val) % q = g.val := by
        rw [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
      simp [Nat.not_lt.mpr (Nat.le_add_right N _), hdiv, hmod, hj, hg]
  right_inv := fun k => by
    dsimp only
    split_ifs with hk
    · ext
      rfl
    · ext
      dsimp
      rw [Nat.mul_comm ((k.val - N) / N / q) q, Nat.div_add_mod ((k.val - N) / N) q,
        Nat.mul_comm ((k.val - N) / N) N, Nat.div_add_mod (k.val - N) N]
      omega

/-- Applying `searchSelectGuesses` to a bit vector reindexed by `searchSlotEquiv` recovers the
coordinate-wise `argmaxGuess` over the uniform and `(j, g)` trial blocks. -/
theorem searchSelectGuesses_of_slotEquiv {n q N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (xU : Fin N → Bool) (Xc : Fin n → Fin q → Fin N → Bool) :
    searchSelectGuesses n q N (List.ofFn ((Equiv.piCongrLeft (fun _ => Bool)
        (searchSlotEquiv n q N hq hN))
        (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))))) =
      List.ofFn fun j : Fin n =>
        argmaxGuess q (trueCount xU) (List.ofFn fun g : Fin q => trueCount (Xc j g)) := by
  let e := searchSlotEquiv n q N hq hN
  have htk : (List.ofFn ((Equiv.piCongrLeft (fun _ => Bool) e)
      (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))))).take N = List.ofFn xU :=
    List.ext_getElem (by
      have h1 : N ≤ (n * q + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
      simp only [List.length_take, List.length_ofFn, Nat.min_eq_left h1]) fun i hi _ => by
      have hiN : i < N := by
        simp only [List.length_take, List.length_ofFn, Nat.lt_min] at hi
        exact hi.1
      simp only [List.getElem_take, List.getElem_ofFn]
      have hk : (⟨i, by
          have h1 : N ≤ (n * q + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos _)
          omega⟩ : Fin ((n * q + 1) * N)) = e (Sum.inl ⟨i, hiN⟩) := rfl
      rw [hk, Equiv.piCongrLeft_apply_apply]
      rfl
  unfold searchSelectGuesses
  rw [htk, list_count_ofFn_true]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjn : j < n := by simpa using hj
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  congr 1
  refine List.ext_getElem (by simp) fun g hg _ => ?_
  have hgq : g < q := by simpa using hg
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hdr : ((List.ofFn ((Equiv.piCongrLeft (fun _ => Bool) e)
      (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))))).drop
      (N + (j * q + g) * N)).take N =
      List.ofFn (Xc ⟨j, hjn⟩ ⟨g, hgq⟩) := by
    have hbd : N + (j * q + g) * N + N ≤ (n * q + 1) * N := by
      have hjg : j * q + g < n * q :=
        (Nat.add_lt_add_left hgq _).trans_le
          ((Nat.add_one_mul j q).symm ▸ Nat.mul_le_mul_right q hjn)
      rw [Nat.add_one_mul]
      have : (j * q + g + 1) * N ≤ n * q * N := Nat.mul_le_mul_right N hjg
      rw [Nat.add_one_mul] at this
      omega
    refine List.ext_getElem (by simp; omega) fun t ht _ => ?_
    have htN : t < N := by simp at ht; omega
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have hk : (⟨N + (j * q + g) * N + t, by omega⟩ : Fin ((n * q + 1) * N)) =
        e (Sum.inr (⟨j, hjn⟩, ⟨g, hgq⟩, ⟨t, htN⟩)) := by
      ext
      dsimp only [e, searchSlotEquiv, Equiv.coe_fn_mk, Sum.elim_inr]
      omega
    rw [hk, Equiv.piCongrLeft_apply_apply]
    rfl
  rw [hdr, list_count_ofFn_true]

/-- Reindex a product law over `Fin ((n * q + 1) * N)` into the uniform-baseline block and nested
`(j, g, t)` coordinate-guess trial blocks of `reduceSearchToDecisionWord`. -/
theorem piFin_searchSlot_eq {n q N : ℕ} (hq : 0 < q) (hN : 0 < N) (stepL : ℕ → PMF Bool) :
    (PMF.piFin fun k : Fin ((n * q + 1) * N) => stepL k.val) =
      (PMF.pi fun t : Fin N => stepL t.val).bind fun xU =>
        (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          stepL (N + ((j.val * q + g.val) * N + t.val))).map fun Xc =>
            (Equiv.piCongrLeft (fun _ => Bool) (searchSlotEquiv n q N hq hN))
              (Sum.elim xU (Function.uncurry fun j => Function.uncurry (Xc j))) := by
  let e := searchSlotEquiv n q N hq hN
  rw [Probability.PMF.piFin_eq_pi]
  have h1 := Probability.PMF.pi_map_piCongrLeft_symm
    (fun k : Fin ((n * q + 1) * N) => stepL k.val) e
  have hsel : (fun s : Fin N ⊕ (Fin n × (Fin q × Fin N)) => stepL (e s).val) =
      Sum.elim (fun t : Fin N => stepL t.val) (fun p : Fin n × (Fin q × Fin N) =>
        stepL (N + ((p.1.val * q + p.2.1.val) * N + p.2.2.val))) :=
    funext fun s => by cases s <;> rfl
  rw [hsel, pi_split_sum] at h1
  have hcur : (PMF.pi fun p : Fin n × (Fin q × Fin N) =>
        stepL (N + ((p.1.val * q + p.2.1.val) * N + p.2.2.val))) =
      (PMF.pi fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
        stepL (N + ((j.val * q + g.val) * N + t.val))).map fun Xc =>
          Function.uncurry fun j => Function.uncurry (Xc j) := by
    ext f
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (fun j g t => f (j, g, t))
      (fun Xc _ hne => by
        rw [ite_eq_right fun h => hne (funext fun j => funext fun g => funext fun t =>
          (congrFun h (j, g, t)).symm)]) (fun h => (h (Finset.mem_univ _)).elim),
      ite_eq_left (funext fun ⟨_, _, _⟩ => rfl)]
    simp only [PMF.pi_apply, ← Fintype.prod_prod_type']
  rw [hcur] at h1
  have hback := congrArg (PMF.map (Equiv.piCongrLeft (fun _ => Bool) e)) h1
  simp only [PMF.map_comp, PMF.map_bind] at hback
  have hid : (Equiv.piCongrLeft (fun _ => Bool) e) ∘
      (Equiv.piCongrLeft (fun _ => Bool) e).symm = id :=
    funext fun v => Equiv.apply_symm_apply _ v
  rw [hid, PMF.map_id] at hback
  simpa only [Function.comp_def] using hback

/-- Exact product-law decomposition of `reduceSearchToDecisionWord` into `(n * q + 1) * N`
independent trial queries followed by `searchSelectGuesses`. -/
theorem eval_reduceSearchToDecisionWord_eq_piFin {n m q N width : ℕ}
    [Fact (Nat.Prime q)] (hN : 0 < N) (κ : ℕ) (D : ℕ → List Bool → ProbComp Bool)
    (P : Matrix (Fin (searchSamples n q N m)) (Fin (n + 1)) (ZMod q)) :
    let rows := decodeZModRows q (encMatrix (searchSamples n q N m) (n + 1) q P)
    ProbComp.eval (reduceSearchToDecisionWord κ n m q N width D
        (encMatrix (searchSamples n q N m) (n + 1) q P)) =
      (PMF.piFin fun k : Fin ((n * q + 1) * N) =>
        (ProbComp.eval (searchTrialRowsPre n m q N width rows k.val)).bind fun blk =>
          ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
        encList encIntBin ((searchSelectGuesses n q N (List.ofFn v)).map Int.ofNat) := by
  intro rows
  have hq : 0 < q := Nat.Prime.pos Fact.out
  let stepL (k : ℕ) : PMF Bool :=
    (ProbComp.eval (searchTrialRowsPre n m q N width rows k)).bind fun blk =>
      ProbComp.eval (D κ (encodeNatRows blk))
  rw [piFin_searchSlot_eq hq hN stepL, PMF.map_bind, reduceSearchToDecisionWord_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_countTrue, PMF.bind_map]
  have hU (t : Fin N) : stepL t.val = ProbComp.eval (uniformTrialWord κ m n q width D) := by
    simp [stepL, searchTrialRowsPre, uniformTrialWord, t.isLt, Function.comp_def]
  let trial (j g t : ℕ) : ProbComp Bool := do
    let s' ← OracleComp.replicate n (ProbComp.sampleModNat width q)
    let r ← OracleComp.replicate m (ProbComp.sampleModNat width q)
    D κ (encodeNatRows (shiftRerandomizeRows n m q j g
      ((rows.drop (((j * q + g) * N + t) * m)).take m) s' r))
  have hC (j : Fin n) (g : Fin q) (t : Fin N) :
      stepL (N + ((j.val * q + g.val) * N + t.val)) = ProbComp.eval (trial j.val g.val t.val) := by
    have hdiv : ((j.val * q + g.val) * N + t.val) / N = j.val * q + g.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt t.isLt, add_zero]
    have hj : (j.val * q + g.val) / q = j.val := by
      rw [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt g.isLt, add_zero]
    have hg : (j.val * q + g.val) % q = g.val := by
      rw [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt g.isLt]
    simp [stepL, trial, searchTrialRowsPre, Nat.not_lt.mpr (Nat.le_add_right N _), hdiv, hj, hg,
      Function.comp_def]
  simp_rw [hU]
  refine congrArg _ (funext fun xU => ?_)
  have hcnt (j : Fin n) :
      ProbComp.eval ((List.range q).mapM fun g =>
          ((List.range N).mapM fun t => trial j.val g t) >>= fun res => pure (res.count true)) =
        (PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
          stepL (N + ((j.val * q + g.val) * N + t.val))).map
            (fun Xjg => List.ofFn fun g : Fin q => trueCount (Xjg g)) :=
    ProbComp.eval_mapM_range_map q _ _ (fun _ => trueCount) fun g => by
      rw [ProbComp.eval_bind, ProbComp.eval_mapM_range, Probability.PMF.piFin_eq_pi, PMF.bind_map]
      simp only [ProbComp.eval_pure, PMF.map, Function.comp_def, ← hC j g]
      exact congrArg (PMF.bind _) (funext fun x => congrArg PMF.pure (list_count_ofFn_true x))
  have hgs := ProbComp.eval_mapM_range_map n
    (fun j : Fin n => PMF.pi fun g : Fin q => PMF.pi fun t : Fin N =>
      stepL (N + ((j.val * q + g.val) * N + t.val)))
    (fun j => ((List.range q).mapM fun g =>
        ((List.range N).mapM fun t => trial j g t) >>= fun res => pure (res.count true)) >>=
      fun cs => pure (argmaxGuess q (∑ i : Fin N, (xU i).toNat) cs))
    (fun _ Xjg => argmaxGuess q (∑ i : Fin N, (xU i).toNat)
      (List.ofFn fun g : Fin q => trueCount (Xjg g)))
    fun j => by
      rw [ProbComp.eval_bind, hcnt j, PMF.bind_map]
      rfl
  change (ProbComp.eval ((List.range n).mapM _)).bind _ = _
  rw [hgs, PMF.bind_map, PMF.map_comp]
  change (PMF.pi _).map _ = _
  refine congrArg (PMF.map · _) (funext fun Xc => ?_)
  simp only [Function.comp_apply, searchSelectGuesses_of_slotEquiv hq hN xU Xc,
    sum_toNat_eq_trueCount]

private theorem decodeSecretFixed_ofList_bitString_of_le {n q m : ℕ}
    (hm : lweSecretBitLen n q ≤ m) (bs : List Bool) :
    decodeSecretFixed n q (List.ofFn (BitString.ofList m bs)) = decodeSecretFixed n q bs := by
  unfold decodeSecretFixed BitString.unpackFixedWidth BitString.listRows
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hiw : i * lweModBits q + lweModBits q ≤ m :=
    ((Nat.succ_mul i (lweModBits q)).symm ▸ Nat.mul_le_mul_right _ (List.mem_range.mp hi)).trans hm
  refine List.ext_getElem (by simp) fun b hb _ => ?_
  have hbw : b < lweModBits q := by simpa using hb
  rw [BitString.getElem_listRow hbw, BitString.getElem_listRow hbw,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl

/-- Polynomial-time certificate for `searchSelectGuesses`. -/
theorem computableInPolyTime_searchSelectGuesses {n q N : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => searchSelectGuesses (n p.1) (q p.1) (N p.1) p.2)
      encTrialResults (encList encUnary) := by
  have hκ := fst encUnary (encList encBool)
  have hres := snd encUnary (encList encBool)
  have hcU := countWithInput (listTakeWithInput hres (hN.comp hκ)) (const true)
  have hA1 := fst (encProd encUnary (encList encBool)) encUnary
  have hj := snd (encProd encUnary (encList encBool)) encUnary
  have hG1 := fst (encProd (encProd encUnary (encList encBool)) encUnary) encUnary
  have hg := snd (encProd (encProd encUnary (encList encBool)) encUnary) encUnary
  have hoff := unary_add' (hN.comp (hκ.comp (hA1.comp hG1)))
    (unary_mul' (unary_add' (unary_mul' (hj.comp hG1) (hq.comp (hκ.comp (hA1.comp hG1)))) hg)
      (hN.comp (hκ.comp (hA1.comp hG1))))
  have hcnt := countWithInput (listTakeWithInput
    (listDropWithInput (hres.comp (hA1.comp hG1)) hoff) (hN.comp (hκ.comp (hA1.comp hG1))))
    (const true)
  have hcounts := mapWithInput (f := fun (p : (ℕ × List Bool) × ℕ) (g : ℕ) =>
      ((p.1.2.drop (N p.1.1 + (p.2 * q p.1.1 + g) * N p.1.1)).take (N p.1.1)).count true)
    (unary_range' (hq.comp (hκ.comp hA1))) (hcnt.of_enc_eq fun _ => rfl)
  exact mapWithInput (unary_range' (hn.comp hκ))
    (computableInPolyTime_argmaxGuess (hq.comp (hκ.comp hA1)) (hcU.comp hA1) hcounts)

/-- Round-trip unpacking of a `ZMod q` matrix packed via `lweSampleToList` recovers
`decodeZModRows q (encMatrix _ _ q P)`. -/
theorem samplesToRows_unpack_of_matrix {n q M : ℕ} [Fact (Nat.Prime q)]
    (P : Matrix (Fin M) (Fin (n + 1)) (ZMod q)) :
    samplesToRows (unpackTorusSamplesFixed n q 0 M
        (packTorusSamplesFixed n q 0 M
          (List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0)))) =
      decodeZModRows q (encMatrix M (n + 1) q P) := by
  have hsamps : (List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0)) =
      rowsToSamples (decodeZModRows q (encMatrix M (n + 1) q P)) := by
    rw [decodeZModRows_encMatrix]
    unfold rowsToSamples lweSampleToList
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun i _ _ => ?_
    simp only [List.getElem_ofFn, Function.comp_def, Prod.mk.injEq]
    exact ⟨List.ext_getElem (by simp) fun _ _ _ => by simp, by simp⟩
  rw [unpackTorusSamplesFixed_packTorusSamplesFixed List.length_ofFn (fun p hp => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨by simp [lweSampleToList], fun x hx => ?_, ?_⟩
      · obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hx
        exact ZMod.val_lt _
      · simpa only [lweSampleToList, pow_zero, mul_one] using ZMod.val_lt (P i 0)),
    hsamps, samplesToRows_rowsToSamples (n := n) (fun r hr => by
      rw [decodeZModRows_encMatrix] at hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      simp)]

private theorem decodeSecretFixed_packSecretFixed_of_encList_eq {n q : ℕ} [Fact (Nat.Prime q)]
    {gs : List ℕ} {s : Fin n → ZMod q}
    (hwin : encList encIntBin (gs.map Int.ofNat) = encZModVec n q s) (j : Fin n) :
    ((decodeSecretFixed n q (packSecretFixed n q (gs.map Int.ofNat))).getD j.val 0 : ZMod q) =
      s j := by
  rw [decodeSecretFixed_packSecretFixed_zmod (Nat.Prime.pos Fact.out)]
  have hzs : encZModVec n q s = encList encIntBin (List.ofFn fun i : Fin n => ((s i).val : ℤ)) := by
    dsimp only [encZModVec, Function.Embedding.coeFn_mk]
    rw [encList_eq_encList_bits_map, encList_eq_encList_bits_map (enc := encIntBin),
      List.map_ofFn, List.map_ofFn]
    exact congrArg (encList encBits) (congrArg List.ofFn (funext fun i => by
      simp only [encZMod, Function.Embedding.coeFn_mk, ZMod.cast_eq_val]
      rfl))
  rw [(encList encIntBin).injective (hwin.trans hzs)]
  simp [j.isLt]

/-- Lift `reduceSearchToDecisionWord` over any `ZeroCoinBoolCircuit` distinguisher `O` (matching a
`ProbComp Bool` distinguisher `D`) to a zero-coin `QuantumLWESolverCircuit` whose coordinate-wise
secret recovery probability dominates that of `reduceSearchToDecisionWord`. -/
theorem exists_quantumLWESolverCircuit_reduceSearchToDecision {n m q N width : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary) (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary) (hN_pos : ∀ κ, 0 < N κ)
    (O : ZeroCoinBoolCircuit (fun κ => torusSamplesBitLen (n κ) (q κ) 0 (m κ)))
    {D : ℕ → List Bool → ProbComp Bool}
    (hOD : ∀ (κ : ℕ) (rows : List (List ℕ)),
      rows.length = m κ → (∀ r ∈ rows, r.length = n κ + 1 ∧ ∀ x ∈ r, x < q κ) →
      O.evalPMF κ (packTorusSamplesFixed (n κ) (q κ) 0 (m κ) (rowsToSamples rows)) =
        ProbComp.eval (D κ (encodeNatRows rows))) :
    ∃ O_s : QuantumLWESolverCircuit encUnary n q (fun _ => 0)
        (fun κ => searchSamples (n κ) (q κ) (N κ) (m κ)),
      (∀ κ, O_s.coinLen κ = 0) ∧
      ∀ (κ : ℕ) (P : Matrix (Fin (searchSamples (n κ) (q κ) (N κ) (m κ)))
          (Fin (n κ + 1)) (ZMod (q κ))) (s : Fin (n κ) → ZMod (q κ)),
        ((ProbComp.eval (reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) D
            (encMatrix (searchSamples (n κ) (q κ) (N κ) (m κ)) (n κ + 1) (q κ) P))).map
              fun w => decide (w = encZModVec (n κ) (q κ) s)) true ≤
          ((O_s.evalPMF κ (List.ofFn fun i =>
              lweSampleToList (fun c => P i c.succ, P i 0))).map
            fun raw => decide (∀ j : Fin (n κ), (raw.getD j.val 0 : ZMod (q κ)) = s j)) true := by
  have hq_bin := unary_to_binary.comp' hq
  let M (κ : ℕ) : ℕ := searchSamples (n κ) (q κ) (N κ) (m κ)
  let K (κ : ℕ) : ℕ := (n κ * q κ + 1) * N κ
  have hK : ComputableInPolyTime K encUnary encUnary := by realize_ppt [K]
  let postProc (κ : ℕ) (res : List Bool) : List Bool :=
    packSecretFixed (n κ) (q κ) ((searchSelectGuesses (n κ) (q κ) (N κ) res).map Int.ofNat)
  have hpostProc : ComputableInPolyTime (fun p : ℕ × List Bool => postProc p.1 p.2)
      (encProd encUnary (encList encBool)) encBits :=
    computableInPolyTime_packSecretFixed (hn.comp (fst _ _)) (hq_bin.comp (fst _ _))
      (mapWithInput (computableInPolyTime_searchSelectGuesses hn hq hN)
        (intBin_natCast_unary.comp (snd _ _)))
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hin_le, hout_le, hwf, heval⟩ :=
    exists_hadamardTrialCircuit (trialPre := fun κ raw k =>
      searchTrialRowsPre (n κ) (m κ) (q κ) (N κ) (width κ)
        (samplesToRows (unpackTorusSamplesFixed (n κ) (q κ) 0 (M κ) raw)) k)
      hn hm hq_bin (computableInPolyTime_searchSamples hn hq hN hm)
      hK (computableInPolyTime_lweSecretBitLen hn hq_bin) O hOD
      (isPPTOn_searchTrialRowsPre hn hm hq hN hwidth) hpostProc
  have h1 := fst encUnary encBits
  let O_s : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M :=
    { coinLen := fun _ => 0, width := fun p => wU p.1, outOff := fun p => outOff p.1,
      gates := fun p => gU p.1, hcoinLen := const 0, hwidth := hwU.comp h1,
      houtOff := houtOff.comp h1, hgates := hgU.comp h1, hin_le := fun κ _ => hin_le κ,
      hout_le := fun κ _ => hout_le κ, hwellFormed := fun p => hwf p.1 }
  refine ⟨O_s, fun _ => rfl, fun κ P s => ?_⟩
  let samps := List.ofFn fun i => lweSampleToList (fun c => P i c.succ, P i 0)
  have hunp := samplesToRows_unpack_of_matrix (n := n κ) (q := q κ) (M := M κ) P
  have heval_O : O_s.evalPMF κ samps =
      (PMF.piFin fun k : Fin (K κ) =>
        (ProbComp.eval (searchTrialRowsPre (n κ) (m κ) (q κ) (N κ) (width κ)
          (decodeZModRows (q κ) (encMatrix (M κ) (n κ + 1) (q κ) P)) k.val)).bind
          fun blk => ProbComp.eval (D κ (encodeNatRows blk))).map fun v =>
        decodeSecretFixed (n κ) (q κ) (postProc κ (List.ofFn v)) := by
    rw [QuantumLWESolverCircuit.evalPMF]
    simp only [O_s, BitString.uniformList_zero, PMF.pure_bind, measureOut]
    rw [← Circuit.measure, heval κ (decodeSecretFixed (n κ) (q κ))
      (decodeSecretFixed_ofList_bitString_of_le le_rfl)
      (packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samps) (length_packTorusSamplesFixed ..)
      (fun k _ _ hblk => searchTrialRowsPre_bounds _ k hblk)]
    dsimp only [samps]
    rw [hunp]
  rw [heval_O, eval_reduceSearchToDecisionWord_eq_piFin (hN_pos κ) κ D P,
    PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun v => ?_
  by_cases hwin : encList encIntBin ((searchSelectGuesses (n κ) (q κ) (N κ) (List.ofFn v)).map
      Int.ofNat) = encZModVec (n κ) (q κ) s
  · have hok := decodeSecretFixed_packSecretFixed_of_encList_eq hwin
    dsimp only [Function.comp_apply, postProc, M]
    rw [ite_eq_left (decide_eq_true hwin).symm, ite_eq_left (decide_eq_true hok).symm]
  · simp [hwin]

/-! ### 4. Compiling Zero-Coin `QuantumLWESolverCircuit` to `UniformCircuitFamily` -/

private theorem decodeSecretFixed_drop_glue_blockEmb {n q w₁ w₂ off : ℕ}
    (hle : w₁ ≤ w₂) (hout : off + lweSecretBitLen n q ≤ w₁) (z : Fin w₁ → Bool)
    (x : Fin w₂ → Bool) :
    decodeSecretFixed n q ((List.ofFn (glue (blockEmb 0 (by omega : 0 + w₁ ≤ w₂)) z x)).drop off) =
      decodeSecretFixed n q ((List.ofFn z).drop off) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take _ _ ((List.ofFn z).drop off)]
  congr 1
  refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega)
    fun j hj _ => ?_
  have hj' : j < lweSecretBitLen n q := by
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hj
    omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, glue_blockEmb_apply]
  rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩]
  exact congrArg z (Fin.ext (Nat.sub_zero _))

private theorem decodeSecretFixed_classicalRun_prefixSwapCodes {n q ℓ outOff W : ℕ}
    (hsec : lweSecretBitLen n q ≤ ℓ) (hinit : ℓ ≤ outOff) (hout : outOff + ℓ ≤ W)
    (y : Fin W → Bool) :
    decodeSecretFixed n q (List.ofFn (classicalRun (prefixSwapCodes outOff ℓ) y)) =
      decodeSecretFixed n q ((List.ofFn y).drop outOff) := by
  rw [← decodeSecretFixed_take, ← decodeSecretFixed_take _ _ ((List.ofFn y).drop outOff)]
  congr 1
  refine List.ext_getElem (by
      simp only [List.length_take, List.length_drop, List.length_ofFn]
      omega) fun j hj _ => ?_
  have hj' : j < lweSecretBitLen n q := by
    simp only [List.length_take, List.length_ofFn] at hj
    omega
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rw [← readBit_of_lt (classicalRun (prefixSwapCodes outOff ℓ) y) (by omega),
    readBit_classicalRun_prefixSwapCodes hinit hout y (by omega),
    readBit_of_lt y (by omega)]

private theorem length_torusLWEInputWord_bounds (κ n q g m : ℕ) (samples : List (List ℕ × ℕ)) :
    (torusLWEInputWord κ n q g m samples).length = torusLWEInputLen κ n q g m ∧
      κ < (torusLWEInputWord κ n q g m samples).length ∧
      lweSecretBitLen n q ≤ (torusLWEInputWord κ n q g m samples).length := by
  have hlen : (torusLWEInputWord κ n q g m samples).length = torusLWEInputLen κ n q g m := by
    simp only [torusLWEInputWord, torusLWEInputLen, torusLWEPayload, torusLWEPayloadLen,
      encProd_apply, List.length_append, length_delimit, encUnary_apply, encBits_apply,
      List.length_replicate, length_packTorusSamplesFixed]
    omega
  refine ⟨hlen, ?_, hlen ▸ lweSecretBitLen_le_torusLWEInputLen κ n q g m⟩
  rw [hlen, torusLWEInputLen]
  omega

/-- Pre-processing map for the `κ`-unrolled deferred-rounds compilation of a zero-coin
`QuantumLWESolverCircuit`. -/
@[expose] def zeroCoinUnrollPrep (n q M : ℕ → ℕ) (ℓ k : ℕ) (bs : List Bool) : List Bool :=
  let q' := (Decoder.pair Decoder.unary Decoder.bits).decode (bs.take ℓ)
  if q'.1 == k then q'.2.take (torusSamplesBitLen (n k) (q k) 0 (M k)) else []

/-- Post-processing map for the `κ`-unrolled deferred-rounds compilation of a zero-coin
`QuantumLWESolverCircuit`. -/
@[expose] def zeroCoinUnrollPost {n q M : ℕ → ℕ}
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (ℓ : ℕ) (bs : List Bool) :
    List Bool :=
  let k := ((Decoder.pair Decoder.unary Decoder.bits).decode (bs.take ℓ)).1
  (bs.drop (deferredRoundOffset ℓ (fun j => O.width (j, []) + ℓ) k + O.outOff (k, []))).take
    (lweSecretBitLen (n k) (q k))

/-- Polynomial-time certificates for the `κ`-unrolled deferred-rounds width, pre-processing, and
post-processing maps compiling a zero-coin `QuantumLWESolverCircuit` at depth `g = 0`. -/
theorem computableInPolyTime_zeroCoinUnroll_prepPost {n q M : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) :
    ComputableInPolyTime (fun p : ℕ × ℕ => O.width (p.2, []) + p.1)
      (encProd encUnary encUnary) encUnary ∧
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List Bool => zeroCoinUnrollPrep n q M p.1.1 p.1.2 p.2)
      encRoundPrepInput encBits ∧
    ComputableInPolyTime (fun p : ℕ × List Bool => zeroCoinUnrollPost O p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hdec := (Decoder.pair Decoder.unary Decoder.bits).computableInPolyTime
  have hrW : ComputableInPolyTime (fun p : ℕ × ℕ => O.width (p.2, []) + p.1)
      (encProd encUnary encUnary) encUnary :=
    unary_add' (O.hwidth.comp ((snd encUnary encUnary).prod (const []))) (fst encUnary encUnary)
  refine ⟨hrW, ?_, ?_⟩
  · have hℓ := (fst encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hk := (snd encUnary encUnary).comp (fst (encProd encUnary encUnary) encBits)
    have hp := hdec.comp (bitsTakeWithInput (snd _ _) hℓ)
    exact ite' (unary_beq ((fst encUnary encBits).comp hp) hk)
      (bitsTakeWithInput ((snd encUnary encBits).comp hp)
        (computableInPolyTime_torusSamplesBitLen (hn.comp hk) (hq.comp hk) (const 0) (hM.comp hk)))
      (const [])
  · have hℓ := fst encUnary encBits
    have hk := (fst encUnary encBits).comp (hdec.comp (bitsTakeWithInput (snd encUnary encBits) hℓ))
    have hoff := computableInPolyTime_deferredRoundOffset
      (rW := fun (p : ℕ × List Bool) k => O.width (k, []) + p.1) hℓ
      ((hrW.comp ((hℓ.comp (fst (encProd encUnary encBits) encUnary)).prod
        (snd (encProd encUnary encBits) encUnary))).of_enc_eq fun _ => rfl) hk
    exact bitsTakeWithInput (bitsDropWithInput (snd encUnary encBits)
        (unary_add' hoff (O.houtOff.comp (hk.prod (const [])))))
      (computableInPolyTime_lweSecretBitLen (hn.comp hk) (hq.comp hk))

/-- Semantic reduction of the `κ`-unrolled deferred-rounds `BitString` product output at index `κ`
to `O.evalPMF κ samples` for a zero-coin `QuantumLWESolverCircuit` at depth `g = 0`. -/
theorem zeroCoinUnroll_piFin_eval_eq_evalPMF {n q M : ℕ → ℕ}
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (h0 : ∀ κ, O.coinLen κ = 0)
    (κ ℓ : ℕ) (hκ_lt : κ < ℓ) (hsec_le : lweSecretBitLen (n κ) (q κ) ≤ ℓ)
    (samples : List (List ℕ × ℕ)) :
    (PMF.piFin fun k : Fin ℓ =>
        (Circuit.measure (Circuit.ofCodes (O.width (k.val, []) + ℓ) (O.gates (k.val, [])))
            (inputState (O.width (k.val, []) + ℓ)
              (if κ == k.val then packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samples else []))).map
          fun y => BitString.ofList ℓ ((List.ofFn y).drop (O.outOff (k.val, [])))).map
        (fun v => decodeSecretFixed (n κ) (q κ)
          (List.ofFn ((List.ofFn v).getD κ (fun _ => false)))) =
      O.evalPMF κ samples := by
  rw [Probability.PMF.piFin_eq_pi]
  have hget : (fun v : Fin ℓ → BitString ℓ =>
      decodeSecretFixed (n κ) (q κ) (List.ofFn ((List.ofFn v).getD κ (fun _ => false)))) =
      (fun b => decodeSecretFixed (n κ) (q κ) (List.ofFn b)) ∘ fun v => v ⟨κ, hκ_lt⟩ :=
    funext fun v => by simp [hκ_lt]
  rw [hget, ← PMF.map_comp, Probability.PMF.pi_map_eval, PMF.map_comp]
  simp only [beq_self_eq_true, ↓reduceIte, QuantumLWESolverCircuit.evalPMF, h0 κ,
    BitString.uniformList_zero, PMF.pure_bind]
  change _ = (Circuit.measure (Circuit.ofCodes (O.width (κ, [])) (O.gates (κ, [])))
    (inputState (O.width (κ, [])) (packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samples))).map
      fun y => decodeSecretFixed (n κ) (q κ) ((List.ofFn y).drop (O.outOff (κ, [])))
  rw [measure_ofCodes_of_width_le (Nat.le_add_right (O.width (κ, [])) ℓ) (O.hwellFormed (κ, [])),
    PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun z => by
    simp only [Function.comp_apply, decodeSecretFixed_ofList_bitString_of_le hsec_le]
    exact decodeSecretFixed_drop_glue_blockEmb (Nat.le_add_right _ ℓ) (O.hout_le κ []) z _)

/-- Compile any zero-coin `QuantumLWESolverCircuit` (at depth `g = 0`) into a fixed-width
`UniformCircuitFamily` with identical `quantumTorusLWESolverPMF` output law on every
`(κ, samples)`. -/
theorem exists_uniformCircuitFamily_of_zeroCoin_quantumLWESolver {n q M : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) (hq : ComputableInPolyTime q encUnary encNat)
    (hM : ComputableInPolyTime M encUnary encUnary)
    (O : QuantumLWESolverCircuit encUnary n q (fun _ => 0) M) (h0 : ∀ κ, O.coinLen κ = 0) :
    ∃ F : UniformCircuitFamily,
      ∀ (κ : ℕ) (samples : List (List ℕ × ℕ)),
        quantumTorusLWESolverPMF F κ (n κ) (q κ) 0 (M κ) samples = O.evalPMF κ samples := by
  obtain ⟨hrW, hprepFn, hpostFn⟩ := computableInPolyTime_zeroCoinUnroll_prepPost hn hq hM O
  obtain ⟨wU, outOff, gU, hwU, houtOff, hgU, hinit_out, hout_le, hwf, heval⟩ :=
    exists_deferredRoundsPostCircuit_hadamard_eval (initLen := id) (coinLen := fun _ => 0)
      (K := id) (outLen := fun ℓ => ℓ + 1) (rW := fun ℓ k => O.width (k, []) + ℓ)
      (rOrc := fun _ k => O.gates (k, [])) id' (const 0) id' hrW
      (O.hgates.comp ((snd encUnary encUnary).prod (const []))) (unary_add' id' (const 1))
      hprepFn hpostFn (fun ℓ k _ g hg => (O.hwellFormed (k, []) g hg).mono (Nat.le_add_right _ ℓ))
  have hle_out (ℓ : ℕ) : ℓ ≤ outOff ℓ := by simpa only [id, Nat.add_zero] using hinit_out ℓ
  have hout_w (ℓ : ℕ) : outOff ℓ + ℓ ≤ wU ℓ :=
    Nat.le_trans (Nat.add_le_add_left (Nat.le_succ ℓ) _) (hout_le ℓ)
  have hclsSwap (ℓ : ℕ) : IsClassical (wU ℓ) (prefixSwapCodes (outOff ℓ) ℓ) :=
    isClassical_prefixSwapCodes (hle_out ℓ) (hout_w ℓ)
  refine ⟨⟨wU, fun ℓ => gU ℓ ++ prefixSwapCodes (outOff ℓ) ℓ, hwU,
      (listAppend encGateCode).comp
        (hgU.prod (computableInPolyTime_prefixSwapCodes houtOff id')),
      fun ℓ => (hle_out ℓ).trans (Nat.le_of_add_right_le (hout_w ℓ)),
      fun ℓ => lt_of_lt_of_le (Nat.succ_pos _) ((Nat.le_add_left _ _).trans (hout_le ℓ)),
      fun ℓ g hg => (List.mem_append.mp hg).elim (hwf ℓ g) (fun h => (hclsSwap ℓ g h).2)⟩,
    fun κ samples => ?_⟩
  set word := torusLWEInputWord κ (n κ) (q κ) 0 (M κ) samples
  set ℓ := word.length
  obtain ⟨_, (hκ_lt : κ < ℓ), (hsec_le : lweSecretBitLen (n κ) (q κ) ≤ ℓ)⟩ :=
    length_torusLWEInputWord_bounds κ (n κ) (q κ) 0 (M κ) samples
  have hdec_word := (Decoder.pair Decoder.unary Decoder.bits).decode_enc
    (κ, torusLWEPayload (n κ) (q κ) 0 (M κ) samples)
  have hstep := heval ℓ ℓ (fun k => O.outOff (k, [])) (BitString.ofList ℓ)
    (decodeSecretFixed (n κ) (q κ))
    (fun bs => funext fun j => by
      simp only [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt])
    (decodeSecretFixed_ofList_bitString_of_le (by omega))
    (fun k _ => Nat.add_le_add_right (Nat.le_of_add_right_le (O.hout_le k [])) ℓ) word rfl
    (fun _ k => if κ == k then packTorusSamplesFixed (n κ) (q κ) 0 (M κ) samples else [])
    (fun _ hc k _ bs htake => by
      simp only [List.eq_nil_of_length_eq_zero hc, List.append_nil, Nat.add_zero, id] at htake
      simp only [zeroCoinUnrollPrep, htake, word, torusLWEInputWord, hdec_word]
      split_ifs with hκk
      · obtain rfl : κ = k := beq_iff_eq.mp hκk
        simp only [torusLWEPayload, List.take_left' (length_packTorusSamplesFixed ..)]
        rfl
      · rfl)
    (fun _ resps => decodeSecretFixed (n κ) (q κ) (List.ofFn (resps.getD κ (fun _ => false))))
    (fun _ hc bs htake => by
      simp only [List.eq_nil_of_length_eq_zero hc, List.append_nil, Nat.add_zero, id] at htake
      simp only [zeroCoinUnrollPost, htake, word, torusLWEInputWord, hdec_word, id,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hκ_lt,
        Option.map_some, Option.getD_some, Nat.add_zero, decodeSecretFixed_take,
        decodeSecretFixed_ofList_bitString_of_le hsec_le])
  change (Circuit.measure (Circuit.ofCodes (wU ℓ) (gU ℓ ++ prefixSwapCodes (outOff ℓ) ℓ))
      (inputState (wU ℓ) word)).map (fun y => decodeSecretFixed (n κ) (q κ) (List.ofFn y)) = _
  rw [measure_run_append_classical_eq _ _ (hclsSwap ℓ), PMF.map_comp,
    show ((fun y => decodeSecretFixed (n κ) (q κ) (List.ofFn y)) ∘
        classicalRun (prefixSwapCodes (outOff ℓ) ℓ)) =
      fun y => decodeSecretFixed (n κ) (q κ) ((List.ofFn y).drop (outOff ℓ)) from
      funext (decodeSecretFixed_classicalRun_prefixSwapCodes hsec_le (hle_out ℓ) (hout_w ℓ)),
    hstep, BitString.uniformList_zero, PMF.pure_bind, foldlM_append_eq_map_piFin, PMF.map_comp]
  exact zeroCoinUnroll_piFin_eval_eq_evalPMF O h0 κ ℓ hκ_lt hsec_le samples

end Cslib.Crypto.PrimeLWE
