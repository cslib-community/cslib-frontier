/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.SchnorrSignature.NativeROM
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.RelatedNonce
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.Extract
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Polynomial-time Schnorr related-nonce extraction and ROM attack

Computes the related-nonce Schnorr key recovery of [BonehShoup2023], Exercise 19.1, on bit words
over a `PrimeOrderGroupFamily`, and lifts it to the general `(a, b)` word-level random-oracle game:

* `schnorrRelatedNonceExtractWord` computes `extractNat (F.order d) (a * c₀) (a * z₀ + b) c₁ z₁`
  on binary encodings (`computableInPolyTime_schnorrRelatedNonceExtractWord`,
  `ofBits_schnorrRelatedNonceExtractWord`, `schnorrRelatedNonceExtractWord_eq_encScalar`).
* `schnorrRelatedNonceWordAdversary` takes `(d, chalLen, a, b, msg₀, sig₀, msg₁, sig₁)` via the
  framed encoding `encSchnorrRelatedNonceInput` (with `chalLen` encoded in unary via `encUnary`),
  makes at most two oracle queries (`isQueryBounded_schnorrRelatedNonceWordAdversary`), is uniform
  strict oracle-PPT (`isOraclePPTOn_schnorrRelatedNonceWordAdversary`), and wins
  `schnorrRelatedNonceWordGame` with probability at least `1 - 2 ^ (-m)` whenever
  `2 ^ m ≤ F.order d` and `msg₀ ≠ msg₁`
  (`one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame`).

## Differences from the book

* **Unary `chalLen` layout in `encSchnorrRelatedNonceInput`:** `chalLen` is framed in unary
  (`encUnary`), while `desc` uses `F.encDesc` and `coeffA`, `offsetB`, `msg₀`, `sig₀`, `msg₁`,
  `sig₁` use `encBits`.
* **Fixed message pair and omitted public key:** `schnorrRelatedNonceWordGame` signs fixed messages
  `msg₀` and `msg₁` under `(pk, sk) ← schnorrSigKeyGen n d` and supplies
  `(d, m, encScalar d a, encScalar d b, msg₀, sig₀, msg₁, sig₁)` without `pk` (the key-recovery
  equation uses only the two responses and challenges).
* **Standing condition `2 ^ m ≤ F.order d`:** Inherited from `schnorrWordROMScheme` so distinct
  `m`-bit challenges inject into `ZMod (F.order d)`. For `a = 0, b = r`, the 1-query leaked-nonce
  specialization lives in `CslibFrontier.Crypto.Computational.SchnorrLeakedNonce`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceExtractWord`: binary-word key recovery from
  a group description `d` and six words `(a, b, c₀, z₀, c₁, z₁)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.SchnorrRelatedNonceInput`: word-level input record for general
  affine related-nonce key recovery, with encoding `encSchnorrRelatedNonceInput`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceWordAdversary`: 2-query uniform strict
  oracle-PPT key-recovery adversary.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceWordGame`: native word-level `a * r₀ + b`
  ROM key-recovery game.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_schnorrRelatedNonceExtractWord`:
  `schnorrRelatedNonceExtractWord` is computable in polynomial time.
* `Cslib.Crypto.PrimeOrderGroupFamily.ofBits_schnorrRelatedNonceExtractWord`: decoded `ZMod`
  agreement with `relatedNonceExtract` when `a * c₀ ≠ c₁` modulo `F.order d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.schnorrRelatedNonceExtractWord_eq_encScalar`: canonical
  `F.encScalar d` equality with `relatedNonceExtract` when `a * c₀ ≠ c₁` modulo `F.order d`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isQueryBounded_schnorrRelatedNonceWordAdversary`:
  `schnorrRelatedNonceWordAdversary` makes at most two external oracle queries.
* `Cslib.Crypto.PrimeOrderGroupFamily.isOraclePPTOn_schnorrRelatedNonceWordAdversary`:
  `schnorrRelatedNonceWordAdversary` is uniform strict oracle PPT with unary `chalLen`.
* `PrimeOrderGroupFamily.one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame`:
  success probability at least `1 - (2 ^ m : ℝ≥0)⁻¹` when `2 ^ m ≤ F.order d` and `msg₀ ≠ msg₁`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.2 and Exercise 19.1.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Cslib.Crypto.Protocols ROMSignature SigmaProtocol Turing.MultiTapeTM
open scoped ENNReal NNReal

variable {F : PrimeOrderGroupFamily}

variable (F) in
/-- The key recovery of [BonehShoup2023], Exercise 19.1, on words: from the description and the
binary numbers `a`, `b`, `c₀`, `z₀`, `c₁`, `z₁`, the binary value of
`extractNat q (a * c₀) (a * z₀ + b) c₁ z₁`. -/
@[expose] def schnorrRelatedNonceExtractWord :
    F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool → List Bool
  | (d, a, b, c₀, z₀, c₁, z₁) =>
    (extractNat (F.order d) (ofBits a * ofBits c₀) (ofBits a * ofBits z₀ + ofBits b) (ofBits c₁)
      (ofBits z₁)).bits

/-- `schnorrRelatedNonceExtractWord` is computable in polynomial time. -/
theorem computableInPolyTime_schnorrRelatedNonceExtractWord :
    ComputableInPolyTime F.schnorrRelatedNonceExtractWord
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits (encProd encBits
        (encProd encBits encBits)))))) encBits := by
  let encIn := encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits encBits)))))
  have hd : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool × List Bool =>
        p.1) encIn F.encDesc := by fun_prop
  have hword {k : F.Desc × List Bool × List Bool × List Bool × List Bool × List Bool ×
      List Bool → List Bool} (hk : ComputableInPolyTime k encIn encBits) :
      ComputableInPolyTime (fun p => ofBits (k p)) encIn encNat :=
    ComputableInPolyTime.bitsToNat.comp hk
  have ha := hword (k := fun p => p.2.1) (by fun_prop)
  have hb := hword (k := fun p => p.2.2.1) (by fun_prop)
  have hc₀ := hword (k := fun p => p.2.2.2.1) (by fun_prop)
  have hz₀ := hword (k := fun p => p.2.2.2.2.1) (by fun_prop)
  have hc₁ := hword (k := fun p => p.2.2.2.2.2.1) (by fun_prop)
  have hz₁ := hword (k := fun p => p.2.2.2.2.2.2) (by fun_prop)
  have hext := computableInPolyTime_extractNat hd (.binary_mul' ha hc₀)
    (.binary_add' (.binary_mul' ha hz₀) hb) hc₁ hz₁
  exact hext.encoding_comp

/-- `schnorrRelatedNonceExtractWord` computes `relatedNonceExtract` on binary numbers, whenever
`a * c₀ ≠ c₁` modulo the group order. -/
theorem ofBits_schnorrRelatedNonceExtractWord (d : F.Desc) (a b c₀ z₀ c₁ z₁ : List Bool)
    (hc : (ofBits a : ZMod (F.order d)) * (ofBits c₀ : ZMod (F.order d)) ≠
      (ofBits c₁ : ZMod (F.order d))) :
    ((ofBits (F.schnorrRelatedNonceExtractWord (d, a, b, c₀, z₀, c₁, z₁)) : ℕ) :
        ZMod (F.order d)) =
      relatedNonceExtract (ofBits a : ZMod (F.order d)) (ofBits b : ZMod (F.order d))
        (ofBits c₀ : ZMod (F.order d)) (ofBits z₀ : ZMod (F.order d))
        (ofBits c₁ : ZMod (F.order d)) (ofBits z₁ : ZMod (F.order d)) := by
  rw [schnorrRelatedNonceExtractWord, ofBits_bits,
    extractNat_cast (by rw [Nat.cast_mul]; exact hc)]
  simp [relatedNonceExtract]

/-- Under the non-degeneracy hypothesis of `ofBits_schnorrRelatedNonceExtractWord`,
`schnorrRelatedNonceExtractWord` returns the canonical encoded scalar `F.encScalar d` of
`relatedNonceExtract`. -/
theorem schnorrRelatedNonceExtractWord_eq_encScalar (d : F.Desc) (a b c₀ z₀ c₁ z₁ : List Bool)
    (hc : (ofBits a : ZMod (F.order d)) * (ofBits c₀ : ZMod (F.order d)) ≠
      (ofBits c₁ : ZMod (F.order d))) :
    F.schnorrRelatedNonceExtractWord (d, a, b, c₀, z₀, c₁, z₁) =
      F.encScalar d
        (relatedNonceExtract (ofBits a : ZMod (F.order d)) (ofBits b : ZMod (F.order d))
          (ofBits c₀ : ZMod (F.order d)) (ofBits z₀ : ZMod (F.order d))
          (ofBits c₁ : ZMod (F.order d)) (ofBits z₁ : ZMod (F.order d))) := by
  have hlt :
      extractNat (F.order d) (ofBits a * ofBits c₀) (ofBits a * ofBits z₀ + ofBits b)
        (ofBits c₁) (ofBits z₁) < F.order d :=
    Nat.mod_lt _ (F.prime_order d).pos
  have hval := congrArg ZMod.val (F.ofBits_schnorrRelatedNonceExtractWord d a b c₀ z₀ c₁ z₁ hc)
  rw [schnorrRelatedNonceExtractWord, ofBits_bits, ZMod.val_natCast,
    Nat.mod_eq_of_lt hlt] at hval
  simp only [schnorrRelatedNonceExtractWord, encScalar, Function.Embedding.coeFn_mk,
    encNat_apply, hval]

/-! ### General affine related-nonce input record, adversary, and word-level ROM game -/

/-- Input passed to `schnorrRelatedNonceWordAdversary`: public group parameters `desc`, random
oracle challenge width `chalLen`, affine nonce relation scalars `(coeffA, offsetB)`, and two
message-signature pairs `(msg₀, sig₀)` and `(msg₁, sig₁)`. -/
structure SchnorrRelatedNonceInput (F : PrimeOrderGroupFamily) where
  /-- Public group description. -/
  desc : F.Desc
  /-- Challenge length `m` in bits. -/
  chalLen : ℕ
  /-- Binary-encoded linear coefficient `a` in `r₁ = a * r₀ + b`. -/
  coeffA : List Bool
  /-- Binary-encoded affine offset `b` in `r₁ = a * r₀ + b`. -/
  offsetB : List Bool
  /-- First signed message word. -/
  msg₀ : List Bool
  /-- First encoded `(commitment, response)` signature word. -/
  sig₀ : List Bool
  /-- Second signed message word. -/
  msg₁ : List Bool
  /-- Second encoded `(commitment, response)` signature word. -/
  sig₁ : List Bool

/-- Canonical framed bit-string encoding for `SchnorrRelatedNonceInput`: `desc` uses `F.encDesc`,
`chalLen` is encoded in unary (`encUnary`), and the remaining six word fields use `encBits`. -/
enc_structure encSchnorrRelatedNonceInput (F : PrimeOrderGroupFamily) :
    SchnorrRelatedNonceInput F where
  desc : F.encDesc, chalLen : encUnary, coeffA : encBits, offsetB : encBits,
  msg₀ : encBits, sig₀ : encBits, msg₁ : encBits, sig₁ : encBits

/-- 2-query word-level Schnorr affine related-nonce key-recovery adversary: recovers both oracle
challenges via `ProbOracleComp.query` on `(msg₀, t₀)` and `(msg₁, t₁)`, then applies
`schnorrRelatedNonceExtractWord`. -/
@[expose] def schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily)
    (input : SchnorrRelatedNonceInput F) : WordOracleComp Unit (List Bool) := do
  let sigPair₀ := (Decoder.bits.pair Decoder.bits).decode input.sig₀
  let sigPair₁ := (Decoder.bits.pair Decoder.bits).decode input.sig₁
  let ro₀ ← List.take input.chalLen <$>
    ProbOracleComp.query ((), encProd encBits encBits (input.msg₀, sigPair₀.1))
  let ro₁ ← List.take input.chalLen <$>
    ProbOracleComp.query ((), encProd encBits encBits (input.msg₁, sigPair₁.1))
  return F.schnorrRelatedNonceExtractWord
    (input.desc, input.coeffA, input.offsetB, ro₀, sigPair₀.2, ro₁, sigPair₁.2)

/-- `schnorrRelatedNonceWordAdversary` makes at most two external oracle queries on every input. -/
theorem isQueryBounded_schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily)
    (input : SchnorrRelatedNonceInput F) :
    (F.schnorrRelatedNonceWordAdversary input).IsQueryBounded 2 := by
  unfold schnorrRelatedNonceWordAdversary
  rw [ProbOracleComp.IsQueryBounded]
  exact ((OracleComp.isCostBounded_map_iff _ _ 1).mpr
    (ProbOracleComp.IsQueryBounded.query _)).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ 1).mpr
      ((OracleComp.isCostBounded_map_iff _ _ 1).mpr
        (ProbOracleComp.IsQueryBounded.query _))

/-- Efficiency certificate: `schnorrRelatedNonceWordAdversary` is uniform strict oracle PPT with
`chalLen` encoded in unary. -/
theorem isOraclePPTOn_schnorrRelatedNonceWordAdversary (F : PrimeOrderGroupFamily) :
    IsOraclePPTOn (F.encSchnorrRelatedNonceInput) encBits F.schnorrRelatedNonceWordAdversary := by
  let E := F.encSchnorrRelatedNonceInput
  let q₀ (x : SchnorrRelatedNonceInput F) : List Bool :=
    encProd encBits encBits (x.msg₀, ((Decoder.bits.pair Decoder.bits).decode x.sig₀).1)
  let q₁ (x : SchnorrRelatedNonceInput F) : List Bool :=
    encProd encBits encBits (x.msg₁, ((Decoder.bits.pair Decoder.bits).decode x.sig₁).1)
  let qry (k : SchnorrRelatedNonceInput F → List Bool) (x : SchnorrRelatedNonceInput F) :
      WordOracleComp Unit (List Bool) :=
    List.take x.chalLen <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), k x)
  let step (x : SchnorrRelatedNonceInput F) (ro₀ : List Bool) : WordOracleComp Unit (List Bool) :=
    (fun ro₁ => F.schnorrRelatedNonceExtractWord
      (x.desc, x.coeffA, x.offsetB, ro₀, ((Decoder.bits.pair Decoder.bits).decode x.sig₀).2,
        ro₁, ((Decoder.bits.pair Decoder.bits).decode x.sig₁).2)) <$> qry q₁ x
  have hq0 : ComputableInPolyTime q₀ E encBits :=
    ((by fun_prop : ComputableInPolyTime _ E (encProd encBits encBits))).encoding_comp
  have hq1 : ComputableInPolyTime (fun p : SchnorrRelatedNonceInput F × List Bool => q₁ p.1)
      (encProd E encBits) encBits :=
    ((by fun_prop :
      ComputableInPolyTime _ (encProd E encBits) (encProd encBits encBits))).encoding_comp
  have hk0 : IsOraclePPTOn E encBits (qry q₀) := IsOraclePPTOn.query_take () hq0 (by fun_prop)
  have hk1 : IsOraclePPTOn (encProd E encBits) encBits (fun p => qry q₁ p.1) :=
    IsOraclePPTOn.query_take () hq1 (by fun_prop)
  have hstep : IsOraclePPTOn (encProd E encBits) encBits (fun p => step p.1 p.2) :=
    hk1.map_with (F.computableInPolyTime_schnorrRelatedNonceExtractWord.comp (by fun_prop))
  change IsOraclePPTOn E encBits (fun x => qry q₀ x >>= step x)
  exact IsOraclePPTOn.bind_with (second := step) hk0 hstep

/-- Native `WordOracleComp` affine related-nonce key-recovery game: `schnorrSigKeyGen` draws
`(pk, sk)`, `sampleExp` draws `r₀`, `r₁ := a * r₀ + b`, two signatures on `msg₀` and `msg₁` are
computed via `schnorrSignCoins` against an `m`-bit stateful random oracle, and `adversary` queries
the same oracle to recover `sk` (public key `pk` is omitted from the adversary input). -/
@[expose] noncomputable def schnorrRelatedNonceWordGame (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (m : ℕ) (a b : ZMod (F.order d)) (msg₀ msg₁ : List Bool)
    (adversary : SchnorrRelatedNonceInput F → WordOracleComp Unit (List Bool)) : Game := do
  let keys ← ProbComp.eval (F.schnorrSigKeyGen n d)
  let r₀ ← ProbComp.eval (F.sampleExp n d)
  let r₀Z : ZMod (F.order d) := r₀
  let r₁Z : ZMod (F.order d) := a * r₀Z + b
  let r₀Bits := F.encScalar d r₀Z
  let r₁Bits := F.encScalar d r₁Z
  let aBits := F.encScalar d a
  let bBits := F.encScalar d b
  let res ← ProbOracleComp.runWith
    (fun (q : Unit × List Bool) (cache : List (List Bool × BitString m)) =>
      (ROMSignature.oracle (BitString m) q.2 cache).map (Prod.map List.ofFn id))
    (do
      let t₀ := F.schnorrCommitBits (d, r₀Bits)
      let ans₀ ← ProbOracleComp.query ((), encProd encBits encBits (msg₀, t₀))
      let sig₀ := encProd encBits encBits
        (F.schnorrSignCoins (d, keys.2, msg₀, r₀Bits, ans₀.take m))
      let t₁ := F.schnorrCommitBits (d, r₁Bits)
      let ans₁ ← ProbOracleComp.query ((), encProd encBits encBits (msg₁, t₁))
      let sig₁ := encProd encBits encBits
        (F.schnorrSignCoins (d, keys.2, msg₁, r₁Bits, ans₁.take m))
      let sk' ← adversary ⟨d, m, aBits, bBits, msg₀, sig₀, msg₁, sig₁⟩
      return decide (sk' = keys.2))
    []
  return res.1

/-- Concrete success probability lower bound for `schnorrRelatedNonceWordAdversary` against an
`m`-bit stateful random oracle when `2 ^ m ≤ F.order d` and `msg₀ ≠ msg₁`: because the two
oracle inputs differ, `c₁` is independent of `c₀` and at most one `m`-bit challenge `c₁` satisfies
`a * c₀ = c₁` modulo `F.order d`, yielding success probability at least `1 - (2 ^ m : ℝ≥0)⁻¹`. -/
theorem one_sub_inv_two_pow_le_succProbability_schnorrRelatedNonceWordGame
    (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ} (hm : 2 ^ m ≤ F.order d)
    (a b : ZMod (F.order d)) {msg₀ msg₁ : List Bool} (hmsg : msg₀ ≠ msg₁) :
    1 - (2 ^ m : ℝ≥0)⁻¹ ≤
      Game.succProbability (F.schnorrRelatedNonceWordGame n d m a b msg₀ msg₁
        F.schnorrRelatedNonceWordAdversary) := by
  rw [tsub_le_iff_right, ← Game.succProbability_add_failProbability _, Game.failProbability,
    ← ENNReal.toNNReal_coe ((2 ^ m : ℝ≥0)⁻¹)]
  refine add_le_add_right (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_) _
  push_cast
  dsimp only [schnorrRelatedNonceWordGame]
  refine PMF.bind_apply_le_on_support _ fun keys hkeys =>
    PMF.bind_apply_le_on_support _ fun r₀ _ => ?_
  rw [F.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkeys
  obtain ⟨α, _, rfl⟩ := hkeys
  simp only [schnorrRelatedNonceWordAdversary, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
    F.schnorrCommitBits_encScalar, F.schnorrSignCoins_encScalar, Decoder.decode_enc]
  dsimp only [Bind.bind, Pure.pure]
  set q₀ := encProd encBits encBits (msg₀, F.encode d ((r₀ : ZMod (F.order d)) • F.generator d))
  set q₁ := encProd encBits encBits
    (msg₁, F.encode d ((a * (r₀ : ZMod (F.order d)) + b) • F.generator d))
  have hne : q₁ ≠ q₀ := fun heq =>
    hmsg (congrArg Prod.fst (((encProd encBits encBits).apply_eq_iff_eq _ _).mp heq)).symm
  have hcmp {x y : List Bool} (h : x ≠ y) : (@BEq.beq _ instBEqOfDecidableEq x y) = false :=
    Bool.eq_false_iff.mpr fun hb => h (of_decide_eq_true hb)
  have hhit₀ (c₀ c₁ : BitString m) : oracle (BitString m) q₀ [(q₁, c₁), (q₀, c₀)] =
      PMF.pure (c₀, [(q₁, c₁), (q₀, c₀)]) :=
    run_oracle_of_lookup_eq_some (by simp [List.lookup, hcmp hne.symm])
  have hhit₁ (c₀ c₁ : BitString m) : oracle (BitString m) q₁ [(q₁, c₁), (q₀, c₀)] =
      PMF.pure (c₁, [(q₁, c₁), (q₀, c₀)]) := run_oracle_of_lookup_eq_some (by simp [List.lookup])
  rw [show oracle (BitString m) q₀ [] = (PMF.uniformOfFintype (BitString m)).bind
    fun c => PMF.pure (c, [(q₀, c)]) from run_oracle_of_lookup_eq_none rfl]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq,
    List.take_of_length_le (List.length_ofFn (f := _)).le]
  refine PMF.bind_apply_le_on_support _ fun c₀ _ => ?_
  rw [show oracle (BitString m) q₁ [(q₀, c₀)] = (PMF.uniformOfFintype (BitString m)).bind
    fun c => PMF.pure (c, [(q₁, c), (q₀, c₀)]) from
      run_oracle_of_lookup_eq_none (by simp [List.lookup, hcmp hne])]
  simp only [PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq,
    hhit₀, hhit₁, List.take_of_length_le (List.length_ofFn (f := _)).le]
  let P (c₁ : BitString m) : Prop := F.schnorrRelatedNonceExtractWord (d, F.encScalar d a,
    F.encScalar d b, List.ofFn c₀, F.encScalar d ((r₀ : ZMod _) + (ofBits (List.ofFn c₀) :
      ZMod _) * α), List.ofFn c₁, F.encScalar d ((a * (r₀ : ZMod _) + b) + (ofBits (List.ofFn c₁)
      : ZMod _) * α)) = F.encScalar d α
  have hbad (c₁ : BitString m) (hnp : ¬ P c₁) :
      (ofBits (List.ofFn c₁) : ZMod (F.order d)) = a * (ofBits (List.ofFn c₀) : ZMod _) := by
    by_contra hne'
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    refine hnp ((F.schnorrRelatedNonceExtractWord_eq_encScalar d _ _ _ _ _ _
      (by simpa [encScalar, encNat_apply] using Ne.symm hne')).trans (congrArg _
      (by simpa [encScalar, encNat_apply, SigmaProtocol.schnorr, SigmaProtocol.linear, smul_eq_mul]
          using SigmaProtocol.relatedNonceExtract_respond (ι := Function.Embedding.refl _)
            (g := (1 : ZMod (F.order d))) α (α • 1) (r₀ : ZMod (F.order d)) a b
            (c₀ := (ofBits (List.ofFn c₀) : ZMod _)) (c₁ := (ofBits (List.ofFn c₁) : ZMod _))
            (Ne.symm hne'))))
  have hsub : {c₁ : BitString m | ¬ P c₁}.Subsingleton := fun c₁ hc₁ c₂ hc₂ => by
    have hlt (c : BitString m) := lt_of_lt_of_le (by simpa using ofBits_lt_two_pow (List.ofFn c)) hm
    have heqZ := (hbad c₁ hc₁).trans (hbad c₂ hc₂).symm
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt c₁), Nat.mod_eq_of_lt (hlt c₂),
      ofBits_ofFn, ofBits_ofFn] at heqZ
    exact (BitString.equivFin m).injective (Fin.ext heqZ)
  refine (le_of_eq (by
    rw [← PMF.bind_pure_decide_apply_true, PMF.bind_apply, PMF.bind_apply]
    exact tsum_congr fun c₁ => by by_cases h : P c₁ <;> (dsimp only [P] at h ⊢; simp [h]))).trans
    ((PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton hsub).trans (by simp))

end Cslib.Crypto.PrimeOrderGroupFamily
