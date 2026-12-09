/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.NQuasiP
public import CslibFrontier.Computability.MCSP.NP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.BitString.SmallBias
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime

/-!
# An `NQuasiP` oracle for small-bias parities of small circuits

The magnification theorem for `MCSP` of Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam
[ChenHiraharaOliveiraPichRajgopalSanthanam2020, Theorem 25] hashes a truth table by a few bits of
an error-correcting code of it and asks an `NQuasiP` oracle whether some truth table of small
circuit complexity has the same bits. This file builds that oracle, with the code of the small-bias
masks of Alon, Goldreich, Håstad and Peralta (`Cslib.BitString.poweringWord`) in place of the
Justesen code of the source: its bits are parities, computable in polynomial time, and two distinct
words agree on at most `5 / 8` of them.

A query (`MaskOracle.query`) is a framed header followed by value bits. The header lists the arity
`n`, a size bound `σ`, padding, and seeds `(a, b)` of masks. The oracle (`MaskOracle.language`,
checked by `MaskOracle.verify`) accepts when `4 n + 9 ≤ (log₂ |x| + 1) ^ 2` (`MaskOracle.arityOk`),
so that the padding pays for time `2 ^ O(n)`, and some truth table of `2 ^ n` bits with circuit
complexity at most `σ` has the listed mask bits at the seeds (`MaskOracle.mem_language_query_iff`).
A witness is the framed truth table followed by an `MCSP` certificate (`Cslib.MCSP.tableVerifier`).

## Main definitions

* `Cslib.GapMCSP.MaskOracle.maskBit`: the mask bit of a word at a seed.
* `Cslib.GapMCSP.MaskOracle.Header`, `Cslib.GapMCSP.MaskOracle.encHeader`: query headers and
  their encoding.
* `Cslib.GapMCSP.MaskOracle.query`: a query word.
* `Cslib.GapMCSP.MaskOracle.verify`: the check of a query and a witness.
* `Cslib.GapMCSP.MaskOracle.language`: the oracle.

## Main results

* `Cslib.GapMCSP.MaskOracle.mem_language_query_iff`: what the oracle answers on a query.
* `Cslib.GapMCSP.MaskOracle.arityOk_query`: enough padding passes the arity test.
* `Cslib.GapMCSP.MaskOracle.language_mem_NQuasiP`: the oracle is in `NQuasiP`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, *Beyond Natural
  Proofs: Hardness Magnification and Locality*][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
* [N. Alon, O. Goldreich, J. Håstad, R. Peralta, *Simple constructions of almost `k`-wise
  independent random variables*][AlonGoldreichHastadPeralta1992]
-/

public section

namespace Cslib.GapMCSP.MaskOracle

open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append length_delimit)
open Turing.MultiTapeTM Cslib.BinaryField Cslib.BitString Circuits Circuits.Boolean
  Complexity Complexity.EasyWitness

/-- The mask bit of a word `y` at the seed `(a, b)`: the inner product of `y` with the powering
mask of the seed in the field of degree `smallBiasDegree |y| 4`. -/
@[expose] def maskBit (y a b : List Bool) : Bool :=
  listDot (poweringWord (fieldTable (smallBiasDegree y.length 4)) y.length a b) y

/-- A query header. -/
structure Header where
  /-- The arity `n` of the truth tables. -/
  arity : ℕ
  /-- The size bound `σ`. -/
  size : ℕ
  /-- Padding: a query with `2 ^ m` bits of padding may have any arity `n` with
  `4 n + 9 ≤ (m + 1) ^ 2` (`MaskOracle.arityOk_query`). -/
  padding : List Bool
  /-- The seeds `(a, b)` of the masks, one for each value bit. -/
  seeds : List (List Bool × List Bool)

/-- **Unary arity, binary size bound, then padding and seeds**: the arity in unary, the size bound
in binary, the padding as raw bits, and the list of seeds, each a framed pair of words, as a framed
tuple. -/
enc_structure encHeader : Header where
  arity : encUnary, size : encNat, padding : encBits, seeds : (encList (encProd encBits encBits))

/-- The decoder of headers. -/
private def headerDecoder : Decoder encHeader :=
  (Decoder.pair .unary (.pair .nat (.pair .bits (.list (.pair .bits .bits))))).map
    (fun (n, σ, p, s) => ⟨n, σ, p, s⟩) (fun h => (h.arity, h.size, h.padding, h.seeds))
    (fun _ => rfl) (fun a => by simp [encHeader_apply, encHeaderFields])

/-- The header of a word: the decoded first frame. -/
def header (x : List Bool) : Header :=
  headerDecoder.decode (undelimit x)

/-- The query with header `h` and value bits `v`: the framed header, then `v`. -/
@[expose] def query (h : Header) (v : List Bool) : List Bool :=
  delimit (encHeader h) ++ v

@[simp] theorem header_query (h : Header) (v : List Bool) : header (query h v) = h := by
  rw [header, query, undelimit_delimit_append, headerDecoder.decode_enc]

@[simp] theorem dropDelimited_query (h : Header) (v : List Bool) :
    dropDelimited (query h v) = v :=
  dropDelimited_delimit_append _ _

/-- The word `y` has the mask bits `v` at the seeds: one bit for each seed, in order. -/
def seedsOk (y : List Bool) (seeds : List (List Bool × List Bool)) (v : List Bool) : Bool :=
  decide (seeds.length = v.length) && (seeds.zip v).all fun p => maskBit y p.1.1 p.1.2 == p.2

/-- The mask bits of `y` at `t` seeds are `v` exactly when they agree one seed at a time. -/
theorem seedsOk_ofFn_iff {t : ℕ} (y : List Bool) (seeds : Fin t → List Bool × List Bool)
    (v : Fin t → Bool) :
    seedsOk y (List.ofFn seeds) (List.ofFn v) = true ↔
      ∀ j, maskBit y (seeds j).1 (seeds j).2 = v j := by
  simp only [seedsOk, List.length_ofFn, decide_true, Bool.true_and]
  induction t with
  | zero => simp
  | succ t ih => simp [List.ofFn_succ, Fin.forall_fin_succ, ih]

/-- The arity of a word is small: `n ≤ (log₂ |x| + 1) ^ 2`, and `4 n + 9` is at most that bound
too, so that witnesses of length `2 ^ (4 n + 9)` are quasi-polynomially long. -/
def arityOk (x : List Bool) : Bool :=
  decide (4 * (header x).arity + 9 ≤ (Nat.log 2 x.length + 1) ^ 2)

/-- A query whose padding has at least `2 ^ m` bits, with `4 n + 9 ≤ (m + 1) ^ 2`, has a small
arity. -/
theorem arityOk_query {h : Header} (v : List Bool) {m : ℕ}
    (hm : 4 * h.arity + 9 ≤ (m + 1) ^ 2) (hpad : 2 ^ m ≤ h.padding.length) :
    arityOk (query h v) = true := by
  have hlen : 2 ^ m ≤ (query h v).length := by
    simp only [query, encHeader_apply, encHeaderFields, List.length_append, length_delimit,
      length_encProd, encBits_apply]
    omega
  have hlog : m ≤ Nat.log 2 (query h v).length :=
    Nat.le_log_of_pow_le one_lt_two hlen
  simp only [arityOk, header_query, decide_eq_true_eq]
  exact hm.trans (Nat.pow_le_pow_left (Nat.succ_le_succ hlog) 2)

/-- The length of witnesses: a framed truth table of `2 ^ n` bits, then an `MCSP` certificate for
the size bound `σ`. -/
def witnessLen (x : List Bool) : ℕ :=
  if arityOk x then
    2 * 2 ^ (header x).arity + 1 +
      certLength (header x).arity (MCSP.budget (header x).arity (header x).size)
  else 0

/-- The check of a witness `c` for a word `x`: the arity is small, the first frame of `c` is a truth
table of `2 ^ n` bits, the rest is an `MCSP` certificate that its circuit complexity is at most `σ`,
and the table has the mask bits of `x` at the seeds of `x`. -/
def verify (p : List Bool × List Bool) : Bool :=
  arityOk p.1 && decide ((undelimit p.2).length = 2 ^ (header p.1).arity) &&
    MCSP.tableVerifier ((undelimit p.2, (header p.1).size), dropDelimited p.2) &&
    seedsOk (undelimit p.2) (header p.1).seeds (dropDelimited p.1)

/-- The language of the oracle: the words with an accepted witness of the right length. -/
def language : Set (List Bool) :=
  {x | ∃ c : List Bool, c.length = witnessLen x ∧ verify (x, c) = true}

/-- The table frame of an accepted witness has `2 ^ n` bits. -/
private theorem length_eq_two_pow_of_verify {x c : List Bool} (h : verify (x, c) = true) :
    (undelimit c).length = 2 ^ (header x).arity := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- **What the oracle answers on a query.** If the arity of a query is small, the query is in the
language exactly when some truth table of `2 ^ n` bits with circuit complexity at most `σ` has the
value bits of the query as mask bits at its seeds. -/
theorem mem_language_query_iff {h : Header} {v : List Bool} (hok : arityOk (query h v) = true) :
    query h v ∈ language ↔
      ∃ T : BitString (2 ^ h.arity),
        complexity interpretation (single ((MCSP.truthTable h.arity).symm T)) ≤ h.size ∧
          seedsOk (List.ofFn T) h.seeds v = true := by
  rw [language, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, -, hc⟩
    have hT := length_eq_two_pow_of_verify hc
    rw [header_query] at hT
    have hc' := hc
    simp only [verify, header_query, dropDelimited_query, Bool.and_eq_true] at hc'
    obtain ⟨⟨-, hV⟩, hS⟩ := hc'
    refine ⟨MCSP.truthTable h.arity (MCSP.tableFunction h.arity (undelimit c)), ?_, ?_⟩
    · rw [Equiv.symm_apply_apply]
      exact MCSP.complexity_le_of_tableVerifier hT hV
    · rwa [MCSP.ofFn_truthTable_tableFunction hT]
  · rintro ⟨T, hT, hS⟩
    have hlen : (List.ofFn T).length = 2 ^ h.arity := List.length_ofFn
    have hf : MCSP.tableFunction h.arity (List.ofFn T) = (MCSP.truthTable h.arity).symm T := by
      conv_lhs => rw [← (MCSP.truthTable h.arity).apply_symm_apply T]
      exact MCSP.tableFunction_ofFn_truthTable _ _
    obtain ⟨u, hu, hV⟩ := MCSP.exists_tableVerifier_append hlen (hf ▸ hT)
    refine ⟨delimit (List.ofFn T) ++ u, ?_, ?_⟩
    · simp only [witnessLen, hok, ↓reduceIte, header_query, List.length_append, length_delimit,
        hlen, hu]
    · simp only [verify, hok, header_query, dropDelimited_query, undelimit_delimit_append,
        dropDelimited_delimit_append, hlen, hS, Bool.and_true,
        Bool.true_and, decide_true]
      simpa using hV []

/-! ### Quasi-polynomial bounds -/

/-- Witnesses have fewer than `2 ^ (log₂ |x| + 1) ^ 2` bits. -/
private theorem witnessLen_add_one_le (x : List Bool) :
    witnessLen x + 1 ≤ 2 ^ (Nat.log 2 x.length + 1) ^ 2 := by
  unfold witnessLen
  split_ifs with hok
  · simp only [arityOk, decide_eq_true_eq] at hok
    set n := (header x).arity
    set s := MCSP.budget n (header x).size
    set P := 2 ^ n
    have hnP : n + 1 ≤ P := Nat.lt_two_pow_self
    have hP : 1 ≤ P := Nat.one_le_two_pow
    have hP2 : P ≤ P ^ 2 := Nat.le_self_pow two_ne_zero P
    have hs : s ≤ 4 * P ^ 2 + 1 := by
      have : s ≤ P * (2 * n + 3) + 1 := min_le_right _ _
      nlinarith
    have hnsP : n + s + 1 ≤ 6 * P ^ 2 := by omega
    have hcert : certLength n s ≤ 108 * P ^ 4 := by
      calc certLength n s ≤ 3 * (n + s + 1) ^ 2 := certLength_le_three_mul_sq n s
        _ ≤ 3 * (6 * P ^ 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnsP 2)
        _ = 108 * P ^ 4 := by ring
    have hP4 : P ≤ P ^ 4 := Nat.le_self_pow (by norm_num) P
    calc 2 * P + 1 + certLength n s + 1 ≤ 2 ^ 7 * P ^ 4 := by omega
      _ = 2 ^ (4 * n + 7) := by rw [pow_add, mul_comm, ← pow_mul, mul_comm n]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  · exact Nat.one_le_two_pow

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

/-- Decoding the header of a word is polynomial-time. -/
private theorem computableInPolyTime_header : ComputableInPolyTime header encBits encHeader :=
  headerDecoder.computableInPolyTime.comp ComputableInPolyTime.undelimit

/-- The arity test is polynomial-time. -/
private theorem computableInPolyTime_arityOk : ComputableInPolyTime arityOk encBits encBool := by
  have := encHeader_arity_polyTime computableInPolyTime_header
  polytime [arityOk]

/-- The witness length is polynomial-time, in binary. -/
private theorem computableInPolyTime_witnessLen :
    ComputableInPolyTime witnessLen encBits encNat := by
  have hH := computableInPolyTime_header
  have hn : ComputableInPolyTime (fun x => (header x).arity) encBits encUnary :=
    encHeader_arity_polyTime hH
  have hσ : ComputableInPolyTime (fun x => (header x).size) encBits encNat :=
    encHeader_size_polyTime hH
  have hnb : ComputableInPolyTime (fun x => (header x).arity) encBits encNat :=
    unary_to_binary.comp hn
  have hp : ComputableInPolyTime (fun x => 2 ^ (header x).arity) encBits encNat :=
    binary_two_pow.comp hn
  have hb : ComputableInPolyTime (fun x => MCSP.budget (header x).arity (header x).size) encBits
      encNat := by
    have : ComputableInPolyTime (fun x => 2 ^ (header x).arity * (2 * (header x).arity + 3) + 1)
        encBits encNat := by polytime
    exact binary_min' hσ this
  have hc : ComputableInPolyTime
      (fun x => certLength (header x).arity (MCSP.budget (header x).arity (header x).size)) encBits
      encNat := by
    polytime [certLength]
  have := computableInPolyTime_arityOk
  polytime [witnessLen]

/-- The field size at a word of length `m` is at most `8 m + 2`. -/
private theorem two_pow_smallBiasDegree_le (m : ℕ) : 2 ^ smallBiasDegree m 4 ≤ 8 * m + 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : max 1 (m * 4) ≠ 0)
  unfold smallBiasDegree
  rw [pow_succ]
  omega

/-- The field degree at a word of length `m` is polynomial-time in unary. -/
private theorem computableInPolyTime_smallBiasDegree :
    ComputableInPolyTime (fun m : ℕ => smallBiasDegree m 4) encUnary encUnary := by
  unfold smallBiasDegree
  fun_prop

/-- The encoding of the inputs of one mask-bit test: a word, a seed, and a bit. -/
private abbrev encTest : List Bool × ((List Bool × List Bool) × Bool) ↪ List Bool :=
  encProd encBits (encProd (encProd encBits encBits) encBool)

/-- Checking one mask bit is polynomial-time. -/
private theorem computableInPolyTime_maskTest :
    ComputableInPolyTime (fun q : List Bool × ((List Bool × List Bool) × Bool) =>
        maskBit q.1 q.2.1.1 q.2.1.2 == q.2.2) encTest encBool := by
  have hy : ComputableInPolyTime (fun q : List Bool × ((List Bool × List Bool) × Bool) => q.1)
      encTest encBits := by polytime
  have hm : ComputableInPolyTime (fun q : List Bool × ((List Bool × List Bool) × Bool) =>
      q.1.length) encTest encUnary := by polytime
  have hw := computableInPolyTime_smallBiasDegree.comp hm
  have hsize : PolyBounded (fun q => (encTest q).length)
      (fun q : List Bool × ((List Bool × List Bool) × Bool) =>
        2 ^ smallBiasDegree q.1.length 4) := by
    refine ⟨fun n => 8 * n + 2, by fun_prop, fun q => ?_⟩
    have h1 := two_pow_smallBiasDegree_le q.1.length
    have h2 : q.1.length ≤ (encTest q).length := by
      simp only [encTest, length_encProd, encBits_apply]
      omega
    dsimp only
    omega
  have htab := computableInPolyTime_fieldTable hw hsize
  have hpw := poweringWord_polyTime htab hm
    (x := fun q : List Bool × ((List Bool × List Bool) × Bool) => q.2.1.1)
    (y := fun q : List Bool × ((List Bool × List Bool) × Bool) => q.2.1.2)
    (by polytime) (by polytime)
  have hdot : ComputableInPolyTime (fun q : List Bool × ((List Bool × List Bool) × Bool) =>
      maskBit q.1 q.2.1.1 q.2.1.2) encTest encBool :=
    bitsListDot hpw hy
  polytime

/-- The check of witnesses is polynomial-time. -/
private theorem computableInPolyTime_verify :
    ComputableInPolyTime verify (encProd encBits encBits) encBool := by
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => header p.1)
      (encProd encBits encBits) encHeader :=
    computableInPolyTime_header.comp (ComputableInPolyTime.fst encBits encBits)
  have hy : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.snd encBits encBits)
  have hu : ComputableInPolyTime (fun p : List Bool × List Bool => dropDelimited p.2)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.snd encBits encBits)
  have hv : ComputableInPolyTime (fun p : List Bool × List Bool => dropDelimited p.1)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.dropDelimited.comp (ComputableInPolyTime.fst encBits encBits)
  have hok : ComputableInPolyTime (fun p : List Bool × List Bool => arityOk p.1)
      (encProd encBits encBits) encBool :=
    computableInPolyTime_arityOk.comp (ComputableInPolyTime.fst encBits encBits)
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => (header p.1).arity)
      (encProd encBits encBits) encUnary := encHeader_arity_polyTime hH
  have hσ : ComputableInPolyTime (fun p : List Bool × List Bool => (header p.1).size)
      (encProd encBits encBits) encNat := encHeader_size_polyTime hH
  have hseeds : ComputableInPolyTime (fun p : List Bool × List Bool => (header p.1).seeds)
      (encProd encBits encBits) (encList (encProd encBits encBits)) := encHeader_seeds_polyTime hH
  have hlen : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide ((undelimit p.2).length = 2 ^ (header p.1).arity))
      (encProd encBits encBits) encBool := by
    have := unary_to_binary.comp (length_bits.comp hy)
    have := binary_two_pow.comp hn
    polytime
  have htab : ComputableInPolyTime (fun p : List Bool × List Bool =>
      MCSP.tableVerifier ((undelimit p.2, (header p.1).size), dropDelimited p.2))
      (encProd encBits encBits) encBool :=
    MCSP.computableInPolyTime_tableVerifier.comp ((hy.prod hσ).prod hu)
  have hall : ComputableInPolyTime (fun p : List Bool × List Bool =>
      ((header p.1).seeds.zip (dropDelimited p.1)).all fun q =>
        maskBit (undelimit p.2) q.1.1 q.1.2 == q.2) (encProd encBits encBits) encBool :=
    allWith computableInPolyTime_maskTest hy
      ((ComputableInPolyTime.zip _ _).comp (hseeds.prod (bitsToList.comp hv)))
  have hcount : ComputableInPolyTime (fun p : List Bool × List Bool =>
      decide ((header p.1).seeds.length = (dropDelimited p.1).length))
      (encProd encBits encBits) encBool := by
    have := unary_to_binary.comp (length_list' hseeds)
    have := unary_to_binary.comp (length_bits.comp hv)
    polytime
  polytime [verify, seedsOk]

end PolyTime

/-- **The oracle is in `NQuasiP`.** -/
theorem language_mem_NQuasiP : language ∈ NQuasiP encBits :=
  mem_NQuasiP_of_polyTime computableInPolyTime_witnessLen computableInPolyTime_verify
    witnessLen_add_one_le

end Cslib.GapMCSP.MaskOracle
