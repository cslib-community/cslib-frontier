/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
import CslibFrontier.Computability.Complexity.Problems.Primes
public import CslibFrontier.Computability.Interactive.Sumcheck.Words
public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.GKR.DelegatedMessages
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Interactive.ToIP
public import CslibFrontier.Computability.Probabilistic.Oracle.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.CoeffList
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
public import Mathlib.Algebra.Field.ZMod

/-!
# Word GKR verifiers with delegated interactive wiring checks

`verifierWithLineCheck` runs the output challenge, all layer reductions and the input table test.
A uniform Boolean-wiring family (`LayeredCircuit.IsLogSpaceUniform`) yields a strict
oracle-polynomial-time implementation using the interactive delegated checker for each layer
(`exists_isOraclePPTOn_verifierWithLineCheck`), without any caller-supplied wiring-MLE oracle.
The native clock of `exists_time_verifierWithLineCheck` separates the input-table scan from the
fixed polynomial in the encoded index, modulus and claimed output. On succinct instances, the
corresponding complete and sound verifier has a near-linear input clock
(`exists_time_uniformVerifier_of_succinct`).

With framed messages, one prover serves both the ordinary GKR rounds and the delegated line
subprotocols (`exists_complete_sound_uniformVerifier`). Combining this verifier with deterministic
binary-input primality testing (`Cslib.Complexity.primes_mem_P`, AKS) yields a perfectly complete
interactive proof and `Cslib.Complexity.IP` membership directly on the general instance type
`Instance I` and encoding `encInstance I encI` (`exists_isInteractiveProof_uniform`,
`mem_IP_uniform`).

For [Goldwasser, Kalai, Rothblum, §4.2][GoldwasserKalaiRothblum2015], the control-length
condition accounts for the arbitrary encoded index permitted by `IsLogSpaceUniform`. This
uniformity interface returns the depth in unary. The unrestricted source family convention
and polynomial-time honest prover remain open on `#892`.

For length-indexed families, `exists_time_uniformVerifier_of_paddedWiring` uses
binary layer counters in the actual adaptive loop. The source wiring recognizer receives its
length parameter in unary; the verifier sees the same number in binary. With the padded
non-input widths of GKR §3.1 and compact programs for depth and width, the time bound on Boolean
words is `(n + depth + 1) * polylog S`, including the input table. If `n ≤ S(n) ≤ a(n+1)^b`,
then `log n ≤ log S(n) ≤ O(log n + 1)`, so the ordinary unary recognizer permits the source
logarithmic workspace in this size regime. STOC Theorem 1 and its footnote 5 start from a
machine printing a circuit on unary input; the time theorem here starts from the layered
circuit’s Boolean wiring recognizer and addresses in the prime-field representation.

## Main definitions

* `Cslib.Interactive.GKR.Instance`, `Cslib.Interactive.GKR.encInstance`: instance record `(ι, p,
  input, claimedOutput)` with binary field modulus and coordinate lists.
* `Cslib.Interactive.GKR.Instance.controlLength`: bit length of the control data excluding the
  input table.
* `Cslib.Interactive.GKR.Instance.CorrectOutputFor`: output-correctness predicate comparing the
  represented output table to `C.output` on the represented input table.
* `Cslib.Interactive.GKR.layerCost`, `Cslib.Interactive.GKR.minModulus`: soundness error numerator
  and `3 * layerCost C` modulus threshold.
* `Cslib.Interactive.GKR.verifierWithLineCheck`: executable function-oracle verifier iterating
  sumcheck and delegated line-reduction checks from the output layer down to the input layer
  (rejecting moduli below `minModulus` by `verifierWithLineCheck_of_lt_minModulus`).

## Main results

* `Cslib.Interactive.GKR.exists_time_verifierWithLineCheck`,
  `Cslib.Interactive.GKR.exists_isOraclePPTOn_verifierWithLineCheck`: native multi-tape Turing
  machine polynomial-time and near-linear input-table runtime bounds for the delegated GKR word
  verifier.
* `Cslib.Interactive.GKR.acceptProb_verifierWithLineCheck_sound`: soundness against all stateful
  randomized word provers `Cslib.Complexity.Prover Unit`.
* `Cslib.Interactive.GKR.exists_complete_sound_uniformVerifier`: exact `= 1` completeness and
  soundness for arbitrary `IsLogSpaceUniform` families via delegated line checks.
* `Cslib.Interactive.GKR.exists_time_uniformVerifier_of_paddedWiring`,
  `Cslib.Interactive.GKR.exists_time_uniformVerifier_of_succinct`: `(n + depth + 1) * polylog S`
  and `(inputBits + 1) * polylog S` native verifier-time specializations.
* `Cslib.Interactive.GKR.exists_isInteractiveProof_uniform`,
  `Cslib.Interactive.GKR.mem_IP_uniform`: interactive proof and `IP (encInstance I encI)`
  membership on the general `Instance I` encoding using deterministic primality testing
  (`Cslib.Complexity.primes_mem_P`).

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015], Theorem 1.1 and Section 3 (locator not re-verified
  against primary PDF)
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022], Section 4.6 (locator not
  re-verified against primary PDF)
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState encWordState encWordState_mk_polyTime encWordState_challenges_polyTime
  encWordState_ok_polyTime encWordState_claim_polyTime)
open Polynomial (evalCoeffListMod)
open Turing.MultiTapePTM.Internal.Oracle
open scoped ENNReal

/-! ### Instances, table encoding, and modular arithmetic -/

/-- Input instance for verifying `C index` over `ZMod modulus`: the circuit index, binary
field modulus `p`, input values `input`, and claimed output values `claimedOutput`. -/
structure Instance (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Field modulus `p` (encoded in binary `encNat`). -/
  modulus : ℕ
  /-- Input gate values ordered by big-endian bit label (`vals[binaryValue a]`), padded with `0`. -/
  input : List ℕ
  /-- Claimed output gate values ordered by big-endian bit label, padded with `0`. -/
  claimedOutput : List ℕ

/-- Tuple encoding of `Instance I` keeping `modulus`, `input`, and `claimedOutput` in binary. -/
enc_structure encInstance (I : Type) (encI : I ↪ List Bool) : Instance I where
  index : encI,
  modulus : encNat,
  input : encNatList,
  claimedOutput : encNatList

/-- Bit length of an instance with the input table removed. It includes the framed family
index, binary field modulus and claimed output supplied to the interactive loop. -/
@[expose]
def Instance.controlLength {I : Type} (encI : I ↪ List Bool) (a : Instance I) : ℕ :=
  2 * ((encI a.index).length + (encNat a.modulus).length) + (encNatList a.claimedOutput).length + 3

/-- The represented output table equals the circuit evaluation on the represented input table. -/
@[expose]
def Instance.CorrectOutputFor {I : Type} (circuit : I → LayeredCircuit)
    (inst : Instance I) : Prop :=
  let C := circuit inst.index
  tableFn inst.modulus (C.width C.depth) inst.claimedOutput =
    C.output (tableFn inst.modulus (C.width 0) inst.input)

/-- Total number of scalar challenges drawn across the GKR protocol on `C`:
`width depth` coordinates in the output step plus `2 * width i + 1` in each layer `i < depth`. -/
private def challengeCount (C : LayeredCircuit) : ℕ :=
  C.width C.depth + ((List.range C.depth).map fun i => 2 * C.width i + 1).sum

/-- Total soundness numerator `1 + width depth + ∑ i < depth, 5 * width i` (including `1` for
fair-coin modular sampling approximation error `≤ 1 / p`). -/
@[expose]
def layerCost (C : LayeredCircuit) : ℕ :=
  1 + C.width C.depth + ((List.range C.depth).map fun i => 5 * C.width i).sum

/-- Minimum field modulus `3 * layerCost C` required for soundness error at most `1 / 3`. -/
@[expose]
def minModulus (C : LayeredCircuit) : ℕ :=
  3 * layerCost C

/-- Fair-coin bit width `2 * (log₂ p + 1) + (log₂ (M + 1) + 1)` per modular field sample. -/
private def coinBits (p M : ℕ) : ℕ :=
  2 * (Nat.log 2 p + 1) + (Nat.log 2 (M + 1) + 1)

/-- Binary bit width `Nat.log 2 p + 1` of one residue modulo `p`. -/
@[expose] def elemWidth (p : ℕ) : ℕ :=
  Nat.log 2 p + 1

/-- Bit-length limit `(D + 1) * elemWidth p` read from each prover message of degree at most `D`. -/
private def polyLimit (p D : ℕ) : ℕ :=
  (D + 1) * elemWidth p

/-- Modular line point `y + t * (w - y) mod p` on `Fin k` coordinates represented as a `k`-element
list of residues below `p`. -/
@[expose] def lineMod (p k : ℕ) (y w : List ℕ) (t : ℕ) : List ℕ :=
  if p = 0 then List.replicate k 0
  else (List.range k).map fun j =>
    (y.getD j 0 + t * subModNat p (w.getD j 0) (y.getD j 0)) % p

/-- Decode a prover bit word as `D + 1` binary residues modulo `p` (`[]` when `p = 0`). -/
private def decodeResidues (p D : ℕ) (word : List Bool) : List ℕ :=
  if p = 0 then []
  else (listRows (D + 1) (elemWidth p) word).map fun row => binaryValue row % p

/-- Encode a list of residues `< p` into concatenated `elemWidth p`-bit big-endian words. -/
@[expose] def encodeResidues (p : ℕ) (l : List ℕ) : List Bool :=
  l.flatMap (binaryWord (elemWidth p))

private theorem layerCost_eq_finset (C : LayeredCircuit) :
    layerCost C = 1 + C.width C.depth + ∑ i ∈ Finset.range C.depth, 5 * C.width i := by
  unfold layerCost
  have hsum : ∀ n : ℕ, ((List.range n).map fun i => 5 * C.width i).sum =
      ∑ i ∈ Finset.range n, 5 * C.width i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum]

private theorem challengeCount_eq_finset (C : LayeredCircuit) :
    challengeCount C = C.width C.depth + ∑ i ∈ Finset.range C.depth, (2 * C.width i + 1) := by
  unfold challengeCount
  have hsum : ∀ n : ℕ, ((List.range n).map fun i => 2 * C.width i + 1).sum =
      ∑ i ∈ Finset.range n, (2 * C.width i + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hsum]

/-- `lineMod p k y w t` always produces a coordinate list of length `k`. -/
theorem length_lineMod (p k : ℕ) (y w : List ℕ) (t : ℕ) :
    (lineMod p k y w t).length = k := by
  unfold lineMod
  split_ifs <;> simp

/-- Every coordinate produced by `lineMod p k y w t` is strictly less than `p` when `0 < p`. -/
theorem mem_lineMod_lt {p k : ℕ} (hp : 0 < p) (y w : List ℕ) (t : ℕ) :
    ∀ v ∈ lineMod p k y w t, v < p := by
  intro v hv
  simp only [lineMod, hp.ne', ↓reduceIte, List.mem_map, List.mem_range] at hv
  obtain ⟨j, _, rfl⟩ := hv
  exact Nat.mod_lt _ hp

private theorem vecOfList_lineMod {p k : ℕ} [Fact p.Prime] (y w : List ℕ) (t : ℕ) :
    vecOfList p k (lineMod p k y w t) =
      GKR.line (vecOfList p k y) (vecOfList p k w) (t : ZMod p) := by
  funext j
  simp only [vecOfList, lineMod, NeZero.ne p, ↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range j.isLt, Option.map_some, Option.getD_some,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, natCast_subModNat]
  rfl

private theorem length_decodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) (word : List Bool) :
    (decodeResidues p D word).length = D + 1 := by
  simp [decodeResidues, hp.ne']

private theorem listRow_encodeResidues {p : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, a < p) (i : ℕ) :
    listRow (elemWidth p) i (encodeResidues p l) =
      if h : i < l.length then binaryWord (elemWidth p) l[i]
      else List.replicate (elemWidth p) false := by
  induction l generalizing i with
  | nil => simp [listRow, encodeResidues]
  | cons a l ih =>
    have hlt : a < 2 ^ elemWidth p :=
      (hl a List.mem_cons_self).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
    have ha := length_binaryWord hlt
    have ih' := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    cases i with
    | zero =>
      simp [listRow, encodeResidues, List.take_append_of_le_length (le_of_eq ha.symm),
        List.take_of_length_le (le_of_eq ha)]
    | succ i =>
      have hi := ih' i
      simp only [listRow, encodeResidues] at hi ⊢
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_append_of_le_length (le_of_eq ha.symm), List.drop_of_length_le (le_of_eq ha),
        List.nil_append, hi]
      simp

private theorem decodeResidues_encodeResidues {p : ℕ} (hp : 0 < p) (D : ℕ) {l : List ℕ}
    (hl : ∀ a ∈ l, a < p) (hlen : l.length ≤ D + 1) :
    decodeResidues p D ((encodeResidues p l).take (polyLimit p D)) =
      (List.range (D + 1)).map fun i => l.getD i 0 := by
  have hlt : ∀ a ∈ l, a < 2 ^ elemWidth p := fun a ha =>
    (hl a ha).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p)
  have hlength : (encodeResidues p l).length ≤ polyLimit p D := by
    have hflat : ∀ (xs : List ℕ), (∀ a ∈ xs, a < 2 ^ elemWidth p) →
        (xs.flatMap (binaryWord (elemWidth p))).length = xs.length * elemWidth p := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ihxs =>
        rw [List.flatMap_cons, List.length_append,
          length_binaryWord (hxs a List.mem_cons_self),
          ihxs (fun b hb => hxs b (List.mem_cons_of_mem a hb)),
          List.length_cons, Nat.succ_mul, Nat.add_comm]
    rw [encodeResidues, hflat l hlt, polyLimit]
    exact Nat.mul_le_mul_right _ hlen
  rw [List.take_of_length_le hlength]
  simp only [decodeResidues, hp.ne', ↓reduceIte, listRows, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, listRow_encodeResidues l hl]
  split_ifs with hi
  · rw [binaryValue_binaryWord, Nat.mod_eq_of_lt (hl _ (List.getElem_mem hi)),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · have hnone : l[i]? = none := List.getElem?_eq_none (not_lt.1 hi)
    rw [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
    have hzero : binaryValue (List.replicate (elemWidth p) false) = 0 := by
      rw [← List.append_nil (List.replicate _ _), binaryValue_replicate_false_append]
      rfl
    rw [hzero, Nat.zero_mod]

private theorem evalTableMLEMod_eq_mod_iff (p k : ℕ) [NeZero p] (xs r : List ℕ) (v : ℕ) :
    evalTableMLEMod p k xs r = v % p ↔
      eval (vecOfList p k r) (multilinearExtension (tableFn p k xs)) = (v : ZMod p) := by
  rw [← natCast_evalTableMLEMod]
  constructor
  · intro h
    rw [h, ZMod.natCast_mod]
  · intro h
    have hlt := evalTableMLEMod_lt (Nat.pos_of_ne_zero (NeZero.ne p)) k xs r
    exact (Nat.mod_eq_of_lt hlt).symm.trans
      ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)

/-! ### Polynomial-time certificates for verifier subroutines -/

section PolyTime

open ComputableInPolyTime

private lemma bitsBinaryValue_mod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {w : γ → List Bool} {p : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encBits)
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => binaryValue (w x) % p x) encIn encNat :=
  binary_mod' (bitsBinaryValue.comp hw) hp

private lemma elemWidth_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat) :
    ComputableInPolyTime (fun x => elemWidth (p x)) encIn encUnary := by
  unfold elemWidth; polytime

private lemma polyLimit_pt {γ : Type} {encIn : γ ↪ List Bool} {p D : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary) :
    ComputableInPolyTime (fun x => polyLimit (p x) (D x)) encIn encUnary := by
  unfold polyLimit elemWidth; polytime

private lemma challengeCount_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun ι => challengeCount (C ι)) encI encUnary := by
  unfold challengeCount
  have hd := uniform.depth_polyTime
  have hw := uniform.width_polyTime
  exact (hw.comp (id'.prod hd)).unary_add'
    (unary_sum.comp (mapWith (f := fun q : I × ℕ => 2 * (C q.1).width q.2 + 1)
      (by polytime) id' (range.comp hd)))

private lemma layerCost_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun ι => layerCost (C ι)) encI encUnary := by
  unfold layerCost
  have hd := uniform.depth_polyTime
  have hw := uniform.width_polyTime
  exact ((const 1).unary_add' (hw.comp (id'.prod hd))).unary_add'
    (unary_sum.comp (mapWith (f := fun q : I × ℕ => 5 * (C q.1).width q.2)
      (by polytime) id' (range.comp hd)))

private lemma minModulus_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ComputableInPolyTime (fun ι => minModulus (C ι)) encI encUnary :=
  (const 3).unary_mul' (layerCost_pt uniform)

private lemma coinBits_pt {γ : Type} {enc : γ ↪ List Bool} {p M : γ → ℕ}
    (hp : ComputableInPolyTime p enc encNat) (hM : ComputableInPolyTime M enc encNat) :
    ComputableInPolyTime (fun x => coinBits (p x) (M x)) enc encUnary := by
  unfold coinBits
  have hpLog : ComputableInPolyTime (fun x => Nat.log 2 (p x)) enc encUnary :=
    binary_log_two.comp hp
  have hMLog : ComputableInPolyTime (fun x => Nat.log 2 (M x + 1)) enc encUnary :=
    binary_log_two.comp (hM.binary_add' (const 1))
  polytime

private theorem padded_width_sum (C : LayeredCircuit) (scale bias : ℕ)
    (hw : ∀ j, j + 1 < C.depth → C.width (j + 1) = C.width 1) :
    ((List.range C.depth).map fun i => scale * C.width i + bias).sum =
      if C.depth = 0 then 0 else
        (scale * C.width 0 + bias) + (C.depth - 1) * (scale * C.width 1 + bias) := by
  cases hd : C.depth with
  | zero => simp
  | succ n =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    have h : (List.range n).map ((fun i => scale * C.width i + bias) ∘ Nat.succ) =
        (List.range n).map (fun _ => scale * C.width 1 + bias) := by
      apply List.map_congr_left
      intro j hj
      rw [Function.comp_apply, hw j (by have := List.mem_range.mp hj; omega)]
    simp [h, List.sum_replicate]

private theorem padded_width_sum_pt {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1)
    (scale bias : ℕ) :
    ComputableInPolyTime (fun i =>
      ((List.range (C i).depth).map fun j => scale * (C i).width j + bias).sum) encI encNat := by
  have weight (j : ℕ) := binary_add' (binary_mul' (const scale)
    (unary_to_binary.comp (hw.comp (id'.prod (const j))))) (const bias)
  have ht := ite_decide (decide_eq' hd (const 0)) (const 0)
    (binary_add' (weight 0) (binary_mul' (binary_sub' hd (const 1)) (weight 1)))
  convert ht using 2 with i
  exact padded_width_sum (C i) scale bias (hpad i)

/-- For a padded layered circuit family with poly-time binary depth and unary layer widths,
`layerCost (C i)` is computable in polynomial time in binary. -/
theorem layerCost_pt_of_padded {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1) :
    ComputableInPolyTime (fun i => layerCost (C i)) encI encNat := by
  have hsum := padded_width_sum_pt hd hw hpad 5 0
  have hcost : ComputableInPolyTime (fun i =>
      1 + (C i).width (C i).depth +
        ((List.range (C i).depth).map fun j => 5 * (C i).width j + 0).sum)
      encI encNat := by
    polytime
  simpa only [layerCost, Nat.add_zero] using hcost

private theorem binary_budgets_of_padded {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hpad : ∀ i j, j + 1 < (C i).depth → (C i).width (j + 1) = (C i).width 1) :
    ComputableInPolyTime (fun i => challengeCount (C i)) encI encNat ∧
      ComputableInPolyTime (fun i => minModulus (C i)) encI encNat := by
  have hsum := padded_width_sum_pt hd hw hpad 2 1
  have hlc := layerCost_pt_of_padded hd hw hpad
  refine ⟨?_, ?_⟩
  · unfold challengeCount
    polytime
  · unfold minModulus
    polytime

theorem computableInPolyTime_lineMod {γ : Type} {encIn : γ ↪ List Bool}
    {p k t : γ → ℕ} {y w : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hy : ComputableInPolyTime y encIn encNatList)
    (hw : ComputableInPolyTime w encIn encNatList)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => lineMod (p x) (k x) (y x) (w x) (t x)) encIn encNatList := by
  unfold lineMod
  have hp0 : ComputableInPolyTime (fun x => decide (p x = 0)) encIn encBool :=
    decide_eq' hp (const 0)
  have hnil : ComputableInPolyTime (fun x => List.replicate (k x) 0) encIn encNatList :=
    replicate (encA := encNat) (encIn := encIn) hk (const 0)
  have hrng : ComputableInPolyTime (fun x => List.range (k x)) encIn (encList encUnary) :=
    range.comp hk
  have hcoord : ComputableInPolyTime
      (fun q : γ × ℕ =>
        ((y q.1).getD q.2 0 +
          t q.1 * subModNat (p q.1) ((w q.1).getD q.2 0) ((y q.1).getD q.2 0)) % p q.1)
      (encProd encIn encUnary) encNat := by
    have hyj := listGetDWithInput (hy.comp (fst _ _)) (snd _ _) 0
    have hwj := listGetDWithInput (hw.comp (fst _ _)) (snd _ _) 0
    have hsub := computableInPolyTime_subModNat (hp.comp (fst _ _)) hwj hyj
    exact binary_mod' (binary_add' hyj (binary_mul' (ht.comp (fst _ _)) hsub)) (hp.comp (fst _ _))
  exact ite_decide hp0 hnil (mapWith hcoord id' hrng)

private lemma decodeResidues_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D : γ → ℕ} {word : γ → List Bool}
    (hp : ComputableInPolyTime p encIn encNat)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hword : ComputableInPolyTime word encIn encBits) :
    ComputableInPolyTime (fun x => decodeResidues (p x) (D x) (word x)) encIn encNatList := by
  unfold decodeResidues
  have hp0 : ComputableInPolyTime (fun x => decide (p x = 0)) encIn encBool :=
    decide_eq' hp (const 0)
  have hrows : ComputableInPolyTime (fun x => listRows (D x + 1) (elemWidth (p x)) (word x))
      encIn (encList encBits) :=
    bitsRowsWithInput (hD.unary_add' (const 1)) (elemWidth_pt hp) hword
  have hmap := mapWith (bitsBinaryValue_mod_pt (snd encIn encBits) (hp.comp (fst encIn encBits)))
    id' hrows
  exact ite_decide hp0 (const []) hmap

private lemma evalTableMLEMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p k : γ → ℕ} {vals r : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hvals : ComputableInPolyTime vals encIn encNatList)
    (hr : ComputableInPolyTime r encIn encNatList) :
    ComputableInPolyTime (fun x => evalTableMLEMod (p x) (k x) (vals x) (r x)) encIn encNat := by
  obtain ⟨e, d, hm⟩ := exists_computableInO_evalTableMLEMod
  let size (x : TablePoint × List ℕ) := (encProd encTablePoint encNatList x).length
  have hQ : PolyBounded size (fun x => (encTablePoint x.1).length) :=
    PolyBounded.self.mono fun x => by simp [size]; omega
  have hV : PolyBounded size (fun x => (encNatList x.2).length) :=
    PolyBounded.self.mono fun x => by simp [size]
  have hB : PolyBounded size (fun x => x.1.width + x.1.modulus.log2) :=
    hQ.mono fun x => by
      have h := Nat.log2_le_size x.1.modulus
      enc_len [encTablePoint_apply, encNat_apply, Nat.size_eq_bits_len]
  have hI := (hQ.add (.const 1)).pow e
  have hR := (hB.add (.const 8)).pow d
  exact (hm.computableInPolyTime (hI.add ((hV.add (.const 1)).mul hR))
    ((hI.add hV).add hR)).comp ((encTablePoint_mk_polyTime hp hk hr).prod hvals)

end PolyTime

/-! ### Executable polynomial-time word GKR verifier -/

/-- State tracked across the layer-by-layer GKR descent (`depth` down to `0`). -/
private structure LayerState where
  /-- Number of layers still to descend (`depth` initially, `0` before the input step). -/
  remaining : ℕ
  /-- Claimed evaluation point at layer `remaining`. -/
  point : List ℕ
  /-- Claimed value `W̃_{remaining}(point) mod p`. -/
  value : ℕ
  /-- Accumulated check bit across all rounds completed so far. -/
  ok : Bool

/-- Encode the remaining layers with `digits` and the point and claimed value in binary. -/
private enc_structure encLayerState (digits : ℕ ↪ List Bool) : LayerState where
  remaining : digits,
  point : encNatList,
  value : encNat,
  ok : encBool

/-- One sumcheck round of GKR on binary modulus `p` and coin width `coinWidth`: read the degree-`2`
prover polynomial `g`, draw a challenge `r ← sampleModNat coinWidth p`, send `encNat r`, verify
`g(0) + g(1) ≡ sc.claim (mod p)`, and update the challenge list and claim. -/
private noncomputable def sumcheckStep (p coinWidth : ℕ) (sc : WordState) :
    FunctionOracleComp Unit WordState := do
  let raw ← List.take (polyLimit p 2) <$> ProbOracleComp.query ((), [])
  let r ← ProbOracleComp.sample (sampleModNat coinWidth p)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
  let rs := decodeResidues p 2 raw
  return sc.advance p rs r

/-- Read the line polynomial and send its random field challenge. Only its endpoint
equality depends on the Boolean wiring. The new claim is determined by the polynomial. -/
private noncomputable def lineStepExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) (sc : WordState) : FunctionOracleComp Unit LayerState := do
  let p := inst.modulus
  let i := st.remaining - 1
  let kIn := (C inst.index).width i
  let y := sc.challenges.take kIn
  let w := (sc.challenges.drop kIn).take kIn
  let raw ← List.take (polyLimit p kIn) <$> ProbOracleComp.query ((), [])
  let t ← ProbOracleComp.sample (sampleModNat coinWidth p)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat t)
  let rs := decodeResidues p kIn raw
  let q0 := evalCoeffListMod p 0 rs
  let q1 := evalCoeffListMod p 1 rs
  (fun lineOk => ⟨i, lineMod p kIn y w t, evalCoeffListMod p t rs, sc.ok && lineOk⟩) <$>
    check ⟨inst.index, i, p, st.point, y, w, sc.claim, q0, q1⟩

/-- Run sumcheck and its line test to descend from layer `st.remaining` to its predecessor. -/
private noncomputable def layerExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) : FunctionOracleComp Unit LayerState := do
  let i := st.remaining - 1
  let kIn := (C inst.index).width i
  let sc ← OracleComp.iterate (2 * kIn) (sumcheckStep inst.modulus coinWidth)
    ⟨[], st.value, st.ok⟩
  lineStepExecWith C check inst coinWidth st sc

private theorem remaining_of_mem_layerExecWith {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I) (cw : ℕ)
    (st next : LayerState) (h : next ∈ OracleComp.support (layerExecWith C check inst cw st)) :
    next.remaining = st.remaining - 1 := by
  simp only [layerExecWith, lineStepExecWith, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  rfl

private noncomputable def outputPrefix (C : LayeredCircuit) (p cw : ℕ)
    (claimedOutput : List ℕ) : FunctionOracleComp Unit LayerState := do
  let r ← ProbOracleComp.sample (OracleComp.replicate (C.width C.depth) (sampleModNat cw p))
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNatList r)
  pure ⟨C.depth, r, evalTableMLEMod p (C.width C.depth) claimedOutput r, true⟩

private noncomputable def runLayers {I α : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (rejected : α) (finish : LayerState → α) : FunctionOracleComp Unit α :=
  let C := circuit inst.index
  let cw := coinBits inst.modulus (challengeCount C)
  if decide (minModulus C ≤ inst.modulus) then do
    let init ← outputPrefix C inst.modulus cw inst.claimedOutput
    finish <$> OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init
  else
    pure rejected

/-- Execute GKR sumcheck and line reductions, using `check` at each layer for the
wiring-dependent endpoint equation. -/
noncomputable def verifierWithLineCheck {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit Bool :=
  runLayers circuit check inst false fun final =>
    final.ok && decide (evalTableMLEMod inst.modulus ((circuit inst.index).width 0) inst.input
      final.point = final.value % inst.modulus)

private structure InputTableClaim where
  evaluation : TablePoint
  ok : Bool
  value : ℕ

private enc_structure encInputTableClaim : InputTableClaim where
  evaluation : encTablePoint, ok : encBool, value : encNat

private def InputTableClaim.accepts (q : InputTableClaim) (xs : List ℕ) : Bool :=
  q.ok && decide (evalTableMLEMod q.evaluation.modulus q.evaluation.width xs q.evaluation.point =
    q.value)

private noncomputable def finalInputClaim {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit InputTableClaim :=
  runLayers circuit check inst ⟨⟨0, 0, []⟩, false, 0⟩ fun final =>
    ⟨⟨inst.modulus, (circuit inst.index).width 0, final.point⟩, final.ok,
      final.value % inst.modulus⟩

private theorem verifierWithLineCheck_eq_finalInputClaim {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) :
    verifierWithLineCheck C check inst =
      (fun q => InputTableClaim.accepts q inst.input) <$>
        finalInputClaim C check { inst with input := [] } := by
  simp only [verifierWithLineCheck, runLayers, finalInputClaim]
  split
  · simp only [map_eq_pure_bind, bind_assoc, pure_bind, InputTableClaim.accepts]
    rfl
  · rfl

/-- `verifierWithLineCheck` rejects immediately whenever `inst.modulus` is below
`minModulus (circuit inst.index)`. -/
theorem verifierWithLineCheck_of_lt_minModulus {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    {inst : Instance I} (hlt : inst.modulus < minModulus (circuit inst.index)) :
    verifierWithLineCheck circuit check inst = pure false := by
  have hnot : ¬ minModulus (circuit inst.index) ≤ inst.modulus := not_le.mpr hlt
  simp [verifierWithLineCheck, runLayers, hnot]

/-! ### Native multi-tape Turing-machine polynomial-time runtime -/

section Runtime

open ComputableInPolyTime

private lemma sampleModNat_support_size_le {coinWidth p r : ℕ}
    (hr : r ∈ (ProbComp.eval (sampleModNat coinWidth p)).support) :
    (encNat r).length ≤ (encNat p).length + coinWidth + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h' : r ∈ (ProbComp.eval (sampleBinaryNat coinWidth)).support := by
      simpa [sampleModNat, ProbComp.eval_map] using hr
    have hlt := (ProbComp.mem_support_sampleBinaryNat_iff coinWidth r).mp h'
    exact (Nat.size_le.2 hlt).trans (by omega)
  · rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hr
    obtain ⟨x, _, rfl⟩ := hr
    have hlt : x % p < p := Nat.mod_lt _ hp
    exact (Nat.size_le_size hlt.le).trans (by omega)

private lemma evalCoeffListMod_size_le {p z : ℕ} {l : List ℕ} :
    (encNat (evalCoeffListMod p z l)).length ≤ (encNat p).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  have h := Polynomial.evalCoeffListMod_lt p z l
  exact (Nat.size_le_size (by omega : evalCoeffListMod p z l ≤ p)).trans (Nat.le_succ _)

private lemma evalTableMLEMod_size_le {p k : ℕ} {vals r : List ℕ} :
    (encNat (evalTableMLEMod p k vals r)).length ≤ (encNat p).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [evalTableMLEMod]
  · have hlt := evalTableMLEMod_lt hp k vals r
    exact (Nat.size_le_size hlt.le).trans (Nat.le_succ _)

private lemma uniform_width_polyBounded {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ cW dW : ℕ, ∀ (ι : I) (i : ℕ), i ≤ (C ι).depth →
      (C ι).width i ≤ cW * ((encI ι).length + 1) ^ dW := by
  have hD := uniform.depth_polyTime.polyBounded
  have hW := uniform.width_polyTime.polyBounded
  have hsub : PolyBounded
      (fun p : {q : I × ℕ // q.2 ≤ (C q.1).depth} => (encI p.val.1).length)
      (fun p => (C p.val.1).width p.val.2) := by
    refine hW.comp (g := fun p : {q : I × ℕ // q.2 ≤ (C q.1).depth} => p.val) ?_
    have hle : ∀ p : {q : I × ℕ // q.2 ≤ (C q.1).depth},
        p.val.2 ≤ (C p.val.1).depth := fun p => p.property
    growth_poly [hle]
  obtain ⟨cW, dW, hle⟩ := hsub.exists_le
  exact ⟨cW, dW, fun ι i hi => hle ⟨(ι, i), hi⟩⟩

/-- Shared PPT wrapper for a GKR polynomial-challenge round: query the prover for a
degree-`deg u` polynomial modulo `p u`, sample a field challenge with `cw u` coins, send it,
and run `post`. -/
private lemma polyChallengeRound_ppt {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {p deg cw : α → ℕ}
    (hp : ComputableInPolyTime p encIn encNat)
    (hdeg : ComputableInPolyTime deg encIn encUnary)
    (hcw : ComputableInPolyTime cw encIn encUnary)
    {post : (((α × List Bool) × ℕ) × List Bool) → FunctionOracleComp Unit β}
    (hpost : IsOraclePPTOn (encProd (encProd (encProd encIn encBits) encNat) encBits) encOut post) :
    IsOraclePPTOn encIn encOut (fun u => do
      let raw ← List.take (polyLimit (p u) (deg u)) <$> ProbOracleComp.query ((), [])
      let r ← ProbOracleComp.sample (sampleModNat (cw u) (p u))
      let ack ← List.take 0 <$> ProbOracleComp.query ((), encNat r)
      post (((u, raw), r), ack)) := by
  have hlim := polyLimit_pt hp hdeg
  have hmod : IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  realize_ppt

private lemma sumcheckStep_ppt :
    IsOraclePPTOn (encProd (encProd encNat encUnary) encWordState) encWordState
      (fun pair : (ℕ × ℕ) × WordState => sumcheckStep pair.1.1 pair.1.2 pair.2) := by
  unfold sumcheckStep
  let encIn := encProd (encProd encNat encUnary) encWordState
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ) × WordState => x.1.1) encIn encNat := by
    fun_prop
  have hcw : ComputableInPolyTime (fun x : (ℕ × ℕ) × WordState => x.1.2) encIn encUnary := by
    fun_prop
  have hsc : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × WordState => x.2) encIn encWordState := by
    fun_prop
  have hPost : ComputableInPolyTime
      (fun u : ((((ℕ × ℕ) × WordState) × List Bool) × ℕ) × List Bool =>
        let x := u.1.1.1
        let raw := u.1.1.2
        let r := u.1.2
        x.2.advance x.1.1 (decodeResidues x.1.1 2 raw) r)
      (encProd (encProd (encProd encIn encBits) encNat) encBits) encWordState := by
    let encAll := encProd (encProd (encProd encIn encBits) encNat) encBits
    have hx : ComputableInPolyTime (fun u => u.1.1.1) encAll encIn := by fun_prop
    have hp' := hp.comp hx
    have hsc' := hsc.comp hx
    have hraw : ComputableInPolyTime (fun u => u.1.1.2) encAll encBits := by fun_prop
    have hr : ComputableInPolyTime (fun u => u.1.2) encAll encNat := by fun_prop
    exact WordState.computableInPolyTime_advance hsc' hp' (decodeResidues_pt hp' (const 2) hraw) hr
  have hRes := polyChallengeRound_ppt hp (const 2) hcw (hPost.isOraclePPTOn (Operation := Unit))
  exact hRes

-- These are the deterministic operations the layer machine performs on the layer label.
private structure LayerAccess {I : Type} (encI : I ↪ List Bool) (digits : ℕ ↪ List Bool)
    (C : I → LayeredCircuit) : Prop where
  width : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2) (encProd encI digits) encUnary
  pred : ComputableInPolyTime (fun i : ℕ => i - 1) digits digits
  binary : ComputableInPolyTime id digits encNat

private theorem LayerAccess.unary {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hu : LayeredCircuit.IsLogSpaceUniform encI C) : LayerAccess encI encUnary C :=
  ⟨hu.width_polyTime, unary_sub.comp (id'.prod (const 1)), unary_to_binary⟩

private theorem LayerAccess.binaryIndex {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary) :
    LayerAccess encI encNat C := ⟨hw, binary_sub' id' (const 1), id'⟩

-- Uniformity-parametrized interface for invoking an oracle-PPT line checker inside the layer loop.
private def LineCheckPPT {I : Type} (encI : I ↪ List Bool) (digits : ℕ ↪ List Bool)
    (check : LineEquation I → FunctionOracleComp Unit Bool) : Prop :=
  ∀ {α : Type} {input : α ↪ List Bool} {q : α → LineEquation I},
    ComputableInPolyTime q input (encLineEquation I encI) →
    ComputableInPolyTime (fun a => (q a).layer) input digits →
    IsOraclePPTOn input encBool (fun a => check (q a))

private lemma lineStepExec_post_pt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {digits : ℕ ↪ List Bool} (access : LayerAccess encI digits C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI digits check) :
    IsOraclePPTOn
      (encProd (encProd (encProd
        (encProd (encProd (encInstance I encI) encUnary)
          (encProd (encLayerState digits) encWordState))
        encBits) encNat) encBits) (encLayerState digits)
      (fun q :
          ((((Instance I × ℕ) × (LayerState × WordState)) × List Bool) × ℕ) × List Bool =>
        let u := q.1.1.1
        let raw := q.1.1.2
        let t := q.1.2
        let p := u.1.1.modulus
        let i := u.2.1.remaining - 1
        let kIn := (C u.1.1.index).width i
        let y := u.2.2.challenges.take kIn
        let w := (u.2.2.challenges.drop kIn).take kIn
        let rs := decodeResidues p kIn raw
        let q0 := evalCoeffListMod p 0 rs
        let q1 := evalCoeffListMod p 1 rs
        (fun lineOk => (⟨i, lineMod p kIn y w t, evalCoeffListMod p t rs,
          u.2.2.ok && lineOk⟩ : LayerState)) <$>
          check ⟨u.1.1.index, i, p, u.2.1.point, y, w, u.2.2.claim, q0, q1⟩) := by
  let encIn :=
    encProd (encProd (encInstance I encI) encUnary) (encProd (encLayerState digits) encWordState)
  let encAll := encProd (encProd (encProd encIn encBits) encNat) encBits
  have hu : ComputableInPolyTime
      (fun q : ((((Instance I × ℕ) × (LayerState × WordState)) × List Bool) × ℕ) × List Bool =>
        q.1.1.1) encAll encIn := by fun_prop
  have hraw : ComputableInPolyTime
      (fun q : ((((Instance I × ℕ) × (LayerState × WordState)) × List Bool) × ℕ) × List Bool =>
        q.1.1.2) encAll encBits := by fun_prop
  have ht : ComputableInPolyTime
      (fun q : ((((Instance I × ℕ) × (LayerState × WordState)) × List Bool) × ℕ) × List Bool =>
        q.1.2) encAll encNat := by fun_prop
  have hInst : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.1.1) encIn (encInstance I encI) := by fun_prop
  have hSt : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.2.1) encIn (encLayerState digits) := by fun_prop
  have hSc : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.2.2) encIn encWordState := by fun_prop
  have hInst' := hInst.comp hu
  have hSt' := hSt.comp hu
  have hSc' := hSc.comp hu
  have hp' := encInstance_modulus_polyTime I encI hInst'
  have hIdx' := encInstance_index_polyTime I encI hInst'
  have hi' := access.pred.comp (encLayerState_remaining_polyTime digits hSt')
  have hkIn' := access.width.comp (ComputableInPolyTime.prod hIdx' hi')
  have hCh := encWordState_challenges_polyTime hSc'
  have hy := listTakeWithInput hCh hkIn'
  have hw := listTakeWithInput (listDropWithInput hCh hkIn') hkIn'
  have hz := encLayerState_point_polyTime digits hSt'
  have hrs := decodeResidues_pt hp' hkIn' hraw
  have hq0 := ComputableInPolyTime.evalCoeffListMod hp' (const 0) hrs
  have hq1 := ComputableInPolyTime.evalCoeffListMod hp' (const 1) hrs
  have hline := encLineEquation_mk_polyTime I encI hIdx' (access.binary.comp hi') hp' hz hy hw
    (encWordState_claim_polyTime hSc') hq0 hq1
  have hprog := hcheck hline hi'
  have hLineMod := computableInPolyTime_lineMod hp' hkIn' hy hw ht
  have hVal := ComputableInPolyTime.evalCoeffListMod hp' ht hrs
  have hpre := fst encAll encBool
  have hOk := ((encWordState_ok_polyTime hSc').comp hpre).bool_and' (snd encAll encBool)
  exact hprog.map_with (encLayerState_mk_polyTime digits (hi'.comp hpre) (hLineMod.comp hpre)
    (hVal.comp hpre) hOk)

private lemma lineStepExec_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {digits : ℕ ↪ List Bool} (access : LayerAccess encI digits C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI digits check) :
    IsOraclePPTOn
      (encProd (encProd (encInstance I encI) encUnary)
          (encProd (encLayerState digits) encWordState))
      (encLayerState digits)
      (fun u => lineStepExecWith C check u.1.1 u.1.2 u.2.1 u.2.2) := by
  unfold lineStepExecWith
  let encIn :=
    encProd (encProd (encInstance I encI) encUnary) (encProd (encLayerState digits) encWordState)
  have hInst : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.1.1) encIn (encInstance I encI) := by fun_prop
  have hcw : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.1.2) encIn encUnary := by fun_prop
  have hSt : ComputableInPolyTime (fun u : (Instance I × ℕ) × (LayerState × WordState) =>
      u.2.1) encIn (encLayerState digits) := by fun_prop
  have hP := encInstance_modulus_polyTime I encI hInst
  have hIdx := encInstance_index_polyTime I encI hInst
  have hLayer : ComputableInPolyTime (fun u => u.2.1.remaining - 1) encIn digits :=
    access.pred.comp (encLayerState_remaining_polyTime digits hSt)
  have hkIn : ComputableInPolyTime
      (fun u => (C u.1.1.index).width (u.2.1.remaining - 1)) encIn encUnary :=
    access.width.comp (ComputableInPolyTime.prod hIdx hLayer)
  have hRes := polyChallengeRound_ppt hP hkIn hcw (lineStepExec_post_pt access hcheck)
  exact hRes

private lemma layerExec_sumcheckLoop_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {digits : ℕ ↪ List Bool} (access : LayerAccess encI digits C) :
    IsOraclePPTOn (encProd (encProd (encInstance I encI) encUnary) (encLayerState digits))
      encWordState
      (fun pair => OracleComp.iterate
        (2 * (C pair.1.1.index).width (pair.2.remaining - 1))
        (sumcheckStep pair.1.1.modulus pair.1.2)
        ⟨[], pair.2.value, pair.2.ok⟩) := by
  let encOuter := encProd (encProd (encInstance I encI) encUnary) (encLayerState digits)
  have hInst : ComputableInPolyTime (fun p : (Instance I × ℕ) × LayerState => p.1.1)
      encOuter (encInstance I encI) := by fun_prop
  have hcw : ComputableInPolyTime (fun p : (Instance I × ℕ) × LayerState => p.1.2)
      encOuter encUnary := by fun_prop
  have hSt : ComputableInPolyTime (fun p : (Instance I × ℕ) × LayerState => p.2)
      encOuter (encLayerState digits) := by fun_prop
  have hkIn : ComputableInPolyTime
      (fun p : (Instance I × ℕ) × LayerState =>
        (C p.1.1.index).width (p.2.remaining - 1)) encOuter encUnary :=
    access.width.comp
      (ComputableInPolyTime.prod (encInstance_index_polyTime I encI hInst)
        (access.pred.comp (encLayerState_remaining_polyTime digits hSt)))
  have hCount : ComputableInPolyTime
      (fun p : (Instance I × ℕ) × LayerState =>
        2 * (C p.1.1.index).width (p.2.remaining - 1)) encOuter encUnary :=
    (const 2).unary_mul' hkIn
  have hInit : ComputableInPolyTime
      (fun p : (Instance I × ℕ) × LayerState =>
        ({ challenges := [], claim := p.2.value, ok := p.2.ok } : WordState))
      encOuter encWordState :=
    encWordState_mk_polyTime (const []) (encLayerState_value_polyTime digits hSt)
      (encLayerState_ok_polyTime digits hSt)
  have hStep' : IsOraclePPTOn (encProd encOuter encWordState) encWordState
      (fun q => sumcheckStep q.1.1.1.modulus q.1.1.2 q.2) := by
    have hPre : ComputableInPolyTime
        (fun q : ((Instance I × ℕ) × LayerState) × WordState =>
          ((q.1.1.1.modulus, q.1.1.2), q.2))
        (encProd encOuter encWordState)
        (encProd (encProd encNat encUnary) encWordState) := by
      have hp := encInstance_modulus_polyTime I encI (hInst.comp (fst encOuter encWordState))
      have hc := hcw.comp (fst encOuter encWordState)
      exact (hp.prod hc).prod (snd encOuter encWordState)
    exact sumcheckStep_ppt.preprocess hPre
  let scInv (p : (Instance I × ℕ) × LayerState) (j : ℕ) (sc : WordState) : Prop :=
    sc.challenges.length = j ∧
      (∀ v ∈ sc.challenges, (encNat v).length ≤ (encNat p.1.1.modulus).length + p.1.2 + 1) ∧
      (encNat sc.claim).length ≤ (encNat p.1.1.modulus).length +
        (encLayerState digits p.2).length + 1
  exact (IsOraclePPTOn.iterateWith_spec hCount hInit hStep' scInv
    (fun p => ⟨rfl, fun _ h => absurd h List.not_mem_nil, by
      have hvl := encLayerState_value_length_le digits p.2
      dsimp only
      omega⟩)
    (fun p j sc hj hsc next hnext => by
      simp only [sumcheckStep, WordState.advance, OracleComp.mem_supportWith_bind_iff,
        OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff,
        ProbOracleComp.support_sample] at hnext
      obtain ⟨raw, -, r, hr, _, -, rfl⟩ := hnext
      refine ⟨by simp [hsc.1], fun v hv => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact hsc.2.1 v hv
        · exact sampleModNat_support_size_le hr
      · exact (evalCoeffListMod_size_le).trans (by omega))
    (size := fun p =>
      2 * (2 * (C p.1.1.index).width (p.2.remaining - 1) *
        (2 * ((encNat p.1.1.modulus).length + p.1.2 + 1) + 1)) +
      2 * ((encNat p.1.1.modulus).length + (encLayerState digits p.2).length + 1) + 16)
    (by
      have hMod : PolyBounded (fun p => (encOuter p).length)
          (fun p => (encNat p.1.1.modulus).length) :=
        (encInstance_modulus_polyTime I encI hInst).polyBounded_length
      growth_poly)
    (fun p j sc hj hsc => by
      have hB1 := length_encList_le_mul encNat (hsc.1.le.trans hj) hsc.2.1
      have hB2 := hsc.2.2
      enc_len [Sumcheck.encWordState_apply, Sumcheck.encWordStateFields])).1

private lemma layerExec_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {digits : ℕ ↪ List Bool} (access : LayerAccess encI digits C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI digits check) :
    IsOraclePPTOn (encProd (encProd (encInstance I encI) encUnary) (encLayerState digits))
      (encLayerState digits)
      (fun pair => layerExecWith C check pair.1.1 pair.1.2 pair.2) := by
  let encOuter := encProd (encProd (encInstance I encI) encUnary) (encLayerState digits)
  have hLinePre : ComputableInPolyTime
      (fun q : ((Instance I × ℕ) × LayerState) × WordState => (q.1.1, (q.1.2, q.2)))
      (encProd encOuter encWordState)
      (encProd (encProd (encInstance I encI) encUnary)
        (encProd (encLayerState digits) encWordState)) := by
    polytime
  have hLine : IsOraclePPTOn (encProd encOuter encWordState) (encLayerState digits)
      (fun q => lineStepExecWith C check q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    ((lineStepExec_ppt access hcheck).preprocess hLinePre).congr fun _ _ oracle s =>
      congrArg (fun p => ProbOracleComp.runWith oracle p s) (by dsimp only [Function.comp_def])
  exact ((layerExec_sumcheckLoop_ppt access).bind_with
    (second := fun pair sc => lineStepExecWith C check pair.1.1 pair.1.2 pair.2 sc) hLine).congr
    fun _ _ oracle s =>
      congrArg (fun p => ProbOracleComp.runWith oracle p s) (by dsimp only [layerExecWith])

private theorem layerExecWith_point_bounds {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (a : Instance I) (cw : ℕ)
    (st next : LayerState) (h : next ∈ OracleComp.support (layerExecWith C check a cw st)) :
    next.point.length = (C a.index).width next.remaining ∧
      (∀ v ∈ next.point, (encNat v).length ≤ (encNat a.modulus).length) ∧
      (encNat next.value).length ≤ (encNat a.modulus).length + 1 := by
  simp only [layerExecWith, lineStepExecWith, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff] at h
  obtain ⟨sc, _, raw, _, t, _, _, _, _, _, rfl⟩ := h
  refine ⟨length_lineMod .., fun v hv => ?_, evalCoeffListMod_size_le⟩
  rcases Nat.eq_zero_or_pos a.modulus with hzero | hpos
  · simp only [lineMod, hzero, ↓reduceIte, List.mem_replicate] at hv
    obtain ⟨_, rfl⟩ := hv
    exact Nat.zero_le _
  · simpa only [encNat_apply, Nat.size_eq_bits_len] using
      Nat.size_le_size (mem_lineMod_lt hpos _ _ _ v hv).le

private theorem exists_time_binary_layerLoop {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2) (encProd encI encNat) encUnary)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    let E := encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat)
    let run := fun a : (Instance I × ℕ) × LayerState => (fun st => (a.1, st)) <$>
      OracleComp.iterate a.2.remaining (layerExecWith C check a.1.1 a.1.2) a.2
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn E E
      (fun a => (a.2.remaining + 1) * P (E a).length)
      run ∧ ∀ a b, b ∈ OracleComp.support (run a) → (E b).length ≤ B (E a).length := by
  let E := encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat)
  let step (a : (Instance I × ℕ) × LayerState) :=
    (fun st => (a.1, st)) <$> layerExecWith C check a.1.1 a.1.2 a.2
  have hp : IsOraclePPTOn E E step :=
    (layerExec_ppt (LayerAccess.binaryIndex hw) (fun hq _ => hcheck.preprocess hq)).pair' (fst _ _)
  have hzero : ComputableInPolyTime (fun a => decide (a.2.remaining = 0)) E encBool :=
    decide_eq' (encLayerState_remaining_polyTime encNat (snd _ _)) (const 0)
  obtain ⟨c, d, hwidth⟩ := hw.polyBounded.exists_le
  let widthCap (n : ℕ) := c * (3 * n + 2) ^ d
  let bound (n : ℕ) := 10 * (n + 1) + 2 * (widthCap n * (2 * n + 1)) + 12
  let inv (a : (Instance I × ℕ) × LayerState) (_ : ℕ) (b : (Instance I × ℕ) × LayerState) :=
    b.1 = a.1 ∧ b.2.remaining ≤ a.2.remaining ∧ (b = a ∨
      (b.2.point.length = (C a.1.1.index).width b.2.remaining ∧
      (∀ v ∈ b.2.point, (encNat v).length ≤ (encNat a.1.1.modulus).length) ∧
      (encNat b.2.value).length ≤ (encNat a.1.1.modulus).length + 1))
  obtain ⟨Q, hQ, machine, hsize⟩ := hp.oraclePhase.exists_time_iterate_to_zero
    (remaining := fun a => a.2.remaining) (size := fun a => bound (E a).length)
    (fun a h => by have hlen := congrArg List.length h; simp [E] at hlen) hzero (by
      intro a ha b hb
      obtain ⟨st, hst, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hb
      have hrem := remaining_of_mem_layerExecWith C check _ _ _ _ hst
      dsimp only
      omega) inv (fun a => ⟨rfl, le_rfl, Or.inl rfl⟩) (by
      intro a n b hn hb z hz
      obtain ⟨st, hst, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
      obtain ⟨hcap, hrem, -⟩ := hb
      have hrem' := remaining_of_mem_layerExecWith C check _ _ _ _ hst
      obtain ⟨hl, hv, hval⟩ := layerExecWith_point_bounds C check _ _ _ _ hst
      refine ⟨hcap, hrem' ▸ (Nat.sub_le _ _).trans hrem, Or.inr ?_⟩
      simpa only [← hcap] using And.intro hl (And.intro hv hval)) (by
      intro a n b hn hb
      obtain ⟨hcap, hrem, rfl | ⟨hlen, hvals, hval⟩⟩ := hb
      · dsimp only [bound]; omega
      let L := (E a).length
      have harg : (encProd (encInstance I encI) encUnary a.1).length ≤ L :=
        length_le_encProd_left _ _ a
      have hi : (encInstance I encI a.1.1).length ≤ L :=
        (length_le_encProd_left _ _ a.1).trans harg
      have hidx := (encInstance_index_length_le I encI a.1.1).trans hi
      have hmod := (encInstance_modulus_length_le I encI a.1.1).trans hi
      have hr0 := (encLayerState_remaining_length_le encNat a.2).trans
        (length_le_encProd_right (encProd (encInstance I encI) encUnary) (encLayerState encNat) a)
      have hr : (encNat b.2.remaining).length ≤ L :=
        (show (encNat b.2.remaining).length ≤ (encNat a.2.remaining).length by
          simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hrem).trans hr0
      have hwi : b.2.point.length ≤ widthCap L := by
        rw [hlen]
        have h := hwidth (a.1.1.index, b.2.remaining)
        apply h.trans
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        enc_len
      have hpt : (encNatList b.2.point).length ≤ widthCap L * (2 * L + 1) :=
        length_encList_le_mul encNat hwi fun v hv => (hvals v hv).trans hmod
      change (E b).length ≤ bound L
      enc_len [E, bound, hcap, encLayerState_apply, encLayerStateFields] at harg ⊢)
  have boundPoly : Cslib.PolynomiallyBounded bound := by dsimp [bound, widthCap]; fun_prop
  have heq (a : (Instance I × ℕ) × LayerState) :
      OracleComp.iterate a.2.remaining step a =
        (fun st => (a.1, st)) <$>
          OracleComp.iterate a.2.remaining (layerExecWith C check a.1.1 a.1.2) a.2 :=
    OracleComp.iterate_map a.2.remaining (layerExecWith C check a.1.1 a.1.2) step
      (fun st => (a.1, st)) (fun _ => rfl) a.2
  simp_rw [heq] at machine hsize
  exact ⟨fun n => Q (bound n), bound, hQ.comp boundPoly, boundPoly, machine, hsize⟩

private noncomputable def binaryPrefix {I : Type} (C : I → LayeredCircuit) (a : Instance I) :
    FunctionOracleComp Unit ((Instance I × ℕ) × LayerState) :=
  let cw := coinBits a.modulus (challengeCount (C a.index))
  if decide (minModulus (C a.index) ≤ a.modulus) then
    (fun init => ((a, cw), init)) <$> outputPrefix (C a.index) a.modulus cw a.claimedOutput
  else pure ((a, cw), ⟨0, [], 0, false⟩)

private theorem binaryPrefix_ppt {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hcount : ComputableInPolyTime (fun i => challengeCount (C i)) encI encNat)
    (hmin : ComputableInPolyTime (fun i => minModulus (C i)) encI encNat) :
    IsOraclePPTOn (encInstance I encI)
      (encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat))
      (binaryPrefix C) := by
  have hcw : ComputableInPolyTime (fun q : ℕ × ℕ => coinBits q.1 q.2)
      (encProd encNat encNat) encUnary := coinBits_pt (by fun_prop) (by fun_prop)
  have hval : ComputableInPolyTime
      (fun q : ℕ × ℕ × List ℕ × List ℕ => evalTableMLEMod q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encProd encNat (encProd encUnary (encProd encNatList encNatList))) encNat :=
    evalTableMLEMod_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hmod : IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  realize_ppt [binaryPrefix, outputPrefix]

private def binaryFinish {I : Type} (C : I → LayeredCircuit)
    (z : (Instance I × ℕ) × LayerState) : InputTableClaim :=
  let a := z.1.1
  if decide (minModulus (C a.index) ≤ a.modulus) then
    ⟨⟨a.modulus, (C a.index).width 0, z.2.point⟩, z.2.ok, z.2.value % a.modulus⟩
  else ⟨⟨0, 0, []⟩, false, 0⟩

private theorem binaryFinish_pt {I : Type} {encI : I ↪ List Bool} {C : I → LayeredCircuit}
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hmin : ComputableInPolyTime (fun i => minModulus (C i)) encI encNat) :
    ComputableInPolyTime (binaryFinish C)
      (encProd (encProd (encInstance I encI) encUnary) (encLayerState encNat))
      encInputTableClaim := by
  let args := encProd (encInstance I encI) encUnary
  have a := (fst (encInstance I encI) encUnary).comp (fst args (encLayerState encNat))
  have state := snd args (encLayerState encNat)
  have hm := encInstance_modulus_polyTime I encI a
  have hi := encInstance_index_polyTime I encI a
  have width := hw.comp (hi.prod (const 0))
  exact ite' (binary_le' (hmin.comp hi) hm) (encInputTableClaim_mk_polyTime
    (encTablePoint_mk_polyTime hm width (encLayerState_point_polyTime encNat state))
    (encLayerState_ok_polyTime encNat state)
    (binary_mod' (encLayerState_value_polyTime encNat state) hm))
    (const _)

private theorem remaining_of_mem_outputPrefix (C : LayeredCircuit) (p cw : ℕ) (vals : List ℕ)
    (init : LayerState) (hinit : init ∈ OracleComp.support (outputPrefix C p cw vals)) :
    init.remaining = C.depth := by
  simp only [outputPrefix, OracleComp.mem_supportWith_bind_iff,
    OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff,
    ProbOracleComp.support_sample] at hinit
  obtain ⟨r, -, _, -, _, -, rfl⟩ := hinit
  rfl

private theorem binaryPrefix_remaining {I : Type} (C : I → LayeredCircuit)
    (a : Instance I) (z : (Instance I × ℕ) × LayerState)
    (hz : z ∈ OracleComp.support (binaryPrefix C a)) : z.2.remaining ≤ (C a.index).depth := by
  simp only [binaryPrefix] at hz
  split at hz
  · obtain ⟨st, hst, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact (remaining_of_mem_outputPrefix _ _ _ _ st hst).le
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hz
    exact Nat.zero_le _

private theorem finalInputClaim_eq_binary {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (a : Instance I) :
    finalInputClaim C check a = (do
      let z ← binaryPrefix C a
      let last ← OracleComp.iterate z.2.remaining (layerExecWith C check z.1.1 z.1.2) z.2
      pure (binaryFinish C (z.1, last))) := by
  by_cases hg : minModulus (C a.index) ≤ a.modulus
  · simp only [finalInputClaim, runLayers, binaryPrefix, hg, decide_true, ↓reduceIte,
      outputPrefix, map_eq_pure_bind, bind_assoc, pure_bind, binaryFinish]
  · simp [binaryPrefix, binaryFinish, finalInputClaim, runLayers, hg]

private theorem exists_time_binary_finalInputClaim {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hw : ComputableInPolyTime (fun q : I × ℕ => (C q.1).width q.2)
      (encProd encI encNat) encUnary)
    (hcount : ComputableInPolyTime (fun i => challengeCount (C i)) encI encNat)
    (hmin : ComputableInPolyTime (fun i => minModulus (C i)) encI encNat)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn (encInstance I encI) encInputTableClaim
        (fun a => ((C a.index).depth + 1) * P ((encInstance I encI a).length))
        (finalInputClaim C check) ∧
      ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
        ∀ z ∈ (ProbOracleComp.runWith oracle (finalInputClaim C check a) s).support,
          (encInputTableClaim z.1).length ≤ B ((encInstance I encI a).length) := by
  let input := encInstance I encI
  let E := encProd (encProd input encUnary) (encLayerState encNat)
  let run (a : (Instance I × ℕ) × LayerState) := (fun st => (a.1, st)) <$>
    OracleComp.iterate a.2.remaining (layerExecWith C check a.1.1 a.1.2) a.2
  have hpre := binaryPrefix_ppt hd hw hcount hmin
  have hpost := binaryFinish_pt hw hmin
  obtain ⟨cPre, dPre, hpreT⟩ := hpre.oraclePhase.exists_tidy_clock
  obtain ⟨cLen, dLen, hpreL⟩ := hpre.length_le
  obtain ⟨P, B, hp, hb, hloop, hloopL⟩ := exists_time_binary_layerLoop hw hcheck
  obtain ⟨cP, dP, hP⟩ := (PolyBounded.of_polynomiallyBounded id hp).exists_le
  obtain ⟨cB, dB, hB⟩ := (PolyBounded.of_polynomiallyBounded id hb).exists_le
  obtain ⟨cPost, dPost, hpostT⟩ :=
    hpost.isOraclePPTOn (Operation := Unit) |>.oraclePhase.exists_tidy_clock
  obtain ⟨cOut, dOut, hout⟩ := hpost.polyBounded_length.exists_le
  let pre (n : ℕ) := cLen * (n + 1) ^ dLen
  let per (n : ℕ) := cP * (pre n + 1) ^ dP
  let last (n : ℕ) := cB * (pre n + 1) ^ dB
  have hfirst := hpreT.bind (prog := binaryPrefix C) (next := run) hloop
    (u := fun a => ((C a.index).depth + 1) * per (input a).length) (by
      intro a State oracle s z hz
      have hlen := hpreL a State oracle s z.2 z.1 hz
      have hrem := binaryPrefix_remaining C a z.1 (ProbOracleComp.mem_support_of_mem oracle hz)
      exact Nat.mul_le_mul (Nat.add_le_add_right hrem 1)
        ((hP _).trans (Nat.mul_le_mul_left cP
          (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dP))))
  have hlast (a : Instance I) (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z
      (hz : z ∈ (ProbOracleComp.runWith oracle (binaryPrefix C a >>= run) s).support) :
      (E z.1).length ≤ last (input a).length := by
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, hb, hz⟩ := hz
    have hlen := hpreL a State oracle s b.2 b.1 hb
    exact (hloopL b.1 z.1 (ProbOracleComp.mem_support_of_mem oracle hz)).trans
      ((hB _).trans (Nat.mul_le_mul_left cB
        (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) dB)))
  have hfinal := hfirst.bind (next := fun z => pure (binaryFinish C z)) hpostT
    (u := fun a => cPost * (last (input a).length + 1) ^ dPost) (by
      intro a State oracle s z hz
      exact Nat.mul_le_mul_left cPost
        (Nat.pow_le_pow_left (Nat.add_le_add_right (hlast a State oracle s z hz) 1) dPost))
  let time (n : ℕ) := 25 * (cPre * (n + 1) ^ dPre) + 5 * per n +
    cPost * (last n + 1) ^ dPost + 54
  let size (n : ℕ) := cOut * (last n + 1) ^ dOut
  have heq (a : Instance I) : finalInputClaim C check a =
      ((binaryPrefix C a >>= run) >>= fun z => pure (binaryFinish C z)) := by
    rw [finalInputClaim_eq_binary]
    simp only [run, map_eq_pure_bind, bind_assoc, pure_bind]
  refine ⟨time, size, by dsimp [time, per, last, pre]; fun_prop,
    by dsimp [size, last, pre]; fun_prop, ?_, ?_⟩
  · rw [funext heq]
    refine hfinal.mono fun a => ?_
    dsimp only [time, input]
    let n := (encInstance I encI a).length
    let d := (C a.index).depth
    change 5 * (5 * (cPre * (n + 1) ^ dPre) + (d + 1) * per n + 9) +
      cPost * (last n + 1) ^ dPost + 9 ≤ (d + 1) * time n
    dsimp only [time]
    nlinarith [Nat.zero_le (d *
      (25 * (cPre * (n + 1) ^ dPre) + cPost * (last n + 1) ^ dPost + 54))]
  · intro a State oracle s z hz
    rw [heq, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hz
    obtain ⟨b, hb, hz⟩ := hz
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hz
    rw [(Prod.mk.inj hz).1]
    exact (hout _).trans (Nat.mul_le_mul_left cOut <|
      Nat.pow_le_pow_left (Nat.add_le_add_right (hlast a State oracle s b hb) 1) dOut)

private lemma verifier_layerLoop_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI encUnary check) :
    IsOraclePPTOn (encProd (encProd (encInstance I encI) encNatList) encBits)
      (encLayerState encUnary)
      (fun p =>
        OracleComp.iterate (C p.1.1.index).depth
          (layerExecWith C check p.1.1
            (coinBits p.1.1.modulus (challengeCount (C p.1.1.index))))
          ({ remaining := (C p.1.1.index).depth,
             point := p.1.2,
             value := evalTableMLEMod p.1.1.modulus
               ((C p.1.1.index).width (C p.1.1.index).depth)
               p.1.1.claimedOutput p.1.2,
             ok := true } : LayerState)) := by
  let encA := encProd (encProd (encInstance I encI) encNatList) encBits
  have h1 : ComputableInPolyTime (fun p : (Instance I × List ℕ) × List Bool => p.1.1)
      encA (encInstance I encI) :=
    (fst (encInstance I encI) encNatList).comp (fst _ encBits)
  have hr : ComputableInPolyTime (fun p : (Instance I × List ℕ) × List Bool => p.1.2)
      encA encNatList :=
    (snd (encInstance I encI) encNatList).comp (fst _ encBits)
  have hIdx := encInstance_index_polyTime I encI h1
  have hP := encInstance_modulus_polyTime I encI h1
  have hOut := encInstance_claimedOutput_polyTime I encI h1
  have hd := uniform.depth_polyTime.comp hIdx
  have hkOut := uniform.width_polyTime.comp (hIdx.prod hd)
  have hcw := coinBits_pt hP (unary_to_binary.comp ((challengeCount_pt uniform).comp hIdx))
  have hval := evalTableMLEMod_pt hP hkOut hOut hr
  have hInit : ComputableInPolyTime
      (fun p : (Instance I × List ℕ) × List Bool =>
        ({ remaining := (C p.1.1.index).depth,
           point := p.1.2,
           value := evalTableMLEMod p.1.1.modulus
             ((C p.1.1.index).width (C p.1.1.index).depth)
             p.1.1.claimedOutput p.1.2,
           ok := true } : LayerState))
      encA (encLayerState encUnary) :=
    encLayerState_mk_polyTime encUnary hd hr hval (const true)
  have hStep : IsOraclePPTOn (encProd encA (encLayerState encUnary)) (encLayerState encUnary)
      (fun q => layerExecWith C check q.1.1.1 (coinBits q.1.1.1.modulus
        (challengeCount (C q.1.1.1.index))) q.2) :=
    (layerExec_ppt (LayerAccess.unary uniform) hcheck).preprocess
      (((h1.comp (fst encA (encLayerState encUnary))).prod
          (hcw.comp (fst encA (encLayerState encUnary)))).prod
        (snd encA (encLayerState encUnary)))
  obtain ⟨cW, dW, hW⟩ := uniform_width_polyBounded uniform
  let lInv (a : (Instance I × List ℕ) × List Bool) (_ : ℕ) (st : LayerState) : Prop :=
    st.remaining ≤ (C a.1.1.index).depth ∧
      st.point.length ≤ (C a.1.1.index).width st.remaining + a.1.2.length ∧
      (∀ v ∈ st.point, (encNat v).length ≤ (encA a).length + 1) ∧
      (encNat st.value).length ≤ (encA a).length + 1
  have haBounds : ∀ a : (Instance I × List ℕ) × List Bool,
      (encI a.1.1.index).length ≤ (encA a).length ∧
      (encNat a.1.1.modulus).length ≤ (encA a).length ∧
      a.1.2.length ≤ (encA a).length ∧
      (∀ v ∈ a.1.2, (encNat v).length ≤ (encA a).length) := by
    intro a
    have hPair : (encProd (encInstance I encI) encNatList a.1).length ≤ (encA a).length :=
      length_le_encProd_left _ _ a
    have hInst : (encInstance I encI a.1.1).length ≤ (encA a).length :=
      (length_le_encProd_left _ _ a.1).trans hPair
    have hList : (encNatList a.1.2).length ≤ (encA a).length :=
      (length_le_encProd_right _ _ a.1).trans hPair
    refine ⟨(encInstance_index_length_le I encI a.1.1).trans hInst,
      (encInstance_modulus_length_le I encI a.1.1).trans hInst,
      (length_le_length_encList encNat a.1.2).trans hList, fun v hv => ?_⟩
    exact (length_le_encList_of_mem encNat hv).trans hList
  exact (IsOraclePPTOn.iterateWith_spec hd hInit hStep lInv
    (fun a => ⟨le_rfl, Nat.le_add_left _ _,
      fun v hv => ((haBounds a).2.2.2 v hv).trans (Nat.le_succ _), by
        have hMod := (haBounds a).2.1
        have hSz := evalTableMLEMod_size_le (p := a.1.1.modulus)
          (k := (C a.1.1.index).width (C a.1.1.index).depth)
          (vals := a.1.1.claimedOutput) (r := a.1.2)
        dsimp only
        exact hSz.trans (by omega)⟩)
    (fun a _ st _ hst next hnext => by
      have hr := remaining_of_mem_layerExecWith C check _ _ st next hnext
      obtain ⟨hl, hv, hval⟩ := layerExecWith_point_bounds C check _ _ st next hnext
      have hm := (haBounds a).2.1
      exact ⟨hr ▸ (Nat.sub_le _ _).trans hst.1, hl ▸ Nat.le_add_right _ _,
        fun v h => (hv v h).trans (by omega), hval.trans (by omega)⟩)
    (size := fun a =>
      2 * (C a.1.1.index).depth +
        2 * ((cW * ((encA a).length + 1) ^ dW + (encA a).length) *
          (2 * ((encA a).length + 1) + 1)) +
        2 * ((encA a).length + 1) + 16)
    (by growth_poly)
    (fun a stepIdx st _ hst => by
      obtain ⟨hIdx, _, hrLen, _⟩ := haBounds a
      have hwLe : st.point.length ≤ cW * ((encA a).length + 1) ^ dW + (encA a).length := by
        have hW' := (hW a.1.1.index st.remaining hst.1).trans
          (Nat.mul_le_mul_left cW (Nat.pow_le_pow_left (Nat.add_le_add_right hIdx 1) dW))
        have hpLen := hst.2.1
        omega
      have hptLen : (encNatList st.point).length ≤
          (cW * ((encA a).length + 1) ^ dW + (encA a).length) * (2 * ((encA a).length + 1) + 1) :=
        length_encList_le_mul encNat hwLe hst.2.2.1
      have hremLen : st.remaining ≤ (C a.1.1.index).depth := hst.1
      have hvalLen := hst.2.2.2
      enc_len [encLayerState_apply, encLayerStateFields])).1

private def inputTableBudget (e d : ℕ) (x : List ℕ × InputTableClaim) : ℕ :=
  ((encInputTableClaim x.2).length + 1) ^ e +
    ((encNatList x.1).length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d

private theorem inputTableClaim_inO :
    ∃ e d, ComputableInO (fun x : List ℕ × InputTableClaim => x.2.accepts x.1)
      (encProd encNatList encInputTableClaim) encBool (inputTableBudget e d)
        (inputTableBudget e d) := by
  open ComputableInO in
  obtain ⟨e, d, hev⟩ := exists_computableInO_evalTableMLEMod
  have hq := ComputableInO.snd encNatList encInputTableClaim
  have hxs := ComputableInO.fst encNatList encInputTableClaim
  have hval := hev.comp ((encInputTableClaim_evaluation_inO.comp_linear hq).prod hxs)
  have hcmp := ComputableInO.and' (encInputTableClaim_ok_inO.comp_linear hq)
    (ComputableInO.eq' hval (encInputTableClaim_value_inO.comp_linear hq))
  refine ⟨e + 2, d, hcmp.mono 24 ?_ ?_⟩ <;> rintro ⟨xs, q⟩
  all_goals
    let n := (encNatList xs).length
    let w := (encInputTableClaim q).length
    let s := (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d
    let big := (w + 1) ^ (e + 2)
    have he : ((encTablePoint q.evaluation).length + 1) ^ e ≤ big :=
      (Nat.pow_le_pow_left (Nat.add_le_add_right (encInputTableClaim_evaluation_length_le q) 1)
        e).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
    have hs : 1 ≤ s := Nat.one_le_pow _ _ (by omega)
    have hn : n + 1 ≤ (n + 1) * s := Nat.le_mul_of_pos_right _ hs
    have hs' : s ≤ (n + 1) * s := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    have hsq : (w + 1) ^ 2 ≤ big :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hw : w + 1 ≤ big := Nat.le_self_pow (by omega) _
    have hv := encInputTableClaim_value_length_le q
    have hp := (encTablePoint_modulus_length_le q.evaluation).trans
      (encInputTableClaim_evaluation_length_le q)
    have hv' := (evalTableMLEMod_size_le (p := q.evaluation.modulus) (k := q.evaluation.width)
      (vals := xs) (r := q.evaluation.point)).trans (Nat.add_le_add_right hp 1)
    have heqlen : ((encNat (evalTableMLEMod q.evaluation.modulus q.evaluation.width xs
          q.evaluation.point)).length + 1) *
        ((encNat (evalTableMLEMod q.evaluation.modulus q.evaluation.width xs
          q.evaluation.point)).length + (encNat q.value).length + 1) ≤ 4 * big := by
      calc
        _ ≤ (w + 2) * (2 * w + 2) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ 4 * (w + 1) ^ 2 := by nlinarith
        _ ≤ 4 * big := Nat.mul_le_mul_left _ hsq
    enc_len [Function.comp_apply, inputTableBudget, big, w, n, s] at *

private theorem finalInputClaim_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI encUnary check) :
    IsOraclePPTOn (encInstance I encI) encInputTableClaim (finalInputClaim C check) := by
  have hM := challengeCount_pt uniform
  have hMin := minModulus_pt uniform
  have hd := uniform.depth_polyTime
  have hw := uniform.width_polyTime
  have hcw : ComputableInPolyTime (fun q : ℕ × ℕ => coinBits q.1 q.2)
      (encProd encNat encUnary) encUnary :=
    coinBits_pt (by fun_prop) (unary_to_binary.comp (by fun_prop))
  have hmod : IsPPTOn (encProd encUnary encNat) encNat (fun q => sampleModNat q.1 q.2) :=
    isPPTOn_sampleModNat (by fun_prop) (by fun_prop)
  have hloop := verifier_layerLoop_ppt uniform hcheck
  unfold finalInputClaim runLayers
  simp only [outputPrefix, bind_assoc, pure_bind]
  realize_ppt

private theorem verifierWithLineCheck_ppt {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : LineCheckPPT encI encUnary check) :
    IsOraclePPTOn (encInstance I encI) encBool (verifierWithLineCheck C check) := by
  let input := encInstance I encI
  have hstrip : ComputableInPolyTime (fun inst : Instance I => { inst with input := [] })
      input input := encInstance_mk_polyTime I encI
    (encInstance_index_polyTime I encI id') (encInstance_modulus_polyTime I encI id')
    (const []) (encInstance_claimedOutput_polyTime I encI id')
  have hresult := (finalInputClaim_ppt uniform hcheck).preprocess hstrip
  have hx := encInstance_input_polyTime I encI (fst input encInputTableClaim)
  have hq := snd input encInputTableClaim
  have he := encInputTableClaim_evaluation_polyTime hq
  have hpost : ComputableInPolyTime
      (fun p : Instance I × InputTableClaim => p.2.accepts p.1.input)
      (encProd input encInputTableClaim) encBool :=
    bool_and.comp ((encInputTableClaim_ok_polyTime hq).prod (decide_eq'
      (evalTableMLEMod_pt (encTablePoint_modulus_polyTime he) (encTablePoint_width_polyTime he)
        hx (encTablePoint_point_polyTime he)) (encInputTableClaim_value_polyTime hq)))
  rw [show verifierWithLineCheck C check = _ from
    funext (verifierWithLineCheck_eq_finalInputClaim C check)]
  exact hresult.map_with (f := fun a q => q.accepts a.input) hpost

private theorem finalInputClaim_parameters {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (q : InputTableClaim)
    (hq : q ∈ OracleComp.support (finalInputClaim C check inst)) :
    q.evaluation.width ≤ (C inst.index).width 0 ∧ q.evaluation.modulus ≤ inst.modulus := by
  simp only [finalInputClaim, runLayers] at hq
  split at hq
  · simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.mem_supportWith_map_iff] at hq
    obtain ⟨_, _, _, _, rfl⟩ := hq
    exact ⟨le_rfl, le_rfl⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hq
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem exists_time_with_inputTable {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} {check : LineEquation I → FunctionOracleComp Unit Bool}
    (rounds : I → ℕ) {per size : ℕ → ℕ} (hper : Cslib.PolynomiallyBounded per)
    (hsize : Cslib.PolynomiallyBounded size)
    (hp : ComputesTidilyInTimeOn (encInstance I encI) encInputTableClaim
      (fun a => (rounds a.index + 1) * per ((encInstance I encI a).length))
      (finalInputClaim C check))
    (hlen : ∀ a (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s,
      ∀ z ∈ (ProbOracleComp.runWith oracle (finalInputClaim C check a) s).support,
        (encInputTableClaim z.1).length ≤ size ((encInstance I encI a).length)) :
    ∃ (P : ℕ → ℕ) (c d : ℕ), Cslib.PolynomiallyBounded P ∧
      ComputesOracleInTimeOn (encInstance I encI) encBool
        (fun a => (rounds a.index + 1) * P (a.controlLength encI) +
          c * ((encNatList a.input).length + 1) * ((C a.index).width 0 + a.modulus.log2 + 8) ^ d)
        (verifierWithLineCheck C check) := by
  let input := encInstance I encI
  let strip (a : Instance I) := { a with input := [] }
  let K (a : Instance I) := (input (strip a)).length
  let N (a : Instance I) := (encNatList a.input).length
  let F (a : Instance I) := (C a.index).width 0 + a.modulus.log2 + 8
  have hK (a : Instance I) : K a = a.controlLength encI := by
    simp [K, input, strip, encInstance_apply, encInstanceFields, Instance.controlLength]; omega
  have hfull (a : Instance I) : (input a).length = K a + 2 * N a := by
    rw [hK]
    simp [input, N, encInstance_apply, encInstanceFields, Instance.controlLength]; omega
  obtain ⟨e, d, hpost⟩ := inputTableClaim_inO
  let upper (m : ℕ) := (size m + 1) ^ e
  let finish (a : Instance I) := upper (K a) + (N a + 1) * F a ^ d
  have hs : ComputableInO strip input input (fun a => (input a).length)
      (fun a => (input a).length) := by
    let h := encInstance_mk_inO I encI (encInstance_index_inO I encI)
      (encInstance_modulus_inO I encI) (ComputableInO.constZero ([] : List ℕ))
      (encInstance_claimedOutput_inO I encI)
    exact h.mono 4 (fun _ => by dsimp [input]; omega) (fun _ => by dsimp [input]; omega)
  have hkeep := ComputableInO.delimit' ((encInstance_input_inO I encI).of_enc_eq
    (g := fun a => encNatList a.input) fun _ => rfl)
  obtain ⟨c, hops, k, Q, hq, M, hM⟩ := hp.map_with_retained (keep := Instance.input)
    (frame := encNatList) (post := fun x => x.2.accepts x.1) hs hkeep hpost
    (finish := finish) (by
      intro a State oracle s z hz
      have hlen := hlen (strip a) State oracle s z hz
      have ⟨hw', hp'⟩ := finalInputClaim_parameters C check (strip a) z.1
        (ProbOracleComp.mem_support_of_mem oracle hz)
      have hparam : z.1.evaluation.width + z.1.evaluation.modulus.log2 + 8 ≤ F a := by
        apply Nat.add_le_add_right (Nat.add_le_add hw' ?_)
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hp'
      have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) e
      have h2 := Nat.mul_le_mul_left (N a + 1) (Nat.pow_le_pow_left hparam d)
      exact Nat.add_le_add h1 h2)
  have hm : ComputesOracleInTimeOn input encBool
      (fun a => c * ((input a).length + (rounds a.index + 1) * per (K a) + finish a + 1))
      (fun a => (fun b => b.accepts a.input) <$> finalInputClaim C check (strip a)) :=
    ⟨hops, k, Q, hq, M, fun a State oracle s =>
      ⟨((hM a).runOracle oracle s).symm,
        ((hM a) []).halted oracle s (M.initialConfig (input a))
          (Turing.Cfg.init_eq_wordsCfg M.initial (input a)) (fun _ => rfl)⟩⟩
  let P (m : ℕ) := c * (m + per m + upper m + 1)
  have hpoly : Cslib.PolynomiallyBounded P := by dsimp [P, upper]; fun_prop
  refine ⟨P, 3 * c, d, hpoly, (hm.mono fun a => ?_).congr ?_⟩
  · have hstep : 1 ≤ F a ^ d := Nat.one_le_pow _ _ (by dsimp [F]; omega)
    have hn := Nat.le_mul_of_pos_right (N a + 1) hstep
    change c * ((input a).length + (rounds a.index + 1) * per (K a) + finish a + 1) ≤
      (rounds a.index + 1) * P _ + 3 * c * (N a + 1) * F a ^ d
    rw [← hK, hfull]
    dsimp only [P, finish]
    rw [Nat.mul_assoc (3 * c)]
    nlinarith [Nat.mul_le_mul_left c hn, Nat.zero_le (rounds a.index * c * (K a + upper (K a) + 1))]
  · intro a State oracle s
    rw [verifierWithLineCheck_eq_finalInputClaim C check]

/-- A strict word machine runs the full GKR verifier in time polynomial in the encoded family
index, modulus and claimed output, plus a cost linear in the input-table bit length. The
per-bit factor is polynomial in the gate-address width and binary modulus length. Arbitrary
natural representatives are charged by their actual encoded lengths. -/
theorem exists_time_verifierWithLineCheck {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    {check : LineEquation I → FunctionOracleComp Unit Bool}
    (hcheck : IsOraclePPTOn (encLineEquation I encI) encBool check) :
    ∃ (P : ℕ → ℕ) (c d : ℕ), Cslib.PolynomiallyBounded P ∧
      ComputesOracleInTimeOn (encInstance I encI) encBool
        (fun a => P (a.controlLength encI) +
          c * ((encNatList a.input).length + 1) * ((C a.index).width 0 + a.modulus.log2 + 8) ^ d)
        (verifierWithLineCheck C check) := by
  have hp := finalInputClaim_ppt hu (check := check) (fun hq _ => hcheck.preprocess hq)
  obtain ⟨c, d, hc⟩ := hp.oraclePhase.exists_tidy_clock
  obtain ⟨k, e, hl⟩ := hp.length_le
  simpa only [Nat.zero_add, one_mul] using exists_time_with_inputTable (fun _ => 0)
    (per := fun n => c * (n + 1) ^ d) (size := fun n => k * (n + 1) ^ e)
    (by fun_prop) (by fun_prop) (by simpa only [Nat.zero_add, one_mul] using hc)
    (fun a State oracle s z hz => hl a State oracle s z.2 z.1 hz)

/-- A uniform Boolean wiring family admits a per-line checker for which the entire GKR
word verifier, including all layer iterations and both table evaluations, has a strict
polynomial clock in the encoded instance. A false line check has depth-dependent error. -/
theorem exists_isOraclePPTOn_verifierWithLineCheck {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (uniform : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance I encI) encBool (verifierWithLineCheck C check) ∧
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ q, q.Correct C → ∃ P, acceptProb (check q) P = 1) ∧
      ∀ q, ¬ q.Correct C → ∀ P, acceptProb (check q) P ≤
        (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹ := by
  obtain ⟨check, hcheck, hcomplete, hsound⟩ := exists_delegatedLineVerifier uniform
  have hcall : LineCheckPPT encI encUnary check := fun hq _ => hcheck.preprocess hq
  exact ⟨check, verifierWithLineCheck_ppt uniform hcall,
    hcheck, hcomplete, hsound⟩

end Runtime

/-! ### Error accumulated by delegated line checks -/

private theorem runWith_iterate_congr {State A : Type}
    (respond₁ respond₂ : Unit × List Bool → StateT State PMF (List Bool))
    (f g : A → FunctionOracleComp Unit A)
    (h : ∀ a s, ProbOracleComp.runWith respond₁ (f a) s = ProbOracleComp.runWith respond₂ (g a) s)
    (m : ℕ) (a : A) (s : State) :
    ProbOracleComp.runWith respond₁ (OracleComp.iterate m f a) s =
      ProbOracleComp.runWith respond₂ (OracleComp.iterate m g a) s := by
  induction m generalizing a s with
  | zero => rfl
  | succ m ih =>
    simp only [OracleComp.iterate_succ_bind, ProbOracleComp.runWith_bind, h, ih]

private theorem runWith_verifierWithLineCheck_congr {I State : Type} (C : I → LayeredCircuit)
    (f g : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (r₁ r₂ : Unit × List Bool → StateT State PMF (List Bool))
    (hn : ∀ (n : ℕ) (s : State), r₁ ((), encNat n) s = r₂ ((), encNat n) s)
    (hl : ∀ (ns : List ℕ) (s : State), r₁ ((), encNatList ns) s = r₂ ((), encNatList ns) s)
    (hc : ∀ q s, ProbOracleComp.runWith r₁ (f q) s = ProbOracleComp.runWith r₂ (g q) s)
    (s : State) :
    ProbOracleComp.runWith r₁ (verifierWithLineCheck C f inst) s =
      ProbOracleComp.runWith r₂ (verifierWithLineCheck C g inst) s := by
  have hnil : ∀ s, r₁ ((), []) s = r₂ ((), []) s := hn 0
  have hsc (cw : ℕ) (st : WordState) (s' : State) :
      ProbOracleComp.runWith r₁ (sumcheckStep inst.modulus cw st) s' =
        ProbOracleComp.runWith r₂ (sumcheckStep inst.modulus cw st) s' := by
    simp only [sumcheckStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hnil, hn,
      ProbOracleComp.runWith_pure]
  have hstep (cw : ℕ) (st : LayerState) (s' : State) :
      ProbOracleComp.runWith r₁ (layerExecWith C f inst cw st) s' =
        ProbOracleComp.runWith r₂ (layerExecWith C g inst cw st) s' := by
    simp only [layerExecWith, ProbOracleComp.runWith_bind,
      runWith_iterate_congr r₁ r₂ _ _ (hsc cw), lineStepExecWith, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, hnil, hn, ProbOracleComp.runWith_sample, hc]
  simp only [verifierWithLineCheck, runLayers]
  split
  · simp only [outputPrefix, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, hl,
      runWith_iterate_congr r₁ r₂ _ _ (hstep _)]
  · rfl

/-- Replacing the line subprotocol by one with a nearby joint law adds at most one copy of its
error per circuit layer. The premise controls the full prover state after each call. -/
private theorem closeTo_run_verifierWithLineCheck {I : Type} (C : I → LayeredCircuit)
    (check actual : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (P : Complexity.Prover Unit) {δ : ℝ≥0∞}
    (hcheck : ∀ q, q.index = inst.index → ∀ s : P.State,
      CloseTo (P.run (check q) s) (P.run (actual q) s) δ) :
    CloseTo (P.run (verifierWithLineCheck C check inst) P.init)
      (P.run (verifierWithLineCheck C actual inst) P.init) ((C inst.index).depth * δ) := by
  have hline (cw : ℕ) (st : LayerState) (sc : WordState) (s : P.State) :
      CloseTo (P.run (lineStepExecWith C check inst cw st sc) s)
        (P.run (lineStepExecWith C actual inst cw st sc) s) δ := by
    simp only [Complexity.Prover.run, lineStepExecWith, ProbOracleComp.runWith_bind]
    apply CloseTo.bind_right
    intro a _
    apply CloseTo.bind_right
    intro r _
    apply CloseTo.bind_right
    intro b _
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
    exact (hcheck _ rfl _).map _
  have hlayer (cw : ℕ) (st : LayerState) (s : P.State) :
      CloseTo (P.run (layerExecWith C check inst cw st) s)
        (P.run (layerExecWith C actual inst cw st) s) δ := by
    simp only [Complexity.Prover.run, layerExecWith, ProbOracleComp.runWith_bind]
    exact CloseTo.bind_right _ (fun a _ => hline _ _ _ _)
  have hloop (cw m : ℕ) (st : LayerState) (s : P.State) :
      CloseTo (P.run (OracleComp.iterate m (layerExecWith C check inst cw) st) s)
        (P.run (OracleComp.iterate m (layerExecWith C actual inst cw) st) s) (m * δ) := by
    induction m generalizing st s with
    | zero => simpa only [OracleComp.iterate_zero, Nat.cast_zero, zero_mul] using CloseTo.refl _
    | succ m ih =>
      simp only [OracleComp.iterate_succ_bind, Complexity.Prover.run, ProbOracleComp.runWith_bind,
        Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
      exact (hlayer cw st s).bind (fun a _ => ih a.1 a.2)
  by_cases h : minModulus (C inst.index) ≤ inst.modulus
  · simp only [verifierWithLineCheck, runLayers, decide_eq_true h, ↓reduceIte,
      Complexity.Prover.run, ProbOracleComp.runWith_bind]
    apply CloseTo.bind_right
    intro a _
    rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_map]
    exact (hloop _ _ _ _).map _
  · simp only [verifierWithLineCheck, runLayers, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono bot_le

open Classical in
/-- Guard a delegated answer by its mathematical line equation and retain the entire subprotocol
interaction. A delegated acceptance of a false equation is the only way the result can change. -/
private noncomputable def LineEquation.guardCheck {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (q : LineEquation I) :
    FunctionOracleComp Unit Bool :=
  (fun ok => ok && decide (q.Correct C)) <$> check q

/-- Soundness cost of all delegated line tests in the native GKR loop. The comparison verifier
communicates with the same stateful prover and guards each returned bit by the exact equation.
The original acceptance probability is at most one percent above the guarded one. -/
private theorem acceptProb_verifierWithLineCheck_le_guarded {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (hsound : ∀ q, ¬ q.Correct C → ∀ P, acceptProb (check q) P ≤
      (100 * max 1 ((C q.index).depth) : ℝ≥0∞)⁻¹)
    (inst : Instance I) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck C check inst) P ≤
      acceptProb (verifierWithLineCheck C (LineEquation.guardCheck C check) inst) P + 1 / 100 := by
  classical
  let d := (C inst.index).depth
  let δ : ℝ≥0∞ := (100 * max 1 d : ℝ≥0∞)⁻¹
  have hloc (q : LineEquation I) (hq : q.index = inst.index) (s : P.State) :
      CloseTo (P.run (check q) s) (P.run (LineEquation.guardCheck C check q) s) δ := by
    by_cases heq : q.Correct C
    · simpa only [LineEquation.guardCheck, heq, decide_true, Bool.and_true, id_map'] using
        (CloseTo.refl (P.run (check q) s)).mono bot_le
    · let μ := P.run (check q) s
      have hb : μ.toOuterMeasure {a | a.1 = true} ≤ δ := by
        have h := hsound q heq {P with init := s}
        simpa only [acceptProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
          Set.preimage, Set.mem_singleton_iff, hq, δ, d, μ, Complexity.Prover.run] using h
      intro event
      simp only [LineEquation.guardCheck, heq, decide_false, Bool.and_false,
        Complexity.Prover.run, ProbOracleComp.runWith_map, PMF.toOuterMeasure_map_apply]
      let keep (a : Bool × P.State) := (false, a.2)
      change μ.toOuterMeasure event ≤ μ.toOuterMeasure (keep ⁻¹' event) + δ
      have hsub : event ⊆ (keep ⁻¹' event) ∪ {a | a.1 = true} := by
        rintro ⟨b, s'⟩ h
        cases b
        · exact Or.inl h
        · exact Or.inr rfl
      exact (MeasureTheory.measure_mono hsub).trans
        ((MeasureTheory.measure_union_le _ _).trans (add_le_add_right hb _))
  have h := (closeTo_run_verifierWithLineCheck C check _ inst P hloc).map Prod.fst {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at h
  refine h.trans (add_le_add_right ?_ _)
  have hd : (d : ℝ≥0∞) ≤ max 1 d := by exact_mod_cast le_max_right 1 d
  calc (d : ℝ≥0∞) * δ ≤ ((max 1 d : ℕ) : ℝ≥0∞) * δ := by gcongr
    _ = 1 / 100 := by
      dsimp only [δ]
      rw [ENNReal.mul_inv (by norm_num) (by norm_num), mul_comm (100 : ℝ≥0∞)⁻¹, ← mul_assoc,
        ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul, one_div]

open Classical in
private theorem guarded_layer_le_exact {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (cw : ℕ) (st : LayerState) (P : Complexity.Prover Unit) (s : P.State)
    (G : Set LayerState) (hG : ∀ r ∈ G, r.ok = true) :
    (P.run (layerExecWith C (LineEquation.guardCheck C check) inst cw st) s).toOuterMeasure
        {r | r.1 ∈ G} ≤
      (P.run (layerExecWith C (fun q => pure (decide (q.Correct C))) inst cw st) s).toOuterMeasure
        {r | r.1 ∈ G} := by
  have hfinish (q : LineEquation I) (next : Bool → LayerState) (hf : (next false).ok = false)
      (s' : P.State) :
      (P.run (next <$> LineEquation.guardCheck C check q) s').toOuterMeasure {r | r.1 ∈ G} ≤
        (P.run (next <$> (pure (decide (q.Correct C)) : FunctionOracleComp Unit Bool))
          s').toOuterMeasure
          {r | r.1 ∈ G} := by
    have hno : next false ∉ G := fun h => Bool.noConfusion (hf.symm.trans (hG _ h))
    simp only [LineEquation.guardCheck, Complexity.Prover.run_eq_runWith,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_pure_apply]
    by_cases hgood : next (decide (q.Correct C)) ∈ G
    · simpa [hgood, Complexity.Prover.run_eq_runWith] using
        Probability.PMF.toOuterMeasure_le_one (P.run (check q) s')
        ((Prod.map (fun ok => ok && decide (q.Correct C)) id) ⁻¹'
          (Prod.map next id) ⁻¹' {r : LayerState × P.State | r.1 ∈ G})
    · have hnone : ((Prod.map (fun ok => ok && decide (q.Correct C)) id) ⁻¹'
          (Prod.map next id) ⁻¹' {r : LayerState × P.State | r.1 ∈ G}) = ∅ := by
        ext ⟨b, u⟩
        cases b <;> simp [hno, hgood]
      rw [hnone]
      simp [hgood]
  simp only [Complexity.Prover.run, layerExecWith, ProbOracleComp.runWith_bind,
    PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
  simp only [lineStepExecWith, ProbOracleComp.runWith_bind, PMF.toOuterMeasure_bind_apply]
  refine tsum_le_tsum fun raw => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun t => mul_le_mul_of_nonneg_left ?_ zero_le
  refine tsum_le_tsum fun ack => mul_le_mul_of_nonneg_left ?_ zero_le
  exact hfinish _ _ (Bool.and_false _) _

/-! ### Word-level bridge, exact simulation, soundness, and completeness -/

section Correctness

/-- Decode a truncated bit word into a univariate polynomial over `ZMod p` of degree at most `D`. -/
private noncomputable def decodePoly (p : ℕ) [Fact p.Prime] (D : ℕ) (word : List Bool) :
    Polynomial (ZMod p) :=
  Polynomial.ofCoeffList ((decodeResidues p D word).map Nat.cast)

/-- Encode the coefficients `X^0, …, X^D` of a polynomial over `ZMod p` as fixed-width big-endian
binary residues. -/
private noncomputable def encodePoly (p : ℕ) [Fact p.Prime] (D : ℕ) (g : Polynomial (ZMod p)) :
    List Bool :=
  encodeResidues p ((g.coeffsBelow (D + 1)).map ZMod.val)

/-- Word-level prover codec for univariate polynomials of degree at most `D` over `ZMod p`. -/
private noncomputable def polyProverCodec (p : ℕ) [Fact p.Prime] (D : ℕ) :
    ProverCodec (Polynomial (ZMod p)) :=
  ProverCodec.ofTotal (encodePoly p D) (decodePoly p D) 0 (polyLimit p D)

/-- Challenge codec for single field elements in `ZMod p` represented as binary naturals. -/
private noncomputable def fieldChallengeCodec (p : ℕ) : ChallengeCodec (ZMod p) where
  encode x := encNat x.val
  decode w := (Decoder.nat.decode w : ZMod p)

/-- Challenge codec for output-layer vectors `Fin k → ZMod p` represented as `encNatList`. -/
private noncomputable def vecChallengeCodec (p k : ℕ) : ChallengeCodec (Fin k → ZMod p) where
  encode v := encNatList (List.ofFn fun j => (v j).val)
  decode w := vecOfList p k ((Decoder.list Decoder.nat).decode w)

private theorem fieldChallengeCodec_lawful {p : ℕ} [NeZero p] :
    (fieldChallengeCodec p).Lawful := by
  intro x
  change ((Decoder.nat.decode (encNat x.val) : ℕ) : ZMod p) = x
  rw [Decoder.nat.decode_enc, ZMod.natCast_zmod_val]

private theorem vecChallengeCodec_lawful {p k : ℕ} [NeZero p] :
    (vecChallengeCodec p k).Lawful := by
  intro v
  have hdec : (Decoder.list Decoder.nat).decode
      (encNatList (List.ofFn fun j : Fin k => (v j).val)) =
      List.ofFn (fun j : Fin k => (v j).val) :=
    (Decoder.list Decoder.nat).decode_enc _
  change vecOfList p k ((Decoder.list Decoder.nat).decode
      (encNatList (List.ofFn fun j : Fin k => (v j).val))) = v
  rw [hdec, vecOfList_ofFn]

private theorem natDegree_decodePoly_le {p : ℕ} [Fact p.Prime] (D : ℕ) (word : List Bool) :
    (decodePoly p D word).natDegree ≤ D := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  refine (Polynomial.natDegree_ofCoeffList_le _).trans ?_
  rw [List.length_map, length_decodeResidues hp]
  omega

private theorem eval_decodePoly {p : ℕ} [Fact p.Prime] (D : ℕ) (word : List Bool) (z : ℕ) :
    (decodePoly p D word).eval (z : ZMod p) =
      ((evalCoeffListMod p z (decodeResidues p D word) : ℕ) : ZMod p) := by
  rw [decodePoly, Polynomial.natCast_evalCoeffListMod]

private theorem decodePoly_take_encodePoly {p : ℕ} [Fact p.Prime] {D : ℕ}
    {g : Polynomial (ZMod p)} (hdeg : g.natDegree ≤ D) :
    decodePoly p D ((encodePoly p D g).take (polyLimit p D)) = g := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  have hl : ∀ a ∈ (g.coeffsBelow (D + 1)).map ZMod.val, a < p := by
    rintro a ha
    rw [List.mem_map] at ha
    obtain ⟨c, _, rfl⟩ := ha
    exact ZMod.val_lt c
  have hlen : ((g.coeffsBelow (D + 1)).map ZMod.val).length ≤ D + 1 := by
    simp
  rw [encodePoly, decodePoly, decodeResidues_encodeResidues hp D hl hlen, List.map_map]
  have hmap : ((List.range (D + 1)).map
      (Nat.cast ∘ fun i => ((g.coeffsBelow (D + 1)).map ZMod.val).getD i 0)) =
      g.coeffsBelow (D + 1) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    have hi'' : i < D + 1 := by simpa using hi
    simp only [Function.comp_apply, List.getElem_map, List.getElem_range,
      List.getD_eq_getElem?_getD, List.getElem?_map, Polynomial.coeffsBelow,
      List.getElem?_range hi'', Option.map_some, Option.getD_some, ZMod.natCast_zmod_val]
  rw [hmap]
  exact Polynomial.ofCoeffList_coeffsBelow (by omega)

/-- Concatenate round codecs along two sequential protocol specifications. -/
private def roundCodecsAppend :
    (s₁ : Spec) → {s₂ : Spec} → RoundCodecs s₁ → RoundCodecs s₂ → RoundCodecs (s₁ ++ s₂)
  | [], _, (), cs₂ => cs₂
  | .prover _ _ :: s₁, _, (c, cs₁), cs₂ => (c, roundCodecsAppend s₁ cs₁ cs₂)
  | .verifier _ :: s₁, _, (c, cs₁), cs₂ => (c, roundCodecsAppend s₁ cs₁ cs₂)

/-- Word codecs for `k` sumcheck rounds of degree `2` over `ZMod p`. -/
private noncomputable def sumcheckCodecs (p : ℕ) [Fact p.Prime] :
    (k : ℕ) → RoundCodecs (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
  | 0 => ()
  | k + 1 => roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ())

/-- Challenge samplers for `k` sumcheck rounds drawing from `Nat.cast <$> sampleModNat ℓ p`. -/
private noncomputable def sumcheckSamplersApprox (p ℓ : ℕ) [Fact p.Prime] :
    (k : ℕ) → PerChallenge ProbComp (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
  | 0 => ()
  | k + 1 => PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (Sumcheck.roundSpec (ZMod p))
      (sumcheckSamplersApprox p ℓ k) (Nat.cast <$> sampleModNat ℓ p, ())

/-- Word codecs for layer `i`: `2 * width i` degree-`2` sumcheck rounds plus the degree-`width i`
line step. -/
private noncomputable def layerCodecs (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] (i : ℕ) :
    RoundCodecs (C.layerSpec (F := ZMod p) i) :=
  roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars i))
    (sumcheckCodecs p (C.sumcheckVars i))
    (polyProverCodec p (C.width i), fieldChallengeCodec p, ())

/-- Approximate challenge samplers for layer `i`. -/
private noncomputable def layerSamplersApprox (C : LayeredCircuit) (p ℓ : ℕ) [Fact p.Prime]
    (i : ℕ) : PerChallenge ProbComp (C.layerSpec (F := ZMod p) i) :=
  PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars i))
    (Sumcheck.roundSpec (ZMod p))
    (sumcheckSamplersApprox p ℓ (C.sumcheckVars i))
    (Nat.cast <$> sampleModNat ℓ p, ())

/-- Word codecs for `C.descendSpec m`. -/
private noncomputable def descendCodecs (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] :
    (m : ℕ) → RoundCodecs (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => roundCodecsAppend (C.layerSpec (F := ZMod p) m)
      (layerCodecs C p m) (descendCodecs C p m)

/-- Approximate challenge samplers for `C.descendSpec m`. -/
private noncomputable def descendSamplersApprox (C : LayeredCircuit) (p ℓ : ℕ) [Fact p.Prime] :
    (m : ℕ) → PerChallenge ProbComp (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => PerChallenge.append (C.layerSpec (F := ZMod p) m) (C.descendSpec (F := ZMod p) m)
      (layerSamplersApprox C p ℓ m) (descendSamplersApprox C p ℓ m)

/-- Word codecs for the full GKR protocol `C.outputSpec ++ C.descendSpec C.depth`. -/
private noncomputable def gkrCodecs (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] :
    RoundCodecs (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) :=
  roundCodecsAppend (C.outputSpec (F := ZMod p))
    (vecChallengeCodec p (C.width C.depth), ()) (descendCodecs C p C.depth)

/-- Approximate challenge samplers for the full GKR protocol. -/
private noncomputable def gkrSamplers (C : LayeredCircuit) (p ℓ : ℕ) [Fact p.Prime] :
    PerChallenge ProbComp (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) :=
  PerChallenge.append (C.outputSpec (F := ZMod p)) (C.descendSpec (F := ZMod p) C.depth)
    (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat ℓ p), ())
    (descendSamplersApprox C p ℓ C.depth)

private theorem runWordRounds_append :
    ∀ (s₁ : Spec) {s₂ : Spec} (c₁ : RoundCodecs s₁) (c₂ : RoundCodecs s₂)
      (smp₁ : PerChallenge ProbComp s₁) (smp₂ : PerChallenge ProbComp s₂),
      runWordRounds (s₁ ++ s₂) (roundCodecsAppend s₁ c₁ c₂)
          (PerChallenge.append s₁ s₂ smp₁ smp₂) =
        runWordRounds s₁ c₁ smp₁ >>= fun (ok₁, τ₁) =>
          (fun (ok₂, τ₂) => (ok₁ && ok₂, Transcript.append s₁ s₂ τ₁ τ₂)) <$>
            runWordRounds s₂ c₂ smp₂
  | [], _, (), _, (), _ => by
      simp [runWordRounds, roundCodecsAppend, PerChallenge.append, Transcript.append]
  | .prover _ _ :: s₁, _, (c, c₁), c₂, smp₁, smp₂ => by
      simp only [List.cons_append, runWordRounds, roundCodecsAppend, PerChallenge.append,
        bind_assoc]
      congr 1 with raw : 1
      rw [runWordRounds_append s₁ c₁ c₂ smp₁ smp₂]
      simp [map_bind, bind_map_left, Functor.map_map, Transcript.append, Bool.and_assoc]
  | .verifier _ :: s₁, _, (c, c₁), c₂, (smp, smp₁), smp₂ => by
      simp only [List.cons_append, runWordRounds, roundCodecsAppend, PerChallenge.append,
        bind_assoc]
      congr 1 with ch : 1
      congr 1 with _ : 1
      rw [runWordRounds_append s₁ c₁ c₂ smp₁ smp₂]
      simp [map_bind, bind_map_left, Functor.map_map, Transcript.append]

/-- Stateful execution of an interactive verifier passing an optional intermediate statement. -/
private noncomputable def runWordState {s : Spec} {S₁ S₂ : Type}
    (V : Verifier OracleSpec.empty s S₁ S₂) (codecs : RoundCodecs s)
    (smp : PerChallenge ProbComp s) (x? : Option S₁) : FunctionOracleComp Unit (Option S₂) :=
  (fun out : Bool × Transcript s => if out.1 then x?.bind (V.outputOn · out.2) else none) <$>
    runWordRounds s codecs smp

private theorem runWordState_sound {s : Spec} {A B : Type}
    (V : Verifier OracleSpec.empty s A B) (codecs : RoundCodecs s)
    {smp : PerChallenge ProbComp s} {δ : PerChallenge (fun _ => ℝ≥0∞) s}
    (hclose : PerChallenge.CloseTo s V.samplers smp δ) {L : Set A} {K : Set B} {ε : ℝ≥0∞}
    (hsound : V.Sound (oP := OracleSpec.empty) World.plain L K ε)
    (a : Option A) (ha : ∀ x ∈ a, x ∉ L) (P : Complexity.Prover Unit) (st : P.State) :
    (P.run (runWordState V codecs smp a) st).toOuterMeasure
      {r | ∃ y ∈ K, r.1 = some y} ≤ ε + PerChallenge.sum s δ := by
  classical
  rw [Complexity.Prover.run_eq_runWith, runWordState, ProbOracleComp.runWith_map,
    PMF.toOuterMeasure_map_apply]
  cases a with
  | none => simp
  | some x =>
    let wins (τ : Transcript s) : Bool := decide (∃ y ∈ K, V.outputOn x τ = some y)
    let event : Set ((Bool × Transcript s) × P.State) :=
      Set.ofPred fun ((ok, τ), _) => (ok && wins τ) = true
    have hevent : (Prod.map (fun out : Bool × Transcript s =>
        if out.1 then (some x).bind (V.outputOn · out.2) else none) id) ⁻¹'
        {r : Option B × P.State | ∃ y ∈ K, r.1 = some y} = event := by
      ext ⟨⟨ok, τ⟩, st'⟩
      cases ok <;> simp [event, wins]
    rw [hevent]
    apply (closeTo_runWordRounds s codecs hclose P st).symm event |>.trans
    apply add_le_add_left
    apply (runWith_runWordRounds_le_optimalTypedStrategy s codecs V.samplers wins P st).trans
    have h := hsound x (ha x rfl) Unit (pure (optimalTypedStrategy s codecs V.samplers wins))
    rw [World.plain_eval_execute, pure_bind, PMF.toOuterMeasure_map_apply] at h
    simpa only [wins, decide_eq_true_eq, Set.preimage_ofPred_eq] using h

private theorem wordVerifierWith_eq_runWordState {s : Spec} {S₁ S₂ : Type}
    (V : Verifier OracleSpec.empty s S₁ S₂) (codecs : RoundCodecs s)
    (smp : PerChallenge ProbComp s) (x : S₁) :
    V.wordVerifierWith codecs smp x =
      Option.isSome <$> runWordState V codecs smp (some x) := by
  simp only [Verifier.wordVerifierWith, runWordState, Functor.map_map]
  congr 1 with ⟨ok, τ⟩ : 1
  cases ok <;> simp

private theorem runWordState_append {s₁ s₂ : Spec} {S₁ S₂ S₃ : Type}
    (V₁ : Verifier OracleSpec.empty s₁ S₁ S₂) (V₂ : Verifier OracleSpec.empty s₂ S₂ S₃)
    (c₁ : RoundCodecs s₁) (c₂ : RoundCodecs s₂)
    (smp₁ : PerChallenge ProbComp s₁) (smp₂ : PerChallenge ProbComp s₂)
    (x? : Option S₁) :
    runWordState (V₁.append V₂) (roundCodecsAppend s₁ c₁ c₂)
        (PerChallenge.append s₁ s₂ smp₁ smp₂) x? =
      runWordState V₁ c₁ smp₁ x? >>= runWordState V₂ c₂ smp₂ := by
  simp only [runWordState, runWordRounds_append, map_bind, bind_map_left, Functor.map_map]
  congr 1 with ⟨ok₁, τ₁⟩ : 1
  congr 1 with ⟨ok₂, τ₂⟩ : 1
  cases ok₁ <;> cases ok₂ <;> simp [outputOn_append, Transcript.split_append, Option.bind_assoc]

private theorem runWordState_bundle {s : Spec} {Θ : Type} {S₁ S₂ : Θ → Type}
    (smpFull : PerChallenge ProbComp s)
    (V : (θ : Θ) → Verifier OracleSpec.empty s (S₁ θ) (S₂ θ))
    (codecs : RoundCodecs s) (smp : PerChallenge ProbComp s) (θ : Θ) (x? : Option (S₁ θ)) :
    runWordState (Verifier.bundle smpFull V) codecs smp (x?.map (Sigma.mk θ)) =
      (Option.map (Sigma.mk θ)) <$> runWordState (V θ) codecs smp x? := by
  simp only [runWordState, Functor.map_map]
  congr 1 with ⟨ok, τ⟩ : 1
  cases ok <;> cases x? <;> simp [Verifier.outputOn_bundle]

private def toSumcheckClaim? (p j : ℕ) (sc : WordState) :
    Option (Sumcheck.Claim (ZMod p) j) :=
  if sc.ok then some ⟨vecOfList p j sc.challenges, (sc.claim : ZMod p)⟩ else none

private def LayerState.toClaim? (C : LayeredCircuit) (p m : ℕ) (st : LayerState) :
    Option (LayerClaim C (ZMod p) m) :=
  if st.ok then some (.ofPoint (vecOfList p (C.width m) st.point) (st.value : ZMod p)) else none

private theorem runWith_map_bind_eq {α β γ₁ γ₂ δ State : Type}
    (respond : Unit × List Bool → StateT State PMF (List Bool))
    (p₁ : FunctionOracleComp Unit α) (p₂ : FunctionOracleComp Unit β) (proj : α → β)
    (k₁ : α → FunctionOracleComp Unit γ₁) (k₂ : β → FunctionOracleComp Unit γ₂)
    (out₁ : γ₁ → δ) (out₂ : γ₂ → δ) (s : State)
    (hp : (ProbOracleComp.runWith respond p₁ s).map (Prod.map proj id) =
      ProbOracleComp.runWith respond p₂ s)
    (hk : ∀ a ∈ OracleComp.support p₁, ∀ s',
      (ProbOracleComp.runWith respond (k₁ a) s').map (Prod.map out₁ id) =
        (ProbOracleComp.runWith respond (k₂ (proj a)) s').map (Prod.map out₂ id)) :
    (ProbOracleComp.runWith respond (p₁ >>= k₁) s).map (Prod.map out₁ id) =
      (ProbOracleComp.runWith respond (p₂ >>= k₂) s).map (Prod.map out₂ id) := by
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, PMF.map_bind, PMF.map_bind]
  have hleft :
      ((ProbOracleComp.runWith respond p₁ s).bind fun x =>
          PMF.map (Prod.map out₁ id) (ProbOracleComp.runWith respond (k₁ x.1) x.2)) =
        (ProbOracleComp.runWith respond p₁ s).bind fun x =>
          PMF.map (Prod.map out₂ id) (ProbOracleComp.runWith respond (k₂ (proj x.1)) x.2) := by
    refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    exact hk x.1 (ProbOracleComp.mem_support_of_mem respond hx) x.2
  rw [hleft, ← hp, PMF.bind_map]
  rfl

private theorem vecOfList_append_singleton {p j : ℕ} {xs : List ℕ}
    (hlen : xs.length = j) (r : ℕ) :
    vecOfList p (j + 1) (xs ++ [r]) = Fin.snoc (vecOfList p j xs) (r : ZMod p) := by
  funext k
  refine Fin.lastCases ?_ (fun k' => ?_) k
  · simp [vecOfList, List.getD_eq_getElem?_getD, hlen]
  · simp only [vecOfList, Fin.snoc_castSucc, Fin.val_castSucc, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show (k' : ℕ) < xs.length by omega)]

private theorem vecOfList_take_castAdd {p k : ℕ} (xs : List ℕ) :
    vecOfList p k (xs.take k) = vecOfList p (k + k) xs ∘ Fin.castAdd k := by
  funext j
  simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]

private theorem vecOfList_drop_natAdd {p k : ℕ} (xs : List ℕ) :
    vecOfList p k ((xs.drop k).take k) = vecOfList p (k + k) xs ∘ Fin.natAdd k := by
  funext j
  simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt,
    List.getElem?_drop, Nat.add_comm]

private theorem sumcheck_round_outputOn {p n j : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (x : Sumcheck.Claim (ZMod p) j)
    (τ : Transcript (Sumcheck.roundSpec (ZMod p))) :
    (Sumcheck.round 2 P j).verifier.outputOn x τ =
      if Sumcheck.accepts 2 x.value τ.1 then some ⟨Fin.snoc x.challenges τ.2.1, τ.1.eval τ.2.1⟩
      else none :=
  rfl

private theorem reduction_id_outputOn {S W : Type} (x : S) :
    (Reduction.id (oP := OracleSpec.empty) (oV := OracleSpec.empty) (S := S)
      (W := W)).verifier.outputOn x () = some x :=
  rfl

private theorem lineStep_outputOn' (C : LayeredCircuit) {p : ℕ} [Fact p.Prime]
    (i : ℕ) (W : (Fin (C.width i) → Bool) → ZMod p)
    (x : SumcheckEnd C (ZMod p) i) (τ : Transcript (Sumcheck.roundSpec (ZMod p))) :
    (C.lineStep i W).verifier.outputOn x τ =
      if C.lineAccepts i x τ.1 then some (C.lineClaim i x τ.1 τ.2.1) else none :=
  rfl

private theorem inputStep_outputOn (C : LayeredCircuit) {p : ℕ} [Fact p.Prime]
    (x : (Fin (C.width 0) → Bool) → ZMod p) (y : LayerClaim C (ZMod p) 0) :
    (C.inputStep x).verifier.outputOn y () =
      if eval y.point (multilinearExtension x) = y.value then some () else none :=
  rfl

private theorem val_natCast_of_mem_sampleModNat {p cw t : ℕ} (hp : 0 < p)
    (ht : t ∈ (ProbComp.eval (sampleModNat cw p)).support) : ((t : ZMod p)).val = t := by
  rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  obtain ⟨x, _, rfl⟩ := ht
  exact ZMod.val_natCast_of_lt (Nat.mod_lt _ hp)

private theorem runWith_sumcheckStep_eq {p coinWidth n j : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (sc : WordState) (hlen : sc.challenges.length = j)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond (sumcheckStep p coinWidth sc) s).map
        (Prod.map (toSumcheckClaim? p (j + 1)) id) =
      ProbOracleComp.runWith respond
        (runWordState (Sumcheck.round 2 P j).verifier
          (polyProverCodec p 2, fieldChallengeCodec p, ())
          (Nat.cast <$> sampleModNat coinWidth p, ())
          (toSumcheckClaim? p j sc)) s := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  simp only [sumcheckStep, runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    ProbComp.eval_map, PMF.map_bind, PMF.bind_map, ProbOracleComp.runWith_pure,
    Function.comp_def, Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
  rw [val_natCast_of_mem_sampleModNat hp hr]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  let word := raw.take (polyLimit p 2)
  have hdeg := natDegree_decodePoly_le 2 word (p := p)
  have hok : (sc.advance p (decodeResidues p 2 word) r).ok = true ↔
      sc.ok = true ∧ Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) :=
    sc.advance_ok_iff (decodeResidues p 2 word) r hdeg
  change (if (sc.advance p (decodeResidues p 2 word) r).ok then _ else _) = _
  rw [if_congr hok rfl rfl]
  by_cases hold : sc.ok <;> simp only [hold, Bool.false_eq_true, ↓reduceIte, false_and,
    true_and, Option.bind_none, Option.bind_some]
  rw [sumcheck_round_outputOn]
  change (if Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) then some _ else none) =
    (if Sumcheck.accepts 2 (sc.claim : ZMod p) (decodePoly p 2 word) then some _ else none)
  split_ifs
  · simp [WordState.advance, vecOfList_append_singleton hlen r,
      (eval_decodePoly 2 _ r).symm]
  · rfl

private theorem runWith_sumcheck_iterate {p coinWidth n : ℕ} [Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod p)) (sc₀ : WordState) (h0 : sc₀.challenges = []) :
    ∀ (k : ℕ) {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool))
      (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀) s).map
          (Prod.map (toSumcheckClaim? p k) id) =
        ProbOracleComp.runWith respond
          (runWordState
            (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
              (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit) (Sumcheck.round 2 P) k).verifier
            (sumcheckCodecs p k) (sumcheckSamplersApprox p coinWidth k)
            (toSumcheckClaim? p 0 sc₀)) s
  | 0, State, respond, s => by
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, Reduction.iterate, iterSpec, sumcheckCodecs, sumcheckSamplersApprox,
        runWordState, runWordRounds, ProbOracleComp.runWith_map]
      have hel : vecOfList p 0 sc₀.challenges = Fin.elim0 := funext fun j => j.elim0
      by_cases hok : sc₀.ok
      · simp [toSumcheckClaim?, reduction_id_outputOn, hok, hel]
      · simp [toSumcheckClaim?, hok]
  | k + 1, State, respond, s => by
      rw [OracleComp.iterate_succ]
      change (ProbOracleComp.runWith respond
        (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀ >>= sumcheckStep p coinWidth) s).map
        (Prod.map (toSumcheckClaim? p (k + 1)) id) = _
      have hlen :
          ∀ sc ∈ OracleComp.support (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀),
            sc.challenges.length = k := by
        intro sc hsc
        refine OracleComp.iterate_invariant (fun j x => x.challenges.length = j)
          (by simp [h0]) (fun j st _ hj next hnext => ?_) sc hsc
        simp only [sumcheckStep, WordState.advance, OracleComp.mem_supportWith_bind_iff,
          OracleComp.mem_supportWith_map_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff,
          ProbOracleComp.support_sample] at hnext
        obtain ⟨raw, -, r, -, _, -, rfl⟩ := hnext
        simp [hj]
      have hV :
          (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) (k + 1)).verifier =
          (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) k).verifier.append (Sumcheck.round 2 P k).verifier := rfl
      rw [hV, sumcheckCodecs, sumcheckSamplersApprox]
      change _ = ProbOracleComp.runWith respond
        (runWordState
          ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) k).verifier.append (Sumcheck.round 2 P k).verifier)
          (roundCodecsAppend (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
            (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ()))
          (PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
            (Sumcheck.roundSpec (ZMod p)) (sumcheckSamplersApprox p coinWidth k)
            (Nat.cast <$> sampleModNat coinWidth p, ()))
          (toSumcheckClaim? p 0 sc₀)) s
      rw [runWordState_append]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond
          (OracleComp.iterate k (sumcheckStep p coinWidth) sc₀)
          (runWordState
            (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
              (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
              (Sumcheck.round 2 P) k).verifier
            (sumcheckCodecs p k) (sumcheckSamplersApprox p coinWidth k)
            (toSumcheckClaim? p 0 sc₀))
          (toSumcheckClaim? p k)
          (fun sc => sumcheckStep p coinWidth sc)
          (runWordState (Sumcheck.round 2 P k).verifier
            (polyProverCodec p 2, fieldChallengeCodec p, ())
            (Nat.cast <$> sampleModNat coinWidth p, ()))
          (toSumcheckClaim? p (k + 1)) id s
          (runWith_sumcheck_iterate P sc₀ h0 k respond s)
          fun sc hsc s' => by
            simpa only [PMF.map_id, Prod.map_id] using
              runWith_sumcheckStep_eq P sc (hlen sc hsc) respond s'

private theorem runWith_lineStep_eq {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (circuit q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct circuit)) (inst : Instance I) [Fact inst.modulus.Prime]
    (coinWidth i : ℕ) (hi : i < (circuit inst.index).depth)
    (W : (Fin ((circuit inst.index).width i) → Bool) → ZMod inst.modulus)
    (st : LayerState) (hrem : st.remaining = i + 1) (sc : WordState)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond
      (lineStepExecWith circuit (fun q => pure (check q)) inst coinWidth st sc) s).map
        (Prod.map (LayerState.toClaim? (circuit inst.index) inst.modulus i) id) =
      ProbOracleComp.runWith respond
        (runWordState ((circuit inst.index).lineStep i W).verifier
          (polyProverCodec inst.modulus ((circuit inst.index).width i),
            fieldChallengeCodec inst.modulus, ())
          (Nat.cast <$> sampleModNat coinWidth inst.modulus, ())
          ((toSumcheckClaim? inst.modulus ((circuit inst.index).sumcheckVars i) sc).map
            (fun c : Sumcheck.Claim (ZMod inst.modulus) ((circuit inst.index).sumcheckVars i) =>
              (⟨vecOfList inst.modulus ((circuit inst.index).width (i + 1)) st.point, c⟩ :
                SumcheckEnd (circuit inst.index) (ZMod inst.modulus) i))))
        s := by
  let C := circuit inst.index
  let p := inst.modulus
  have hp : 0 < p := Nat.Prime.pos Fact.out
  change (ProbOracleComp.runWith respond
      (lineStepExecWith circuit (fun q => pure (check q)) inst coinWidth st sc) s).map
      (Prod.map (LayerState.toClaim? C p i) id) = _
  simp only [lineStepExecWith, map_pure, hrem, Nat.add_sub_cancel,
    runWordState, runWordRounds,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_sample, ProbComp.eval_map, PMF.map_bind, PMF.bind_map,
    ProbOracleComp.runWith_pure, Function.comp_def, Prod.map]
  congr 1 with ⟨raw, s₁⟩ : 1
  simp only [fieldChallengeCodec]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun t ht => ?_
  rw [val_natCast_of_mem_sampleModNat hp ht]
  congr 1 with ⟨_, s₂⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 2
  simp only [polyProverCodec, ProverCodec.ofTotal, ProverCodec.decodeOrDefault,
    Option.isSome_some, Option.getD_some, Bool.true_and, toSumcheckClaim?]
  by_cases hok : sc.ok
  · simp only [hok, ↓reduceIte, Option.map_some, Option.bind_some]
    rw [lineStep_outputOn']
    let y := sc.challenges.take (C.width i)
    let w := (sc.challenges.drop (C.width i)).take (C.width i)
    let rs := decodeResidues p (C.width i) (raw.take (polyLimit p (C.width i)))
    let q : Polynomial (ZMod p) := decodePoly p (C.width i) (raw.take (polyLimit p (C.width i)))
    let xEnd : SumcheckEnd C (ZMod p) i :=
      ⟨vecOfList p (C.width (i + 1)) st.point,
        ⟨vecOfList p (C.sumcheckVars i) sc.challenges, (sc.claim : ZMod p)⟩⟩
    have hy : xEnd.left = vecOfList p (C.width i) y := (vecOfList_take_castAdd sc.challenges).symm
    have hw : xEnd.right = vecOfList p (C.width i) w := (vecOfList_drop_natAdd sc.challenges).symm
    have hq0 : q.eval 0 = ((evalCoeffListMod p 0 rs : ℕ) : ZMod p) := by
      rw [show (0 : ZMod p) = ((0 : ℕ) : ZMod p) by simp]
      exact eval_decodePoly (C.width i) _ 0
    have hq1 : q.eval 1 = ((evalCoeffListMod p 1 rs : ℕ) : ZMod p) := by
      rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp]
      exact eval_decodePoly (C.width i) _ 1
    have hdeg : q.natDegree ≤ C.width i := natDegree_decodePoly_le (C.width i) _
    let data : LineEquation I := ⟨inst.index, i, p, st.point, y, w, sc.claim,
      evalCoeffListMod p 0 rs, evalCoeffListMod p 1 rs⟩
    have hcomb : check data = true ↔ C.lineAccepts i xEnd q := by
      rw [hcheck data hi hp]
      simp only [data, LineEquation.Correct, hi, hp, true_and, LayeredCircuit.lineAccepts,
        hdeg, LayeredCircuit.combine, hq0, hq1, hy, hw]
      with_unfolding_all rfl
    by_cases hline : check data = true
    · have ha := hcomb.mp hline
      rw [ite_eq_left ha]
      simp only [LayerState.toClaim?, Bool.true_and]
      change (if check data = true then
          some (LayerClaim.ofPoint (vecOfList p (C.width i) (lineMod p (C.width i) y w t))
            ((evalCoeffListMod p t rs : ℕ) : ZMod p))
        else none) = some (C.lineClaim i xEnd q (t : ZMod p))
      simp only [hline, ↓reduceIte, LayeredCircuit.lineClaim]
      rw [vecOfList_lineMod, ← hy, ← hw, ← eval_decodePoly (C.width i) _ t]
    · have ha : ¬ C.lineAccepts i xEnd q := fun h => hline (hcomb.mpr h)
      rw [ite_eq_right ha]
      simp only [LayerState.toClaim?, Bool.true_and]
      change (if check data = true then
          some (LayerClaim.ofPoint (vecOfList p (C.width i) (lineMod p (C.width i) y w t))
            ((evalCoeffListMod p t rs : ℕ) : ZMod p))
        else none) = none
      simp only [hline, Bool.false_eq_true, ↓reduceIte]
  · simp [hok, LayerState.toClaim?]

private theorem runWith_layerExec_eq {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (circuit q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct circuit)) (inst : Instance I) [Fact inst.modulus.Prime]
    (coinWidth i : ℕ) (hi : i < (circuit inst.index).depth)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (st : LayerState) (hrem : st.remaining = i + 1)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    (ProbOracleComp.runWith respond
      (layerExecWith circuit (fun q => pure (check q)) inst coinWidth st) s).map
        (Prod.map (LayerState.toClaim? (circuit inst.index) inst.modulus i) id) =
      ProbOracleComp.runWith respond
        (runWordState ((circuit inst.index).layer x i).verifier
          (layerCodecs (circuit inst.index) inst.modulus i)
          (layerSamplersApprox (circuit inst.index) inst.modulus coinWidth i)
          (st.toClaim? (circuit inst.index) inst.modulus (i + 1))) s := by
  let C := circuit inst.index
  let p := inst.modulus
  let W := C.value x i
  let z := vecOfList p (C.width (i + 1)) st.point
  let sc₀ : WordState := ⟨[], st.value, st.ok⟩
  have hLayerDef :
      (C.layer x i).verifier =
        (C.sumcheckStage i W).verifier.append (C.lineStep i W).verifier := rfl
  change (ProbOracleComp.runWith respond
      (layerExecWith circuit (fun q => pure (check q)) inst coinWidth st) s).map
      (Prod.map (LayerState.toClaim? C p i) id) =
    ProbOracleComp.runWith respond
      (runWordState (C.layer x i).verifier (layerCodecs C p i) (layerSamplersApprox C p coinWidth i)
        (st.toClaim? C p (i + 1))) s
  rw [hLayerDef, layerCodecs, layerSamplersApprox, runWordState_append]
  have hExec : layerExecWith circuit (fun q => pure (check q)) inst coinWidth st =
      OracleComp.iterate (C.sumcheckVars i) (sumcheckStep p coinWidth) sc₀ >>=
        lineStepExecWith circuit (fun q => pure (check q)) inst coinWidth st := by
    simp only [layerExecWith, hrem, Nat.add_sub_cancel, two_mul,
      LayeredCircuit.sumcheckVars]
    rfl
  rw [hExec]
  have hStart : st.toClaim? C p (i + 1) = (toSumcheckClaim? p 0 sc₀).map (Sigma.mk z) := by
    have hel : Fin.elim0 = vecOfList p 0 [] := funext fun j => j.elim0
    by_cases hok : st.ok <;> simp [LayerState.toClaim?, toSumcheckClaim?, sc₀, hok, z, hel]
  have hStage :
      (ProbOracleComp.runWith respond
          (OracleComp.iterate (C.sumcheckVars i) (sumcheckStep p coinWidth) sc₀) s).map
          (Prod.map
            (fun sc => (toSumcheckClaim? p (C.sumcheckVars i) sc).map
              (fun c : Sumcheck.Claim (ZMod p) (C.sumcheckVars i) =>
                (⟨z, c⟩ : SumcheckEnd C (ZMod p) i)))
            id) =
        ProbOracleComp.runWith respond
          (runWordState (C.sumcheckStage i W).verifier
            (sumcheckCodecs p (C.sumcheckVars i))
            (sumcheckSamplersApprox p coinWidth (C.sumcheckVars i))
            (st.toClaim? C p (i + 1))) s := by
    have hV :
        (C.sumcheckStage i W).verifier =
          Verifier.bundle (Sumcheck.samplers (ZMod p) (C.sumcheckVars i))
            fun z' => (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
              (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
              (Sumcheck.round 2 (C.summand i W z')) (C.sumcheckVars i)).verifier := rfl
    rw [hStart, hV, runWordState_bundle, ProbOracleComp.runWith_map]
    have hIter :
        (ProbOracleComp.runWith respond
            (OracleComp.iterate (C.sumcheckVars i) (sumcheckStep p coinWidth) sc₀) s).map
            (Prod.map (toSumcheckClaim? p (C.sumcheckVars i)) id) =
          ProbOracleComp.runWith respond
            (runWordState
              (Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
                (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
                (Sumcheck.round 2 (C.summand i W z)) (C.sumcheckVars i)).verifier
              (sumcheckCodecs p (C.sumcheckVars i))
              (sumcheckSamplersApprox p coinWidth (C.sumcheckVars i))
              (toSumcheckClaim? p 0 sc₀)) s :=
      runWith_sumcheck_iterate (coinWidth := coinWidth) (C.summand i W z) sc₀ rfl
        (C.sumcheckVars i) respond s
    rw [← hIter, PMF.map_comp]
    congr 1
  simpa only [Prod.map_id, PMF.map_id] using
    runWith_map_bind_eq respond
      (OracleComp.iterate (C.sumcheckVars i) (sumcheckStep p coinWidth) sc₀)
      (runWordState (C.sumcheckStage i W).verifier
        (sumcheckCodecs p (C.sumcheckVars i))
        (sumcheckSamplersApprox p coinWidth (C.sumcheckVars i))
        (st.toClaim? C p (i + 1)))
      (fun sc => (toSumcheckClaim? p (C.sumcheckVars i) sc).map
        (fun c : Sumcheck.Claim (ZMod p) (C.sumcheckVars i) =>
          (⟨z, c⟩ : SumcheckEnd C (ZMod p) i)))
      (lineStepExecWith circuit (fun q => pure (check q)) inst coinWidth st)
      (runWordState (C.lineStep i W).verifier
        (polyProverCodec p (C.width i), fieldChallengeCodec p, ())
        (Nat.cast <$> sampleModNat coinWidth p, ()))
      (LayerState.toClaim? C p i) id s hStage
      fun sc _ s' => by
        simpa only [PMF.map_id, Prod.map_id] using
          runWith_lineStep_eq circuit check hcheck inst coinWidth i hi W st hrem sc respond s'

private noncomputable def LayerState.toInput? {I : Type} (circuit : I → LayeredCircuit)
    (inst : Instance I) [Fact inst.modulus.Prime]
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (st : LayerState) : Option Unit :=
  (st.toClaim? (circuit inst.index) inst.modulus 0).bind
    fun y => ((circuit inst.index).inputStep x).verifier.outputOn y ()

private theorem runWith_descend_eq {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (circuit q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct circuit)) (inst : Instance I) [Fact inst.modulus.Prime]
    (coinWidth : ℕ)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus) :
    ∀ (m : ℕ), m ≤ (circuit inst.index).depth →
      ∀ (st : LayerState), st.remaining = m →
      ∀ {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State),
      (ProbOracleComp.runWith respond (OracleComp.iterate m
        (layerExecWith circuit (fun q => pure (check q)) inst coinWidth) st) s).map
          (Prod.map (LayerState.toInput? circuit inst x) id) =
        ProbOracleComp.runWith respond
          (runWordState ((circuit inst.index).descend x m).verifier
            (descendCodecs (circuit inst.index) inst.modulus m)
            (descendSamplersApprox (circuit inst.index) inst.modulus coinWidth m)
            (st.toClaim? (circuit inst.index) inst.modulus m)) s
  | 0, _, st, _, State, respond, s => by
      simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map,
        id_eq, LayeredCircuit.descend, LayeredCircuit.descendSpec, descendCodecs,
        descendSamplersApprox, runWordState, runWordRounds, ProbOracleComp.runWith_map,
        LayerState.toInput?, ↓reduceIte]
  | m + 1, hm, st, hrem, State, respond, s => by
      rw [OracleComp.iterate_succ_bind]
      have hV :
          ((circuit inst.index).descend x (m + 1)).verifier =
            ((circuit inst.index).layer x m).verifier.append
              ((circuit inst.index).descend x m).verifier := rfl
      rw [hV, descendCodecs, descendSamplersApprox]
      change _ = ProbOracleComp.runWith respond
        (runWordState
          (((circuit inst.index).layer x m).verifier.append
            ((circuit inst.index).descend x m).verifier)
          (roundCodecsAppend ((circuit inst.index).layerSpec (F := ZMod inst.modulus) m)
            (layerCodecs (circuit inst.index) inst.modulus m)
            (descendCodecs (circuit inst.index) inst.modulus m))
          (PerChallenge.append ((circuit inst.index).layerSpec (F := ZMod inst.modulus) m)
            ((circuit inst.index).descendSpec (F := ZMod inst.modulus) m)
            (layerSamplersApprox (circuit inst.index) inst.modulus coinWidth m)
            (descendSamplersApprox (circuit inst.index) inst.modulus coinWidth m))
          (st.toClaim? (circuit inst.index) inst.modulus (m + 1))) s
      rw [runWordState_append]
      have hNextRem : ∀ next ∈ OracleComp.support
          (layerExecWith circuit (fun q => pure (check q)) inst coinWidth st),
          next.remaining = m := by
        intro next hnext
        rw [remaining_of_mem_layerExecWith _ _ _ _ _ _ hnext, hrem, Nat.add_sub_cancel]
      simpa only [Prod.map_id, PMF.map_id] using
        runWith_map_bind_eq respond
          (layerExecWith circuit (fun q => pure (check q)) inst coinWidth st)
          (runWordState ((circuit inst.index).layer x m).verifier
            (layerCodecs (circuit inst.index) inst.modulus m)
            (layerSamplersApprox (circuit inst.index) inst.modulus coinWidth m)
            (st.toClaim? (circuit inst.index) inst.modulus (m + 1)))
          (LayerState.toClaim? (circuit inst.index) inst.modulus m)
          (OracleComp.iterate m (layerExecWith circuit (fun q => pure (check q)) inst coinWidth))
          (runWordState ((circuit inst.index).descend x m).verifier
            (descendCodecs (circuit inst.index) inst.modulus m)
            (descendSamplersApprox (circuit inst.index) inst.modulus coinWidth m))
          (LayerState.toInput? circuit inst x) id s
          (runWith_layerExec_eq circuit check hcheck
            inst coinWidth m (by omega) x st hrem respond s)
          fun next hnext s' => by
            simpa only [Prod.map_id, PMF.map_id] using
              runWith_descend_eq circuit check hcheck inst coinWidth x m (by omega) next
                (hNextRem next hnext) respond s'

private theorem runWith_outputPrefix {State : Type} (C : LayeredCircuit) (p cw : ℕ) [Fact p.Prime]
    (claimedOutput : List ℕ) (respond : Unit × List Bool → StateT State PMF (List Bool))
    (s : State) :
      (ProbOracleComp.runWith respond (outputPrefix C p cw claimedOutput) s).map
          (Prod.map (LayerState.toClaim? C p C.depth) id) =
        ProbOracleComp.runWith respond
          (runWordState (C.outputStep (F := ZMod p)).verifier
            (vecChallengeCodec p (C.width C.depth), ())
            (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat cw p), ())
            (some (tableFn p (C.width C.depth) claimedOutput))) s := by
  dsimp only [outputPrefix]
  rw [← OracleComp.map_ofFn_replicateFin]
  simp only [runWordState, runWordRounds, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, ProbComp.eval_map,
    ProbComp.eval_replicateFin_map_coords, Function.comp_def, Prod.map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
  have huLt : ∀ j : Fin (C.width C.depth), u j < p := fun j => by
    have hj := (ProbComp.mem_support_replicateFin_iff _ _ _).mp hu j
    rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at hj
    obtain ⟨y, _, hy⟩ := hj
    rw [← hy]
    exact Nat.mod_lt _ (Nat.Prime.pos Fact.out)
  have henc :
      (vecChallengeCodec p (C.width C.depth)).encode (fun j => (u j : ZMod p)) =
        encNatList (List.ofFn u) := by
    simp only [vecChallengeCodec]
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < C.width C.depth := by simpa using hj
    simp only [List.getElem_ofFn, ZMod.val_natCast_of_lt (huLt ⟨j, hj'⟩)]
  rw [henc]
  congr 1 with ⟨_, s₁⟩ : 1
  simp only [PMF.pure_map, Prod.map, id_eq]
  congr 1
  simp only [LayerState.toClaim?, ↓reduceIte, Option.bind_some,
    LayeredCircuit.outputStep_outputOn, LayerClaim.ofPoint]
  have hvec : vecOfList p (C.width C.depth) (List.ofFn u) = fun j => (u j : ZMod p) := by
    funext j
    simp [vecOfList, List.getD_eq_getElem?_getD]
  rw [hvec]
  simp [natCast_evalTableMLEMod, hvec]


private theorem runWith_exactVerifier {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (circuit q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct circuit)) (inst : Instance I) [Fact inst.modulus.Prime]
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    {State : Type} (respond : Unit × List Bool → StateT State PMF (List Bool)) (s : State) :
    ProbOracleComp.runWith respond
        (verifierWithLineCheck circuit (fun q => pure (check q)) inst) s =
      ProbOracleComp.runWith respond
        (((circuit inst.index).protocol (tableFn inst.modulus
            ((circuit inst.index).width 0) inst.input)).verifier.wordVerifierWith
          (gkrCodecs (circuit inst.index) inst.modulus)
          (gkrSamplers (circuit inst.index) inst.modulus
            (coinBits inst.modulus (challengeCount (circuit inst.index))))
          (tableFn inst.modulus ((circuit inst.index).width (circuit inst.index).depth)
            inst.claimedOutput))
        s := by
  let C := circuit inst.index
  let p := inst.modulus
  let cw := coinBits p (challengeCount C)
  let x := tableFn p (C.width 0) inst.input
  let D := tableFn p (C.width C.depth) inst.claimedOutput
  have hProtoV :
      (C.protocol x).verifier =
        (C.outputStep (F := ZMod p)).verifier.append (C.descend x C.depth).verifier := rfl
  rw [wordVerifierWith_eq_runWordState, hProtoV, gkrCodecs, gkrSamplers, runWordState_append,
    ProbOracleComp.runWith_map]
  let prefixL := outputPrefix C p cw inst.claimedOutput
  have hLHS : verifierWithLineCheck circuit (fun q => pure (check q)) inst =
      prefixL >>= fun init =>
        (fun final : LayerState => final.ok && decide
          (evalTableMLEMod p (C.width 0) inst.input final.point = final.value % p)) <$>
          OracleComp.iterate C.depth
            (layerExecWith circuit (fun q => pure (check q)) inst cw) init := by
    simp only [verifierWithLineCheck, runLayers, hmin, decide_true, ↓reduceIte, prefixL,
      C, p, cw, map_eq_pure_bind]
  rw [hLHS]
  have hPrefixEq := runWith_outputPrefix C p cw inst.claimedOutput respond s
  have hPrefixRem := remaining_of_mem_outputPrefix C p cw inst.claimedOutput
  have hOutEq : ∀ final : LayerState,
      (final.ok &&
        decide (evalTableMLEMod p (C.width 0) inst.input final.point = final.value % p)) =
        (LayerState.toInput? circuit inst x final).isSome := by
    intro final
    by_cases hok : final.ok
    · have hEqIff := evalTableMLEMod_eq_mod_iff p (C.width 0) inst.input final.point final.value
      change _ ↔ eval (vecOfList p (C.width 0) final.point) (multilinearExtension x) =
        (final.value : ZMod p) at hEqIff
      dsimp only [C, p] at hEqIff
      by_cases hcmp : evalTableMLEMod p (C.width 0) inst.input final.point = final.value % p
      · simp only [LayerState.toInput?, LayerState.toClaim?, hok, ↓reduceIte, Option.bind_some,
          inputStep_outputOn, LayerClaim.ofPoint, LayerClaim.point, LayerClaim.value,
          hEqIff.mp hcmp, Option.isSome_some, hcmp, decide_true, Bool.true_and]
      · simp only [LayerState.toInput?, LayerState.toClaim?, hok, ↓reduceIte, Option.bind_some,
          inputStep_outputOn, LayerClaim.ofPoint, LayerClaim.point, LayerClaim.value,
          mt hEqIff.mpr hcmp, Option.isSome_none, hcmp, decide_false, Bool.and_false]
    · simp [LayerState.toInput?, LayerState.toClaim?, hok]
  have hEq := runWith_map_bind_eq respond prefixL
    (runWordState (C.outputStep (F := ZMod p)).verifier
      (vecChallengeCodec p (C.width C.depth), ())
      (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat cw p), ())
      (some D))
    (LayerState.toClaim? C p C.depth)
    (fun init => (fun final : LayerState => final.ok && decide
      (evalTableMLEMod p (C.width 0) inst.input final.point = final.value % p)) <$>
      OracleComp.iterate C.depth (layerExecWith circuit (fun q => pure (check q)) inst cw) init)
    (fun y? => runWordState (C.descend x C.depth).verifier
      (descendCodecs C p C.depth) (descendSamplersApprox C p cw C.depth) y?)
    id Option.isSome s hPrefixEq
    fun init hinit s' => by
      have hDesc := runWith_descend_eq circuit check hcheck inst cw x C.depth le_rfl init
        (hPrefixRem init hinit) respond s'
      have hMap := congrArg (PMF.map (Prod.map Option.isSome id)) hDesc
      simpa only [Prod.map_id, PMF.map_id, ProbOracleComp.runWith_map, PMF.map_comp,
        Function.comp_def, Prod.map, id_eq, hOutEq] using hMap
  simpa only [PMF.map_id, Prod.map_id, ProbOracleComp.runWith_map] using hEq

/-! ### Statistical closeness, soundness, completeness, and `IP` membership -/

private theorem coinBits_spec (p M : ℕ) : M * p ^ 2 ≤ 2 ^ coinBits p M := by
  have hp : p < 2 ^ (Nat.log 2 p + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have hM : M + 1 < 2 ^ (Nat.log 2 (M + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (M + 1)
  have hp2 : p ^ 2 ≤ 2 ^ (2 * (Nat.log 2 p + 1)) := by
    calc p ^ 2 = p * p := by ring
      _ ≤ 2 ^ (Nat.log 2 p + 1) * 2 ^ (Nat.log 2 p + 1) := Nat.mul_le_mul hp.le hp.le
      _ = 2 ^ (2 * (Nat.log 2 p + 1)) := by rw [← Nat.pow_add, two_mul]
  calc M * p ^ 2
      ≤ 2 ^ (Nat.log 2 (M + 1) + 1) * 2 ^ (2 * (Nat.log 2 p + 1)) :=
        Nat.mul_le_mul (by omega) hp2
    _ = 2 ^ coinBits p M := by
        rw [mul_comm, ← Nat.pow_add]
        rfl

private theorem mul_div_coinBits_le {p M : ℕ} (hp : 0 < p) :
    (M : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ≥0∞) := by
  have hreal : (M : ℝ) * ((p : ℝ) / 2 ^ coinBits p M) ≤ 1 / (p : ℝ) := by
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp
    have hpowR : (0 : ℝ) < (2 : ℝ) ^ coinBits p M := by positivity
    rw [← mul_div_assoc, div_le_div_iff₀ hpowR hpR]
    have hbound : (M : ℝ) * (p : ℝ) * (p : ℝ) ≤ (2 : ℝ) ^ coinBits p M := by
      have hN := coinBits_spec p M
      exact_mod_cast (show M * p * p ≤ 2 ^ coinBits p M by simpa [pow_two, mul_assoc] using hN)
    linarith
  have hENN := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast,
    ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by exact_mod_cast hp),
    ENNReal.ofReal_one, ENNReal.ofReal_natCast] at hENN
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast]
  exact hENN

private noncomputable def sumcheckCloseErrors (p : ℕ) [Fact p.Prime] (ε : ℝ≥0∞) :
    (k : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
  | 0 => ()
  | k + 1 => PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (Sumcheck.roundSpec (ZMod p)) (sumcheckCloseErrors p ε k) (ε, ())

private noncomputable def layerCloseErrors (C : LayeredCircuit) (p : ℕ) [Fact p.Prime]
    (ε : ℝ≥0∞) (i : ℕ) : PerChallenge (fun _ => ℝ≥0∞) (C.layerSpec (F := ZMod p) i) :=
  PerChallenge.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars i))
    (Sumcheck.roundSpec (ZMod p)) (sumcheckCloseErrors p ε (C.sumcheckVars i)) (ε, ())

private noncomputable def descendCloseErrors (C : LayeredCircuit) (p : ℕ) [Fact p.Prime]
    (ε : ℝ≥0∞) : (m : ℕ) → PerChallenge (fun _ => ℝ≥0∞) (C.descendSpec (F := ZMod p) m)
  | 0 => ()
  | m + 1 => PerChallenge.append (C.layerSpec (F := ZMod p) m) (C.descendSpec (F := ZMod p) m)
      (layerCloseErrors C p ε m) (descendCloseErrors C p ε m)

private noncomputable def gkrCloseErrors (C : LayeredCircuit) (p cw : ℕ) [Fact p.Prime] :
    PerChallenge (fun _ => ℝ≥0∞)
      (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) :=
  let ε : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
  PerChallenge.append (C.outputSpec (F := ZMod p)) (C.descendSpec (F := ZMod p) C.depth)
    ((C.width C.depth : ℝ≥0∞) * ε, ()) (descendCloseErrors C p ε C.depth)

private theorem sum_sumcheckCloseErrors {p : ℕ} [Fact p.Prime] (ε : ℝ≥0∞) :
    ∀ k, PerChallenge.sum (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
        (sumcheckCloseErrors p ε k) = (k : ℝ≥0∞) * ε
  | 0 => by simp [sumcheckCloseErrors, iterSpec, PerChallenge.sum]
  | k + 1 => by
      change PerChallenge.sum (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k ++
          Sumcheck.roundSpec (ZMod p))
        (PerChallenge.append _ _ (sumcheckCloseErrors p ε k) (ε, ())) = _
      rw [PerChallenge.sum_append, sum_sumcheckCloseErrors ε k]
      simp [PerChallenge.sum, add_mul, Nat.cast_add]

private theorem sum_descendCloseErrors {C : LayeredCircuit} {p : ℕ} [Fact p.Prime] (ε : ℝ≥0∞) :
    ∀ m, PerChallenge.sum (C.descendSpec (F := ZMod p) m)
        (descendCloseErrors C p ε m) =
      ((∑ i ∈ Finset.range m, (2 * C.width i + 1) : ℕ) : ℝ≥0∞) * ε
  | 0 => by simp [descendCloseErrors, LayeredCircuit.descendSpec, PerChallenge.sum]
  | m + 1 => by
      change PerChallenge.sum (C.layerSpec (F := ZMod p) m ++ C.descendSpec (F := ZMod p) m)
        (PerChallenge.append _ _ (layerCloseErrors C p ε m)
          (descendCloseErrors C p ε m)) = _
      rw [PerChallenge.sum_append, layerCloseErrors, PerChallenge.sum_append,
        sum_sumcheckCloseErrors ε (C.sumcheckVars m), sum_descendCloseErrors ε m,
        Finset.sum_range_succ, Nat.cast_add, add_mul]
      simp only [PerChallenge.sum, add_zero]
      push_cast
      ring

private theorem sum_gkrCloseErrors_le (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] :
    PerChallenge.sum (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
        (gkrCloseErrors C p (coinBits p (challengeCount C))) ≤ 1 / (p : ℝ≥0∞) := by
  have hp : 0 < p := Nat.Prime.pos Fact.out
  change PerChallenge.sum (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
    (PerChallenge.append (C.outputSpec (F := ZMod p)) (C.descendSpec (F := ZMod p) C.depth)
      _ (descendCloseErrors C p _ C.depth)) ≤ _
  rw [PerChallenge.sum_append, sum_descendCloseErrors]
  simp only [PerChallenge.sum, add_zero]
  rw [← add_mul, ← Nat.cast_add, ← challengeCount_eq_finset]
  exact mul_div_coinBits_le hp

private theorem closeTo_perChallenge_append {s₁ s₂ : Spec}
    {smp₁ smp₁' : PerChallenge ProbComp s₁} {smp₂ smp₂' : PerChallenge ProbComp s₂}
    {δ₁ : PerChallenge (fun _ => ℝ≥0∞) s₁} {δ₂ : PerChallenge (fun _ => ℝ≥0∞) s₂}
    (h1 : PerChallenge.CloseTo s₁ smp₁ smp₁' δ₁)
    (h2 : PerChallenge.CloseTo s₂ smp₂ smp₂' δ₂) :
    PerChallenge.CloseTo (s₁ ++ s₂)
      (PerChallenge.append s₁ s₂ smp₁ smp₂)
      (PerChallenge.append s₁ s₂ smp₁' smp₂')
      (PerChallenge.append s₁ s₂ δ₁ δ₂) := by
  induction s₁ with
  | nil => exact h2
  | cons r s₁ ih =>
    cases r with
    | prover _ _ => exact ih h1
    | verifier _ => exact ⟨h1.1, ih h1.2⟩

private theorem closeTo_sumcheckSamplers {p cw : ℕ} [Fact p.Prime] :
    ∀ k, PerChallenge.CloseTo (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (Sumcheck.samplers (ZMod p) k)
      (sumcheckSamplersApprox p cw k)
      (sumcheckCloseErrors p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) k)
  | 0 => trivial
  | k + 1 => by
      refine closeTo_perChallenge_append (closeTo_sumcheckSamplers k) ⟨?_, trivial⟩
      rw [ProbComp.eval_uniform, ProbComp.eval_map]
      exact (closeTo_of_dist_le_ofReal (ProbComp.dist_map_natCast_eval_sampleModNat_le cw p)).symm

private theorem closeTo_layerSamplers (C : LayeredCircuit) {p cw : ℕ} [Fact p.Prime]
    (x : (Fin (C.width 0) → Bool) → ZMod p) (m : ℕ) :
    PerChallenge.CloseTo (C.layerSpec (F := ZMod p) m) (C.layer x m).verifier.samplers
      (layerSamplersApprox C p cw m)
      (layerCloseErrors C p (ENNReal.ofReal ((p : ℝ) / 2 ^ cw)) m) := by
  change PerChallenge.CloseTo
    (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars m) ++
      Sumcheck.roundSpec (ZMod p))
    (PerChallenge.append _ _ (Sumcheck.samplers (ZMod p) (C.sumcheckVars m))
      (ProbComp.uniform (ZMod p), ()))
    (PerChallenge.append _ _ (sumcheckSamplersApprox p cw (C.sumcheckVars m))
      (Nat.cast <$> sampleModNat cw p, ()))
    (PerChallenge.append _ _ (sumcheckCloseErrors p _ (C.sumcheckVars m))
      (ENNReal.ofReal ((p : ℝ) / 2 ^ cw), ()))
  refine closeTo_perChallenge_append (closeTo_sumcheckSamplers (C.sumcheckVars m)) ⟨?_, trivial⟩
  rw [ProbComp.eval_uniform, ProbComp.eval_map]
  exact (closeTo_of_dist_le_ofReal (ProbComp.dist_map_natCast_eval_sampleModNat_le cw p)).symm

private def LayerState.trueClaim (C : LayeredCircuit) (p : ℕ) [Fact p.Prime]
    (x : (Fin (C.width 0) → Bool) → ZMod p) (i : ℕ) (st : LayerState) : Prop :=
  ∃ y ∈ C.layerLang i (C.value x i), st.toClaim? C p i = some y

open Classical in
private theorem guarded_layer_sound {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    [Fact inst.modulus.Prime]
    (cw i : ℕ) (hi : i < (circuit inst.index).depth)
    (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (st : LayerState) (hrem : st.remaining = i + 1)
    (hbad : ¬ st.trueClaim (circuit inst.index) inst.modulus x (i + 1))
    (P : Complexity.Prover Unit) (s : P.State) :
    let C := circuit inst.index
    let ε := ENNReal.ofReal ((inst.modulus : ℝ) / 2 ^ cw)
    (P.run (layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw st)
      s).toOuterMeasure
      {r | r.1.trueClaim C inst.modulus x i} ≤
      PerChallenge.sum (C.layerSpec (F := ZMod inst.modulus) i) (C.layerError i) +
        PerChallenge.sum _ (layerCloseErrors C inst.modulus ε i) := by
  let C := circuit inst.index
  let exactCheck (q : LineEquation I) := decide (q.Correct circuit)
  let G : Set LayerState := {r | r.trueClaim C inst.modulus x i}
  have hok (r : LayerState) (hr : r ∈ G) : r.ok = true := by
    obtain ⟨y, _, hy⟩ := hr
    by_contra! h
    simp [LayerState.toClaim?, h] at hy
  refine (guarded_layer_le_exact circuit check inst cw st P s G hok).trans ?_
  have hsim := runWith_layerExec_eq circuit exactCheck (fun q _ _ => decide_eq_true_iff)
    inst cw i hi x st hrem P.respond s
  have hevent := congrArg (fun μ => μ.toOuterMeasure
    {r | ∃ y ∈ C.layerLang i (C.value x i), r.1 = some y}) hsim
  rw [PMF.toOuterMeasure_map_apply] at hevent
  refine hevent.le.trans ?_
  exact runWordState_sound _ _ (closeTo_layerSamplers C x i) (C.layer_rbrSound x i).sound _
    (fun y hy hK => hbad ⟨y, hK, hy⟩) P s

private theorem guarded_descend_sound {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    [Fact inst.modulus.Prime]
    (cw : ℕ) (x : (Fin ((circuit inst.index).width 0) → Bool) → ZMod inst.modulus)
    (P : Complexity.Prover Unit) (m : ℕ) (hm : m ≤ (circuit inst.index).depth)
    (st : LayerState) (hrem : st.remaining = m)
    (hbad : ¬ st.trueClaim (circuit inst.index) inst.modulus x m) (s : P.State) :
    let C := circuit inst.index
    let p := inst.modulus
    let ε := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
    (P.run (OracleComp.iterate m
      (layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw) st) s).toOuterMeasure
        {r | r.1.trueClaim C p x 0} ≤
      PerChallenge.sum _ (C.descendError (F := ZMod p) m) +
        PerChallenge.sum _ (descendCloseErrors C p ε m) := by
  let C := circuit inst.index
  let p := inst.modulus
  let ε := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
  induction m generalizing st s with
  | zero =>
    simp [OracleComp.iterate_zero, Complexity.Prover.run_pure, PMF.toOuterMeasure_pure_apply, hbad]
  | succ m ih =>
    let layer := layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw
    let G : Set (LayerState × P.State) := {a | a.1.trueClaim C p x m}
    let K : Set (LayerState × P.State) := {a | a.1.trueClaim C p x 0}
    let nextError := PerChallenge.sum _ (C.layerError (F := ZMod p) m) +
      PerChallenge.sum _ (layerCloseErrors C p ε m)
    let tailError := PerChallenge.sum _ (C.descendError (F := ZMod p) m) +
      PerChallenge.sum _ (descendCloseErrors C p ε m)
    have hb : (P.run (layer st) s).toOuterMeasure G ≤ nextError :=
      guarded_layer_sound circuit check inst cw m hm x st hrem hbad P s
    dsimp only
    rw [OracleComp.iterate_succ_bind, Complexity.Prover.run_eq_runWith, ProbOracleComp.runWith_bind]
    refine (Probability.PMF.toOuterMeasure_bind_le_add (P.run (layer st) s)
      (fun a => P.run (OracleComp.iterate m layer a.1) a.2) G K tailError ?_).trans ?_
    · intro a ha hag
      have hr := remaining_of_mem_layerExecWith _ _ _ _ _ _ (ProbOracleComp.mem_support_of_mem
        P.respond ha)
      exact ih (by omega) a.1 (by omega) hag a.2
    · refine (add_le_add_left hb _).trans_eq ?_
      change nextError + tailError =
        PerChallenge.sum _ (PerChallenge.append _ _ (C.layerError (F := ZMod p) m)
          (C.descendError m)) + PerChallenge.sum _ (PerChallenge.append _ _
            (layerCloseErrors C p ε m) (descendCloseErrors C p ε m))
      rw [PerChallenge.sum_append, PerChallenge.sum_append]
      dsimp only [nextError, tailError]
      simp only [add_assoc, add_left_comm, add_comm]

private theorem final_test_true_iff (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] (xs : List ℕ)
    (st : LayerState) :
    (st.ok && decide (evalTableMLEMod p (C.width 0) xs st.point = st.value % p)) = true ↔
      st.trueClaim C p (tableFn p (C.width 0) xs) 0 := by
  have hEq := evalTableMLEMod_eq_mod_iff p (C.width 0) xs st.point st.value
  by_cases hok : st.ok
  · simp [LayerState.trueClaim, LayerState.toClaim?, hok, LayeredCircuit.layerLang,
      LayeredCircuit.value, LayerClaim.ofPoint, LayerClaim.value, LayerClaim.point, hEq]
  · simp [LayerState.trueClaim, LayerState.toClaim?, hok]

private theorem closeTo_outputSamplers (C : LayeredCircuit) (p cw : ℕ) [Fact p.Prime] :
    PerChallenge.CloseTo (C.outputSpec (F := ZMod p)) (C.outputStep (F := ZMod p)).verifier.samplers
      (OracleComp.replicateFin (C.width C.depth) (Nat.cast <$> sampleModNat cw p), ())
      ((C.width C.depth : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) / 2 ^ cw), ()) := by
  refine ⟨?_, trivial⟩
  rw [ProbComp.eval_uniform]
  simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
    (closeTo_of_dist_le_ofReal (dist_replicateFin_sampleModNat_le (C.width C.depth) cw p)).symm

private theorem guarded_verifier_sound {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    [Fact inst.modulus.Prime]
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hbad : ¬ inst.CorrectOutputFor circuit) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck circuit (LineEquation.guardCheck circuit check) inst) P ≤
      (layerCost (circuit inst.index) : ℝ≥0∞) / inst.modulus := by
  let C := circuit inst.index
  let p := inst.modulus
  let cw := coinBits p (challengeCount C)
  let ε : ℝ≥0∞ := ENNReal.ofReal ((p : ℝ) / 2 ^ cw)
  let x := tableFn p (C.width 0) inst.input
  let D := tableFn p (C.width C.depth) inst.claimedOutput
  let outputPart := outputPrefix C p cw inst.claimedOutput
  let layer := layerExecWith circuit (LineEquation.guardCheck circuit check) inst cw
  let good (i : ℕ) : Set (LayerState × P.State) := {a | a.1.trueClaim C p x i}
  let terminal (st : LayerState) := st.ok && decide
    (evalTableMLEMod p (C.width 0) inst.input st.point = st.value % p)
  let tailError := PerChallenge.sum _ (C.descendError (F := ZMod p) C.depth) +
    PerChallenge.sum _ (descendCloseErrors C p ε C.depth)
  have hprog : verifierWithLineCheck circuit (LineEquation.guardCheck circuit check) inst =
      outputPart >>= fun st => terminal <$> OracleComp.iterate C.depth layer st := by
    simp only [verifierWithLineCheck, runLayers, hmin, decide_true, ↓reduceIte, outputPart,
      terminal, map_eq_pure_bind, C, p, cw, layer]
  have hinit : (P.run outputPart P.init).toOuterMeasure (good C.depth) ≤
      (C.width C.depth : ℝ≥0∞) / Fintype.card (ZMod p) + (C.width C.depth : ℝ≥0∞) * ε := by
    have hclose := closeTo_outputSamplers C p cw
    have hs := runWordState_sound _ (vecChallengeCodec p (C.width C.depth), ()) hclose
      (C.outputStep_rbrSound x).sound (some D) (by
        intro y hy
        obtain rfl : y = D := (Option.some.inj hy).symm
        exact hbad) P P.init
    have heq := congrArg (fun μ => μ.toOuterMeasure
      {r | ∃ y ∈ C.layerLang C.depth (C.value x C.depth), r.1 = some y})
      (runWith_outputPrefix C p cw inst.claimedOutput P.respond P.init)
    rw [PMF.toOuterMeasure_map_apply] at heq
    refine heq.le.trans ?_
    simpa only [D, Complexity.Prover.run_eq_runWith, PerChallenge.sum, add_zero] using hs
  have hdesc : (P.run (verifierWithLineCheck circuit (LineEquation.guardCheck circuit check) inst)
      P.init).toOuterMeasure {a | a.1 = true} ≤
      ((P.run outputPart P.init).toOuterMeasure (good C.depth)) + tailError := by
    rw [hprog, Complexity.Prover.run_eq_runWith, ProbOracleComp.runWith_bind]
    apply Probability.PMF.toOuterMeasure_bind_le_add _ _ (good C.depth) _ tailError
    intro a ha hag
    have hr := remaining_of_mem_outputPrefix C p cw inst.claimedOutput a.1
      (ProbOracleComp.mem_support_of_mem P.respond ha)
    rw [ProbOracleComp.runWith_map, PMF.toOuterMeasure_map_apply]
    convert guarded_descend_sound circuit check inst cw x P C.depth le_rfl a.1 hr hag a.2 using 1
    congr 1
    ext r
    exact final_test_true_iff C p inst.input r.1
  rw [acceptProb, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  refine hdesc.trans ((add_le_add_left hinit _).trans ?_)
  have hsum := sum_gkrCloseErrors_le C p
  change PerChallenge.sum _ (PerChallenge.append _ _ _
    (descendCloseErrors C p ε C.depth)) ≤ _ at hsum
  rw [PerChallenge.sum_append] at hsum
  simp only [PerChallenge.sum, add_zero] at hsum
  have halg : (C.width C.depth : ℝ≥0∞) / Fintype.card (ZMod p) +
      PerChallenge.sum _ (C.descendError (F := ZMod p) C.depth) =
        ((C.width C.depth + ∑ i ∈ Finset.range C.depth, 5 * C.width i : ℕ) : ℝ≥0∞) / p := by
    simpa only [ZMod.card] using C.outputError_add_sum_descendError (F := ZMod p)
  dsimp only [tailError]
  rw [add_add_add_comm, halg]
  refine (add_le_add_right hsum _).trans_eq ?_
  rw [← ENNReal.add_div, add_comm, ← Nat.cast_one (R := ℝ≥0∞), ← Nat.cast_add,
    ← Nat.add_assoc, ← layerCost_eq_finset]

/-- Soundness of the word GKR loop with delegated wiring checks against an arbitrary stateful
prover. On an incorrect output, the algebraic reductions and finite-coin sampling contribute
`layerCost / modulus`. Amplified line checks cost at most a further `1 / 100` in total. -/
theorem acceptProb_verifierWithLineCheck_sound {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (hsound : ∀ q, ¬ q.Correct circuit → ∀ P, acceptProb (check q) P ≤
      (100 * max 1 ((circuit q.index).depth) : ℝ≥0∞)⁻¹)
    (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hbad : ¬ inst.CorrectOutputFor circuit) (P : Complexity.Prover Unit) :
    acceptProb (verifierWithLineCheck circuit check inst) P ≤
      (layerCost (circuit inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  by_cases hmin : minModulus (circuit inst.index) ≤ inst.modulus
  · have : Fact inst.modulus.Prime := ⟨hp⟩
    exact (acceptProb_verifierWithLineCheck_le_guarded circuit check hsound inst P).trans
      (add_le_add_left (guarded_verifier_sound circuit check inst hmin hbad P) _)
  · have hzero : acceptProb (verifierWithLineCheck circuit check inst) P = 0 := by
      apply Complexity.acceptProb_eq_zero P
      simp [verifierWithLineCheck, runLayers, hmin, Complexity.Prover.run_pure]
    rw [hzero]
    exact zero_le

private theorem challengeCodecsLawful_append :
    ∀ {s₁ s₂ : Spec} {c₁ : RoundCodecs s₁} {c₂ : RoundCodecs s₂},
      RoundCodecs.ChallengesLawful c₁ → RoundCodecs.ChallengesLawful c₂ →
      RoundCodecs.ChallengesLawful (roundCodecsAppend s₁ c₁ c₂)
  | [], _, (), _, _, h2 => h2
  | .prover _ _ :: s₁, _, (_, _), _, h1, h2 => challengeCodecsLawful_append (s₁ := s₁) h1 h2
  | .verifier _ :: s₁, _, (_, _), _, ⟨hc, h1⟩, h2 =>
      ⟨hc, challengeCodecsLawful_append (s₁ := s₁) h1 h2⟩

private theorem challengeCodecsLawful_sumcheck (p : ℕ) [Fact p.Prime] :
    ∀ k, RoundCodecs.ChallengesLawful (sumcheckCodecs p k)
  | 0 => trivial
  | k + 1 => challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p k)
      ⟨fieldChallengeCodec_lawful, trivial⟩

private theorem challengeCodecsLawful_descend (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] :
    ∀ m, RoundCodecs.ChallengesLawful (descendCodecs C p m)
  | 0 => trivial
  | m + 1 => challengeCodecsLawful_append
      (challengeCodecsLawful_append (challengeCodecsLawful_sumcheck p (C.sumcheckVars m))
        ⟨fieldChallengeCodec_lawful, trivial⟩)
      (challengeCodecsLawful_descend C p m)

private theorem challengeCodecsLawful_gkrCodecs (C : LayeredCircuit) (p : ℕ) [Fact p.Prime] :
    RoundCodecs.ChallengesLawful (gkrCodecs C p) :=
  challengeCodecsLawful_append ⟨vecChallengeCodec_lawful, trivial⟩
    (challengeCodecsLawful_descend C p C.depth)

private theorem validStrat_append {α β : Type} {Q : α → Prop} {R : β → Prop} :
    ∀ (s₁ : Spec) {s₂ : Spec} (c₁ : RoundCodecs s₁) (c₂ : RoundCodecs s₂)
      (st₁ : ProverStrategy (ProbOracleComp OracleSpec.empty) s₁ α)
      (next : α → ProbOracleComp OracleSpec.empty
        (ProverStrategy (ProbOracleComp OracleSpec.empty) s₂ β)),
      ProverStrategy.ValidForCodecs Q s₁ c₁ st₁ →
      (∀ a, Q a → ∀ st₂ ∈ OracleComp.support (next a), ProverStrategy.ValidForCodecs R s₂ c₂ st₂) →
      ∀ st ∈ OracleComp.support (ProverStrategy.append s₁ s₂ st₁ next),
        ProverStrategy.ValidForCodecs R (s₁ ++ s₂) (roundCodecsAppend s₁ c₁ c₂) st
  | [], _, (), _, a, next, h1, h2, st, hst => h2 a h1 st hst
  | .prover _ _ :: s₁, s₂, (c, cs₁), c₂, st₁, next, h1, h2, st, hst => by
      simp only [ProverStrategy.append, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst
      subst hst
      intro m rest hm
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hm
      obtain ⟨⟨m', st₁'⟩, hst1, rest', hrest', hEq⟩ := hm
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨hdec, hvalid1⟩ := h1 m st₁' hst1
      exact ⟨hdec, validStrat_append s₁ cs₁ c₂ st₁' next hvalid1 h2 rest hrest'⟩
  | .verifier _ :: s₁, s₂, (_, cs₁), c₂, st₁, next, h1, h2, st, hst => by
      simp only [ProverStrategy.append, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst
      subst hst
      intro ch rest hrest
      simp only [OracleComp.mem_supportWith_bind_iff] at hrest
      obtain ⟨st₁', hst1, hrest'⟩ := hrest
      exact validStrat_append s₁ cs₁ c₂ st₁' next (h1 ch st₁' hst1) h2 rest hrest'

private theorem validStrat_bindLeaf {α β : Type} {Q : α → Prop} :
    ∀ (s : Spec) (c : RoundCodecs s)
      (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α)
      (f : Transcript s → α → ProbOracleComp OracleSpec.empty β),
      ProverStrategy.ValidForCodecs Q s c st →
      ∀ st' ∈ OracleComp.support (ProverStrategy.bindLeaf s st f),
        ProverStrategy.ValidForCodecs (fun _ => True) s c st'
  | [], (), _, _, _, _, _ => trivial
  | .prover _ _ :: s, (c, cs), st, f, h, st', hst' => by
      simp only [ProverStrategy.bindLeaf, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hst'
      subst hst'
      intro m rest hm
      simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hm
      obtain ⟨⟨m', st₁⟩, hst1, rest', hrest', hEq⟩ := hm
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      obtain ⟨hdec, hv⟩ := h m st₁ hst1
      exact ⟨hdec, validStrat_bindLeaf s cs st₁ _ hv rest hrest'⟩
  | .verifier _ :: s, (_, cs), st, f, h, st', hst' => by
      simp only [ProverStrategy.bindLeaf, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hst'
      subst hst'
      intro ch rest hrest
      simp only [OracleComp.mem_supportWith_bind_iff] at hrest
      obtain ⟨st₁, hst1, hrest'⟩ := hrest
      exact validStrat_bindLeaf s cs st₁ _ (h ch st₁ hst1) rest hrest'

private def PerChallenge.SuppSub :
    (s : Spec) → PerChallenge ProbComp s → PerChallenge ProbComp s → Prop
  | [], (), () => True
  | .prover _ _ :: s, smp₁, smp₂ => PerChallenge.SuppSub s smp₁ smp₂
  | .verifier _ :: s, (d₁, smp₁), (d₂, smp₂) =>
      (ProbComp.eval d₁).support ⊆ (ProbComp.eval d₂).support ∧ PerChallenge.SuppSub s smp₁ smp₂

private theorem support_runStrategy_mono {α : Type} :
    ∀ (s : Spec) (smp₁ smp₂ : PerChallenge ProbComp s),
      PerChallenge.SuppSub s smp₁ smp₂ →
      ∀ (st : ProverStrategy (ProbOracleComp OracleSpec.empty) s α),
        (plainLaw (runStrategy s smp₁ st)).support ⊆
          (plainLaw (runStrategy s smp₂ st)).support
  | [], (), (), _, _, _, hx => hx
  | .prover _ _ :: s, smp₁, smp₂, hsub, st, ⟨⟨m, τ⟩, a⟩, hx => by
      simp only [runStrategy, plainLaw_bind, plainLaw_pure, PMF.mem_support_bind_iff,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hx ⊢
      obtain ⟨⟨m', st'⟩, hst', ⟨τ', a'⟩, hr, ⟨rfl, rfl⟩, rfl⟩ := hx
      exact ⟨⟨m, st'⟩, hst', (τ, a),
        support_runStrategy_mono s smp₁ smp₂ hsub st' hr, ⟨rfl, rfl⟩, rfl⟩
  | .verifier _ :: s, (d₁, smp₁), (d₂, smp₂), ⟨hd, hsub⟩, st, ⟨⟨ch, τ⟩, a⟩, hx => by
      simp only [runStrategy, plainLaw_bind, plainLaw_sample, plainLaw_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx ⊢
      obtain ⟨ch', hch', st', hst', ⟨τ', a'⟩, hr, ⟨rfl, rfl⟩, rfl⟩ := hx
      exact ⟨ch, hd hch', st', hst', (τ, a),
        support_runStrategy_mono s smp₁ smp₂ hsub st' hr, ⟨rfl, rfl⟩, rfl⟩

private theorem support_plainLaw_runStrategy_mono {α : Type}
    (s : Spec) {smp₁ smp₂ : PerChallenge ProbComp s} (hsub : PerChallenge.SuppSub s smp₁ smp₂)
    (P : ProbOracleComp OracleSpec.empty (ProverStrategy (ProbOracleComp OracleSpec.empty) s α)) :
    (plainLaw (P >>= runStrategy s smp₁)).support ⊆
      (plainLaw (P >>= runStrategy s smp₂)).support := by
  intro x hx
  simp only [plainLaw_bind, PMF.mem_support_bind_iff] at hx ⊢
  obtain ⟨st, hst, hx'⟩ := hx
  exact ⟨st, hst, support_runStrategy_mono s smp₁ smp₂ hsub st hx'⟩

private theorem suppSub_perChallenge_append :
    ∀ {s₁ s₂ : Spec} {a₁ b₁ : PerChallenge ProbComp s₁} {a₂ b₂ : PerChallenge ProbComp s₂},
      PerChallenge.SuppSub s₁ a₁ b₁ → PerChallenge.SuppSub s₂ a₂ b₂ →
      PerChallenge.SuppSub (s₁ ++ s₂) (PerChallenge.append s₁ s₂ a₁ a₂)
        (PerChallenge.append s₁ s₂ b₁ b₂)
  | [], _, _, _, _, _, _, h2 => h2
  | .prover _ _ :: s₁, _, _, _, _, _, h1, h2 =>
      suppSub_perChallenge_append (s₁ := s₁) h1 h2
  | .verifier _ :: s₁, _, _, _, _, _, ⟨hd, h1⟩, h2 =>
      ⟨hd, suppSub_perChallenge_append (s₁ := s₁) h1 h2⟩

private theorem suppSub_gkrSamplers (C : LayeredCircuit) {p cw : ℕ} [Fact p.Prime]
    (x : (Fin (C.width 0) → Bool) → ZMod p) :
    PerChallenge.SuppSub (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
      (gkrSamplers C p cw) (C.protocol x).verifier.samplers := by
  have hunif : ∀ {α : Type} [Fintype α] [Nonempty α] (d : ProbComp α),
      (ProbComp.eval d).support ⊆ (ProbComp.eval (ProbComp.uniform α)).support := fun d y _ => by
    rw [ProbComp.eval_uniform, PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  have hsc : ∀ k, PerChallenge.SuppSub (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
      (sumcheckSamplersApprox p cw k) (Sumcheck.samplers (ZMod p) k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih => exact suppSub_perChallenge_append ih ⟨hunif _, trivial⟩
  have hdesc : ∀ m, PerChallenge.SuppSub (C.descendSpec (F := ZMod p) m)
      (descendSamplersApprox C p cw m) (C.descend x m).verifier.samplers := by
    intro m
    induction m with
    | zero => trivial
    | succ m ih =>
      change PerChallenge.SuppSub (C.layerSpec (F := ZMod p) m ++ C.descendSpec (F := ZMod p) m)
        (PerChallenge.append (C.layerSpec (F := ZMod p) m) (C.descendSpec (F := ZMod p) m)
          (layerSamplersApprox C p cw m) (descendSamplersApprox C p cw m))
        (PerChallenge.append (C.layerSpec (F := ZMod p) m) (C.descendSpec (F := ZMod p) m)
          (C.layer x m).verifier.samplers (C.descend x m).verifier.samplers)
      refine suppSub_perChallenge_append ?_ ih
      change PerChallenge.SuppSub
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars m) ++
          Sumcheck.roundSpec (ZMod p))
        (PerChallenge.append _ _ (sumcheckSamplersApprox p cw (C.sumcheckVars m))
          (Nat.cast <$> sampleModNat cw p, ()))
        (PerChallenge.append _ _ (Sumcheck.samplers (ZMod p) (C.sumcheckVars m))
          (ProbComp.uniform (ZMod p), ()))
      exact suppSub_perChallenge_append (hsc (C.sumcheckVars m)) ⟨hunif _, trivial⟩
  change PerChallenge.SuppSub
    (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
    (gkrSamplers C p cw)
    (PerChallenge.append (C.outputSpec (F := ZMod p)) (C.descendSpec (F := ZMod p) C.depth)
      (ProbComp.uniform _, ()) (C.descend x C.depth).verifier.samplers)
  exact suppSub_perChallenge_append ⟨hunif _, trivial⟩ (hdesc C.depth)

private theorem validStrat_protocol (C : LayeredCircuit) {p : ℕ} [Fact p.Prime]
    (x : (Fin (C.width 0) → Bool) → ZMod p)
    (D : (Fin (C.width C.depth) → Bool) → ZMod p) :
    ∀ st ∈ OracleComp.support ((C.protocol x).prover D ()),
      ProverStrategy.ValidForCodecs (fun _ => True)
        (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth)
        (gkrCodecs C p) st := by
  have hSumcheck : ∀ {n : ℕ} (P : MvPolynomial (Fin n) (ZMod p)), (∀ v, P.degreeOf v ≤ 2) →
      ∀ k, k ≤ n → ∀ (claim : Sumcheck.Claim (ZMod p) 0) st,
        st ∈ OracleComp.support
          ((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
            (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
            (Sumcheck.round 2 P) k).prover claim ()) →
        ProverStrategy.ValidForCodecs (fun _ => True)
          (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k) (sumcheckCodecs p k) st := by
    intro n P hP k hk
    induction k with
    | zero => intro _ _ _; trivial
    | succ k ih =>
      intro claim st hst
      change st ∈ OracleComp.support
        (((Reduction.iterate (s := fun _ => Sumcheck.roundSpec (ZMod p))
          (S := Sumcheck.Claim (ZMod p)) (W := fun _ => Unit)
          (Sumcheck.round 2 P) k).prover claim ()) >>= fun st₁ =>
          ProverStrategy.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
            (Sumcheck.roundSpec (ZMod p)) st₁ fun ⟨claim', _⟩ =>
            (Sumcheck.round 2 P k).prover claim' ()) at hst
      obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
      refine validStrat_append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) k)
        (sumcheckCodecs p k) (polyProverCodec p 2, fieldChallengeCodec p, ())
        st₁ _ (ih (by omega) claim st₁ hst₁) ?_ st hst'
      intro ⟨claim', _⟩ _ st₂ hst₂
      simp only [Sumcheck.round, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst₂
      subst hst₂
      intro g st₃ hg
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hg
      rcases hg with ⟨rfl, rfl⟩
      refine ⟨?_, fun _ _ _ => trivial⟩
      simp only [polyProverCodec, ProverCodec.ofTotal]
      congr 1
      exact decodePoly_take_encodePoly (Sumcheck.natDegree_roundPoly_le 2 P hP (by omega) _)
  have hLayer : ∀ i (claim : LayerClaim C (ZMod p) (i + 1)) st,
        st ∈ OracleComp.support ((C.layer x i).prover claim ()) →
      ProverStrategy.ValidForCodecs (fun _ => True) (C.layerSpec (F := ZMod p) i)
        (layerCodecs C p i) st := by
    intro i claim st hst
    change st ∈ OracleComp.support
      (((C.sumcheckStage i (C.value x i)).prover claim ()) >>= fun st₁ =>
        ProverStrategy.append (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars i))
          (Sumcheck.roundSpec (ZMod p)) st₁ fun ⟨endClaim, _⟩ =>
          (C.lineStep i (C.value x i)).prover endClaim ()) at hst
    obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
    have hv1 : ProverStrategy.ValidForCodecs (fun _ => True)
        (iterSpec (fun _ => Sumcheck.roundSpec (ZMod p)) (C.sumcheckVars i))
        (sumcheckCodecs p (C.sumcheckVars i)) st₁ := by
      simp only [LayeredCircuit.sumcheckStage, Sumcheck.bundleRounds, Reduction.bundle,
        OracleComp.mem_supportWith_bind_iff] at hst₁
      obtain ⟨st₀, hst₀, hbl⟩ := hst₁
      exact validStrat_bindLeaf _ _ st₀ _
        (hSumcheck (C.summand i (C.value x i) claim.1)
          (C.degreeOf_summand_le i (C.value x i) claim.1)
          (C.sumcheckVars i) le_rfl claim.2 st₀ hst₀) st₁ hbl
    refine validStrat_append _ (sumcheckCodecs p (C.sumcheckVars i))
      (polyProverCodec p (C.width i), fieldChallengeCodec p, ()) st₁ _ hv1 ?_ st hst'
    intro ⟨endClaim, _⟩ _ st₂ hst₂
    simp only [LayeredCircuit.lineStep, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst₂
    subst hst₂
    intro q st₃ hq
    simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hq
    rcases hq with ⟨rfl, rfl⟩
    refine ⟨?_, fun _ _ _ => trivial⟩
    simp only [polyProverCodec, ProverCodec.ofTotal]
    congr 1
    exact decodePoly_take_encodePoly (natDegree_restrictLine_le _ _ _)
  have hDesc : ∀ m (claim : LayerClaim C (ZMod p) m) st,
        st ∈ OracleComp.support ((C.descend x m).prover claim ()) →
      ProverStrategy.ValidForCodecs (fun _ => True) (C.descendSpec (F := ZMod p) m)
        (descendCodecs C p m) st := by
    intro m
    induction m with
    | zero => intro _ _ _; trivial
    | succ m ih =>
      intro claim st hst
      change st ∈ OracleComp.support
        (((C.layer x m).prover claim ()) >>= fun st₁ =>
          ProverStrategy.append (C.layerSpec (F := ZMod p) m) (C.descendSpec (F := ZMod p) m)
            st₁ fun ⟨nextClaim, _⟩ => (C.descend x m).prover nextClaim ()) at hst
      obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
      refine validStrat_append _ (layerCodecs C p m) (descendCodecs C p m) st₁ _
        (hLayer m claim st₁ hst₁) (fun ⟨nextClaim, _⟩ _ st₂ hst₂ =>
          ih nextClaim st₂ hst₂) st hst'
  intro st hst
  change st ∈ OracleComp.support
    (((C.outputStep (F := ZMod p)).prover D ()) >>= fun st₁ =>
      ProverStrategy.append (C.outputSpec (F := ZMod p))
        (C.descendSpec (F := ZMod p) C.depth) st₁ fun ⟨nextClaim, _⟩ =>
        (C.descend x C.depth).prover nextClaim ()) at hst
  obtain ⟨st₁, hst₁, hst'⟩ := OracleComp.mem_supportWith_bind_iff.mp hst
  simp only [LayeredCircuit.outputStep, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst₁
  subst hst₁
  refine validStrat_append (Q := fun _ : LayerClaim C (ZMod p) C.depth × Unit => True)
    (R := fun _ : Unit × Unit => True) (C.outputSpec (F := ZMod p))
    (vecChallengeCodec p (C.width C.depth), ()) (descendCodecs C p C.depth)
    (fun r => pure (.ofPoint r (eval r (multilinearExtension D)), ()))
    (fun ⟨nextClaim, _⟩ => (C.descend x C.depth).prover nextClaim ())
    (fun ch st₂ hst₂ => by
      simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff] at hst₂
      subst hst₂
      trivial)
    (fun ⟨nextClaim, _⟩ _ st₂ hst₂ => hDesc C.depth nextClaim st₂ hst₂) st hst'

private theorem exactVerifier_complete {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.layer < (circuit q.index).depth → 0 < q.modulus →
      (check q = true ↔ q.Correct circuit)) (inst : Instance I) (hp : Nat.Prime inst.modulus)
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor circuit) :
    ∃ P : Cslib.Complexity.Prover Unit,
      acceptProb (verifierWithLineCheck circuit (fun q => pure (check q)) inst) P = 1 := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  let C := circuit inst.index
  let p := inst.modulus
  let cw := coinBits p (challengeCount C)
  let x := tableFn p (C.width 0) inst.input
  let D := tableFn p (C.width C.depth) inst.claimedOutput
  let Pcomp := (C.protocol x).prover D ()
  let P : Cslib.Complexity.Prover Unit := honestWordProver (gkrCodecs C p) Pcomp
  refine ⟨P, ?_⟩
  have hRunSim :
      (P.run (verifierWithLineCheck circuit (fun q => pure (check q)) inst) P.init).map Prod.fst =
        (P.run ((C.protocol x).verifier.wordVerifierWith (gkrCodecs C p) (gkrSamplers C p cw) D)
          P.init).map Prod.fst := by
    simp only [Complexity.Prover.run_eq_runWith,
      runWith_exactVerifier circuit check hcheck inst hmin]
    rfl
  have hLaw :
      (P.run ((C.protocol x).verifier.wordVerifierWith (gkrCodecs C p) (gkrSamplers C p cw) D)
        P.init).map Prod.fst =
        (plainLaw (Pcomp >>= runStrategy _ (gkrSamplers C p cw))).map
          (fun r => true && ((C.protocol x).verifier.outputOn D r.1).isSome) := by
    have hEmbed :=
      runWith_honestWordState_runWordRounds_embed_of_valid
        (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) (gkrCodecs C p)
        (challengeCodecsLawful_gkrCodecs C p) (gkrSamplers C p cw) Pcomp
        (HonestWordState.respond _ (gkrCodecs C p)) id
        (fun _ _ => by simp [Prod.map_id, PMF.map_id]) (validStrat_protocol C x D)
    have hMap := congrArg (PMF.map (fun out : Bool × Transcript
        (C.outputSpec (F := ZMod p) ++ C.descendSpec (F := ZMod p) C.depth) =>
      out.1 && ((C.protocol x).verifier.outputOn D out.2).isSome)) hEmbed
    simpa only [Complexity.Prover.run_eq_runWith, Verifier.wordVerifierWith,
      ProbOracleComp.runWith_map, P, honestWordProver, PMF.map_comp, Function.comp_def,
      Prod.map, id_eq] using hMap
  have hFalse : ((P.run (verifierWithLineCheck circuit (fun q => pure (check q)) inst)
      P.init).map Prod.fst) false = 0 := by
    rw [hRunSim, hLaw, PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨r, hr, hfalse⟩
    have hrFull := support_plainLaw_runStrategy_mono _ (suppSub_gkrSamplers C x) Pcomp hr
    have hComp := C.protocol_complete x D ()
      (by simpa [Instance.CorrectOutputFor, C, p, x, D] using hcorr)
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply] at hComp
    have hNotIn : Execution.mk r.1 ((C.protocol x).verifier.outputOn D r.1) r.2 ∉
        {e | ¬ (e.output = some e.result.1 ∧ Accept e.result.1 e.result.2)} := by
      exact Set.disjoint_left.mp ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).mp
        (le_antisymm hComp zero_le)) hrFull
    simp only [Set.mem_ofPred_eq, not_not] at hNotIn
    obtain ⟨hout, _⟩ := hNotIn
    dsimp only at hfalse
    rw [hout] at hfalse
    simp at hfalse
  have hSum := ((P.run (verifierWithLineCheck circuit (fun q => pure (check q)) inst)
    P.init).map Prod.fst).tsum_coe
  rw [tsum_bool] at hSum
  rw [hFalse, zero_add] at hSum
  exact hSum

/-- A log-space-uniform Boolean wiring predicate suffices for the native word GKR loop on
prime moduli. When the prime meets `minModulus`, a stateful honest prover is accepted with
certainty on each correct output. For incorrect outputs the error is at most
`layerCost / modulus + 1 / 100`. The checker has a strict native polynomial clock on each line
equation. The honest prover is computationally unbounded. -/
private theorem exists_complete_sound_of_lineLanguage {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit}
    (hd : ComputableInPolyTime (fun i => (C i).depth) encI encNat)
    (hline : {q : LineEquation I | q.Correct C} ∈ PSPACE (encLineEquation I encI)) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C →
        ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  classical
  obtain ⟨V, answer, limit, hV, hl, hb, hc, hs⟩ := exists_statelessLineVerifier hd hline
  let check := LineEquation.withMessages encI V limit
  have hcheck := LineEquation.isOraclePPTOn_withMessages encI hV hl
  refine ⟨check, hcheck, ?_,
    acceptProb_verifierWithLineCheck_sound C check
      (fun q hq P => LineEquation.withMessages_sound encI limit q _ (hs q hq) P)⟩
  intro inst hp hmin hcorr
  let exactCheck (q : LineEquation I) : Bool := decide (q.Correct C)
  obtain ⟨P, hP⟩ := exactVerifier_complete C exactCheck (fun _ _ _ => decide_eq_true_iff)
    inst hp hmin hcorr
  let P' := LineEquation.combinedProver encI C answer P
  refine ⟨P', ?_⟩
  have heq := runWith_verifierWithLineCheck_congr C check (fun q => pure (exactCheck q)) inst
    P'.respond P.respond
    (fun n => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inl ⟨n, rfl⟩))
    (fun ns => LineEquation.combinedProver_ordinary encI C answer P _ (Or.inr ⟨ns, rfl⟩))
    (fun q s => LineEquation.combinedProver_withMessages encI C V answer limit hb hc P q s) P.init
  simpa only [acceptProb, Prover.run_eq_runWith] using
    congrArg (fun μ => μ.map Prod.fst true) heq |>.trans hP

/-- A log-space-uniform Boolean wiring predicate suffices for the native word GKR loop on
prime moduli. When the prime meets `minModulus`, a stateful honest prover is accepted with
certainty on each correct output. For incorrect outputs the error is at most
`layerCost / modulus + 1 / 100`. The checker has a strict native polynomial clock on each line
equation. The honest prover is computationally unbounded. -/
theorem exists_complete_sound_uniformVerifier {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ check : LineEquation I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encLineEquation I encI) encBool check ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C →
        ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  exact exists_complete_sound_of_lineLanguage
    (ComputableInPolyTime.unary_to_binary.comp hu.depth_polyTime) (lineEquation_mem_PSPACE hu)

/-- The Boolean input and the one-hot target output of the padded arithmetic circuit. -/
@[expose] def Instance.ofBooleanWord (p : ℕ) (word : List Bool) : Instance ℕ :=
  ⟨word.length, p, word.map Bool.toNat, [1]⟩

private theorem prefixedInput_inO {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList) :
    ∃ d, ComputableInO (fun x : List Bool × InputTableClaim =>
        prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat)
      (encProd encBits encInputTableClaim) encNatList
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ d)
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ d) := by
  open ComputableInO in
  have hbits : ComputableInO (fun w : List Bool => w.map Bool.toNat) encBits encNatList
      (fun w => w.length) (fun w => w.length) :=
    Universal.computableInO_map_eBit.of_enc_eq fun w => by
      induction w with
      | nil => rfl
      | cons b ws ih =>
        cases b <;> (simp only [List.map_cons, encNatList, encList_cons, ih]; congr 1)
  have hmod : ComputableInO (fun x : List Bool × InputTableClaim => x.2.evaluation.modulus)
      (encProd encBits encInputTableClaim) encNat
      (fun x => (encProd encBits encInputTableClaim x).length)
      (fun x => (encProd encBits encInputTableClaim x).length) :=
    encTablePoint_modulus_inO.comp_linear
      (encInputTableClaim_evaluation_inO.comp_linear (snd encBits encInputTableClaim))
  obtain ⟨dp, _, hpDeg⟩ := hpref.exists_degree
  have hpf : ComputableInO (fun x : List Bool × InputTableClaim =>
        prefixInput x.2.evaluation.modulus)
      (encProd encBits encInputTableClaim) encNatList
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ (dp + 1))
      (fun x => (x.1.length + 1) + ((encInputTableClaim x.2).length + 1) ^ (dp + 1)) := by
    refine (hpDeg.inO.comp hmod).mono 4 (fun x => ?_) (fun x => ?_)
    all_goals
      have hm := (encTablePoint_modulus_length_le x.2.evaluation).trans
        (encInputTableClaim_evaluation_length_le x.2)
      have hpow : ((encNat x.2.evaluation.modulus).length + 1) ^ dp ≤
          ((encInputTableClaim x.2).length + 1) ^ (dp + 1) :=
        (Nat.pow_le_pow_left (by omega) dp).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hlin : (encInputTableClaim x.2).length ≤
          ((encInputTableClaim x.2).length + 1) ^ (dp + 1) :=
        (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
      enc_len at hm ⊢
  have hmap := hbits.comp_linear (fst encBits encInputTableClaim)
  have hraw := ComputableInO.append (encOut := encNatList) hpf hmap
    (g := fun x => prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat)
    (fun x => by simp [encNatList, encList_append])
  refine ⟨dp + 1, hraw.mono 4 (fun x => ?_) (fun x => ?_)⟩
  all_goals
    have hlin : (encInputTableClaim x.2).length ≤
        ((encInputTableClaim x.2).length + 1) ^ (dp + 1) :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    enc_len

private theorem prefixedInputTable_bound {prefixInput : ℕ → List ℕ} {cl dl d E : ℕ}
    (hlO : ∀ m, (encNatList (prefixInput m)).length ≤ cl * ((encNat m).length + 1) ^ dl)
    (hE : dl + d ≤ E) (w : List Bool) (q : InputTableClaim) :
    ((encNatList (prefixInput q.evaluation.modulus ++ w.map Bool.toNat)).length + 1) *
        (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d ≤
      cl * 8 ^ d * ((encInputTableClaim q).length + 1) ^ E +
        3 * ((w.length + 1) * (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d) := by
  have hm := (encTablePoint_modulus_length_le q.evaluation).trans
    (encInputTableClaim_evaluation_length_le q)
  have hpf_len : (encNatList (prefixInput q.evaluation.modulus)).length ≤
      cl * ((encInputTableClaim q).length + 1) ^ dl :=
    (hlO q.evaluation.modulus).trans (Nat.mul_le_mul_left cl (Nat.pow_le_pow_left (by omega) dl))
  have hbits_len : (encNatList (w.map Bool.toNat)).length ≤ 3 * w.length := by
    simpa [Nat.mul_comm] using length_encList_le encNat (w.map Bool.toNat) (b := 1) fun v hv => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      cases b <;> decide
  have hFd_le : (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d ≤
      8 ^ d * ((encInputTableClaim q).length + 1) ^ d := by
    have hwq := (encTablePoint_width_length_le q.evaluation).trans
      (encInputTableClaim_evaluation_length_le q)
    have hlog : q.evaluation.modulus.log2 ≤ (encNat q.evaluation.modulus).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size _
    simp only [encUnary_apply, List.length_replicate] at hwq
    simpa only [Nat.mul_pow] using Nat.pow_le_pow_left
      (by omega : q.evaluation.width + q.evaluation.modulus.log2 + 8 ≤
        8 * ((encInputTableClaim q).length + 1)) d
  have hxs : (encNatList (prefixInput q.evaluation.modulus ++ w.map Bool.toNat)).length + 1 ≤
      cl * ((encInputTableClaim q).length + 1) ^ dl + 3 * (w.length + 1) := by
    simp only [encNatList, encList_append, List.length_append] at hpf_len hbits_len ⊢
    omega
  refine (Nat.mul_le_mul_right _ hxs).trans ?_
  rw [add_mul, mul_assoc 3]
  refine Nat.add_le_add_right ((Nat.mul_le_mul_left _ hFd_le).trans ?_) _
  rw [show cl * ((encInputTableClaim q).length + 1) ^ dl *
        (8 ^ d * ((encInputTableClaim q).length + 1) ^ d) =
      cl * 8 ^ d * ((encInputTableClaim q).length + 1) ^ (dl + d) by rw [pow_add]; ring]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hE)

private theorem prefixedInputTable_inO {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList) :
    ∃ e d, ComputableInO
      (fun x : List Bool × InputTableClaim =>
        x.2.accepts (prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat))
      (encProd encBits encInputTableClaim) encBool
      (fun x => ((encInputTableClaim x.2).length + 1) ^ e +
        (x.1.length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d)
      (fun x => ((encInputTableClaim x.2).length + 1) ^ e +
        (x.1.length + 1) * (x.2.evaluation.width + x.2.evaluation.modulus.log2 + 8) ^ d) := by
  open ComputableInO in
  obtain ⟨e0, d, hacc⟩ := inputTableClaim_inO
  obtain ⟨dp, happ⟩ := prefixedInput_inO hpref
  obtain ⟨cl, dl, hlO⟩ := hpref.polyBounded_length.exists_le
  have hcomp := hacc.comp (happ.prod (snd encBits encInputTableClaim))
  let E := max e0 (max dp dl) + d + 2
  refine ⟨E, d, hcomp.mono (cl * 8 ^ d + 10) ?_ ?_⟩ <;> rintro ⟨w, q⟩
  all_goals
    have hpowE {k : ℕ} (hk : k ≤ E) :
        ((encInputTableClaim q).length + 1) ^ k ≤ ((encInputTableClaim q).length + 1) ^ E :=
      Nat.pow_le_pow_right (by omega) hk
    have hpowE1 := hpowE (show e0 ≤ E by dsimp [E]; omega)
    have hpowE2 := hpowE (show dp ≤ E by dsimp [E]; omega)
    have hlin : (encInputTableClaim q).length ≤ ((encInputTableClaim q).length + 1) ^ E :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by dsimp [E]; omega) _)
    have hwF : w.length + 1 ≤
        (w.length + 1) * (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d :=
      Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
    have hterm := prefixedInputTable_bound hlO (show dl + d ≤ E by dsimp [E]; omega) w q
    have hprod : (encProd encBits encInputTableClaim (w, q)).length =
        2 * w.length + 1 + (encInputTableClaim q).length := by enc_len
    dsimp only [Function.comp_apply, inputTableBudget]
    rw [hprod]
    set A := ((encInputTableClaim q).length + 1) ^ E
    set B := (w.length + 1) * (q.evaluation.width + q.evaluation.modulus.log2 + 8) ^ d
    rw [show (cl * 8 ^ d + 10) * (A + B + 1) =
        cl * 8 ^ d * A + cl * 8 ^ d * B + cl * 8 ^ d + 10 * A + 10 * B + 10 by ring]
    omega

private theorem exists_tidy_openFinalClaim (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    {openInst : ℕ → FunctionOracleComp Unit (Instance ℕ)}
    (hopen : IsOraclePPTOn encNat (encInstance ℕ encNat) openInst)
    (hopen_idx : ∀ n (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (openInst n) s).support → z.1.index = n) :
    ∃ P B : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧ Cslib.PolynomiallyBounded B ∧
      ComputesTidilyInTimeOn encNat encInputTableClaim
        (fun n => ((C n).depth + 1) * P (encNat n).length)
        (fun n => openInst n >>= finalInputClaim C check) ∧
      ∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
        z ∈ (ProbOracleComp.runWith oracle (openInst n >>= finalInputClaim C check) s).support →
          (encInputTableClaim z.1).length ≤ B (encNat n).length := by
  obtain ⟨hcount, hmin⟩ := binary_budgets_of_padded hd hw hpad
  obtain ⟨t, b, ht, hb, core, hlen⟩ := exists_time_binary_finalInputClaim hd hw hcount hmin hc
  obtain ⟨cO, dO, hOT⟩ := hopen.oraclePhase.exists_tidy_clock
  obtain ⟨cOL, dOL, hOL⟩ := hopen.length_le
  obtain ⟨ct, dt, htLe⟩ := (PolyBounded.of_polynomiallyBounded id ht).exists_le
  obtain ⟨cb, db, hbLe⟩ := (PolyBounded.of_polynomiallyBounded id hb).exists_le
  let L (m : ℕ) := cOL * (m + 1) ^ dOL
  let t' (m : ℕ) := ct * (L m + 1) ^ dt
  let P (m : ℕ) := 5 * (cO * (m + 1) ^ dO) + t' m + 9
  let B (m : ℕ) := cb * (L m + 1) ^ db
  have hbind := hOT.bind core (u := fun n => ((C n).depth + 1) * t' (encNat n).length) (by
    intro n State oracle s z hz
    have hidx := hopen_idx n State oracle s z hz
    have hzl := hOL n State oracle s z.2 z.1 hz
    rw [hidx]
    exact Nat.mul_le_mul_left _ ((htLe _).trans
      (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (Nat.add_le_add_right hzl 1) dt))))
  refine ⟨P, B, by dsimp [P, t', L]; fun_prop, by dsimp [B, L]; fun_prop,
    hbind.mono fun n => by
      dsimp only [P]
      set A := 5 * (cO * ((encNat n).length + 1) ^ dO)
      set T := t' (encNat n).length
      set D := (C n).depth
      nlinarith,
    fun n State oracle s z hz => ?_⟩
  rw [ProbOracleComp.runWith_bind] at hz
  supp_cases hz with ⟨mid, hmid, hz⟩
  have hml := hOL n State oracle s mid.2 mid.1 hmid
  exact (hlen mid.1 State oracle mid.2 z hz).trans
    ((hbLe _).trans (Nat.mul_le_mul_left cb (Nat.pow_le_pow_left (Nat.add_le_add_right hml 1) db)))

private theorem verifierWithLineCheck_prefixed_eq_map_finalInputClaim (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (prefixInput : ℕ → List ℕ)
    (inst : Instance ℕ) (hin : inst.input = []) (w : List Bool) :
    verifierWithLineCheck C check
        { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat } =
      (fun q => q.accepts (prefixInput q.evaluation.modulus ++ w.map Bool.toNat)) <$>
        finalInputClaim C check inst := by
  rw [verifierWithLineCheck_eq_finalInputClaim]
  have hnil : ({ { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat } with
      input := [] } : Instance ℕ) = inst := by
    cases inst
    cases hin
    rfl
  rw [hnil]
  simp only [finalInputClaim, runLayers]
  split
  · simp only [map_bind, Functor.map_map]
  · simp [InputTableClaim.accepts]

/-- Given an oracle-PPT opening phase `openInst` producing `Instance ℕ` (with `input := []` and
`claimedOutput := [1]`) from `n = w.length` and a poly-time `p`-dependent input prefix
`prefixInput`, running `verifierWithLineCheck` on `prefixInput inst.modulus ++ w.map Bool.toNat`
has a single halting oracle clock `(w.length + (C w.length).depth + 1) * Q ((S w.length).log2)`. -/
theorem exists_time_prefixedVerifier_of_padded (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {check : LineEquation ℕ → FunctionOracleComp Unit Bool}
    (hc : IsOraclePPTOn (encLineEquation ℕ encNat) encBool check)
    {prefixInput : ℕ → List ℕ}
    (hpref : ComputableInPolyTime prefixInput encNat encNatList)
    {openInst : ℕ → FunctionOracleComp Unit (Instance ℕ)}
    (hopen : IsOraclePPTOn encNat (encInstance ℕ encNat) openInst)
    (hopen_idx : ∀ n (State : Type)
      (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
      z ∈ (ProbOracleComp.runWith oracle (openInst n) s).support →
        z.1.index = n ∧ z.1.input = [] ∧ z.1.claimedOutput = [1])
    (S : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hwidth : ∀ n, 2 ^ (C n).width 0 ≤ S n)
    (hopen_mod : ∃ P : ℕ → ℕ, Cslib.PolynomiallyBounded P ∧
      ∀ n (State : Type) (oracle : Unit × List Bool → StateT State PMF (List Bool)) s z,
        z ∈ (ProbOracleComp.runWith oracle (openInst n) s).support →
          z.1.modulus ≤ P (S n)) :
    ∃ (time : List Bool → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn encBits encBool time
        (fun w => do
          let inst ← openInst w.length
          verifierWithLineCheck C check
            { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat }) ∧
      Cslib.PolynomiallyBounded Q ∧
      ∀ w : List Bool,
        time w ≤ (w.length + (C w.length).depth + 1) * Q (S w.length).log2 := by
  obtain ⟨P, B, hP, hB, hcore, hlen⟩ := exists_tidy_openFinalClaim C hd hw hpad hc hopen
    fun n State oracle s z hz => (hopen_idx n State oracle s z hz).1
  obtain ⟨e, d, hpost⟩ := prefixedInputTable_inO hpref
  obtain ⟨Pm, hPm, hmodLe⟩ := hopen_mod
  obtain ⟨cm, dm, hPmLe⟩ := (PolyBounded.of_polynomiallyBounded id hPm).exists_le
  let M (n : ℕ) := cm * (S n + 1) ^ dm
  let finish (w : List Bool) := (B (encNat w.length).length + 1) ^ e +
    (w.length + 1) * ((C w.length).width 0 + (M w.length).log2 + 8) ^ d
  obtain ⟨c, hops, k, Qs, hq, Mach, hM⟩ := hcore.map_with_retained (keep := id) (frame := encBits)
    (post := fun x => x.2.accepts (prefixInput x.2.evaluation.modulus ++ x.1.map Bool.toNat))
    ComputableInO.lengthNat (ComputableInO.delimit' (ComputableInO.id' (encMid := encBits))) hpost
    (finish := finish) (fun w State oracle s z hz => by
      have hbl := hlen w.length State oracle s z hz
      rw [ProbOracleComp.runWith_bind] at hz
      supp_cases hz with ⟨mid, hmid, hz⟩
      have ⟨hw', hp'⟩ := finalInputClaim_parameters C check mid.1 z.1
        (ProbOracleComp.mem_support_of_mem oracle hz)
      rw [(hopen_idx w.length State oracle s mid hmid).1] at hw'
      have hlog : z.1.evaluation.modulus.log2 ≤ (M w.length).log2 := by
        have hml : z.1.evaluation.modulus ≤ M w.length :=
          hp'.trans ((hmodLe w.length State oracle s mid hmid).trans (hPmLe (S w.length)))
        simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b := 2) hml
      exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right hbl 1) e)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [id]; omega) d)))
  obtain ⟨Q, hQ, hQle⟩ : PolyBounded (fun n => (S n).log2) (fun n =>
      c * (1 + P (encNat n).length + (B (encNat n).length + 1) ^ e +
        ((C n).width 0 + (M n).log2 + 8) ^ d + 1)) := by
    have hidxBits : PolyBounded (fun n => (S n).log2) (fun n => (encNat n).length) :=
      (PolyBounded.self.add (.const 1)).mono fun n => length_encNat_le_log2 (hn n)
    have hw0 : PolyBounded (fun n => (S n).log2) (fun n => (C n).width 0) :=
      PolyBounded.self.mono fun n => by
        simpa only [Nat.log2_eq_log_two] using Nat.le_log_of_pow_le Nat.one_lt_two (hwidth n)
    have hlogM : PolyBounded (fun n => (S n).log2) (fun n => (M n).log2) :=
      ((PolyBounded.const (cm.size + 2 * dm + 1)).mul (PolyBounded.self.add (.const 1))).mono
        fun n => (Nat.size_eq_bits_len _ ▸ Nat.log2_le_size (M n)).trans
          (length_encNat_le_of_le_mul_pow (le_rfl : M n ≤ cm * (S n + 1) ^ dm))
    growth_poly [(PolyBounded.of_polynomiallyBounded id hP).comp hidxBits,
      (PolyBounded.of_polynomiallyBounded id hB).comp hidxBits, hw0, hlogM]
  refine ⟨_, Q, (show ComputesOracleInTimeOn encBits encBool _
      (fun w => (fun b => b.accepts (prefixInput b.evaluation.modulus ++ w.map Bool.toNat)) <$>
        (openInst w.length >>= finalInputClaim C check)) from
      ⟨hops, k, Qs, hq, Mach, fun w State oracle s =>
        ⟨((hM w).runOracle oracle s).symm, ((hM w) []).halted oracle s (Mach.initialConfig w)
          (Turing.Cfg.init_eq_wordsCfg Mach.initial w) (fun _ => rfl)⟩⟩).congr
      (fun w State oracle s => by
        simp only [map_bind, ProbOracleComp.runWith_bind]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨inst, s₁⟩ hinst => ?_
        rw [verifierWithLineCheck_prefixed_eq_map_finalInputClaim C check prefixInput inst
          (hopen_idx w.length State oracle s (inst, s₁) hinst).2.1 w, ProbOracleComp.runWith_map]),
    hQ, fun w => ?_⟩
  have hle := hQle w.length
  dsimp only [finish] at hle ⊢
  set P0 := P (encNat w.length).length
  set B0 := (B (encNat w.length).length + 1) ^ e
  set F0 := ((C w.length).width 0 + (M w.length).log2 + 8) ^ d
  exact (Nat.mul_le_mul_left c (by nlinarith :
    w.length + ((C w.length).depth + 1) * P0 + (B0 + (w.length + 1) * F0) + 1 ≤
      (w.length + (C w.length).depth + 1) * (1 + P0 + B0 + F0 + 1))).trans (by
    rw [← mul_assoc, mul_comm c, mul_assoc]
    exact Nat.mul_le_mul_left _ hle)

/-- Verifier time for the represented padded arithmetic families of GKR §3.1 and §4.2.
A unary-length machine recognizes actual wiring, and the depth and widths are accessible on
binary indices. One stateful native checker runs in `(n + depth + 1) * polylog S` on the
Boolean table of length `n` with target output `[1]`, including the input-table lookup.
Completeness and soundness apply to that same checker. This step toward STOC Theorem 1 assumes
the already-layered family and its compact depth and width programs. -/
theorem exists_time_uniformVerifier_of_paddedWiring (C : ℕ → LayeredCircuit)
    (hd : ComputableInPolyTime (fun n => (C n).depth) encNat encNat)
    (hw : ComputableInPolyTime (fun q : ℕ × ℕ => (C q.1).width q.2)
      (encProd encNat encNat) encUnary)
    (hpad : ∀ n j, j + 1 < (C n).depth → (C n).width (j + 1) = (C n).width 1)
    {wiring : WiringQuery ℕ → Bool}
    (hlookup : ComputableInLogSpace wiring (encWiringQuery ℕ encUnary encNat) encBool)
    (hcorrect : ∀ n g i, i < (C n).depth →
      ∀ (a : Fin ((C n).width (i + 1)) → Bool) (b c : Fin ((C n).width i) → Bool),
        wiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ = (C n).isWiring g i a b c)
    (S p : ℕ → ℕ) (hn : ∀ n, n ≤ S n) (hwidth : ∀ n, 2 ^ (C n).width 0 ≤ S n)
    (hfield : PolyBounded S p) :
    ∃ (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (time : Instance ℕ → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn (encInstance ℕ encNat) encBool time (verifierWithLineCheck C check) ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ w : List Bool, time (Instance.ofBooleanWord (p w.length) w) ≤
        (w.length + (C w.length).depth + 1) * Q (S w.length).log2) ∧
      (∀ a : Instance ℕ, a.modulus.Prime → minModulus (C a.index) ≤ a.modulus →
        a.CorrectOutputFor C → ∃ P, acceptProb (verifierWithLineCheck C check a) P = 1) ∧
      ∀ a : Instance ℕ, a.modulus.Prime → ¬ a.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check a) P ≤
          (layerCost (C a.index) : ℝ≥0∞) / a.modulus + 1 / 100 := by
  have hl := lineEquation_mem_PSPACE_of_unaryWiring hd hw hlookup hcorrect
  obtain ⟨check, hc, htrue, hfalse⟩ := exists_complete_sound_of_lineLanguage hd hl
  obtain ⟨hcount, hmin⟩ := binary_budgets_of_padded hd hw hpad
  obtain ⟨t, b, ht, hb, core, hlen⟩ := exists_time_binary_finalInputClaim hd hw hcount hmin hc
  obtain ⟨P, c, d, hP, machine⟩ := exists_time_with_inputTable (fun n => (C n).depth)
    ht hb core hlen
  obtain ⟨cf, df, hpf⟩ := hfield.exists_le
  let logSize (n : ℕ) := (S n).log2
  let bits (n : ℕ) := (encNat (p n)).length
  have bitsLe (n : ℕ) := length_encNat_le_of_le_mul_pow (hpf n)
  have hbits : PolyBounded logSize bits := by
    apply PolyBounded.mono (v := fun n => (cf.size + 2 * df + 1) * (logSize n + 1))
      ((PolyBounded.const _).mul (PolyBounded.self.add (.const 1)))
    intro n
    exact bitsLe n
  let control (n : ℕ) := 2 * ((encNat n).length + bits n) + (encNatList [1]).length + 3
  have idxBits : PolyBounded logSize (fun n => (encNat n).length) :=
    (PolyBounded.self.add (.const 1)).mono fun n => length_encNat_le_log2 (hn n)
  have hcontrol : PolyBounded logSize control :=
    (((PolyBounded.const 2).mul (idxBits.add hbits)).add (.const _)).add (.const 3)
  have hw0 : PolyBounded logSize (fun n => (C n).width 0) := PolyBounded.self.mono fun n => by
    simpa only [logSize, Nat.log2_eq_log_two] using Nat.le_log_of_pow_le Nat.one_lt_two (hwidth n)
  have hlogp : PolyBounded logSize (fun n => (p n).log2) := hbits.mono fun n => by
    simpa only [bits, encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size (p n)
  have hfixed := (PolyBounded.of_polynomiallyBounded id hP).comp hcontrol
  have hunit := (PolyBounded.const (3 * c)).mul (((hw0.add hlogp).add (.const 8)).pow d)
  obtain ⟨Q, hQ, hQle⟩ := hfixed.add hunit
  refine ⟨check, _, Q, machine, hQ, fun word => ?_, htrue, hfalse⟩
  let n := word.length
  let F := (C n).width 0 + (p n).log2 + 8
  let D := (C n).depth
  let N := (encNatList (word.map Bool.toNat)).length
  have hwlen : N ≤ 3 * n := by
    have h := length_encList_le encNat (word.map Bool.toNat) (b := 1) (by
      intro v hv
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      cases b <;> decide)
    simpa [N, n, Nat.mul_comm] using h
  change (D + 1) * P (control n) + c * (N + 1) * F ^ d ≤ (n + D + 1) * Q (logSize n)
  have ht : c * (N + 1) * F ^ d ≤ (n + D + 1) * (3 * c * F ^ d) := by
    calc
      _ ≤ c * (3 * (n + D + 1)) * F ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))
      _ = _ := by ring
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ (show D + 1 ≤ n + D + 1 by omega)) ht).trans
    (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (hQle n))

/-- Verifier-time specialization of the delegated GKR construction
[Goldwasser, Kalai, Rothblum, §4.2][GoldwasserKalaiRothblum2015]. For any collection of
instances whose input layer has at most `S` represented gates and whose encoded control data
has polylogarithmic length in `S`, this single native verifier takes at most
`(inputBits + 1) * polylog S` steps. The native clock, perfect completeness and soundness
refer to the same interactive program. The size condition charges the family index, modulus
and claimed output. It can be checked on any subcollection of the full instance type. -/
theorem exists_time_uniformVerifier_of_succinct {I J : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C)
    (inputs : J → Instance I) (size : J → ℕ)
    (hwidth : ∀ j, 2 ^ (C (inputs j).index).width 0 ≤ size j)
    (hcontrol : PolyBounded (fun j => (size j).log2) (fun j => (inputs j).controlLength encI)) :
    ∃ (check : LineEquation I → FunctionOracleComp Unit Bool) (time : Instance I → ℕ) (Q : ℕ → ℕ),
      ComputesOracleInTimeOn (encInstance I encI) encBool time (verifierWithLineCheck C check) ∧
      Cslib.PolynomiallyBounded Q ∧
      (∀ j, time (inputs j) ≤ ((encNatList (inputs j).input).length + 1) * Q (size j).log2) ∧
      (∀ inst : Instance I, inst.modulus.Prime → minModulus (C inst.index) ≤ inst.modulus →
        inst.CorrectOutputFor C → ∃ P, acceptProb (verifierWithLineCheck C check inst) P = 1) ∧
      ∀ inst : Instance I, inst.modulus.Prime → ¬ inst.CorrectOutputFor C → ∀ P,
        acceptProb (verifierWithLineCheck C check inst) P ≤
          (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus + 1 / 100 := by
  obtain ⟨check, hcheck, hc, hs⟩ := exists_complete_sound_uniformVerifier hu
  obtain ⟨P, c, d, hP, machine⟩ := exists_time_verifierWithLineCheck hu hcheck
  let width (j : J) := (C (inputs j).index).width 0
  let field (j : J) := (inputs j).modulus.log2
  let logSize (j : J) := (size j).log2
  have hw : PolyBounded logSize width := PolyBounded.self.mono fun j => by
    simpa only [logSize, width, Nat.log2_eq_log_two] using
      Nat.le_log_of_pow_le Nat.one_lt_two (hwidth j)
  have hf : PolyBounded logSize field := hcontrol.mono fun j => by
    have hb := Nat.log2_le_size (inputs j).modulus
    rw [← Nat.size_eq_bits_len] at hb
    dsimp [field, Instance.controlLength, encNat_apply]
    omega
  have hfixed := (PolyBounded.of_polynomiallyBounded id hP).comp hcontrol
  have hunit := (PolyBounded.const c).mul (((hw.add hf).add (.const 8)).pow d)
  obtain ⟨Q, hQ, hle⟩ := hfixed.add hunit
  refine ⟨check, _, Q, machine, hQ, fun j => ?_, hc, hs⟩
  let n := (encNatList (inputs j).input).length
  have h := Nat.mul_le_mul_left (n + 1) (hle j)
  dsimp only [width, field, logSize] at h
  change P _ + c * (n + 1) * _ ^ d ≤ _
  exact (by nlinarith : P ((inputs j).controlLength encI) +
    c * (n + 1) * ((C (inputs j).index).width 0 + (inputs j).modulus.log2 + 8) ^ d ≤
    (n + 1) * (P ((inputs j).controlLength encI) +
      c * ((C (inputs j).index).width 0 + (inputs j).modulus.log2 + 8) ^ d)).trans h

/-- Interactive proof on general `Instance I` inputs for the language of prime-modulus instances
with `4 * layerCost ≤ modulus` and correct circuit outputs. Deterministic binary-input primality
testing (`Cslib.Complexity.primes_mem_P`, AKS) checks `a.modulus.Prime` in polynomial time before
running the delegated GKR word verifier; the modulus threshold accounts for delegated line checks
and achieves soundness error at most `1 / 3` with perfect completeness `1`. -/
theorem exists_isInteractiveProof_uniform {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    ∃ V : Instance I → FunctionOracleComp Unit Bool,
      IsOraclePPTOn (encInstance I encI) encBool V ∧
      IsInteractiveProof V {a : Instance I | a.modulus.Prime ∧
        4 * layerCost (C a.index) ≤ a.modulus ∧ a.CorrectOutputFor C} 1 (1 / 3) := by
  obtain ⟨isPrime, hisPrime, hprime⟩ := mem_P.mp primes_mem_P
  obtain ⟨check, hcheck, hc, hs⟩ := exists_complete_sound_uniformVerifier hu
  have hclock := verifierWithLineCheck_ppt hu (fun hq _ => hcheck.preprocess hq)
  let V (a : Instance I) : FunctionOracleComp Unit Bool :=
    if isPrime a.modulus && decide (4 * layerCost (C a.index) ≤ a.modulus) then
      verifierWithLineCheck C check a
    else pure false
  have hV : IsOraclePPTOn (encInstance I encI) encBool V := by
    have hcost := layerCost_pt hu
    have hPrimeInst : ComputableInPolyTime (fun a : Instance I => isPrime a.modulus)
        (encInstance I encI) encBool :=
      hisPrime.comp (encInstance_modulus_polyTime I encI .id')
    realize_ppt [V]
  refine ⟨V, hV, fun inst ⟨hp, hm, hgood⟩ => ?_, fun inst hbad P => ?_⟩
  · have hpi : isPrime inst.modulus = true := (hprime inst.modulus).mp hp
    obtain ⟨P, h⟩ := hc inst hp (by unfold minModulus; omega) hgood
    exact ⟨P, by simpa [V, hpi, hm] using h.ge⟩
  · by_cases hguard : isPrime inst.modulus = true ∧ 4 * layerCost (C inst.index) ≤ inst.modulus
    · have hp : inst.modulus.Prime := (hprime inst.modulus).mpr hguard.1
      have hw := hs inst hp (fun h => hbad ⟨hp, hguard.2, h⟩) P
      have hq : (layerCost (C inst.index) : ℝ≥0∞) / inst.modulus ≤ 1 / 4 := by
        apply ENNReal.div_le_of_le_mul
        rw [mul_comm, mul_one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
        exact_mod_cast hguard.2
      have hconstants : (1 / 4 : ℝ≥0∞) + 1 / 100 ≤ 1 / 3 := by
        apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_add]
      simpa [V, hguard.1, hguard.2] using hw.trans ((add_le_add_left hq _).trans hconstants)
    · have hz : acceptProb (pure false) P = 0 := by
        simp [acceptProb, Prover.run_pure]
      simp [V, hguard, hz]

/-- `Cslib.Complexity.IP` membership on the general `Instance I` encoding (`encInstance I encI`)
for any `IsLogSpaceUniform` layered circuit family, combining delegated wiring checks with
deterministic polynomial-time primality testing (`Cslib.Complexity.primes_mem_P`). -/
theorem mem_IP_uniform {I : Type} {encI : I ↪ List Bool}
    {C : I → LayeredCircuit} (hu : LayeredCircuit.IsLogSpaceUniform encI C) :
    {a : Instance I | a.modulus.Prime ∧ 4 * layerCost (C a.index) ≤ a.modulus ∧
      a.CorrectOutputFor C} ∈ IP (encInstance I encI) := by
  obtain ⟨V, hV, hIP⟩ := exists_isInteractiveProof_uniform hu
  exact mem_IP_of hV hIP (ENNReal.div_le_of_le_mul (by norm_num)) le_rfl

private theorem ofNatCoeffList_decodeResidues_encodeResidues {p : ℕ} [Fact p.Prime] (D : ℕ)
    {cs : List ℕ} (hcs_lt : ∀ c ∈ cs, c < p) (hcs_len : cs.length ≤ D + 1) :
    Polynomial.ofNatCoeffList p (decodeResidues p D ((encodeResidues p cs).take (polyLimit p D))) =
      Polynomial.ofNatCoeffList p cs := by
  rw [decodeResidues_encodeResidues (Nat.Prime.pos Fact.out) D hcs_lt hcs_len]
  ext k
  simp only [Polynomial.ofNatCoeffList, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  by_cases hk : k < D + 1
  · rw [List.getElem?_range hk]
    cases hget : cs[k]? <;> simp [hget]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    simp

private theorem support_sampleModNat_lt {p cw t : ℕ} (hp : 0 < p)
    (ht : t ∈ (ProbComp.eval (sampleModNat cw p)).support) : t < p := by
  rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  obtain ⟨x, _, rfl⟩ := ht
  exact Nat.mod_lt _ hp

private theorem support_replicate_sampleModNat {p cw : ℕ} (hp : 0 < p) :
    ∀ k r, r ∈ (ProbComp.eval (OracleComp.replicate k (sampleModNat cw p))).support →
      r.length = k ∧ ∀ v ∈ r, v < p
  | 0, r, hr => by
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr; simp
  | k + 1, r, hr => by
    rw [OracleComp.replicate_succ] at hr
    supp_cases hr with ⟨v, hv, rs, hrs, rfl⟩
    obtain ⟨hlen, hmem⟩ := support_replicate_sampleModNat hp k rs hrs
    refine ⟨by simp [hlen], fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact support_sampleModNat_lt hp hv
    · exact hmem a ha'

private theorem support_runWith_sumcheckStep_honest {p cw n : ℕ} [Fact p.Prime]
    (Ppoly : MvPolynomial (Fin n) (ZMod p)) (prover : Complexity.Prover Unit)
    (st : List ℕ → Bool → prover.State) {j : ℕ} (hj : j < n)
    (sc : WordState) (hok : sc.ok = true) (hlen : sc.challenges.length = j)
    (hclaim : Sumcheck.partialSum Ppoly (vecOfList p j sc.challenges) = (sc.claim : ZMod p))
    (hreq : ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < p) ∧
      Polynomial.ofNatCoeffList p cs = Sumcheck.roundPoly Ppoly (vecOfList p j sc.challenges) ∧
      prover.respond ((), []) (st sc.challenges false) =
        PMF.pure (encodeResidues p cs, st sc.challenges true))
    (hchal : ∀ r, r < p → ∃ w, prover.respond ((), encNat r) (st sc.challenges true) =
      PMF.pure (w, st (sc.challenges ++ [r]) false)) :
    ∀ out ∈ (ProbOracleComp.runWith prover.respond (sumcheckStep p cw sc)
        (st sc.challenges false)).support,
      out.1.ok = true ∧ out.1.challenges.length = j + 1 ∧
      Sumcheck.partialSum Ppoly (vecOfList p (j + 1) out.1.challenges) = (out.1.claim : ZMod p) ∧
      out.2 = st out.1.challenges false := by
  obtain ⟨cs, hcs_len, hcs_lt, hcs_poly, hresp⟩ := hreq
  intro out hout
  simp only [sumcheckStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
    hresp, PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, PMF.bind_map, Function.comp_def,
    PMF.mem_support_bind_iff] at hout
  obtain ⟨r, hr, hout⟩ := hout
  have hr_lt : r < p := support_sampleModNat_lt (Nat.Prime.pos Fact.out) hr
  obtain ⟨w, hw⟩ := hchal r hr_lt
  simp only [hw, PMF.mem_support_pure_iff] at hout
  obtain ⟨_, rfl, rfl⟩ := hout
  set rs := decodeResidues p 2 ((encodeResidues p cs).take (polyLimit p 2))
  have hrs : Polynomial.ofNatCoeffList p rs =
      Sumcheck.roundPoly Ppoly (vecOfList p j sc.challenges) :=
    (ofNatCoeffList_decodeResidues_encodeResidues 2 hcs_lt hcs_len).trans hcs_poly
  have hsum : ((evalCoeffListMod p 0 rs + evalCoeffListMod p 1 rs : ℕ) : ZMod p) =
      (sc.claim : ZMod p) := by
    rw [Nat.cast_add, Polynomial.natCast_evalCoeffListMod, Polynomial.natCast_evalCoeffListMod,
      Nat.cast_zero, Nat.cast_one]
    change (Polynomial.ofNatCoeffList p rs).eval 0 + (Polynomial.ofNatCoeffList p rs).eval 1 = _
    rw [hrs, Sumcheck.roundPoly_eval_zero_add_one Ppoly hj, hclaim]
  have hchk : (evalCoeffListMod p 0 rs + evalCoeffListMod p 1 rs) % p = sc.claim % p :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mp hsum
  have hnext : ((evalCoeffListMod p r rs : ℕ) : ZMod p) =
      Sumcheck.partialSum Ppoly (vecOfList p (j + 1) (sc.challenges ++ [r])) := by
    rw [Polynomial.natCast_evalCoeffListMod]
    change (Polynomial.ofNatCoeffList p rs).eval (r : ZMod p) = _
    rw [hrs, Sumcheck.eval_roundPoly_eq, vecOfList_append_singleton hlen r]
  refine ⟨by simp [WordState.advance, hok, hchk], by simp [WordState.advance, hlen],
    by simpa [WordState.advance] using hnext.symm, rfl⟩

private theorem support_runWith_sumcheck_iterate_honest {p cw n : ℕ} [Fact p.Prime]
    (Ppoly : MvPolynomial (Fin n) (ZMod p)) (prover : Complexity.Prover Unit)
    (st : List ℕ → Bool → prover.State) (sc₀ : WordState) (hok₀ : sc₀.ok = true)
    (hch₀ : sc₀.challenges = [])
    (hclaim₀ : Sumcheck.partialSum Ppoly (vecOfList p 0 sc₀.challenges) = (sc₀.claim : ZMod p))
    (hreq : ∀ ch : List ℕ, ch.length < n → ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < p) ∧
      Polynomial.ofNatCoeffList p cs =
        Sumcheck.roundPoly Ppoly (vecOfList p ch.length ch) ∧
      prover.respond ((), []) (st ch false) = PMF.pure (encodeResidues p cs, st ch true))
    (hchal : ∀ ch : List ℕ, ch.length < n → ∀ r, r < p →
      ∃ w, prover.respond ((), encNat r) (st ch true) = PMF.pure (w, st (ch ++ [r]) false)) :
    ∀ k, k ≤ n → ∀ out ∈ (ProbOracleComp.runWith prover.respond
        (OracleComp.iterate k (sumcheckStep p cw) sc₀) (st [] false)).support,
      out.1.ok = true ∧ out.1.challenges.length = k ∧
      Sumcheck.partialSum Ppoly (vecOfList p k out.1.challenges) = (out.1.claim : ZMod p) ∧
      out.2 = st out.1.challenges false
  | 0, _, out, hout => by
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨hok₀, by simp [hch₀], hclaim₀, by simp [hch₀]⟩
  | k + 1, hk, out, hout => by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨mid, hmid, hout⟩ := hout
    obtain ⟨hmok, hmlen, hmclaim, hmst⟩ :=
      support_runWith_sumcheck_iterate_honest Ppoly prover st sc₀ hok₀ hch₀ hclaim₀ hreq hchal k
        (by omega) mid hmid
    rw [hmst] at hout
    have hreq' := hreq mid.1.challenges (by omega)
    rw [hmlen] at hreq'
    exact support_runWith_sumcheckStep_honest Ppoly prover st (by omega) mid.1 hmok hmlen hmclaim
      hreq' (hchal mid.1.challenges (by omega)) out hout

private theorem vecOfList_two_mul_eq_append {p k : ℕ} (ch : List ℕ) :
    vecOfList p (k + k) ch =
      Fin.append (vecOfList p k (ch.take k)) (vecOfList p k ((ch.drop k).take k)) := by
  funext l
  refine Fin.addCases (fun a => ?_) (fun a => ?_) l
  · rw [Fin.append_left]
    simp [vecOfList, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt a.isLt]
  · rw [Fin.append_right]
    simp only [vecOfList, Fin.val_natAdd, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt a.isLt, List.getElem?_drop]

private theorem support_runWith_lineStep_honest {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) [Fact inst.modulus.Prime] (cw : ℕ)
    (prover : Complexity.Prover Unit)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.Correct circuit →
      ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    {i : ℕ} (hi : i < (circuit inst.index).depth) (stL : LayerState)
    (hrem : stL.remaining = i + 1) (sc : WordState) (hsc_ok : sc.ok = true)
    (hsc_claim : Sumcheck.partialSum
        ((circuit inst.index).summand i
          ((circuit inst.index).value
            (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
          (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) stL.point))
        (vecOfList inst.modulus ((circuit inst.index).width i + (circuit inst.index).width i)
          sc.challenges) = (sc.claim : ZMod inst.modulus))
    (hlnReq : ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
      (∀ c ∈ cs, c < inst.modulus) ∧
      Polynomial.ofNatCoeffList inst.modulus cs =
        restrictLine
          (vecOfList inst.modulus ((circuit inst.index).width i)
            (sc.challenges.take ((circuit inst.index).width i)))
          (vecOfList inst.modulus ((circuit inst.index).width i)
            ((sc.challenges.drop ((circuit inst.index).width i)).take
              ((circuit inst.index).width i)))
          ((circuit inst.index).value
            (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
      prover.respond ((), []) (st (i + 1) stL.point sc.challenges false) =
        PMF.pure (encodeResidues inst.modulus cs, st (i + 1) stL.point sc.challenges true))
    (hlnChal : ∀ t, t < inst.modulus →
      ∃ w, prover.respond ((), encNat t) (st (i + 1) stL.point sc.challenges true) =
        PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
          (sc.challenges.take ((circuit inst.index).width i))
          ((sc.challenges.drop ((circuit inst.index).width i)).take
            ((circuit inst.index).width i)) t) [] false)) :
    ∀ out ∈ (ProbOracleComp.runWith prover.respond
        (lineStepExecWith circuit check inst cw stL sc)
        (st (i + 1) stL.point sc.challenges false)).support,
      out.1.remaining = i ∧ out.1.ok = true ∧ out.1.point.length = (circuit inst.index).width i ∧
      eval (vecOfList inst.modulus ((circuit inst.index).width i) out.1.point)
        (multilinearExtension ((circuit inst.index).value
          (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)) =
        (out.1.value : ZMod inst.modulus) ∧
      out.2 = st i out.1.point [] false := by
  set C := circuit inst.index
  set p := inst.modulus
  set kIn := C.width i
  set W := C.value (tableFn p (C.width 0) inst.input) i
  set z := vecOfList p (C.width (i + 1)) stL.point
  obtain ⟨cs, hcs_len, hcs_lt, hcs_poly, hresp⟩ := hlnReq
  intro out hout
  simp only [lineStepExecWith, hrem, Nat.add_sub_cancel, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    hresp, PMF.pure_map, Prod.map, id_eq, PMF.pure_bind,
    PMF.bind_map, Function.comp_def] at hout
  supp_cases hout with ⟨t, ht, a, ha, a_1, ha_1, hout⟩
  obtain ⟨w, hw⟩ := hlnChal t (support_sampleModNat_lt (Nat.Prime.pos Fact.out) ht)
  simp only [hw, PMF.mem_support_pure_iff] at ha
  subst ha
  set y := sc.challenges.take kIn
  set w' := (sc.challenges.drop kIn).take kIn
  set rs := decodeResidues p kIn ((encodeResidues p cs).take (polyLimit p kIn))
  have hrs : Polynomial.ofNatCoeffList p rs =
      restrictLine (vecOfList p kIn y) (vecOfList p kIn w') W :=
    (ofNatCoeffList_decodeResidues_encodeResidues kIn hcs_lt hcs_len).trans hcs_poly
  have hEnd : eval (Fin.append (vecOfList p kIn y) (vecOfList p kIn w')) (C.summand i W z) =
      (sc.claim : ZMod p) := by
    rw [← vecOfList_two_mul_eq_append, ← Sumcheck.partialSum_self]
    exact hsc_claim
  have hEval (a : ℕ) : ((evalCoeffListMod p a rs : ℕ) : ZMod p) =
      eval (line (vecOfList p kIn y) (vecOfList p kIn w') (a : ZMod p))
        (multilinearExtension W) := by
    rw [Polynomial.natCast_evalCoeffListMod]
    change (Polynomial.ofNatCoeffList p rs).eval (a : ZMod p) = _
    rw [hrs, eval_restrictLine]
  have hlineCorr : (⟨inst.index, i, p, stL.point, y, w', sc.claim,
      evalCoeffListMod p 0 rs, evalCoeffListMod p 1 rs⟩ : LineEquation I).Correct circuit := by
    refine ⟨hi, Nat.Prime.pos Fact.out, ?_⟩
    rw [← hEnd, C.eval_summand, LayeredCircuit.combine]
    simpa [Nat.cast_zero, Nat.cast_one, line_zero, line_one] using
      congrArg₂ (fun u v => eval (Sum.elim z (Sum.elim (vecOfList p kIn y) (vecOfList p kIn w')))
          (multilinearExtension (C.addPred i)) * (u + v) +
        eval (Sum.elim z (Sum.elim (vecOfList p kIn y) (vecOfList p kIn w')))
          (multilinearExtension (C.multPred i)) * (u * v)) (hEval 0).symm (hEval 1).symm
  have hchkTrue := hcheck _ rfl hlineCorr (st i (lineMod p kIn y w' t) [] false)
  rw [hchkTrue, PMF.mem_support_pure_iff] at ha_1
  subst ha_1
  subst hout
  dsimp only [Prod.map, id_eq]
  refine ⟨rfl, by simp [hsc_ok], length_lineMod p kIn y w' t, ?_, rfl⟩
  rw [vecOfList_lineMod]
  exact (hEval t).symm

private theorem support_runWith_layerExecWith_honest {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) [Fact inst.modulus.Prime] (cw : ℕ)
    (prover : Complexity.Prover Unit)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.Correct circuit →
      ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    {i : ℕ} (hi : i < (circuit inst.index).depth) (stL : LayerState)
    (hrem : stL.remaining = i + 1) (hok : stL.ok = true)
    (hval : eval (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) stL.point)
        (multilinearExtension ((circuit inst.index).value
          (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) (i + 1))) =
        (stL.value : ZMod inst.modulus))
    (hscReq : ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          Sumcheck.roundPoly
            ((circuit inst.index).summand i
              ((circuit inst.index).value
                (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
              (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) stL.point))
            (vecOfList inst.modulus ch.length ch) ∧
        prover.respond ((), []) (st (i + 1) stL.point ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) stL.point ch true))
    (hscChal : ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∀ r, r < inst.modulus →
      ∃ w, prover.respond ((), encNat r) (st (i + 1) stL.point ch true) =
        PMF.pure (w, st (i + 1) stL.point (ch ++ [r]) false))
    (hlnReq : ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
        (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          restrictLine
            (vecOfList inst.modulus ((circuit inst.index).width i)
              (ch.take ((circuit inst.index).width i)))
            (vecOfList inst.modulus ((circuit inst.index).width i)
              ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)))
            ((circuit inst.index).value
              (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
        prover.respond ((), []) (st (i + 1) stL.point ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) stL.point ch true))
    (hlnChal : ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∀ t, t < inst.modulus →
      ∃ w, prover.respond ((), encNat t) (st (i + 1) stL.point ch true) =
        PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
          (ch.take ((circuit inst.index).width i))
          ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)) t)
          [] false)) :
    ∀ out ∈ (ProbOracleComp.runWith prover.respond
        (layerExecWith circuit check inst cw stL)
        (st (i + 1) stL.point [] false)).support,
      out.1.remaining = i ∧ out.1.ok = true ∧ out.1.point.length = (circuit inst.index).width i ∧
      eval (vecOfList inst.modulus ((circuit inst.index).width i) out.1.point)
        (multilinearExtension ((circuit inst.index).value
          (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)) =
        (out.1.value : ZMod inst.modulus) ∧
      out.2 = st i out.1.point [] false := by
  set C := circuit inst.index
  set p := inst.modulus
  set kIn := C.width i
  set W := C.value (tableFn p (C.width 0) inst.input) i
  set z := vecOfList p (C.width (i + 1)) stL.point
  have hclaim0 :
      Sumcheck.partialSum (C.summand i W z) (vecOfList p 0 []) = (stL.value : ZMod p) := by
    rw [Subsingleton.elim (vecOfList p 0 []) Fin.elim0, Sumcheck.partialSum_zero_eq_sum,
      C.sum_eval_summand]
    exact hval
  intro out hout
  simp only [layerExecWith, hrem, Nat.add_sub_cancel, ProbOracleComp.runWith_bind] at hout
  supp_cases hout with ⟨mid, hsc, hout⟩
  have h2k : 2 * kIn = kIn + kIn := Nat.two_mul kIn
  obtain ⟨hsc_ok, hsc_len, hsc_claim, hst⟩ := support_runWith_sumcheck_iterate_honest
    (C.summand i W z) prover (st (i + 1) stL.point) ⟨[], stL.value, stL.ok⟩ hok rfl hclaim0
    (fun ch hch => hscReq ch (by omega)) (fun ch hch => hscChal ch (by omega))
    (2 * kIn) (by omega) mid hsc
  rw [hst] at hout
  rw [h2k] at hsc_claim
  exact support_runWith_lineStep_honest circuit check inst cw prover hcheck st hi stL hrem mid.1
    hsc_ok hsc_claim (hlnReq mid.1.challenges hsc_len) (hlnChal mid.1.challenges hsc_len) out hout

private theorem support_runWith_layerExecWith_iterate_honest {I : Type}
    (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) [Fact inst.modulus.Prime] (cw : ℕ) (prover : Complexity.Prover Unit)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.Correct circuit →
      ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    (hscReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          Sumcheck.roundPoly
            ((circuit inst.index).summand i
              ((circuit inst.index).value
                (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
              (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) z))
            (vecOfList inst.modulus ch.length ch) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hscChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∀ r, r < inst.modulus →
      ∃ w, prover.respond ((), encNat r) (st (i + 1) z ch true) =
        PMF.pure (w, st (i + 1) z (ch ++ [r]) false))
    (hlnReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
        (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          restrictLine
            (vecOfList inst.modulus ((circuit inst.index).width i)
              (ch.take ((circuit inst.index).width i)))
            (vecOfList inst.modulus ((circuit inst.index).width i)
              ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)))
            ((circuit inst.index).value
              (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hlnChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∀ t, t < inst.modulus →
      ∃ w, prover.respond ((), encNat t) (st (i + 1) z ch true) =
        PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
          (ch.take ((circuit inst.index).width i))
          ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)) t)
          [] false)) :
    let C := circuit inst.index
    let p := inst.modulus
    let x := tableFn p (C.width 0) inst.input
    ∀ k, k ≤ C.depth → ∀ stL₀ : LayerState,
      stL₀.remaining = C.depth → stL₀.ok = true → stL₀.point.length = C.width C.depth →
      eval (vecOfList p (C.width C.depth) stL₀.point) (multilinearExtension (C.value x C.depth)) =
        (stL₀.value : ZMod p) →
      ∀ out ∈ (ProbOracleComp.runWith prover.respond
          (OracleComp.iterate k (layerExecWith circuit check inst cw) stL₀)
          (st C.depth stL₀.point [] false)).support,
        out.1.remaining = C.depth - k ∧ out.1.ok = true ∧
        out.1.point.length = C.width (C.depth - k) ∧
        eval (vecOfList p (C.width (C.depth - k)) out.1.point)
          (multilinearExtension (C.value x (C.depth - k))) = (out.1.value : ZMod p) ∧
        out.2 = st (C.depth - k) out.1.point [] false := by
  intro C p x k
  induction k with
  | zero =>
    intro _ stL₀ hrem hok hpt hval out hout
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    simp only [Nat.sub_zero]
    exact ⟨hrem, hok, hpt, hval, trivial⟩
  | succ k ih =>
    intro hk stL₀ hrem hok hpt hval out hout
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind] at hout
    supp_cases hout with ⟨mid, hmid, hout⟩
    obtain ⟨hmrem, hmok, hmpt, hmval, hmst⟩ := ih (by omega) stL₀ hrem hok hpt hval mid hmid
    have hsub : C.depth - k = (C.depth - (k + 1)) + 1 := by omega
    have hlt : C.depth - (k + 1) < C.depth := by omega
    rw [hmst, hsub] at hout
    rw [hsub] at hmpt hmval
    exact support_runWith_layerExecWith_honest circuit check inst cw prover hcheck st hlt
      mid.1 (by omega) hmok hmval
      (hscReq _ hlt _ hmpt) (hscChal _ hlt _ hmpt)
      (hlnReq _ hlt _ hmpt) (hlnChal _ hlt _ hmpt) out hout

/-- Generalization of `acceptProb_verifierWithLineCheck_of_honestProver` to an interactive
delegated line checker `check` that accepts every correct line equation with probability `1`
without disturbing the outer prover state. -/
theorem acceptProb_verifierWithLineCheck_of_honestProver_withCheck {I : Type}
    (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) [Fact inst.modulus.Prime]
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor circuit)
    (prover : Complexity.Prover Unit)
    (hcheck : ∀ q : LineEquation I, q.index = inst.index → q.Correct circuit →
      ∀ s : prover.State, ProbOracleComp.runWith prover.respond (check q) s = PMF.pure (true, s))
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    (hOut : ∀ r : List ℕ, r.length = (circuit inst.index).width (circuit inst.index).depth →
      (∀ v ∈ r, v < inst.modulus) →
      ∃ w, prover.respond ((), encNatList r) prover.init =
        PMF.pure (w, st (circuit inst.index).depth r [] false))
    (hscReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          Sumcheck.roundPoly
            ((circuit inst.index).summand i
              ((circuit inst.index).value
                (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
              (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) z))
            (vecOfList inst.modulus ch.length ch) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hscChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∀ r, r < inst.modulus →
      ∃ w, prover.respond ((), encNat r) (st (i + 1) z ch true) =
        PMF.pure (w, st (i + 1) z (ch ++ [r]) false))
    (hlnReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
        (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          restrictLine
            (vecOfList inst.modulus ((circuit inst.index).width i)
              (ch.take ((circuit inst.index).width i)))
            (vecOfList inst.modulus ((circuit inst.index).width i)
              ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)))
            ((circuit inst.index).value
              (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hlnChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∀ t, t < inst.modulus →
      ∃ w, prover.respond ((), encNat t) (st (i + 1) z ch true) =
        PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
          (ch.take ((circuit inst.index).width i))
          ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)) t)
          [] false)) :
    acceptProb (verifierWithLineCheck circuit check inst) prover = 1 := by
  set C := circuit inst.index
  set p := inst.modulus
  set cw := coinBits p (challengeCount C)
  set x := tableFn p (C.width 0) inst.input
  have hFalse : ((prover.run (verifierWithLineCheck circuit check inst)
      prover.init).map Prod.fst) false = 0 := by
    rw [PMF.apply_eq_zero_iff, PMF.support_map]
    rintro ⟨⟨b, s⟩, hmem, hb⟩
    dsimp only at hb
    subst hb
    have hmin' : minModulus (circuit inst.index) ≤ inst.modulus := hmin
    simp only [Complexity.Prover.run_eq_runWith, verifierWithLineCheck, runLayers, hmin',
      decide_true, ↓reduceIte, outputPrefix, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.bind_map, Function.comp_def] at hmem
    supp_cases hmem with ⟨⟨initSt, s₀⟩, ⟨r, hr, a, ha, hinit⟩, final, hstep, hres⟩
    obtain ⟨hr_len, hr_lt⟩ := support_replicate_sampleModNat (Nat.Prime.pos Fact.out) _ r hr
    obtain ⟨w, hw⟩ := hOut r hr_len hr_lt
    simp only [hw, PMF.mem_support_pure_iff] at ha
    obtain ⟨_, rfl, rfl⟩ := ha
    simp only [Prod.mk.injEq] at hinit
    rcases hinit with ⟨rfl, rfl⟩
    have hval0 : eval (vecOfList p (C.width C.depth) r) (multilinearExtension (C.value x C.depth)) =
        (evalTableMLEMod p (C.width C.depth) inst.claimedOutput r : ZMod p) := by
      rw [natCast_evalTableMLEMod]
      exact congrArg (fun f => eval (vecOfList p (C.width C.depth) r) (multilinearExtension f))
        hcorr.symm
    obtain ⟨_, hfok, _, hfval, _⟩ :=
      support_runWith_layerExecWith_iterate_honest circuit check inst cw prover hcheck st
        hscReq hscChal hlnReq hlnChal C.depth le_rfl
        ⟨C.depth, r, evalTableMLEMod p (C.width C.depth) inst.claimedOutput r, true⟩
        rfl rfl hr_len hval0 final hstep
    rw [Nat.sub_self] at hfval
    have hfinalEq : evalTableMLEMod p (C.width 0) inst.input final.1.point = final.1.value % p :=
      (evalTableMLEMod_eq_mod_iff p (C.width 0) inst.input final.1.point final.1.value).mpr hfval
    have hres1 : (final.1.ok &&
        decide (evalTableMLEMod p (C.width 0) inst.input final.1.point =
          final.1.value % p)) = false :=
      (Prod.mk.inj hres).1
    simp [hfok, hfinalEq] at hres1
  have hSum := ((prover.run (verifierWithLineCheck circuit check inst)
    prover.init).map Prod.fst).tsum_coe
  rw [tsum_bool, hFalse, zero_add] at hSum
  exact hSum

/-- Any prover that responds honestly to the GKR output challenge, degree-`≤ 2` sumcheck rounds,
and degree-`≤ width i` line restrictions achieves acceptance probability `1` against
`verifierWithLineCheck` with any line-equation checker accepting all correct equations. -/
theorem acceptProb_verifierWithLineCheck_of_honestProver {I : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → Bool)
    (hcheck : ∀ q : LineEquation I, q.Correct circuit → check q = true)
    (inst : Instance I) [Fact inst.modulus.Prime]
    (hmin : minModulus (circuit inst.index) ≤ inst.modulus)
    (hcorr : inst.CorrectOutputFor circuit)
    (prover : Complexity.Prover Unit)
    (st : ℕ → List ℕ → List ℕ → Bool → prover.State)
    (hOut : ∀ r : List ℕ, r.length = (circuit inst.index).width (circuit inst.index).depth →
      (∀ v ∈ r, v < inst.modulus) →
      ∃ w, prover.respond ((), encNatList r) prover.init =
        PMF.pure (w, st (circuit inst.index).depth r [] false))
    (hscReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ 3 ∧ (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          Sumcheck.roundPoly
            ((circuit inst.index).summand i
              ((circuit inst.index).value
                (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i)
              (vecOfList inst.modulus ((circuit inst.index).width (i + 1)) z))
            (vecOfList inst.modulus ch.length ch) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hscChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length < 2 * (circuit inst.index).width i →
      ∀ r, r < inst.modulus →
      ∃ w, prover.respond ((), encNat r) (st (i + 1) z ch true) =
        PMF.pure (w, st (i + 1) z (ch ++ [r]) false))
    (hlnReq : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∃ cs : List ℕ, cs.length ≤ (circuit inst.index).width i + 1 ∧
        (∀ c ∈ cs, c < inst.modulus) ∧
        Polynomial.ofNatCoeffList inst.modulus cs =
          restrictLine
            (vecOfList inst.modulus ((circuit inst.index).width i)
              (ch.take ((circuit inst.index).width i)))
            (vecOfList inst.modulus ((circuit inst.index).width i)
              ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)))
            ((circuit inst.index).value
              (tableFn inst.modulus ((circuit inst.index).width 0) inst.input) i) ∧
        prover.respond ((), []) (st (i + 1) z ch false) =
          PMF.pure (encodeResidues inst.modulus cs, st (i + 1) z ch true))
    (hlnChal : ∀ i, i < (circuit inst.index).depth →
      ∀ z : List ℕ, z.length = (circuit inst.index).width (i + 1) →
      ∀ ch : List ℕ, ch.length = 2 * (circuit inst.index).width i →
      ∀ t, t < inst.modulus →
      ∃ w, prover.respond ((), encNat t) (st (i + 1) z ch true) =
        PMF.pure (w, st i (lineMod inst.modulus ((circuit inst.index).width i)
          (ch.take ((circuit inst.index).width i))
          ((ch.drop ((circuit inst.index).width i)).take ((circuit inst.index).width i)) t)
          [] false)) :
    acceptProb (verifierWithLineCheck circuit (fun q => pure (check q)) inst) prover = 1 :=
  acceptProb_verifierWithLineCheck_of_honestProver_withCheck circuit (fun q => pure (check q)) inst
    hmin hcorr prover
    (fun q _ hq s => by simp [ProbOracleComp.runWith_pure, hcheck q hq])
    st hOut hscReq hscChal hlnReq hlnChal

private theorem support_runWith_historyReply_append {α : Type}
    (reply : List (List Bool × List Bool) → List Bool → List Bool)
    (comp : FunctionOracleComp Unit α) (h : List (List Bool × List Bool)) :
    ∀ out ∈ (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) (hist : List (List Bool × List Bool)) =>
          PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)])) comp h).support,
      h <+: out.2 ∧
      ∀ k (hk : k < out.2.length), h.length ≤ k →
        (out.2[k]).2 = reply (out.2.take k) (out.2[k]).1 := by
  induction comp generalizing h with
  | pure a =>
    intro out hout
    simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
      PMF.mem_support_pure_iff] at hout
    subst hout
    exact ⟨List.prefix_rfl, fun k hk hge => by dsimp only at hk; omega⟩
  | liftBind q next ih =>
    rcases q with n | ⟨⟨⟩, m⟩
    · intro out hout
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.bind_map, Function.comp_def, PMF.mem_support_bind_iff] at hout
      obtain ⟨x, _, hout⟩ := hout
      exact ih x h out hout
    · intro out hout
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        OracleComp.sumHandler, PMF.pure_bind] at hout
      obtain ⟨hpre, hrep⟩ := ih (reply h m) (h ++ [(m, reply h m)]) out hout
      have hpre' : h <+: out.2 := (List.prefix_append h [(m, reply h m)]).trans hpre
      refine ⟨hpre', fun k hk hge => ?_⟩
      by_cases hlt : h.length < k
      · exact hrep k hk (by simp; omega)
      · obtain rfl : k = h.length := by omega
        obtain ⟨suf, hsuf⟩ := hpre
        have helem : out.2[h.length] = (m, reply h m) := by simp [← hsuf]
        have htake : out.2.take h.length = h := by simp [← hsuf]
        simp [helem, htake]

private theorem support_runWith_sumcheck_iterate_history {p cw : ℕ} (hp : 0 < p)
    (reply : List (List Bool × List Bool) → List Bool → List Bool) :
    ∀ k sc h, ∀ out ∈ (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) (hist : List (List Bool × List Bool)) =>
          PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)]))
        (OracleComp.iterate k (sumcheckStep p cw) sc) h).support,
      out.2.length = h.length + 2 * k ∧
      ∀ e ∈ out.2.drop h.length, e.1.length ≤ (encNat p).length
  | 0, sc, h, out, hout => by
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    simp
  | k + 1, sc, h, out, hout => by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨mid, hmid, hout⟩ := hout
    obtain ⟨hmlen, hmmsg⟩ := support_runWith_sumcheck_iterate_history hp reply k sc h mid hmid
    simp only [sumcheckStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, PMF.bind_map, Function.comp_def] at hout
    supp_cases hout with ⟨r, hr, hEq⟩
    subst hEq
    have hlt := length_encNat_mono (support_sampleModNat_lt hp hr).le
    refine ⟨by simp [hmlen]; omega, fun e he => ?_⟩
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.mem_append] at he
    rcases he with he | he
    · exact hmmsg e he
    · rw [List.mem_append, List.mem_singleton, List.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Nat.zero_le _
      · exact hlt

private theorem support_runWith_layerExecWith_iterate_history {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → Bool) (inst : Instance I)
    (hp : 0 < inst.modulus) (cw : ℕ)
    (reply : List (List Bool × List Bool) → List Bool → List Bool) :
    ∀ k, k ≤ (circuit inst.index).depth → ∀ st h, st.remaining = (circuit inst.index).depth →
      ∀ out ∈ (ProbOracleComp.runWith
          (fun (q : Unit × List Bool) (hist : List (List Bool × List Bool)) =>
            PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)]))
          (OracleComp.iterate k (layerExecWith circuit (fun q => pure (check q)) inst cw) st)
          h).support,
        out.1.remaining = (circuit inst.index).depth - k ∧
        out.2.length = h.length +
          ∑ i ∈ Finset.Ico ((circuit inst.index).depth - k) (circuit inst.index).depth,
            (4 * (circuit inst.index).width i + 2) ∧
        ∀ e ∈ out.2.drop h.length, e.1.length ≤ (encNat inst.modulus).length
  | 0, _, st, h, hrem, out, hout => by
    simp only [OracleComp.iterate_zero, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    simp [hrem]
  | k + 1, hk, st, h, hrem, out, hout => by
    rw [OracleComp.iterate_succ, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨mid, hmid, hout⟩ := hout
    obtain ⟨hmrem, hmlen, hmmsg⟩ := support_runWith_layerExecWith_iterate_history circuit check
      inst hp cw reply k (by omega) st h hrem mid hmid
    have hi : mid.1.remaining - 1 = (circuit inst.index).depth - (k + 1) := by omega
    simp only [layerExecWith, hi, ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨scMid, hsc, hout⟩ := hout
    obtain ⟨hsclen, hscmsg⟩ := support_runWith_sumcheck_iterate_history hp reply
      (2 * (circuit inst.index).width ((circuit inst.index).depth - (k + 1)))
      ⟨[], mid.1.value, mid.1.ok⟩ mid.2 scMid hsc
    simp only [lineStepExecWith, hi, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.pure_map, Prod.map, id_eq, PMF.pure_bind, PMF.bind_map, Function.comp_def] at hout
    supp_cases hout with ⟨t, ht, hEq⟩
    subst hEq
    have htlen := length_encNat_mono (support_sampleModNat_lt hp ht).le
    have hico : Finset.Ico ((circuit inst.index).depth - (k + 1)) (circuit inst.index).depth =
        insert ((circuit inst.index).depth - (k + 1))
          (Finset.Ico ((circuit inst.index).depth - k) (circuit inst.index).depth) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsum : ∑ j ∈ Finset.Ico ((circuit inst.index).depth - (k + 1)) (circuit inst.index).depth,
          (4 * (circuit inst.index).width j + 2) =
        (4 * (circuit inst.index).width ((circuit inst.index).depth - (k + 1)) + 2) +
          ∑ j ∈ Finset.Ico ((circuit inst.index).depth - k) (circuit inst.index).depth,
            (4 * (circuit inst.index).width j + 2) := by
      rw [hico, Finset.sum_insert (by simp; omega)]
    have hpre1 : mid.2 <+: scMid.2 :=
      (support_runWith_historyReply_append reply _ mid.2 scMid hsc).1
    refine ⟨rfl, by simp [hsclen, hmlen, hsum]; omega, fun e he => ?_⟩
    rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.mem_append] at he
    rcases he with he | he
    · obtain ⟨suf, hsuf⟩ := hpre1
      rw [← hsuf, List.drop_append_of_le_length (by omega), List.mem_append] at he
      rcases he with he | he
      · exact hmmsg e he
      · exact hscmsg e (by simpa [← hsuf] using he)
    · rw [List.mem_append, List.mem_singleton, List.mem_singleton] at he
      rcases he with rfl | rfl
      · exact Nat.zero_le _
      · exact htlen

/-- Every execution of `verifierWithLineCheck` (with a deterministic line checker) against a
history-function prover produces a transcript of length at most
`1 + ∑ i ∈ Finset.range C.depth, (4 * C.width i + 2)` whose verifier messages have length at most
`max 1 (C.width C.depth) * (2 * (encNat p).length + 1)` and whose replies match `reply` on every
prefix. -/
theorem support_runWith_verifierWithLineCheck_historyReply {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → Bool)
    (inst : Instance I) (reply : List (List Bool × List Bool) → List Bool → List Bool)
    {out : Bool × List (List Bool × List Bool)}
    (hout : out ∈ (ProbOracleComp.runWith
        (fun (q : Unit × List Bool) (hist : List (List Bool × List Bool)) =>
          PMF.pure (reply hist q.2, hist ++ [(q.2, reply hist q.2)]))
        (verifierWithLineCheck circuit (fun q => pure (check q)) inst) []).support) :
    out.2.length ≤ 1 + ∑ i ∈ Finset.range (circuit inst.index).depth,
      (4 * (circuit inst.index).width i + 2) ∧
    (∀ e ∈ out.2,
      e.1.length ≤ max 1 ((circuit inst.index).width (circuit inst.index).depth) *
        (2 * (encNat inst.modulus).length + 1)) ∧
    (∀ k (hk : k < out.2.length), (out.2[k]).2 = reply (out.2.take k) (out.2[k]).1) := by
  have hrep := (support_runWith_historyReply_append reply _ [] out hout).2
  by_cases hmin : minModulus (circuit inst.index) ≤ inst.modulus
  · have hp : 0 < inst.modulus := by
      have h1 : 1 ≤ layerCost (circuit inst.index) := by simp [layerCost]; omega
      have h3 : 3 * layerCost (circuit inst.index) ≤ inst.modulus := hmin
      omega
    simp only [verifierWithLineCheck, runLayers, hmin,
      decide_true, ↓reduceIte, outputPrefix, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, PMF.pure_map, Prod.map, id_eq,
      PMF.pure_bind, PMF.bind_map, Function.comp_def] at hout
    supp_cases hout with ⟨initPair, ⟨r, hr, hinit⟩, final, hstep, hres⟩
    simp only [List.nil_append] at hinit
    subst hinit
    have hout2 : out.2 = final.2 := (Prod.mk.inj hres).2.symm
    obtain ⟨hr_len, hr_lt⟩ := support_replicate_sampleModNat hp
      ((circuit inst.index).width (circuit inst.index).depth) r hr
    obtain ⟨_, hlen, hmsg⟩ := support_runWith_layerExecWith_iterate_history circuit check inst hp
      (coinBits inst.modulus (challengeCount (circuit inst.index))) reply
      (circuit inst.index).depth le_rfl
      ⟨(circuit inst.index).depth, r,
        evalTableMLEMod inst.modulus ((circuit inst.index).width (circuit inst.index).depth)
          inst.claimedOutput r, true⟩
      [(encNatList r, reply [] (encNatList r))] rfl final hstep
    rw [Nat.sub_self, Nat.Ico_zero_eq_range] at hlen
    have hpre := (support_runWith_historyReply_append reply _
      [(encNatList r, reply [] (encNatList r))] final hstep).1
    refine ⟨by rw [hout2]; simpa only [List.length_singleton] using hlen.le, fun e he => ?_,
      fun k hk => hrep k hk (Nat.zero_le k)⟩
    rw [hout2] at he
    obtain ⟨suf, hsuf⟩ := hpre
    rw [← hsuf, List.mem_append, List.mem_singleton] at he
    rcases he with rfl | he
    · exact (length_encList_le_mul encNat hr_len.le fun v hv =>
        length_encNat_mono (hr_lt v hv).le).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    · have hle := hmsg e (by simpa [← hsuf] using he)
      have h1 : 1 ≤ max 1 ((circuit inst.index).width (circuit inst.index).depth) := le_max_left _ _
      nlinarith
  · simp only [verifierWithLineCheck, runLayers, hmin,
      decide_false, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure,
      PMF.mem_support_pure_iff] at hout
    subst hout
    simp

end Correctness

end Cslib.Interactive.GKR
