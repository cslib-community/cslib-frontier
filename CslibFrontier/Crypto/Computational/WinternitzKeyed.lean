/-
Copyright (c) 2026 Gabriel Larotonda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Larotonda
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.OneTimeSignature.DominationFree
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.Negligible
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool

/-!
# Winternitz one-time signatures for a keyed chain family

Plain Winternitz (no masks) over a keyed family `H k : {0,1}^n → {0,1}^n` of polynomial-time,
length-preserving functions. The parameters may depend on `n` (`Params`): chains of `P.d n` steps
(digits in base `P.d n + 1`), and `P.len n = P.n0 n + P.n1 n` digits from
`OneTimeSignature.winternitzDigitList`, `P.n0 n` for the message and `P.n1 n` for the checksum.
`Params.const d` is the textbook choice with `n` and `n` digits; `Params.base w` takes base `2 ^ w`
and `⌈n / w⌉` message digits, so about `2n / w` chains; `Params.baseShort w` keeps those message
digits and takes the checksum digits of [BonehShoup2023], logarithmic in `n`.

## Main definitions

* `chain`, `chainLe`: the chains `H k^[j]`, uncapped and capped.
* `Params`, `Params.const`, `Params.base`, `Params.baseShort`: the parameters, polynomial time
  in unary, with the bounds domination-freeness needs.
* `digits`, `keyGen`, `sign`, `verify`, `scheme`: the scheme as a `SignatureScheme`.
* `stepFn`, `stepValid`, `chainSource`, `chainSourceMix`: the one-step map on framed triples
  `(k, c, y)`, its domain, the challenge source at level `c`, and at a random level below `P.d n`
  (`sampleLevel`).
* `simKeys`, `simKeysGen`, `simSign`, `extract`, `inverter`: the reduction from a one-time forger
  to an inverter of `stepFn`.
* `collisionCandidates`, `findCollision`, `finder`: the reduction to a collision finder for `H`,
  scored on `crValid` (words of `n` bits).

## Main results

* `computableInPolyTime_chain`, `computableInPolyTime_chainLe`: the chains are polynomial time.
* `verify_sign`: correctness.
* `isPPT_inverter`, `isPPT_finder`: both reductions are strict PPT for every oracle-PPT forger.
* `succProbability_eufOneTimeGame_le`: for `n ≥ 1`,
  `succ(forger) ≤ dyadicSize (P.len n) · ∑_{c < P.d n} succ(inverter, level c) + succ(finder)`.
* `eval_sampleLevel_of_lt`, `eval_sampleLevel_top`, `eval_sampleLevel_two_pow`: the exact law of
  the random level; it is uniform when `P.d n` is a power of two, and not in general.
* `succProbability_eufOneTimeGame_le_mix`: the same bound with one inversion success, against the
  random level, and the extra factor `dyadicSize (P.d n - 1)`.
  `succProbability_eufOneTimeGame_le_mix_two_pow` is the uniform case, with the factor `P.d n`.
* `oneTimeEUFCMA`: one-wayness of one chain step at a random level and collision resistance of `H`
  on `n`-bit words give one-time EUF-CMA security, for any polynomial `P.d`.
* `oneTimeEUFCMA_of_levels`, `oneTimeEUFCMA_const`: for a constant number of steps `d`,
  one-wayness at every level `c < d` suffices.

## Proof outline

A forgery on `m*` that wins after a query on `m` (or no query) has a chain `i` whose digit
`c = b*_i` is below `b_i` (domination-freeness, Lemma 14.5 of [BonehShoup2023], p. 593, through
`winternitzDigits_dominationFree`). The inverter guesses `i` (fair coins over `dyadicSize (P.len n)`
slots) and is given a challenge at level `c + 1` on chain `i`; its keys have the honest
distribution, and it signs every message whose digit on chain `i` is above `c` exactly as the honest
signer (`sign_eq_simSign`), so the coupled runs give the forgery the same probability
(`run_oneTimeSigningOracleOn_apply_eq_of_agree`). The forged word is then a preimage of the
challenge unless its next step leaves the honest chain, and in that case the walks of the forged and
honest words collide below the top (`exists_collision_level`), which the finder detects
(`isCollision_findCollision`).

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], version 0.6,
  Section 14.3 (Definition 14.4, p. 591; Lemma 14.5, p. 593). Theorem 14.4 (p. 592) is the
  source's security theorem, for an unkeyed function that is one-way on `d` iterates
  (Definition 14.5, p. 591). The statement here is an independent formulation: the family is
  keyed, and collision resistance of the chain function is an extra hypothesis.
-/
public section

namespace Cslib.Crypto.WinternitzKeyed

open ProbComp Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The chain of `j` steps of `H k` from `x`, as a fold over `List.range j`. -/
@[expose] def chain (H : List Bool → List Bool → List Bool) (k : List Bool) (j : ℕ)
    (x : List Bool) : List Bool :=
  (List.range j).foldl (fun y _ => H k y) x

theorem chain_eq_iterate (H : List Bool → List Bool → List Bool) (k : List Bool) (j : ℕ)
    (x : List Bool) : chain H k j x = (H k)^[j] x := by
  unfold chain
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']
    rfl

theorem length_chain {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H k x).length = x.length) (k : List Bool) (j : ℕ) (x : List Bool) :
    (chain H k j x).length = x.length := by
  rw [chain_eq_iterate]
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hlen, ih]

/-- **The chains are polynomial time**, for a polynomial-time, length-preserving `H`, with the
number of steps in unary. -/
theorem computableInPolyTime_chain {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) :
    ComputableInPolyTime (fun p : List Bool × ℕ × List Bool => chain H p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encUnary encBits)) encBits := by
  unfold chain
  refine ComputableInPolyTime.foldlWith_inv
    (encIn := encProd encBits (encProd encUnary encBits)) (par := fun p => p.1)
    (list := fun p => List.range p.2.1) (init := fun p => p.2.2) (step := fun k y _ => H k y)
    (encA := encNat) (encL := encList encNat) (encP := encBits) (by fun_prop)
    (ComputableInPolyTime.range_binary' (by fun_prop)) (by fun_prop)
    (hH.comp (by fun_prop)) (fun p acc => acc.length = p.2.2.length) (fun _ => rfl)
    (fun p acc _ _ h => by simp only [hlen, h])
    (PolyBounded.self (size := fun p : List Bool × ℕ × List Bool =>
      (encProd encBits (encProd encUnary encBits) p).length)) ?_
  intro p acc h
  simp only [encBits_apply, h]
  have h1 := length_le_encProd_right encUnary encBits p.2
  have h2 := length_le_encProd_right encBits (encProd encUnary encBits) p
  simp only [encBits_apply] at h1
  omega


/-- The encoding of the arguments `((d, k), j)` of a capped chain: the cap `d` in unary, the key
`k`, and the step count `j` in binary. -/
abbrev encChainArgs : (ℕ × List Bool) × ℕ ↪ List Bool :=
  encProd (encProd encUnary encBits) encNat

/-- At most `d` steps of `H k` from `x`: step `i < d` applies `H k` when `i < j`, so the result is
`H k^[min j d] x`. The step count `j` is binary, the cap `d` unary. -/
@[expose] def chainLe (H : List Bool → List Bool → List Bool) (d : ℕ) (k : List Bool) (j : ℕ)
    (x : List Bool) : List Bool :=
  (List.range d).foldl (fun y i => if i < j then H k y else y) x

theorem chainLe_eq_iterate (H : List Bool → List Bool → List Bool) (d : ℕ) (k : List Bool)
    (j : ℕ) (x : List Bool) : chainLe H d k j x = (H k)^[min j d] x := by
  unfold chainLe
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    split_ifs with h
    · rw [show min j (d + 1) = min j d + 1 by omega, Function.iterate_succ_apply']
    · rw [show min j (d + 1) = min j d by omega]

theorem length_chainLe {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H k x).length = x.length) (d : ℕ) (k : List Bool) (j : ℕ) (x : List Bool) :
    (chainLe H d k j x).length = x.length := by
  rw [chainLe_eq_iterate, ← chain_eq_iterate, length_chain hlen]

/-- **Capped chains are polynomial time**, with a unary cap and a binary step count. -/
@[program_certificate]
theorem computableInPolyTime_chainLe {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × ℕ) × List Bool => chainLe H p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encChainArgs) encBits) encBits := by
  unfold chainLe
  refine ComputableInPolyTime.foldlWith_inv
    (encIn := encProd (encChainArgs) encBits)
    (par := fun p => (p.1.1.2, p.1.2))
    (list := fun p => List.range p.1.1.1) (init := fun p => p.2)
    (step := fun q y i => if i < q.2 then H q.1 y else y)
    (encA := encNat) (encL := encList encNat) (encP := encProd encBits encNat) (by fun_prop)
    (ComputableInPolyTime.range_binary' (by fun_prop)) (by fun_prop) ?_
    (fun p acc => acc.length = p.2.length) (fun _ => rfl)
    (fun p acc _ _ h => by split_ifs <;> simp only [hlen, h])
    (PolyBounded.self (size := fun p : ((ℕ × List Bool) × ℕ) × List Bool =>
      (encProd (encChainArgs) encBits p).length)) ?_
  · have := hH
    realize_ppt
  · intro p acc h
    have h1 := length_le_encProd_right (encChainArgs) encBits p
    simp only [encBits_apply] at h1 ⊢
    omega

/-! ### Parameters -/

/-- **The parameters** at security parameter `n`: chains of `d n` steps (digits in base
`d n + 1`), `n0 n` message digits and `n1 n` checksum digits, all computable in polynomial time
in unary. `two_pow_le` lets an `n`-bit message fit in `n0 n` digits, and `checksum_lt` lets the
checksum fit in `n1 n` digits, which is what domination-freeness needs
(`OneTimeSignature.winternitzDigits_dominationFree`). -/
structure Params where
  /-- Steps per chain. -/
  d : ℕ → ℕ
  /-- Message digits. -/
  n0 : ℕ → ℕ
  /-- Checksum digits. -/
  n1 : ℕ → ℕ
  d_polyTime : ComputableInPolyTime d encUnary encUnary
  n0_polyTime : ComputableInPolyTime n0 encUnary encUnary
  n1_polyTime : ComputableInPolyTime n1 encUnary encUnary
  d_polyBounded : PolynomiallyBounded d
  n0_polyBounded : PolynomiallyBounded n0
  n1_polyBounded : PolynomiallyBounded n1
  one_le_d : ∀ n, 1 ≤ d n
  two_pow_le : ∀ n, 2 ^ n ≤ (d n + 1) ^ n0 n
  checksum_lt : ∀ n, d n * n0 n < (d n + 1) ^ n1 n

namespace Params

/-- The number of chains, `n0 n + n1 n`. -/
@[expose] def len (P : Params) (n : ℕ) : ℕ := P.n0 n + P.n1 n

@[fun_prop, program_certificate]
theorem computableInPolyTime_len (P : Params) : ComputableInPolyTime P.len encUnary encUnary :=
  ComputableInPolyTime.unary_add' P.n0_polyTime P.n1_polyTime

theorem mul_lt_succ_pow (d n : ℕ) : d * n < (d + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ (d + 1) ^ n := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ, Nat.mul_succ]
    nlinarith

/-- **Constant base, `n` message digits and `n` checksum digits**: enough for every `d ≥ 1`, not
optimal. -/
@[expose] def const (d : ℕ) (hd : 1 ≤ d) : Params where
  d := fun _ => d
  n0 := id
  n1 := id
  d_polyTime := ComputableInPolyTime.const d
  n0_polyTime := by fun_prop
  n1_polyTime := by fun_prop
  d_polyBounded := by fun_prop
  n0_polyBounded := by fun_prop
  n1_polyBounded := by fun_prop
  one_le_d := fun _ => hd
  two_pow_le := fun n => Nat.pow_le_pow_left (by omega) n
  checksum_lt := fun n => mul_lt_succ_pow d n

/-- **Base `2 ^ w`**, `⌈n / w⌉` message digits and as many checksum digits: about `2n / w` chains
of `2 ^ w - 1` steps (`2n` for `const`). -/
@[expose] def base (w : ℕ) (hw : 1 ≤ w) : Params where
  d := fun _ => 2 ^ w - 1
  n0 := fun n => (n + (w - 1)) / w
  n1 := fun n => (n + (w - 1)) / w
  d_polyTime := ComputableInPolyTime.const _
  n0_polyTime := (ComputableInPolyTime.unary_div_const w).comp (by fun_prop)
  n1_polyTime := (ComputableInPolyTime.unary_div_const w).comp (by fun_prop)
  d_polyBounded := by fun_prop
  n0_polyBounded := PolynomiallyBounded.mono_of_le (g := fun n => n + (w - 1)) (by fun_prop)
    fun n => Nat.div_le_self _ _
  n1_polyBounded := PolynomiallyBounded.mono_of_le (g := fun n => n + (w - 1)) (by fun_prop)
    fun n => Nat.div_le_self _ _
  one_le_d := fun _ => by
    have := Nat.one_lt_two_pow_iff.mpr (show w ≠ 0 by omega)
    omega
  two_pow_le := fun n => by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have h1 := Nat.div_add_mod (n + (w - 1)) w
    have h2 := Nat.mod_lt (n + (w - 1)) (show 0 < w by omega)
    generalize w * ((n + (w - 1)) / w) = m at h1 ⊢
    omega
  checksum_lt := fun n => mul_lt_succ_pow _ _

/-- **Base `2 ^ w` with the short checksum**: `⌈n / w⌉` message digits and
`⌈log_{2 ^ w} ((2 ^ w - 1) · ⌈n / w⌉)⌉ + 1` checksum digits, the count of [BonehShoup2023],
Section 14.3 (p. 593). The checksum is at most `(2 ^ w - 1) · ⌈n / w⌉`, so its digits grow as
`log n` (`⌈n / w⌉` for `base`). -/
@[expose] def baseShort (w : ℕ) (hw : 1 ≤ w) : Params where
  d := fun _ => 2 ^ w - 1
  n0 := fun n => (n + (w - 1)) / w
  n1 := fun n => Nat.clog (2 ^ w) ((2 ^ w - 1) * ((n + (w - 1)) / w)) + 1
  d_polyTime := ComputableInPolyTime.const _
  n0_polyTime := (ComputableInPolyTime.unary_div_const w).comp (by fun_prop)
  n1_polyTime := ComputableInPolyTime.unary_add'
    ((ComputableInPolyTime.unary_clog_const (2 ^ w)).comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const _)
        ((ComputableInPolyTime.unary_div_const w).comp (by fun_prop))))
    (ComputableInPolyTime.const 1)
  d_polyBounded := by fun_prop
  n0_polyBounded := PolynomiallyBounded.mono_of_le (g := fun n => n + (w - 1)) (by fun_prop)
    fun n => Nat.div_le_self _ _
  n1_polyBounded := PolynomiallyBounded.mono_of_le
    (g := fun n => (2 ^ w - 1) * (n + (w - 1)) + 1) (by fun_prop) fun n => by
      have hb : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
      have h1 : Nat.clog (2 ^ w) ((2 ^ w - 1) * ((n + (w - 1)) / w)) ≤
          (2 ^ w - 1) * ((n + (w - 1)) / w) :=
        Nat.clog_le_of_le_pow (Nat.lt_pow_self hb).le
      have h2 : (2 ^ w - 1) * ((n + (w - 1)) / w) ≤ (2 ^ w - 1) * (n + (w - 1)) :=
        Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      exact Nat.succ_le_succ (h1.trans h2)
  one_le_d := fun _ => by
    have := Nat.one_lt_two_pow_iff.mpr (show w ≠ 0 by omega)
    omega
  two_pow_le := fun n => by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, ← pow_mul]
    refine Nat.pow_le_pow_right (by omega) ?_
    have h1 := Nat.div_add_mod (n + (w - 1)) w
    have h2 := Nat.mod_lt (n + (w - 1)) (show 0 < w by omega)
    generalize w * ((n + (w - 1)) / w) = m at h1 ⊢
    omega
  checksum_lt := fun n => by
    have hb : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
    rw [Nat.sub_add_cancel Nat.one_le_two_pow]
    exact (Nat.le_pow_clog hb _).trans_lt (Nat.pow_lt_pow_right hb (Nat.lt_succ_self _))

theorem polynomiallyBounded_len (P : Params) : PolynomiallyBounded P.len := by
  have := P.n0_polyBounded
  have := P.n1_polyBounded
  unfold len
  fun_prop

theorem polynomiallyBounded_dyadicSize_len (P : Params) :
    PolynomiallyBounded fun n => dyadicSize (P.len n) := by
  have := P.n0_polyBounded
  have := P.n1_polyBounded
  refine PolynomiallyBounded.mono_of_le (g := fun n => 2 * (P.n0 n + P.n1 n + 1)) (by fun_prop)
    fun n => dyadicSize_le _

theorem polynomiallyBounded_dyadicSize_d (P : Params) :
    PolynomiallyBounded fun n => dyadicSize (P.d n - 1) := by
  have := P.d_polyBounded
  refine PolynomiallyBounded.mono_of_le (g := fun n => 2 * (P.d n + 1)) (by fun_prop)
    fun n => (dyadicSize_le _).trans (by change _ ≤ 2 * (P.d n + 1); omega)

end Params

/-! ### The scheme -/

/-- The `P.len n` Winternitz digits of an `n`-bit message: `P.n0 n` base-`(P.d n + 1)` digits of
the message read as a little-endian number, then `P.n1 n` digits of the checksum. -/
@[expose] def digits (P : Params) (msg : List Bool) : List ℕ :=
  OneTimeSignature.winternitzDigitList (P.d msg.length) (P.n0 msg.length) (P.n1 msg.length)
    (ofBits msg)

/-- The signature, with chain `i` shifted down by `s` steps: entry `j` is chain `j` advanced by its
digit (minus `s` when `j = i`). The scheme signs with `s = 0`; the reduction uses the shift to
answer from a challenge placed `s` steps up chain `i`. The key must have the message's length. -/
@[expose] def signCore (H : List Bool → List Bool → List Bool) (P : Params) (k : List Bool)
    (i s : ℕ) (xs : List (List Bool)) (msg : List Bool) : List Bool :=
  let ds := digits P msg
  if k.length == msg.length && xs.length == P.len msg.length then
    encList encBits ((List.range (P.len msg.length)).map fun j =>
      chainLe H (P.d msg.length) k (ds.getD j 0 - if j == i then s else 0) (xs.getD j []))
  else
    []

/-- Key generation: a key `k` and `P.len n` secret words; the public key is `k` and the chain
tops. -/
@[expose] noncomputable def keyGen (H : List Bool → List Bool → List Bool) (P : Params) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList n
  let xs ← OracleComp.replicate (P.len n) (BitString.sampleList n)
  return (encList encBits (k :: xs.map (chainLe H (P.d n) k (P.d n))), encList encBits (k :: xs))

/-- Signing: the secret key is `k` followed by the secret words. -/
@[expose] def sign (H : List Bool → List Bool → List Bool) (P : Params) (sk msg : List Bool) :
    ProbComp (List Bool) :=
  let w := frames sk
  pure (signCore H P (w.headD []) 0 0 w.tail msg)

/-- Verification: complete each revealed word to the top of its chain and compare. -/
@[expose] def verify (H : List Bool → List Bool → List Bool) (P : Params) (pk msg sig : List Bool) :
    Bool :=
  let pw := frames pk
  let sw := frames sig
  let k := pw.headD []
  let ds := digits P msg
  (pw.tail.length == P.len msg.length) && (sw.length == P.len msg.length) &&
    (List.range (P.len msg.length)).all fun j =>
      (sw.getD j []).length == msg.length &&
        chainLe H (P.d msg.length) k (P.d msg.length - ds.getD j 0) (sw.getD j []) ==
          pw.tail.getD j []

/-- The digits are polynomial time (from `winternitzDigitList_polyTime`). -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_digits (P : Params) :
    ComputableInPolyTime (digits P) encBits (encList encNat) := by
  have hl : ComputableInPolyTime List.length encBits encUnary := by fun_prop
  have hg : ComputableInPolyTime
      (fun msg : List Bool => (P.d msg.length, P.n0 msg.length, P.n1 msg.length, ofBits msg))
      encBits (encProd encNat (encProd encUnary (encProd encUnary encNat))) := by
    refine ComputableInPolyTime.prod
      (ComputableInPolyTime.unary_to_binary.comp (P.d_polyTime.comp hl)) ?_
    refine ComputableInPolyTime.prod (P.n0_polyTime.comp hl)
      (ComputableInPolyTime.prod (P.n1_polyTime.comp hl) (by fun_prop))
  have h := OneTimeSignature.winternitzDigitList_polyTime.comp hg
  rw [show digits P = fun msg => OneTimeSignature.winternitzDigitList (P.d msg.length)
    (P.n0 msg.length) (P.n1 msg.length) (ofBits msg) from rfl]
  simpa only [Function.comp_def] using h

section Certificates

variable {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (P : Params)

attribute [local fun_prop] computableInPolyTime_frames Cslib.Probability.IsPPTOn.replicate

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_signCore :
    ComputableInPolyTime
      (fun p : ((List Bool × ℕ) × ℕ) × List (List Bool) × List Bool =>
        signCore H P p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encBits encUnary) encUnary)
        (encProd (encList encBits) encBits)) encBits := by
  have := computableInPolyTime_chainLe hH hlen
  have := P.d_polyTime
  realize_ppt [signCore]

include hH hlen in
@[program_certificate]
theorem isPPTOn_keyGen :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen H P) := by
  have := computableInPolyTime_chainLe hH hlen
  have := P.d_polyTime
  realize_ppt [keyGen]

include hH hlen in
@[program_certificate]
theorem isPPTOn_sign :
    IsPPTOn (encProd encBits encBits) encBits (fun p => sign H P p.1 p.2) := by
  have := computableInPolyTime_signCore hH hlen P
  realize_ppt [sign]

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_verify :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => verify H P p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBool := by
  have := computableInPolyTime_chainLe hH hlen
  have := P.d_polyTime
  realize_ppt [verify]

end Certificates

/-! ### Correctness -/

theorem getD_digits_le (P : Params) (msg : List Bool) (j : ℕ) :
    (digits P msg).getD j 0 ≤ P.d msg.length := by
  unfold digits
  by_cases hj : j < (OneTimeSignature.winternitzDigitList (P.d msg.length) (P.n0 msg.length)
      (P.n1 msg.length) (ofBits msg)).length
  · rw [List.getD_eq_getElem _ _ hj, OneTimeSignature.getElem_winternitzDigitList]
    exact Nat.lt_succ_iff.mp (Fin.isLt _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem chainLe_sub_chainLe (H : List Bool → List Bool → List Bool) {d b : ℕ} (hb : b ≤ d)
    (k x : List Bool) : chainLe H d k (d - b) (chainLe H d k b x) = chainLe H d k d x := by
  simp only [chainLe_eq_iterate, ← Function.iterate_add_apply]
  congr 1
  omega

private theorem frames_encList_bits (l : List (List Bool)) :
    frames (encList encBits l) = l := by
  rw [frames_encList]
  exact List.map_id l

theorem verify_sign {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H k x).length = x.length) (P : Params) (n : ℕ)
    (keys : List Bool × List Bool) (hkeys : keys ∈ (ProbComp.eval (keyGen H P n)).support)
    (msg : List Bool) (hmsg : msg.length = n)
    (sig : List Bool) (hsig : sig ∈ (ProbComp.eval (sign H P keys.2 msg)).support) :
    verify H P keys.1 msg sig = true := by
  supp_cases hkeys [keyGen] with ⟨k, hk, xs, hxs, rfl⟩
  have hkl : k.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
  obtain ⟨hxsLen, hxsElem⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
  have hb (j : ℕ) : (digits P msg).getD j 0 ≤ P.d n := hmsg ▸ getD_digits_le P msg j
  supp_cases hsig [sign, signCore, frames_encList_bits, List.headD_cons, List.tail_cons, hxsLen,
    hmsg, hkl, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  simp only [verify, frames_encList_bits, List.headD_cons, List.tail_cons, List.length_map,
    List.length_range, hxsLen, hmsg, beq_self_eq_true, Bool.true_and, List.all_eq_true,
    List.mem_range, Bool.and_eq_true, beq_iff_eq]
  intro j hj
  have hjx : j < xs.length := by omega
  have hx : (xs.getD j []).length = n := by
    rw [List.getD_eq_getElem _ _ hjx]
    exact BitString.length_of_mem_support_uniformList
      (BitString.eval_sampleList n ▸ hxsElem _ (List.getElem_mem hjx))
  rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range,
    List.getD_eq_getElem (xs.map _) _ (by simpa only [List.length_map] using hjx),
    List.getElem_map, ← List.getD_eq_getElem xs [] hjx]
  simp only [ite_self, Nat.sub_zero]
  exact ⟨by rw [length_chainLe hlen, hx], chainLe_sub_chainLe H (hb j) _ _⟩

/-- **Keyed Winternitz** with parameters `P`, for a polynomial-time, length-preserving keyed
family `H`. -/
@[expose] noncomputable def scheme (H : List Bool → List Bool → List Bool) (P : Params)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) : SignatureScheme where
  keyGen := keyGen H P
  sign := sign H P
  verify := verify H P
  keyGen_ppt := isPPTOn_keyGen hH hlen P
  sign_ppt := isPPTOn_sign hH hlen P
  verify_polyTime := computableInPolyTime_verify hH hlen P
  verify_sign := verify_sign hlen P

/-! ### Chain one-wayness and the reduction -/

/-- One step of the chain on a framed triple `(k, level, y) ↦ (k, level, H k y)`; the level is a
unary word and is carried unchanged. -/
@[expose] def stepFn (H : List Bool → List Bool → List Bool) (w : List Bool) : List Bool :=
  let p := frames w
  encList encBits [p.getD 0 [], p.getD 1 [], H (p.getD 0 []) (p.getD 2 [])]

/-- The domain of `stepFn` at length `n`: three frames, key and value of length `n`. -/
@[expose] def stepValid (n : ℕ) (w : List Bool) : Bool :=
  let p := frames w
  p.length == 3 && (p.getD 0 []).length == n && (p.getD 2 []).length == n

/-- The challenge source at level `c`: a fresh key and the value `c` steps up a fresh chain. The
challenge is `stepFn` of it, one step higher, and an inverter must return the value at level `c`
(or any other preimage under `H k`). -/
@[expose] noncomputable def chainSource (H : List Bool → List Bool → List Bool) (c n : ℕ) :
    ProbComp (List Bool) := do
  let k ← BitString.sampleList n
  let x ← BitString.sampleList n
  return encList encBits [k, List.replicate c true, chain H k c x]

/-- Every challenge of `chainSource` is in the domain of `stepFn`: the `supported` field of
`OneWayFrom (stepFn H) stepValid (chainSource H c)` holds for a length-preserving `H`. -/
theorem stepValid_of_mem_support_chainSource {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H k x).length = x.length) (c n : ℕ) (w : List Bool)
    (hw : w ∈ (ProbComp.eval (chainSource H c n)).support) : stepValid n w = true := by
  supp_cases hw [chainSource] with ⟨k, hk, x, hx, rfl⟩
  have hkl : k.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hk)
  have hxl : x.length = n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hx)
  simp only [stepValid, frames_encList_bits]
  simp [hkl, length_chain hlen, hxl]

/-- The simulated keys: the secret words are `front ++ y :: back`, so chain `i = front.length`
holds the challenge `y` (at level `s`) instead of a secret word; the public key tops chain `i` with
`d - s` more steps, and the signing key records `i` and `s`. -/
@[expose] def simKeys (H : List Bool → List Bool → List Bool) (d : ℕ) (k : List Bool) (i s : ℕ)
    (y : List Bool) (front back : List (List Bool)) : List Bool × List Bool :=
  (encList encBits (k :: (front.map (chainLe H d k d) ++
      chainLe H d k (d - s) y :: back.map (chainLe H d k d))),
    encList encBits (k :: List.replicate i true :: List.replicate s true :: (front ++ y :: back)))

/-- The simulated signer: `signCore` with the shift recorded in the simulated signing key. -/
@[expose] def simSign (H : List Bool → List Bool → List Bool) (P : Params) (sk msg : List Bool) :
    ProbComp (List Bool) :=
  let w := frames sk
  pure (signCore H P (w.getD 0 []) (w.getD 1 []).length (w.getD 2 []).length (w.drop 3) msg)

/-- Sample the simulated keys around a challenge `z = (k, c, y)` with `y` at level `c + 1`,
placed on chain `i`. -/
@[expose] noncomputable def simKeysGen (H : List Bool → List Bool → List Bool) (P : Params)
    (n : ℕ) (z : List Bool) (i : ℕ) : ProbComp (List Bool × List Bool) := do
  let front ← OracleComp.replicate i (BitString.sampleList n)
  let back ← OracleComp.replicate (P.len n - i - 1) (BitString.sampleList n)
  let p := frames z
  return simKeys H (P.d n) (p.getD 0 []) i ((p.getD 1 []).length + 1) (p.getD 2 []) front back

/-- The inverter's answer from a forgery `(msg, sig)`: walk the forged word on chain `i` up to the
challenge's level `c`, framed as `(k, c, ·)`. -/
@[expose] def extract (H : List Bool → List Bool → List Bool) (P : Params) (z : List Bool)
    (i : ℕ) (msg sig : List Bool) : List Bool :=
  let p := frames z
  encList encBits [p.getD 0 [], p.getD 1 [],
    chainLe H (P.d msg.length) (p.getD 0 []) ((p.getD 1 []).length - (digits P msg).getD i 0)
      ((frames sig).getD i [])]

/-- **The chain inverter.** On a challenge `(k, c, y)` with `y` at level `c + 1`, guess a chain
`i < P.len n`, place `y` on it, answer the one signing query from the shifted chain, and walk the
forged word on chain `i` up to level `c`. The inverter reads the level from the challenge. -/
@[expose] noncomputable def inverter (H : List Bool → List Bool → List Bool) (P : Params)
    (adversary : Forger) (n : ℕ) (z : List Bool) : ProbComp (List Bool) := do
  let i ← sampleDyadicIndex (P.len n)
  if i < P.len n then do
    let (pk, sk) ← simKeysGen H P n z i
    let ((msg, sig), _) ← (OracleComp.interpret
      (OracleComp.sumHandler (fun q => StateT.lift (ProbComp.unifFin q))
        (SignatureScheme.oneTimeSigningOracleOn (·.length == n) (simSign H P) sk))
      (adversary n pk)).run []
    return extract H P z i msg sig
  else
    return []

/-- Walk `x`, a word at level `b`, up to level `l`. -/
@[expose] def walk (H : List Bool → List Bool → List Bool) (d : ℕ) (k : List Bool) (l b : ℕ)
    (x : List Bool) : List Bool :=
  chainLe H d k (l - b) x

/-- The candidate pairs on one chain: the forged word `x` (at level `b`) and the honest word `y`
(at level `0`), both walked up to every level `l < d`. -/
@[expose] def chainCandidates (H : List Bool → List Bool → List Bool) (d : ℕ) (k : List Bool)
    (b : ℕ) (x y : List Bool) : List (List Bool × List Bool) :=
  (List.range d).map fun l => (walk H d k l b x, walk H d k l 0 y)

/-- The candidate pairs of a forgery against honest keys: on every chain `j` and level
`l < P.d n`, the forged word walked up to `l` and the honest word at `l`. -/
@[expose] def collisionCandidates (H : List Bool → List Bool → List Bool) (P : Params) (n : ℕ)
    (k : List Bool) (xs : List (List Bool)) (msg sig : List Bool) :
    List (List Bool × List Bool) :=
  (List.range (P.len n)).flatMap fun j =>
    chainCandidates H (P.d n) k ((digits P msg).getD j 0) ((frames sig).getD j []) (xs.getD j [])

/-- The first candidate pair that is a collision of `H k` on `n`-bit words, if any. -/
@[expose] def findCollision (H : List Bool → List Bool → List Bool) (P : Params) (n : ℕ)
    (k : List Bool) (xs : List (List Bool)) (msg sig : List Bool) : List Bool × List Bool :=
  ((collisionCandidates H P n k xs msg sig).find? fun pr =>
    pr.1.length == n && pr.2.length == n && pr.1 != pr.2 && H k pr.1 == H k pr.2).getD ([], [])

/-- **The collision finder.** On a key `k`, play the one-time game with honest keys around `k`
and look for a collision between the forged and the honest chains. -/
@[expose] noncomputable def finder (H : List Bool → List Bool → List Bool) (P : Params)
    (adversary : Forger) (n : ℕ) (k : List Bool) : ProbComp (List Bool × List Bool) := do
  let xs ← OracleComp.replicate (P.len n) (BitString.sampleList n)
  let ((msg, sig), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun q => StateT.lift (ProbComp.unifFin q))
      (SignatureScheme.oneTimeSigningOracleOn (·.length == n) (sign H P)
        (encList encBits (k :: xs))))
    (adversary n (encList encBits (k :: xs.map (chainLe H (P.d n) k (P.d n)))))).run []
  return findCollision H P n k xs msg sig

section ReductionCertificates

variable {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (P : Params)

attribute [local fun_prop] computableInPolyTime_frames Cslib.Probability.IsPPTOn.replicate

include hH in
@[program_certificate]
theorem computableInPolyTime_stepFn :
    ComputableInPolyTime (stepFn H) encBits encBits := by
  have := hH
  realize_ppt [stepFn]

include hH hlen in
@[program_certificate]
theorem isPPTOn_simSign :
    IsPPTOn (encProd encBits encBits) encBits (fun p => simSign H P p.1 p.2) := by
  have := computableInPolyTime_signCore hH hlen P
  realize_ppt [simSign]

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_simKeys :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool × List (List Bool) × List (List Bool) =>
        simKeys H p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encProd (encProd (encProd (encProd encUnary encBits) encUnary) encUnary)
        (encProd encBits (encProd (encList encBits) (encList encBits))))
      (encProd encBits encBits) := by
  have := computableInPolyTime_chainLe hH hlen
  realize_ppt [simKeys]

include hH hlen in
@[program_certificate]
theorem isPPTOn_simKeysGen :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary) (encProd encBits encBits)
      (fun q : (ℕ × List Bool) × ℕ => simKeysGen H P q.1.1 q.1.2 q.2) := by
  have := computableInPolyTime_simKeys hH hlen
  have := P.d_polyTime
  realize_ppt [simKeysGen]

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_extract :
    ComputableInPolyTime
      (fun p : (List Bool × ℕ) × List Bool × List Bool => extract H P p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encUnary) (encProd encBits encBits)) encBits := by
  have := computableInPolyTime_chainLe hH hlen
  have := P.d_polyTime
  realize_ppt [extract]

include hH hlen in
/-- **The chain inverter is strict PPT** for every oracle-PPT forger. -/
theorem isPPT_inverter {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBits (inverter H P adversary) := by
  have := SignatureScheme.isPPTOn_run_oneTimeSigningOracleOn
    (adm := fun n m => m.length == n) (by fun_prop) (isPPTOn_simSign hH hlen P) hadversary
  have := isPPTOn_simKeysGen hH hlen P
  have := computableInPolyTime_extract hH hlen P
  realize_ppt [inverter]

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_walk :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool =>
        walk H p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encChainArgs) encNat) encBits) encBits := by
  have h := computableInPolyTime_chainLe hH hlen
  have hg : ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × ℕ) × ℕ) × List Bool =>
        (((p.1.1.1.1, p.1.1.1.2), p.1.1.2 - p.1.2), p.2))
      (encProd (encProd (encChainArgs) encNat) encBits)
      (encProd (encChainArgs) encBits) := by
    refine ComputableInPolyTime.prod (ComputableInPolyTime.prod (by fun_prop) ?_) (by fun_prop)
    exact ComputableInPolyTime.binary_sub' (by fun_prop) (by fun_prop)
  exact h.comp hg

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_chainCandidates :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
        chainCandidates H p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encChainArgs) encBits) encBits)
      (encList (encProd encBits encBits)) := by
  have hw := computableInPolyTime_walk hH hlen
  have hf : ComputableInPolyTime
      (fun q : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × ℕ =>
        (walk H q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.1.1.2 q.1.1.2,
          walk H q.1.1.1.1.1 q.1.1.1.1.2 q.2 0 q.1.2))
      (encProd (encProd (encProd (encChainArgs) encBits) encBits)
        encNat)
      (encProd encBits encBits) := by
    have := hw
    realize_ppt
  exact ComputableInPolyTime.mapWith (par := id) hf (by fun_prop)
    (ComputableInPolyTime.range_binary' (by fun_prop))

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_collisionCandidates :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List (List Bool)) × List Bool × List Bool =>
        collisionCandidates H P p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encUnary encBits) (encList encBits)) (encProd encBits encBits))
      (encList (encProd encBits encBits)) := by
  have := computableInPolyTime_chainCandidates hH hlen
  have := P.d_polyTime
  realize_ppt [collisionCandidates]

include hH hlen in
@[program_certificate]
theorem computableInPolyTime_findCollision :
    ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List (List Bool)) × List Bool × List Bool =>
        findCollision H P p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2)
      (encProd (encProd (encProd encUnary encBits) (encList encBits)) (encProd encBits encBits))
      (encProd encBits encBits) := by
  have := computableInPolyTime_collisionCandidates hH hlen P
  have := hH
  realize_ppt [findCollision]

include hH hlen in
/-- **The collision finder is strict PPT** for every oracle-PPT forger. -/
theorem isPPT_finder {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (finder H P adversary) := by
  have := SignatureScheme.isPPTOn_run_oneTimeSigningOracleOn
    (adm := fun n m => m.length == n) (by fun_prop) (isPPTOn_sign hH hlen P) hadversary
  have := computableInPolyTime_findCollision hH hlen P
  have := computableInPolyTime_chainLe hH hlen
  have := P.d_polyTime
  realize_ppt [finder]

end ReductionCertificates

/-! ### Security: auxiliary facts -/

/-- **Domination-freeness of the digits** (Lemma 14.5 of [BonehShoup2023], p. 593, through
`winternitzDigits_dominationFree`): two different `n`-bit messages have some position where the
first digit is smaller. -/
theorem exists_digits_lt (P : Params) {msg msg' : List Bool}
    (hlen : msg.length = msg'.length) (hne : msg ≠ msg') :
    ∃ j < P.len msg.length, (digits P msg).getD j 0 < (digits P msg').getD j 0 := by
  set n := msg.length
  let M := {w : List Bool // w.length = n}
  have hdf := OneTimeSignature.winternitzDigits_dominationFree (M := M) (d := P.d n)
    (n0 := P.n0 n) (n1 := P.n1 n) (f := fun w => ofBits w.val)
    (fun a b h => Subtype.ext (ofBits_injective_of_length_eq (a.property.trans b.property.symm) h))
    (fun w => by
      have := ofBits_lt_two_pow w.val
      rw [w.property] at this
      exact this.trans_le (P.two_pow_le n))
    (P.checksum_lt n)
  have hne' : (⟨msg', hlen.symm⟩ : M) ≠ ⟨msg, rfl⟩ := fun h => hne (congrArg Subtype.val h).symm
  have hnot := hdf hne'
  simp only [Pi.le_def, not_forall, not_le] at hnot
  obtain ⟨j, hj⟩ := hnot
  refine ⟨j.val, j.isLt, ?_⟩
  simp only [digits]
  rw [← hlen]
  have hl (m : ℕ) : j.val < (OneTimeSignature.winternitzDigitList (P.d n) (P.n0 n) (P.n1 n)
      m).length := by
    simp [OneTimeSignature.winternitzDigitList_length]
  rw [List.getD_eq_getElem _ _ (hl _), List.getD_eq_getElem _ _ (hl _),
    OneTimeSignature.getElem_winternitzDigitList, OneTimeSignature.getElem_winternitzDigitList]
  exact hj

/-- An `n`-bit message with its first bit flipped is another `n`-bit message. -/
theorem exists_ne_of_length_pos {msg : List Bool} (h : 1 ≤ msg.length) :
    ∃ msg' : List Bool, msg'.length = msg.length ∧ msg' ≠ msg := by
  obtain _ | ⟨b, t⟩ := msg
  · simp at h
  · exact ⟨(!b) :: t, rfl, by simp⟩

/-- If two signers agree on all requests satisfying `agree`, running any adaptive program against
`oneTimeSigningOracleOn adm` with either signer assigns the same probability to every outcome whose
query log satisfies `agree` (`run_oneTimeSigningOracle_apply_eq_of_agree`, for two signers). -/
private theorem run_oneTimeSigningOracleOn_apply_eq_of_agree {α : Type} (adm : List Bool → Bool)
    (sign₁ sign₂ : List Bool → List Bool → ProbComp (List Bool)) (sk₁ sk₂ : List Bool)
    {agree : List Bool → Prop} (hagree : ∀ req, agree req → sign₁ sk₁ req = sign₂ sk₂ req)
    (prog : FunctionOracleComp Unit α) (s : List (List Bool)) (a : α)
    (queried' : List (List Bool)) (hq' : ∀ r ∈ queried', agree r) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun q s => ProbComp.eval
          (SignatureScheme.oneTimeSigningOracleOn adm sign₁ sk₁ q s))) prog).run s)
        (a, queried') =
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (fun q s => ProbComp.eval
          (SignatureScheme.oneTimeSigningOracleOn adm sign₂ sk₂ q s))) prog).run s)
      (a, queried') := by
  have habsorb (sign : List Bool → List Bool → ProbComp (List Bool)) (sk : List Bool)
      (q : Unit × List Bool) : ∀ t, (¬ ∀ r ∈ t, agree r) →
      ∀ x ∈ (ProbComp.eval (SignatureScheme.oneTimeSigningOracleOn adm sign sk q t)).support,
        ¬ ∀ r ∈ x.2, agree r
    | [], ht => absurd (fun _ h => nomatch h) ht
    | _ :: _, ht => fun ⟨_, _⟩ hx => by
        supp_cases hx [SignatureScheme.oneTimeSigningOracleOn, List.isEmpty_cons,
          Bool.and_false, Bool.false_eq_true]
        exact ht
  refine (OracleComp.IdenticalUntilBad.sumHandler_lift_left ProbComp.unifOracle
    (bad := fun t => ¬ ∀ r ∈ t, agree r)
    ⟨fun ⟨⟨⟩, msg⟩ t _ val t' ht' => ?_, habsorb sign₁ sk₁, habsorb sign₂ sk₂⟩).run_apply
      prog s a queried' (not_not.mpr hq')
  simp only [SignatureScheme.oneTimeSigningOracleOn]
  split_ifs
  · by_cases hmsg : agree msg
    · rw [hagree msg hmsg]
    · have hzero (sign : List Bool → List Bool → ProbComp (List Bool)) (sk : List Bool) :
          ProbComp.eval (do let sig ← sign sk msg; return (sig, [msg])) (val, t') = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hmem => by
          supp_cases hmem
          exact ht' fun h => hmsg (h msg List.mem_cons_self)
      rw [hzero sign₁ sk₁, hzero sign₂ sk₂]
  · rfl

theorem pure_apply_true (b : Bool) : (PMF.pure b) true = if b then 1 else 0 := by
  cases b <;> simp

theorem bind_pure_apply_true {β : Type*} (ν : PMF β) (g : β → Bool) :
    (ν.bind fun x => PMF.pure (g x)) true = ∑' x, ν x * if g x then 1 else 0 := by
  rw [PMF.bind_apply]
  refine tsum_congr fun x => ?_
  cases g x <;> simp

/-- Summing a pointwise bound with finitely many reduction terms and one extra term. -/
theorem bind_le_sum_add {α β ι : Type*} [Fintype ι] (μ : PMF α) (p : α → PMF β)
    (win fwin : α → β → Bool) (q : α → ι → PMF β) (invWin : α → ι → β → Bool)
    (hpt : ∀ w ∈ μ.support, ∀ x, p w x * (if win w x then 1 else 0) ≤
      (∑ t, q w t x * if invWin w t x then 1 else 0) + p w x * if fwin w x then 1 else 0) :
    (μ.bind fun w => (p w).bind fun x => PMF.pure (win w x)) true ≤
      (∑ t, (μ.bind fun w => (q w t).bind fun x => PMF.pure (invWin w t x)) true) +
        (μ.bind fun w => (p w).bind fun x => PMF.pure (fwin w x)) true := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine tsum_le_tsum fun w => ?_
  by_cases hw : w ∈ μ.support
  · rw [← Finset.mul_sum, ← mul_add]
    simp only [pure_apply_true]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc ∑' x, p w x * (if win w x then 1 else 0)
        ≤ ∑' x, ((∑ t, q w t x * if invWin w t x then 1 else 0) +
            p w x * if fwin w x then 1 else 0) := tsum_le_tsum (hpt w hw)
      _ = _ := by
          rw [CompleteLattice.summable.tsum_add CompleteLattice.summable,
            Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  · simp [(PMF.apply_eq_zero_iff μ w).mpr hw]

/-- Lifting a bound of that shape through an outer sample. -/
theorem bind_le_sum_add_of_forall {α ι : Type*} [Fintype ι] (μ : PMF α) (f h : α → PMF Bool)
    (g : α → ι → PMF Bool) (hle : ∀ a ∈ μ.support, f a true ≤ (∑ t, g a t true) + h a true) :
    (μ.bind f) true ≤ (∑ t, (μ.bind fun a => g a t) true) + (μ.bind h) true := by
  simp only [PMF.bind_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
    ← CompleteLattice.summable.tsum_add CompleteLattice.summable]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [← Finset.mul_sum, ← mul_add]
    gcongr
    exact hle a ha
  · simp [(PMF.apply_eq_zero_iff μ a).mpr ha]

/-! ### Security: the coupling -/

section Coupling

variable (H : List Bool → List Bool → List Bool) (d : ℕ) (P : Params)

/-- The forger's run against `oneTimeSigningOracleOn` on `n`-bit words with signer `sign'`. -/
@[expose] noncomputable def runWith (adversary : Forger) (n : ℕ) (pk : List Bool)
    (sign' : List Bool → List Bool → ProbComp (List Bool)) (sk : List Bool) :
    PMF ((List Bool × List Bool) × List (List Bool)) :=
  ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun q => StateT.lift (ProbComp.unifFin q))
      (SignatureScheme.oneTimeSigningOracleOn (·.length == n) sign' sk)) (adversary n pk)).run [])

/-- The honest public key on key `k` and secret words `xs`. -/
@[expose] def realPk (k : List Bool) (xs : List (List Bool)) : List Bool :=
  encList encBits (k :: xs.map (chainLe H d k d))

/-- The source value at level `c` on the word `x`. -/
@[expose] def sourceOf (k : List Bool) (c : ℕ) (x : List Bool) : List Bool :=
  encList encBits [k, List.replicate c true, chain H k c x]

/-- The simulated keys for a guess `(c, i)`, from the honest secret words `xs`: the challenge is
`stepFn` of the source on `xs[i]`. -/
@[expose] def simOf (k : List Bool) (c i : ℕ) (xs : List (List Bool)) : List Bool × List Bool :=
  simKeys H d k i (c + 1) (H k (chain H k c (xs.getD i []))) (xs.take i) (xs.drop (i + 1))

/-- The forger wins the one-time game. -/
@[expose] def winOf (n : ℕ) (pk : List Bool) (out : (List Bool × List Bool) × List (List Bool)) :
    Bool :=
  (out.1.1.length == n) && !out.2.contains out.1.1 && verify H P pk out.1.1 out.1.2

/-- The inverter wins with guess `(c, i)`, on the source from `xs[i]`. -/
@[expose] def invWinOf (n : ℕ) (k : List Bool) (xs : List (List Bool)) (c i : ℕ)
    (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  let x := sourceOf H k c (xs.getD i [])
  let x' := extract H P (stepFn H x) i out.1.1 out.1.2
  decide (i < P.len n) && (stepValid n x' && stepFn H x' == stepFn H x)

/-- Words of `n` bits: the domain of the collision game. -/
@[expose] def crValid (n : ℕ) (w : List Bool) : Bool := w.length == n

/-- The collision finder wins on the forgery `out`. -/
@[expose] def fwinOf (n : ℕ) (k : List Bool) (xs : List (List Bool))
    (out : (List Bool × List Bool) × List (List Bool)) : Bool :=
  isCollision H crValid n k (findCollision H P n k xs out.1.1 out.1.2).1
    (findCollision H P n k xs out.1.1 out.1.2).2

variable {H}

theorem length_iterate (hlen : ∀ k x, (H k x).length = x.length) (k : List Bool) (m : ℕ)
    (x : List Bool) : ((H k)^[m] x).length = x.length := by
  rw [← chain_eq_iterate, length_chain hlen]

theorem chainLe_zero (k x : List Bool) : chainLe H d k 0 x = x := by
  simp [chainLe_eq_iterate]

theorem eq_take_getD_drop {xs : List (List Bool)} {i : ℕ} (hi : i < xs.length) :
    xs = xs.take i ++ xs.getD i [] :: xs.drop (i + 1) := by
  rw [List.getD_eq_getElem _ _ hi, List.getElem_cons_drop, List.take_append_drop]

theorem chainLe_top_of_source {c : ℕ} (hc : c < d) (k x : List Bool) :
    chainLe H d k (d - (c + 1)) (H k (chain H k c x)) = chainLe H d k d x := by
  simp only [chainLe_eq_iterate, chain_eq_iterate, min_self,
    show min (d - (c + 1)) d = d - (c + 1) by omega]
  rw [← Function.iterate_succ_apply' (H k), ← Function.iterate_add_apply]
  congr 1
  omega

theorem simOf_fst {c i : ℕ} (hc : c < d) (k : List Bool) {xs : List (List Bool)}
    (hi : i < xs.length) : (simOf H d k c i xs).1 = realPk H d k xs := by
  simp only [simOf, simKeys, realPk, chainLe_top_of_source d hc]
  conv_rhs => rw [eq_take_getD_drop hi]
  simp

private theorem take_length_of_lt {xs : List (List Bool)} {i : ℕ} (hi : i < xs.length) :
    (xs.take i).length = i := List.length_take_of_le hi.le

/-- Off the guessed chain, and on it when the digit is above the guessed level, the shifted
signer answers like the honest one. -/
theorem sign_eq_simSign {c i n : ℕ} {k : List Bool} (hk : k.length = n) {xs : List (List Bool)}
    (hi : i < xs.length) {req : List Bool}
    (hreq : req.length ≠ n ∨ c < (digits P req).getD i 0) :
    sign H P (encList encBits (k :: xs)) req = simSign H P (simOf H d k c i xs).2 req := by
  have hti := take_length_of_lt hi
  have hws : (xs.take i ++ H k (chain H k c (xs.getD i [])) :: xs.drop (i + 1)).length =
      xs.length := by
    simp only [List.length_append, List.length_cons, List.length_drop, hti]; omega
  simp only [sign, simSign, simOf, simKeys, frames_encList_bits, List.headD_cons, List.tail_cons,
    List.getD_cons_zero, List.getD_cons_succ, List.length_replicate, List.drop_succ_cons,
    List.drop_zero]
  congr 1
  unfold signCore
  rw [hws]
  split_ifs with hl
  · have hreq_len : req.length = n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hl
      omega
    have hci : c < (digits P req).getD i 0 := hreq.resolve_left (by omega)
    dsimp only
    congr 1
    refine List.map_congr_left fun j _ => ?_
    by_cases hj : j = i
    · subst hj
      have hget : (xs.take j ++ H k (chain H k c (xs.getD j [])) :: xs.drop (j + 1)).getD j [] =
          H k (chain H k c (xs.getD j [])) := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
        simp [hti]
      have hb := getD_digits_le P req j
      simp only [beq_self_eq_true, ↓reduceIte, hget]
      split_ifs <;> simp only [chainLe_eq_iterate, chain_eq_iterate] <;>
        rw [← Function.iterate_succ_apply' (H k), ← Function.iterate_add_apply] <;>
        congr 1 <;> omega
    · have hne : (j == i) = false := by simpa using hj
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
      split_ifs <;>
      · congr 1
        conv_lhs => rw [eq_take_getD_drop hi]
        exact List.getD_append_cons_of_ne _ _ _ _ _ (by omega)
  · rfl

/-- If the forged word `w` at level `c` reaches the honest top but its next step misses the honest
chain, some level `l < d` holds a collision between the two walks. -/
theorem exists_collision_level {c : ℕ} (hc : c < d)
    (k w x : List Bool)
    (htop : chainLe H d k (d - c) w = chainLe H d k d x)
    (hmiss : H k w ≠ H k (chain H k c x)) :
    ∃ l < d, walk H d k l c w ≠ walk H d k l 0 x ∧
      H k (walk H d k l c w) = H k (walk H d k l 0 x) := by
  let u : ℕ → List Bool := fun l => (H k)^[l - c] w
  let v : ℕ → List Bool := fun l => (H k)^[l] x
  have hwalk (l : ℕ) (hl : l ≤ d) : walk H d k l c w = u l ∧ walk H d k l 0 x = v l := by
    simp only [walk, chainLe_eq_iterate, u, v, Nat.sub_zero,
      show min (l - c) d = l - c by omega, show min l d = l by omega, and_self]
  have hstep (l : ℕ) (hl : c ≤ l) : u (l + 1) = H k (u l) ∧ v (l + 1) = H k (v l) := by
    simp only [u, v, show l + 1 - c = (l - c) + 1 by omega, Function.iterate_succ_apply',
      and_self]
  have hd : u d = v d := by
    have := htop
    simp only [chainLe_eq_iterate, min_self, show min (d - c) d = d - c by omega] at this
    exact this
  have hbase : u (c + 1) ≠ v (c + 1) := by
    rw [(hstep c le_rfl).1, (hstep c le_rfl).2]
    simpa [u, v, chain_eq_iterate] using hmiss
  by_contra hno
  push Not at hno
  have hall : ∀ m, c + 1 ≤ m → m ≤ d → u m ≠ v m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ m hm ih =>
      intro hmd heq
      have hne := ih (by omega)
      obtain ⟨hu, hv⟩ := hwalk m (by omega)
      obtain ⟨hu', hv'⟩ := hstep m (by omega)
      exact hne (by
        have := hno m (by omega) (by rw [hu, hv]; exact hne)
        rw [hu, hv, ← hu', ← hv'] at this
        exact absurd heq this)
  exact hall d (by omega) le_rfl hd

/-- In that case the finder's search succeeds. -/
theorem isCollision_findCollision (hlen : ∀ k x, (H k x).length = x.length) {n i : ℕ}
    (hi : i < P.len n) (k : List Bool) (xs : List (List Bool)) (msg sig : List Bool)
    {l : ℕ} (hl : l < P.d n)
    (hw : ((frames sig).getD i []).length = n) (hx : (xs.getD i []).length = n)
    (hne : walk H (P.d n) k l ((digits P msg).getD i 0) ((frames sig).getD i []) ≠
      walk H (P.d n) k l 0 (xs.getD i []))
    (hcol : H k (walk H (P.d n) k l ((digits P msg).getD i 0) ((frames sig).getD i [])) =
      H k (walk H (P.d n) k l 0 (xs.getD i []))) :
    isCollision H crValid n k (findCollision H P n k xs msg sig).1
      (findCollision H P n k xs msg sig).2 = true := by
  let pred : List Bool × List Bool → Bool := fun pr =>
    pr.1.length == n && pr.2.length == n && pr.1 != pr.2 && H k pr.1 == H k pr.2
  have hmem : (walk H (P.d n) k l ((digits P msg).getD i 0) ((frames sig).getD i []),
      walk H (P.d n) k l 0 (xs.getD i [])) ∈ collisionCandidates H P n k xs msg sig := by
    simp only [collisionCandidates, chainCandidates, List.mem_flatMap, List.mem_range,
      List.mem_map]
    exact ⟨i, hi, l, hl, rfl⟩
  have hpred : pred (walk H (P.d n) k l ((digits P msg).getD i 0) ((frames sig).getD i []),
      walk H (P.d n) k l 0 (xs.getD i [])) = true := by
    simp only [pred, walk, length_chainLe hlen, hw, hx, beq_self_eq_true, Bool.true_and,
      bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true]
    exact ⟨by simpa [walk] using hne, by simpa [walk] using hcol⟩
  obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨_, hmem, hpred⟩ : ((collisionCandidates H P n k xs msg sig).find?
      pred).isSome)
  have hp := List.find?_some hpr
  have hfc : findCollision H P n k xs msg sig = pr := by
    simp only [findCollision]
    rw [show (fun pr : List Bool × List Bool =>
      pr.1.length == n && pr.2.length == n && pr.1 != pr.2 && H k pr.1 == H k pr.2) = pred
      from rfl, hpr, Option.getD_some]
  rw [hfc]
  simp only [pred, Bool.and_eq_true, beq_iff_eq] at hp
  simp only [isCollision, crValid, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.1.2⟩, hp.2⟩

/-- **The pointwise bound.** A winning forgery against honest keys is either won by the inverter
with the guess `(c, i)` (the forgery's digit and a chain where it is below the queried message's),
whose run gives that forgery the same probability, or is a collision found by the finder. -/
theorem pointwise_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger) {n : ℕ}
    (hn : 1 ≤ n) {k : List Bool} (hk : k.length = n) {xs : List (List Bool)}
    (hxs : xs.length = P.len n) (hxe : ∀ x ∈ xs, x.length = n)
    (out : (List Bool × List Bool) × List (List Bool)) :
    runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs)) out *
        (if winOf H P n (realPk H (P.d n) k xs) out then 1 else 0) ≤
      (∑ t : Fin (P.d n) × Fin (dyadicSize (P.len n)),
        runWith adversary n (simOf H (P.d n) k t.1 t.2 xs).1 (simSign H P)
          (simOf H (P.d n) k t.1 t.2 xs).2
          out * if invWinOf H P n k xs t.1 t.2 out then 1 else 0) +
      runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs)) out *
        if fwinOf H P n k xs out then 1 else 0 := by
  obtain ⟨⟨msg, sig⟩, queried⟩ := out
  cases hwin : winOf H P n (realPk H (P.d n) k xs) ((msg, sig), queried)
  · simp
  by_cases hsupp : ((msg, sig), queried) ∈
      (runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs))).support
  swap
  · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, zero_mul]
    exact zero_le
  have hqlen : queried.length ≤ 1 :=
    (scheme H P hH hlen).length_le_one_of_mem_support_run_oneTimeSigningOracle n
      (encList encBits (k :: xs)) (adversary n (realPk H (P.d n) k xs))
      (by rw [← ProbOracleComp.eval_run_interpret]; exact hsupp)
  simp only [winOf, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hwin
  obtain ⟨⟨hmsg, hnot⟩, hver⟩ := hwin
  obtain ⟨i, hi, hcd, hagree⟩ : ∃ i < P.len n, (digits P msg).getD i 0 < P.d n ∧
      ∀ r ∈ queried, r.length = n → (digits P msg).getD i 0 < (digits P r).getD i 0 := by
    have hflip : ∃ i < P.len n, (digits P msg).getD i 0 < P.d n := by
      obtain ⟨m', hm'len, hm'ne⟩ := exists_ne_of_length_pos (msg := msg) (by omega)
      obtain ⟨j, hj, hlt⟩ := exists_digits_lt P hm'len.symm hm'ne.symm
      exact ⟨j, hmsg ▸ hj, hlt.trans_le (by
        have := getD_digits_le P m' j
        rwa [hm'len, hmsg] at this)⟩
    rcases queried with _ | ⟨r, _ | ⟨r₂, rest⟩⟩
    · obtain ⟨j, hj, hlt⟩ := hflip
      exact ⟨j, hj, hlt, by simp⟩
    · by_cases hr : r.length = n
      · have hne : msg ≠ r := by
          rintro rfl
          simp at hnot
        obtain ⟨j, hj, hlt⟩ := exists_digits_lt P (hmsg.trans hr.symm) hne
        refine ⟨j, hmsg ▸ hj, hlt.trans_le (hr ▸ getD_digits_le P r j), fun r' hr' _ => ?_⟩
        rw [List.mem_singleton.mp hr']
        exact hlt
      · obtain ⟨j, hj, hlt⟩ := hflip
        exact ⟨j, hj, hlt, by simp [hr]⟩
    · simp at hqlen
  set c := (digits P msg).getD i 0 with hc_def
  have hixs : i < xs.length := by omega
  have hver_i : ((frames sig).getD i []).length = n ∧
      chainLe H (P.d n) k (P.d n - c) ((frames sig).getD i []) =
        chainLe H (P.d n) k (P.d n) (xs.getD i []) := by
    simp only [verify, realPk, frames_encList_bits, List.headD_cons, List.tail_cons,
      List.length_map, hxs, hmsg, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hver
    have h3 := hver.2 i hi
    rw [List.getD_eq_getElem (xs.map _) _ (by simpa using hixs), List.getElem_map,
      ← List.getD_eq_getElem _ _ hixs] at h3
    exact h3
  have hx : (xs.getD i []).length = n := by
    rw [List.getD_eq_getElem _ _ hixs]
    exact hxe _ (List.getElem_mem hixs)
  by_cases hNC : H k ((frames sig).getD i []) = H k (chain H k c (xs.getD i []))
  · let t : Fin (P.d n) × Fin (dyadicSize (P.len n)) := (⟨c, hcd⟩, ⟨i, hi.trans (lt_dyadicSize _)⟩)
    have hrun : runWith adversary n (simOf H (P.d n) k c i xs).1 (simSign H P)
      (simOf H (P.d n) k c i xs).2
        ((msg, sig), queried) =
        runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs))
          ((msg, sig), queried) := by
      rw [simOf_fst (P.d n) hcd k hixs]
      simp only [runWith, ProbOracleComp.eval_run_interpret]
      refine (run_oneTimeSigningOracleOn_apply_eq_of_agree (·.length == n) (sign H P)
        (simSign H P) _ _ (agree := fun req => req.length ≠ n ∨ c < (digits P req).getD i 0)
        (fun req hreq => sign_eq_simSign (P.d n) P hk hixs hreq) (adversary n _) [] _ _
        (fun r hr => ?_)).symm
      by_cases h : r.length = n
      · exact Or.inr (hagree r hr h)
      · exact Or.inl h
    have hinv : invWinOf H P n k xs c i ((msg, sig), queried) = true := by
      simp only [invWinOf, sourceOf, stepFn, extract, stepValid, frames_encList_bits,
        List.getD_cons_zero, List.getD_cons_succ, List.length_replicate, ← hc_def,
        Nat.sub_self, chainLe_zero, List.length_cons, List.length_nil, hk, hver_i.1, hNC,
        beq_self_eq_true, Bool.and_self, Bool.and_true, decide_eq_true_eq]
      exact hi
    refine le_add_right ((le_of_eq ?_).trans (Finset.single_le_sum
      (f := fun t : Fin (P.d n) × Fin (dyadicSize (P.len n)) =>
        runWith adversary n (simOf H (P.d n) k t.1 t.2 xs).1 (simSign H P)
          (simOf H (P.d n) k t.1 t.2 xs).2
          ((msg, sig), queried) *
            if invWinOf H P n k xs t.1 t.2 ((msg, sig), queried) then 1 else 0)
      (fun _ _ => zero_le) (Finset.mem_univ t)))
    simp only [t, hrun, hinv, ite_true]
  · obtain ⟨l, hl, hne, heq⟩ := exists_collision_level (P.d n) hcd k _ _ hver_i.2 hNC
    have hf : fwinOf H P n k xs ((msg, sig), queried) = true :=
      isCollision_findCollision P hlen hi k xs msg sig hl hver_i.1 hx hne heq
    simp only [hf, ite_true]
    exact le_add_self

theorem eval_eufOneTimeGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger) (n : ℕ) :
    ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n) =
      (BitString.uniformList n).bind fun k =>
        (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind fun xs =>
          (runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs))).bind
            fun out => PMF.pure (winOf H P n (realPk H (P.d n) k xs) out) := by
  simp only [SignatureScheme.eufOneTimeGame, scheme, keyGen, runWith, winOf, realPk, pmf_norm,
    BitString.eval_sampleList]
  rfl

theorem eval_collisionGame (adversary : Forger) (n : ℕ) :
    ProbComp.eval (collisionGame H crValid (finder H P adversary) n) =
      (BitString.uniformList n).bind fun k =>
        (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind fun xs =>
          (runWith adversary n (realPk H (P.d n) k xs) (sign H P) (encList encBits (k :: xs))).bind
            fun out => PMF.pure (fwinOf H P n k xs out) := by
  simp only [collisionGame, finder, runWith, fwinOf, realPk, pmf_norm, BitString.eval_sampleList]

/-- The inverter's game at level `c` with its chain guess fixed to `i`. -/
@[expose] noncomputable def trialOf (adversary : Forger) (n c i : ℕ) : PMF Bool :=
  (BitString.uniformList n).bind fun k => (BitString.uniformList n).bind fun x0 =>
    (if i < P.len n then
        (ProbComp.eval (simKeysGen H P n (stepFn H (sourceOf H k c x0)) i)).bind fun keys =>
          (runWith adversary n keys.1 (simSign H P) keys.2).bind fun out =>
            PMF.pure (extract H P (stepFn H (sourceOf H k c x0)) i out.1.1 out.1.2)
      else PMF.pure []).bind fun x' =>
      PMF.pure (stepValid n (sourceOf H k c x0) && stepValid n x' &&
        stepFn H x' == stepFn H (sourceOf H k c x0))

theorem bind_bind_uniform_comm {α β γ : Type*} {m : ℕ} (μ : PMF α) (ν : PMF β)
    (F : α → β → Fin m → PMF γ) [NeZero m] :
    (μ.bind fun a => ν.bind fun b => (PMF.uniformOfFintype (Fin m)).bind fun i => F a b i) =
      (PMF.uniformOfFintype (Fin m)).bind fun i => μ.bind fun a => ν.bind fun b => F a b i := by
  calc _ = μ.bind (fun a => (PMF.uniformOfFintype (Fin m)).bind fun i =>
        ν.bind fun b => F a b i) := by
        congr 1
        funext a
        exact PMF.bind_comm _ _ _
    _ = _ := PMF.bind_comm _ _ _

theorem eval_inversionGameFrom (adversary : Forger) (n c : ℕ) :
    ProbComp.eval (inversionGameFrom (stepFn H) stepValid (chainSource H c)
        (inverter H P adversary) n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (P.len n)))).bind fun i =>
        trialOf (H := H) P adversary n c i.val := by
  have : NeZero (dyadicSize (P.len n)) := ⟨(dyadicSize_pos _).ne'⟩
  simp only [inversionGameFrom, chainSource, inverter, pmf_norm, BitString.eval_sampleList,
    eval_sampleDyadicIndex]
  refine (bind_bind_uniform_comm _ _ _).trans ?_
  congr 1
  funext i
  simp only [trialOf, sourceOf, runWith]
  refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
  refine PMF.bind_congr_on_support _ _ _ fun x0 _ => ?_
  split_ifs <;> simp [pmf_norm]

private theorem dyadicSize_mul_eval_inversionGameFrom (adversary : Forger) (n c : ℕ) :
    (dyadicSize (P.len n) : ℝ≥0∞) *
        ProbComp.eval (inversionGameFrom (stepFn H) stepValid (chainSource H c)
          (inverter H P adversary) n) true =
      ∑ i : Fin (dyadicSize (P.len n)), trialOf (H := H) P adversary n c i.val true := by
  rw [eval_inversionGameFrom, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast (dyadicSize_pos _).ne') (ENNReal.natCast_ne_top _),
    one_mul]

theorem eval_replicate_split {α : Type} (prog : ProbComp α) {m j : ℕ} (hj : j < m) :
    ProbComp.eval (OracleComp.replicate m prog) =
      (do
        let xStar ← ProbComp.eval prog
        let front ← ProbComp.eval (OracleComp.replicate j prog)
        (ProbComp.eval (OracleComp.replicate (m - j - 1) prog)).map fun back =>
          front ++ xStar :: back) := by
  conv_lhs => rw [show m = j + (m - j - 1 + 1) by omega, OracleComp.replicate_add,
    OracleComp.replicate_succ]
  simp only [pmf_norm]
  rw [PMF.bind_comm]
  rfl

/-- **The inverter's trial matches the coupled run**: guessing `(c, i)` on the honest secret
words is the inverter's game at level `c` with chain guess `i`. -/
theorem bind_invWin_le_trial (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger)
    (n c i : ℕ) :
    ((BitString.uniformList n).bind fun k =>
      (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind fun xs =>
        (runWith adversary n (simOf H (P.d n) k c i xs).1 (simSign H P)
          (simOf H (P.d n) k c i xs).2).bind
          fun out => PMF.pure (invWinOf H P n k xs c i out)) true ≤
      trialOf (H := H) P adversary n c i true := by
  by_cases hi : i < P.len n
  swap
  · have : ((BitString.uniformList n).bind fun k =>
        (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind fun xs =>
          (runWith adversary n (simOf H (P.d n) k c i xs).1 (simSign H P)
            (simOf H (P.d n) k c i xs).2).bind
            fun out => PMF.pure (invWinOf H P n k xs c i out)) = PMF.pure false := by
      simp [invWinOf, hi]
    rw [this]
    simp
  refine le_of_eq (congrArg (fun μ : PMF Bool => μ true) ?_)
  simp only [trialOf, hi, ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  have hkl : k.length = n := BitString.length_of_mem_support_uniformList hk
  rw [eval_replicate_split (BitString.sampleList n) hi]
  simp only [BitString.eval_sampleList, simKeysGen, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun x0 hx0 => ?_
  have hx0l : x0.length = n := BitString.length_of_mem_support_uniformList hx0
  refine PMF.bind_congr_on_support _ _ _ fun front hfront => ?_
  have hfl : front.length = i := ((ProbComp.mem_support_replicate_iff _ _ _).mp hfront).1
  refine PMF.bind_congr_on_support _ _ _ fun back _ => ?_
  have hsrc : stepValid n (sourceOf H k c x0) = true := by
    simp only [stepValid, sourceOf, frames_encList_bits, List.length_cons, List.length_nil,
      List.getD_cons_zero, List.getD_cons_succ, hkl, length_chain hlen, hx0l, beq_self_eq_true,
      Bool.and_self]
  have hstep : stepFn H (sourceOf H k c x0) =
      encList encBits [k, List.replicate c true, H k (chain H k c x0)] := by
    simp only [stepFn, sourceOf, frames_encList_bits, List.getD_cons_zero, List.getD_cons_succ]
  have hget : (front ++ x0 :: back).getD i [] = x0 := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simp [hfl]
  have hsim : simOf H (P.d n) k c i (front ++ x0 :: back) =
      simKeys H (P.d n) k i (c + 1) (H k (chain H k c x0)) front back := by
    simp only [simOf, hget]
    congr 1
    · rw [← hfl, List.take_left']
      rfl
    · rw [← hfl, show front.length + 1 = front.length + 1 from rfl, List.drop_append]
      simp
  simp only [hsim, hget, invWinOf, hsrc, hstep, frames_encList_bits, List.getD_cons_zero,
    List.getD_cons_succ, List.length_replicate, decide_eq_true hi, Bool.true_and, pmf_norm]

/-- **Concrete security of keyed Winternitz.** For `n ≥ 1`, a one-time forger's success is at most
`dyadicSize (P.len n)` times the sum over the levels `c < P.d n` of the inverter's success against
the chain source at level `c`, plus the collision finder's success. -/
theorem succProbability_eufOneTimeGame_le
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger) {n : ℕ}
    (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n)) ≤
      (dyadicSize (P.len n) : ℝ≥0) * (∑ c : Fin (P.d n), Game.succProbability (ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n))) +
      Game.succProbability (ProbComp.eval (collisionGame H crValid (finder H P adversary) n)) := by
  have key : ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n) true ≤
      (dyadicSize (P.len n) : ℝ≥0∞) * (∑ c : Fin (P.d n), ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n)
          true) +
      ProbComp.eval (collisionGame H crValid (finder H P adversary) n) true := by
    rw [eval_eufOneTimeGame, eval_collisionGame]
    refine (bind_le_sum_add_of_forall (ι := Fin (P.d n) × Fin (dyadicSize (P.len n))) _ _
      (h := fun k => (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind
        fun xs => (runWith adversary n (realPk H (P.d n) k xs) (sign H P)
          (encList encBits (k :: xs))).bind fun out => PMF.pure (fwinOf H P n k xs out))
      (g := fun k (t : Fin (P.d n) × Fin (dyadicSize (P.len n))) =>
        (ProbComp.eval (OracleComp.replicate (P.len n) (BitString.sampleList n))).bind
        fun xs => (runWith adversary n (simOf H (P.d n) k t.1 t.2 xs).1 (simSign H P)
          (simOf H (P.d n) k t.1 t.2 xs).2).bind fun out =>
            PMF.pure (invWinOf H P n k xs t.1 t.2 out)) fun k hk => ?_).trans ?_
    · have hkl : k.length = n := BitString.length_of_mem_support_uniformList hk
      refine bind_le_sum_add _ _ _ _ _ _ fun xs hxs out => ?_
      obtain ⟨hxsl, hxse⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hxs
      exact pointwise_le P hH hlen adversary hn hkl hxsl
        (fun x hx => BitString.length_of_mem_support_uniformList
          (BitString.eval_sampleList n ▸ hxse x hx)) out
    · gcongr ?_ + _
      calc _ ≤ ∑ t : Fin (P.d n) × Fin (dyadicSize (P.len n)),
            trialOf (H := H) P adversary n t.1 t.2 true :=
            Finset.sum_le_sum fun t _ => bind_invWin_le_trial P hlen adversary n t.1 t.2
        _ = ∑ c : Fin (P.d n), ∑ i : Fin (dyadicSize (P.len n)),
            trialOf (H := H) P adversary n c i true := Fintype.sum_prod_type _
        _ = _ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ =>
              (dyadicSize_mul_eval_inversionGameFrom P adversary n c).symm
  have hfin : (dyadicSize (P.len n) : ℝ≥0∞) * (∑ c : Fin (P.d n), ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n)
          true) +
      ProbComp.eval (collisionGame H crValid (finder H P adversary) n) true ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _), PMF.apply_ne_top _ _⟩
  refine (ENNReal.toNNReal_mono hfin key).trans (le_of_eq ?_)
  rw [ENNReal.toNNReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_mul, ENNReal.toNNReal_sum fun _ _ => PMF.apply_ne_top _ _]
  simp [Game.succProbability]

end Coupling

/-! ### Asymptotic security -/

/-- A random level below `d`: uniform below `dyadicSize (d - 1)` (fair coins), capped at `d - 1`.
Its law is `eval_sampleLevel_of_lt` and `eval_sampleLevel_top`. The cap makes the top level
heavier: for `d = 3` the levels have probabilities `1/4`, `1/4`, `1/2`. It is uniform when `d` is
a power of two (`eval_sampleLevel_two_pow`). -/
@[expose] noncomputable def sampleLevel (d : ℕ) : ProbComp ℕ := do
  let i ← sampleDyadicIndex (d - 1)
  pure (min i (d - 1))

theorem eval_sampleLevel (d : ℕ) :
    ProbComp.eval (sampleLevel d) =
      (PMF.uniformOfFintype (Fin (dyadicSize (d - 1)))).map fun i => min i.val (d - 1) := by
  simp only [sampleLevel, pmf_norm, eval_sampleDyadicIndex, PMF.map, Function.comp_def]

/-- Every level below the top one has probability `1 / dyadicSize (d - 1)`. -/
theorem eval_sampleLevel_of_lt {d c : ℕ} (hc : c + 1 < d) :
    (ProbComp.eval (sampleLevel d) c).toNNReal = (dyadicSize (d - 1) : ℝ≥0)⁻¹ := by
  have hlt := lt_dyadicSize (d - 1)
  rw [eval_sampleLevel, PMF.map_apply, tsum_fintype,
    Finset.sum_eq_single (⟨c, by omega⟩ : Fin (dyadicSize (d - 1)))]
  · rw [ite_eq_left (by simp only; omega), PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  · intro i _ hi
    refine ite_eq_right fun h => hi (Fin.ext ?_)
    simp only
    omega
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The top level `d - 1` takes the rest of the mass:
`(dyadicSize (d - 1) - (d - 1)) / dyadicSize (d - 1)`. -/
theorem eval_sampleLevel_top (d : ℕ) :
    (ProbComp.eval (sampleLevel d) (d - 1)).toNNReal =
      ((dyadicSize (d - 1) - (d - 1) : ℕ) : ℝ≥0) * (dyadicSize (d - 1) : ℝ≥0)⁻¹ := by
  have hlt := lt_dyadicSize (d - 1)
  rw [eval_sampleLevel, PMF.map_apply, tsum_fintype]
  refine (congrArg ENNReal.toNNReal ((Finset.sum_subset
    (Finset.subset_univ (Finset.Ici (⟨d - 1, hlt⟩ : Fin (dyadicSize (d - 1)))))
    fun i _ hi => ite_eq_right fun h => hi ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ite_eq_left ?_))).trans ?_
  · rw [Finset.mem_Ici, Fin.le_def]
    simp only
    omega
  · rw [Finset.mem_Ici, Fin.le_def] at hi
    simp only at hi
    omega
  · simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Finset.sum_const, Fin.card_Ici,
      nsmul_eq_mul, ENNReal.toNNReal_mul, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

theorem dyadicSize_two_pow_sub_one (k : ℕ) : dyadicSize (2 ^ (k + 1) - 1) = 2 ^ (k + 1) := by
  have h : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ k := by positivity
  rw [dyadicSize, Nat.log_eq_of_pow_le_of_lt_pow (m := k) (by omega) (by omega)]

/-- **The uniform case**: for a power of two `d = 2 ^ (k + 1)`, every level below `d` has
probability `1 / d`. -/
theorem eval_sampleLevel_two_pow {k c : ℕ} (hc : c < 2 ^ (k + 1)) :
    (ProbComp.eval (sampleLevel (2 ^ (k + 1))) c).toNNReal = ((2 ^ (k + 1) : ℕ) : ℝ≥0)⁻¹ := by
  rcases Nat.lt_or_ge (c + 1) (2 ^ (k + 1)) with h | h
  · rw [eval_sampleLevel_of_lt h, dyadicSize_two_pow_sub_one]
  · obtain rfl : c = 2 ^ (k + 1) - 1 := by omega
    rw [eval_sampleLevel_top, dyadicSize_two_pow_sub_one,
      show 2 ^ (k + 1) - (2 ^ (k + 1) - 1) = 1 by omega, Nat.cast_one, one_mul]

/-- The challenge source at a random level: `c` from `sampleLevel (P.d n)`, then
`chainSource H c`. Chain one-wayness against it is chain one-wayness on average over the levels
below `P.d n`, with the weights of `sampleLevel`. -/
@[expose] noncomputable def chainSourceMix (H : List Bool → List Bool → List Bool) (P : Params)
    (n : ℕ) : ProbComp (List Bool) := do
  let c ← sampleLevel (P.d n)
  chainSource H c n

/-- Every challenge of `chainSourceMix` is in the domain of `stepFn`: the `supported` field of
the hypothesis `OneWayFrom (stepFn H) stepValid (chainSourceMix H P)` of `oneTimeEUFCMA` holds
for a length-preserving `H`. -/
theorem stepValid_of_mem_support_chainSourceMix {H : List Bool → List Bool → List Bool}
    (hlen : ∀ k x, (H k x).length = x.length) (P : Params) (n : ℕ) (w : List Bool)
    (hw : w ∈ (ProbComp.eval (chainSourceMix H P n)).support) : stepValid n w = true := by
  supp_cases hw [chainSourceMix] with ⟨c, -, hw⟩
  exact stepValid_of_mem_support_chainSource hlen _ n w hw

theorem eval_inversionGameFrom_mix (H : List Bool → List Bool → List Bool) (P : Params)
    (inv : Inverter) (n : ℕ) :
    ProbComp.eval (inversionGameFrom (stepFn H) stepValid (chainSourceMix H P) inv n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (P.d n - 1)))).bind fun i =>
        ProbComp.eval (inversionGameFrom (stepFn H) stepValid
          (chainSource H (min i.val (P.d n - 1))) inv n) := by
  simp only [inversionGameFrom, chainSourceMix, sampleLevel, pmf_norm, eval_sampleDyadicIndex]

/-- **The levels against the mixed source**: the sum over the levels `c < P.d n` of the
inversion successes is at most `dyadicSize (P.d n - 1)` times the success against
`chainSourceMix`. -/
theorem sum_succProbability_le_mix (H : List Bool → List Bool → List Bool) (P : Params)
    (inv : Inverter) (n : ℕ) :
    ∑ c : Fin (P.d n), Game.succProbability (ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSource H c) inv n)) ≤
      (dyadicSize (P.d n - 1) : ℝ≥0) * Game.succProbability (ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSourceMix H P) inv n)) := by
  set g : ℕ → ℝ≥0∞ := fun c =>
    ProbComp.eval (inversionGameFrom (stepFn H) stepValid (chainSource H c) inv n) true with hg
  have hfin (c : ℕ) : g c ≠ ⊤ := PMF.apply_ne_top _ _
  have hD : (dyadicSize (P.d n - 1) : ℝ≥0∞) * ProbComp.eval
      (inversionGameFrom (stepFn H) stepValid (chainSourceMix H P) inv n) true =
      ∑ i : Fin (dyadicSize (P.d n - 1)), g (min i.val (P.d n - 1)) := by
    rw [eval_inversionGameFrom_mix, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, ← mul_assoc,
      ENNReal.mul_inv_cancel (by exact_mod_cast (dyadicSize_pos _).ne')
        (ENNReal.natCast_ne_top _), one_mul]
  have hle : ∑ c : Fin (P.d n), g c ≤
      ∑ i : Fin (dyadicSize (P.d n - 1)), g (min i.val (P.d n - 1)) := by
    rw [Fin.sum_univ_eq_sum_range g,
      Fin.sum_univ_eq_sum_range (fun i => g (min i (P.d n - 1)))]
    calc ∑ c ∈ Finset.range (P.d n), g c = ∑ c ∈ Finset.range (P.d n), g (min c (P.d n - 1)) :=
          Finset.sum_congr rfl fun c hc => by
            rw [Finset.mem_range] at hc
            rw [min_eq_left (by omega)]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono
          (by have := lt_dyadicSize (P.d n - 1); omega))
  calc ∑ c : Fin (P.d n), Game.succProbability (ProbComp.eval
          (inversionGameFrom (stepFn H) stepValid (chainSource H c) inv n))
      = (∑ c : Fin (P.d n), g c).toNNReal := by
        rw [ENNReal.toNNReal_sum fun _ _ => hfin _]
    _ ≤ ((dyadicSize (P.d n - 1) : ℝ≥0∞) * ProbComp.eval
          (inversionGameFrom (stepFn H) stepValid (chainSourceMix H P) inv n) true).toNNReal :=
        ENNReal.toNNReal_mono (by rw [hD]; exact ENNReal.sum_ne_top.mpr fun _ _ => hfin _)
          (hle.trans hD.symm.le)
    _ = _ := by
        rw [ENNReal.toNNReal_mul]
        simp [Game.succProbability]

/-- **Concrete security against the random level**: the bound of
`succProbability_eufOneTimeGame_le` with the sum over the levels replaced by one success, against
`chainSourceMix`, whose level has the exact law of `sampleLevel (P.d n)`. The loss is
`dyadicSize (P.len n) * dyadicSize (P.d n - 1)`; no uniformity is used. -/
theorem succProbability_eufOneTimeGame_le_mix {H : List Bool → List Bool → List Bool}
    {P : Params}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger) {n : ℕ} (hn : 1 ≤ n) :
    Game.succProbability (ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n)) ≤
      (dyadicSize (P.len n) : ℝ≥0) * ((dyadicSize (P.d n - 1) : ℝ≥0) *
        Game.succProbability (ProbComp.eval (inversionGameFrom (stepFn H) stepValid
          (chainSourceMix H P) (inverter H P adversary) n))) +
      Game.succProbability (ProbComp.eval (collisionGame H crValid (finder H P adversary) n)) :=
  (succProbability_eufOneTimeGame_le P hH hlen adversary hn).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (sum_succProbability_le_mix H P _ n) zero_le) _)

/-- **The uniform case of the concrete bound**: if the number of steps at `n` is a power of two
`2 ^ (k + 1)`, the level is uniform (`eval_sampleLevel_two_pow`) and it costs exactly the factor
`P.d n`. -/
theorem succProbability_eufOneTimeGame_le_mix_two_pow {H : List Bool → List Bool → List Bool}
    {P : Params}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length) (adversary : Forger) {n k : ℕ} (hn : 1 ≤ n)
    (hd : P.d n = 2 ^ (k + 1)) :
    Game.succProbability (ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n)) ≤
      (dyadicSize (P.len n) : ℝ≥0) * ((P.d n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (inversionGameFrom (stepFn H) stepValid
          (chainSourceMix H P) (inverter H P adversary) n))) +
      Game.succProbability (ProbComp.eval (collisionGame H crValid (finder H P adversary) n)) := by
  have h := succProbability_eufOneTimeGame_le_mix hH hlen adversary hn (P := P)
  rwa [show dyadicSize (P.d n - 1) = P.d n by rw [hd, dyadicSize_two_pow_sub_one]] at h

/-- **One-time security of keyed Winternitz.** If one step of the chains is one-way against the
source at a random level below `P.d n` (`chainSourceMix`) and `H` is collision resistant on
`n`-bit words, the scheme is one-time EUF-CMA secure. The number of steps `P.d n` may grow with
`n` (polynomially). -/
theorem oneTimeEUFCMA {H : List Bool → List Bool → List Bool} {P : Params}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : OneWayFrom (stepFn H) stepValid (chainSourceMix H P))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H P hH hlen).OneTimeEUFCMA := by
  refine SignatureScheme.OneTimeEUFCMA.of_negligible fun adversary hadversary => ?_
  have hinv := hOW.secure.negligible_succProbability _ (isPPT_inverter hH hlen P hadversary)
  have hcr := hCR.negligible (finder H P adversary) (isPPT_finder hH hlen P hadversary)
  have := P.polynomiallyBounded_len
  have := P.d_polyBounded
  negligible eventually (Filter.eventually_atTop.mpr ⟨1, fun n hn =>
    succProbability_eufOneTimeGame_le_mix hH hlen adversary hn⟩)

/-- **One-time security with a constant number of steps**, from one-wayness at each level. If
`P.d n = d` for all `n`, one step of the chains is one-way at every level `c < d`, and `H` is
collision resistant on `n`-bit words, the scheme is one-time EUF-CMA secure. -/
theorem oneTimeEUFCMA_of_levels {H : List Bool → List Bool → List Bool} {P : Params} {d : ℕ}
    (hPd : ∀ n, P.d n = d)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : ∀ c < d, OneWayFrom (stepFn H) stepValid (chainSource H c))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H P hH hlen).OneTimeEUFCMA := by
  refine SignatureScheme.OneTimeEUFCMA.of_negligible fun adversary hadversary => ?_
  have hinv (c : Fin d) : Negligible (fun n => Game.succProbability (ProbComp.eval
      (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n))) :=
    (hOW c c.isLt).secure.negligible_succProbability _ (isPPT_inverter hH hlen P hadversary)
  have hcr := hCR.negligible (finder H P adversary) (isPPT_finder hH hlen P hadversary)
  have hsum : Negligible (fun n => ∑ c : Fin d, Game.succProbability (ProbComp.eval
      (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n))) := by
    have h := Negligible.sum (Finset.univ : Finset (Fin d))
      (ε := fun (c : Fin d) n => Game.succProbability (ProbComp.eval
        (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n)))
      (fun c _ => hinv c)
    convert h using 1
    funext n
    rw [Finset.sum_apply]
  have := P.polynomiallyBounded_len
  have hle (n : ℕ) (hn : 1 ≤ n) :
      Game.succProbability (ProbComp.eval ((scheme H P hH hlen).eufOneTimeGame adversary n)) ≤
        (dyadicSize (P.len n) : ℝ≥0) * (∑ c : Fin d, Game.succProbability (ProbComp.eval
          (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n))) +
        Game.succProbability (ProbComp.eval
          (collisionGame H crValid (finder H P adversary) n)) := by
    have h := succProbability_eufOneTimeGame_le P hH hlen adversary hn
    rwa [Fin.sum_univ_eq_sum_range (fun c => Game.succProbability (ProbComp.eval
      (inversionGameFrom (stepFn H) stepValid (chainSource H c) (inverter H P adversary) n))),
      hPd n, ← Fin.sum_univ_eq_sum_range] at h
  negligible eventually (Filter.eventually_atTop.mpr ⟨1, hle⟩)

/-- **One-time security for a constant base** (`Params.const d`: `n` message digits and `n`
checksum digits). -/
theorem oneTimeEUFCMA_const {H : List Bool → List Bool → List Bool} {d : ℕ} (hd : 1 ≤ d)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ k x, (H k x).length = x.length)
    (hOW : ∀ c < d, OneWayFrom (stepFn H) stepValid (chainSource H c))
    (hCR : CollisionResistantOn H crValid) :
    (scheme H (Params.const d hd) hH hlen).OneTimeEUFCMA :=
  oneTimeEUFCMA_of_levels (fun _ => rfl) hH hlen hOW hCR

end Cslib.Crypto.WinternitzKeyed
