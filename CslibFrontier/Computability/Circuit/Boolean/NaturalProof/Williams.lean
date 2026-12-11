/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Crypto.Primitives.PRG.Circuit

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.Generator
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.Generator
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EasyWitnessLemma
import CslibFrontier.Computability.Complexity.Classes.MIP.Arithmetization
import CslibFrontier.Computability.Complexity.Classes.PH.Meyer
import CslibFrontier.Computability.Complexity.Problems.BoundedHalting
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Constructivity is unavoidable for `NEXP` lower bounds (Williams 2013/2016)

In the Razborov–Rudich natural proofs framework [RazborovRudich1997], a combinatorial property
`C : ∀ n, Set (BooleanFunction n)` is *natural* against `P/poly` when it satisfies three
conditions: **usefulness** (`NaturalProof.IsUseful PPoly C`), **constructivity** (its truth-table
language `truthTableLanguage C` is efficiently decidable in the truth-table length `N = 2 ^ n`),
and **largeness** (`NaturalProof.IsLarge C`, holding for at least a `2 ^ (-O(n))` fraction of all
`2 ^ 2 ^ n` Boolean functions on `n` inputs).

Ryan Williams [Williams2016] (Theorem 1.1; STOC 2013; arXiv:1212.1891) proved that for typical
nonuniform circuit classes—here instantiated at De Morgan `P/poly`—**constructivity and usefulness
are unavoidable** for `NEXP` circuit lower bounds:

$$\mathsf{NEXP} \not\subseteq \mathsf{P/poly} \iff
  \exists C,\ (\exists^\infty n,\ (C\ n).\mathrm{Nonempty}) \;\wedge\;
  \mathrm{IsUseful}\ \mathsf{PPoly}\ C \;\wedge\;
  \exists c,\ \mathrm{truthTableLanguage}\ C \in
    \mathsf{P}/(c \cdot (\lfloor \log_2 N \rfloor + 1)).$$

Here `N = 2 ^ n` is the length of a truth table on `n` variables, so `O(log N) = O(n)` bits of
advice are supplied per input length (`Cslib.Complexity.PWithAdvice`), which lies strictly inside
`P/poly` (`PWithAdvice_subset_PPoly`). Note that allowing `poly(N) = 2 ^ O(n)` bits of advice
(`P/poly`-constructivity without largeness) would make the right-hand side unconditionally true by
hardwiring a single Shannon-hard truth table per length.

Combined with the Razborov–Rudich natural proofs barrier (`not_isUseful_PPoly_of_isNatural`,
`not_isUseful_PPoly_of_isNatural_of_generator`), this shows that **largeness** is the property
that must be avoided under standard cryptographic assumptions: whenever exponentially secure
polynomial-size keyed function families (or subexponentially secure polynomial-size
length-doubling pseudorandom generators) exist, every `P/O(log N)`-constructive property useful
against `P/poly` fails `IsLarge` and `IsNatural PPoly`.

## Proof overview

1. **`EXP ⊄ P/poly` branch (`exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn`):**
   Since `BoundedHalting` is in `E` and `EXP`-complete under polynomial-time many-one reductions,
   `EXP ⊄ P/poly` yields a strictly increasing sequence `nSeq d` where
   `BoundedHalting.slice (nSeq d)` has De Morgan complexity exceeding `(nSeq d) ^ d`. The singleton
   property `C n = {BoundedHalting.slice n}` on `n = nSeq d` (and `∅` elsewhere) is infinitely
   often nonempty, useful against `P/poly`, decided in `P/1` (one advice bit flagging
   `N = 2 ^ nSeq d`, scanning all `2 ^ m = N` inputs in time `N · 2 ^ O(m) = poly(N)`), and
   unconditionally non-large (`|C n| ≤ 1`).
2. **`EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` branch
   (`exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn`):**
   Take `A ∈ NEXP \ P/poly` with uniform succinct 3-CNF tableau decoder `(q, r, D)` from
   `MIP.exists_succinctCNF_of_mem_NEXP` (`q x = r x + 2`). By `smallWitnessLanguage` in `Σ₂^P`
   and Meyer's theorem (`EXP_eq_SigmaP_two_of_EXP_subset_PPoly`), `A` cannot have
   polynomial-size witness circuits. Padding the arity to `r' x = max (r x) x.length` gives
   `x.length ≤ r' x` and `q x ≤ r' x + 2`, so a strictly increasing sequence `xSeq d ∈ A` has
   every padded satisfying assignment of complexity exceeding `(r' (xSeq d)) ^ d`. The property of
   padded satisfying assignments at `m = r' (xSeq d)` is recognized in `P/(3 (⌊log₂ N⌋ + 1))` by
   storing `true :: frame (xSeq d)` in the advice and checking all `2 ^ (q x) ≤ 4 N` clauses in
   polynomial time in `N`.
3. **Converse (`not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log`):**
   Given a non-trivial useful property `C` decided by `V_C (advice |T|, T)` with
   `|advice N| = c (⌊log₂ N⌋ + 1)`, compile `y ↦ V_C (unframe y, y.drop (|y| / 2))` to a uniform
   succinct tableau 3-CNF family `(q, r, D)` on pairs `u = frame 1^m ++ α` with input length
   `2 ^ (m + 1)`. Under `NEXP ⊆ P/poly`, the Impagliazzo–Kabanets–Wigderson Easy-Witness Lemma
   (`Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`,
   [ImpagliazzoKabanetsWigderson2002]) gives a polynomial `s` bounding the circuit complexity of
   some satisfying assignment `σ` of `D u`. Extracting the second half `T = y.drop (2 ^ m)` via
   `inputLabel (2 ^ m + k) = 1 + 4 * (2 ^ m + k)` expresses the accepted function `f_T ∈ C m` as a
   pure coordinate substitution of `σ`, so
   `complexity f_T ≤ complexity σ + 2 ≤ s(|u|) + 2 = poly(m)`, contradicting `IsUseful PPoly C` at
   a large `m` with `(C m).Nonempty`.

## Model and scope notes

* Circuit size counts all De Morgan gates (`AND`, `OR`, `NOT`, and constants), matching
  `Cslib.Circuits.Boolean.PPoly` and `Cslib.Circuits.Boolean.NaturalProof`.
* Uniform time is native binary multi-tape Turing machine polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) with exact advice length
  `Cslib.Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))`.
* This module formalizes the `P/poly` instantiation of [Williams2016, Theorem 1.1] together with
  shared `E`-slice `P/1`-constructivity and singleton non-largeness lemmas reused by
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.WilliamsLowDepth`.

## Main results

* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn`:
  `EXP ⊄ P/poly` implies an infinitely-often nonempty, `P/1`-constructive, non-large property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn`:
  `NEXP ⊄ P/poly` implies an infinitely-often nonempty, `P/O(log N)`-constructive property
  useful against `P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log`:
  conversely, any infinitely-often nonempty, `P/O(log N)`-constructive property useful against
  `P/poly` implies `NEXP ⊄ P/poly`.
* `Cslib.Circuits.Boolean.not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`:
  **Williams's theorem** [Williams2016, Theorem 1.1] for `P/poly`.
* `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log`,
  `Cslib.Circuits.Boolean.not_isLarge_of_useful_PWithAdvice_log_of_generator`:
  under exponentially secure polynomial-size keyed function families (or a subexponentially
  secure length-doubling PRG), every `P/O(log N)`-constructive property useful against `P/poly`
  fails largeness and `P/poly`-naturality.
* `Cslib.Circuits.Boolean.exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn`:
  combining Williams's theorem with Razborov–Rudich, `NEXP ⊄ P/poly` plus a subexponentially
  secure PRG yields a `P/O(log N)`-constructive (hence `P/poly`-constructive) property useful
  against `P/poly` that is not large.

## References

* [O. Goldreich, S. Goldwasser, S. Micali, *How to construct random functions*][GGM1986]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP NaturalProof Complexity
open _root_.Turing _root_.Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Logic.PL

/-! ### Shared truth-table, usefulness, and advice helpers -/

/-- On truth tables of length `2 ^ m`, `MCSP.tableFunction` agrees with the inverse of
`MCSP.truthTable`. -/
private theorem tableFunction_eq_truthTable_symm {m : ℕ} {T : List Bool} (hT : T.length = 2 ^ m) :
    MCSP.tableFunction m T =
      (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) := by
  let f : BooleanFunction m :=
    (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm))
  have hof : List.ofFn (MCSP.truthTable m f) = T := by
    refine List.ext_getElem (by simp only [List.length_ofFn, hT]) fun i _ _ => ?_
    simp only [List.getElem_ofFn, f, Equiv.apply_symm_apply]
  exact (congrArg (MCSP.tableFunction m) hof.symm).trans (MCSP.tableFunction_ofFn_truthTable m f)

/-- Along any sequence `seq : ℕ → ℕ`, a polynomially bounded function `s` satisfies
`s (seq d) ≤ seq d ^ d` whenever `N₀ ≤ seq d` and `d₀ ≤ d`. -/
private theorem exists_le_pow_seq {s : ℕ → ℕ} (hs : PolynomiallyBounded s) (seq : ℕ → ℕ) :
    ∃ d₀ N₀ : ℕ, ∀ d, N₀ ≤ seq d → d₀ ≤ d → s (seq d) ≤ seq d ^ d := by
  obtain ⟨a, k, hsle⟩ := polynomiallyBounded_iff_le.mp hs
  refine ⟨2 * k + 2, max a 2, fun d hn hd => ?_⟩
  have hna : a ≤ seq d := (le_max_left a 2).trans hn
  have hn2 : 2 ≤ seq d := (le_max_right a 2).trans hn
  calc s (seq d)
      ≤ a * (seq d + 1) ^ k := hsle (seq d)
    _ ≤ seq d * (2 * seq d) ^ k := by gcongr; omega
    _ = 2 ^ k * seq d ^ (k + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ seq d ^ k * seq d ^ (k + 1) := by gcongr
    _ = seq d ^ (2 * k + 1) := by rw [← pow_add]; congr 1; omega
    _ ≤ seq d ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ seq d ^ d := Nat.pow_le_pow_right (by omega) hd

private theorem isUseful_PPoly_of_strictMono_pow_lt {C : ∀ n, Set (BooleanFunction n)}
    {seq : ℕ → ℕ} (hmono : StrictMono seq)
    (hsupp : ∀ n, (C n).Nonempty → ∃ d, n = seq d)
    (hhard : ∀ d, ∀ f ∈ C (seq d), seq d ^ d < complexity interpretation (single f)) :
    IsUseful PPoly C := by
  refine isUseful_PPoly_iff.2 fun s hs => ?_
  obtain ⟨d₀, N₀, hbound⟩ := exists_le_pow_seq hs seq
  refine (eventually_ge_atTop (max (seq d₀) N₀)).mono fun n hn f hf => ?_
  obtain ⟨d, rfl⟩ := hsupp n ⟨f, hf⟩
  have hd_ge : d₀ ≤ d := by
    by_contra! hlt
    exact (hmono hlt).not_ge ((le_max_left _ _).trans hn)
  exact (hbound d ((le_max_right _ _).trans hn) hd_ge).trans_lt (hhard d f hf)

/-- Any property holding for at most one Boolean function at every input length fails `IsLarge`. -/
theorem not_isLarge_of_ncard_le_one {C : ∀ n, Set (BooleanFunction n)}
    (hcard : ∀ n, (C n).ncard ≤ 1) : ¬ IsLarge C := by
  rintro ⟨c, hc⟩
  have hpoly : PolynomiallyBounded (fun n => c * n) := by fun_prop
  obtain ⟨n, hlarge, hlt⟩ := (hc.and hpoly.eventually_lt_two_pow).exists
  have hle : 2 ^ 2 ^ n ≤ 2 ^ (c * n) :=
    hlarge.trans ((Nat.mul_le_mul_left _ (hcard n)).trans_eq (Nat.mul_one _))
  exact (Nat.pow_lt_pow_right one_lt_two hlt).not_ge hle

/-- Advice padding monotonicity: `P/1 ⊆ P/(⌊log₂ N⌋ + 1)` (`c = 1`). -/
theorem PWithAdvice_one_subset_log :
    Complexity.PWithAdvice (fun _ => 1) ⊆
      Complexity.PWithAdvice (fun N => 1 * (Nat.log 2 N + 1)) := by
  intro L hL
  obtain ⟨adv, hlen, A, ⟨v, hv, hvA⟩, hmem⟩ := hL
  refine ⟨fun N => adv N ++ List.replicate (Nat.log 2 N) false, fun N => ?_,
    {p | v (p.1.take 1, p.2) = true}, ?_, fun x => ?_⟩
  · simp only [List.length_append, hlen N, List.length_replicate, one_mul]
    omega
  · refine ⟨fun p => v (p.1.take 1, p.2), ?_, fun _ => Iff.rfl⟩
    exact hv.comp ((bitsTakeWithInput (fst encBits encBits) (const 1)).prod (snd encBits encBits))
  · rw [hmem x, hvA]
    change (v (adv x.length, x) = true) ↔
      v ((adv x.length ++ List.replicate (Nat.log 2 x.length) false).take 1, x) = true
    rw [List.take_append_of_le_length (by rw [hlen]), List.take_of_length_le (by rw [hlen])]

/-- A thinned singleton property along any schedule `nSeq : ℕ → ℕ` has at most one function at
every input length, so it is not large. -/
theorem not_isLarge_singletonSchedule (L : Language Bool) (nSeq : ℕ → ℕ) :
    ¬ IsLarge (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :=
  not_isLarge_of_ncard_le_one fun n => by
    by_cases h : ∃ d, n = nSeq d
    · have heq : ({f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n} :
          Set (BooleanFunction n)) = {L.slice n} := Set.ext fun f => by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h, true_and]
      rw [heq, Set.ncard_singleton]
    · have heq : ({f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n} :
          Set (BooleanFunction n)) = ∅ := Set.ext fun f => by
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hd => False.elim (h hd)
      rw [heq, Set.ncard_empty]
      exact Nat.zero_le 1

private theorem computableInPolyTime_snd_log_length :
    ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
      (encProd encBits encBits) encUnary :=
  binary_log_two.comp (unary_to_binary.comp (length_bits.comp (snd encBits encBits)))

/-- If `(L : Set (List Bool)) ∈ E encBits` and `C n ⊆ {L.slice n}` at every input length `n`, then
`truthTableLanguage C` is decided in `P/1`: one advice bit at length `N` flags whether `N = 2 ^ m`
with `L.slice m ∈ C m`, and the verifier checks all `2 ^ m = N` entries of the truth table against
`L` in time `N · 2 ^ O(m) = poly(N)`. -/
private theorem truthTableLanguage_mem_PWithAdvice_one_of_subset_slice
    {L : Language Bool} {C : ∀ n, Set (BooleanFunction n)}
    (hL : (L : Set (List Bool)) ∈ Complexity.E encBits)
    (hsub : ∀ n, C n ⊆ {L.slice n}) :
    (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) := by
  classical
  obtain ⟨k_L, hk_L⟩ := mem_E_iff.mp hL
  obtain ⟨g, hg_iff, hgO⟩ := exists_computableInO_of_mem_DTIME hk_L
  let adv : ℕ → List Bool := fun N => [decide (∃ m, N = 2 ^ m ∧ L.slice m ∈ C m)]
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (p.1 = [true]) &&
      decide (p.2.length = 2 ^ m) &&
      (BitString.enumList m).all fun z => decide (MCSP.tableValue p.2 z = g (z.take m))
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hsnd := snd encBits encBits
    have hm := computableInPolyTime_snd_log_length
    have hTlen_le (p : List Bool × List Bool) : p.2.length ≤ (encP p).length := by
      simp only [encP, length_encProd, encBits_apply]
      omega
    have hc1 := decide_eq' (fst encBits encBits) (const [true])
    have hc2 := decide_eq' (unary_to_binary.comp (length_bits.comp hsnd)) (binary_two_pow.comp hm)
    have hpow_le (p : List Bool × List Bool) : 2 ^ Nat.log 2 p.2.length ≤ p.2.length + 1 :=
      (Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
    have hlist := bitsEnumList_of_polyBounded hm
      ⟨fun len => len + 1, by fun_prop, fun p =>
        (hpow_le p).trans (Nat.add_le_add_right (hTlen_le p) 1)⟩
    have hg_mono : Monotone (fun n => 2 ^ (k_L * n)) := fun _ _ h =>
      Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k_L h)
    have hg_bound : PolyBounded (fun p : List Bool × List Bool => (encP p).length)
        (fun p => 2 ^ (k_L * Nat.log 2 p.2.length)) :=
      ⟨fun len => (len + 1) ^ k_L, by fun_prop, fun p => by
        dsimp only
        rw [Nat.mul_comm k_L, pow_mul]
        exact Nat.pow_le_pow_left ((hpow_le p).trans
          (Nat.add_le_add_right (hTlen_le p) 1)) k_L⟩
    have hg_take := ComputableInO.computableInPolyTime_take hg_mono hgO hm hg_bound
    have htab_pt : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => MCSP.tableValue q.1.2 q.2)
        (encProd encP encBits) encBool :=
      MCSP.computableInPolyTime_tableValue.comp
        ((hsnd.comp (fst encP encBits)).prod (snd encP encBits))
    have hc3 := allWithInput
      (test := fun (p : List Bool × List Bool) (z : List Bool) =>
        decide (MCSP.tableValue p.2 z = g (z.take (Nat.log 2 p.2.length))))
      hlist (decide_eq' htab_pt hg_take)
    unfold decider
    exact bool_and' (bool_and' hc1 hc2) hc3
  refine ⟨adv, fun _ => rfl, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
    fun T => ?_⟩
  change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
  dsimp only [decider, adv]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true, List.all_eq_true]
  constructor
  · rintro ⟨m, hlen, hfC⟩
    have hf_eq : (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hlen.symm)) =
        L.slice m := Set.mem_singleton_iff.mp (hsub m hfC)
    have hlog : Nat.log 2 T.length = m := by rw [hlen, Nat.log_pow one_lt_two]
    refine ⟨⟨⟨m, hlen, hf_eq ▸ hfC⟩, by rw [hlog, hlen]⟩, fun z hz => ?_⟩
    rw [hlog] at hz ⊢
    have hzlen : z.length = m := BitString.mem_enumList.mp hz
    rw [List.take_of_length_le hzlen.le]
    let y : BitString m := BitString.ofList m z
    have hy : List.ofFn y = z := BitString.ofFn_ofList hzlen
    rw [← hy]
    have htv : MCSP.tableValue T (List.ofFn y) = MCSP.tableFunction m T y := rfl
    rw [htv, tableFunction_eq_truthTable_symm hlen, hf_eq, Bool.eq_iff_iff,
      Language.slice_eq_true_iff]
    exact hg_iff (List.ofFn y)
  · rintro ⟨⟨⟨m, hlen, hmC⟩, -⟩, hall⟩
    have hlog : Nat.log 2 T.length = m := by rw [hlen, Nat.log_pow one_lt_two]
    have hfn_eq : (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hlen.symm)) =
        L.slice m := by
      funext y
      have hmem_z : List.ofFn y ∈ BitString.enumList (Nat.log 2 T.length) := by
        rw [hlog, BitString.mem_enumList, List.length_ofFn]
      have hy_eq := hall (List.ofFn y) hmem_z
      rw [hlog, List.take_of_length_le (by simp only [List.length_ofFn, le_rfl])] at hy_eq
      rw [← tableFunction_eq_truthTable_symm hlen]
      change MCSP.tableValue T (List.ofFn y) = L.slice m y
      rw [hy_eq, Bool.eq_iff_iff, Language.slice_eq_true_iff]
      exact (hg_iff (List.ofFn y)).symm
    exact ⟨m, hlen, hfn_eq.symm ▸ hmC⟩

/-- For any language `L ∈ E` and schedule `nSeq : ℕ → ℕ`, the thinned singleton property
`{f | (∃ d, n = nSeq d) ∧ f = L.slice n}` is decided in `P/1` (one advice bit flagging
`N = 2 ^ nSeq d`, scanning all `2 ^ m = N` inputs in time `N · 2 ^ O(m) = poly(N)`). -/
theorem truthTableLanguage_singletonSchedule_mem_PWithAdvice_one
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits)
    (nSeq : ℕ → ℕ) :
    (truthTableLanguage (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :
      Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) :=
  truthTableLanguage_mem_PWithAdvice_one_of_subset_slice hL_E fun _ _ hf => hf.2

private theorem polyBounded_log_advice (c : ℕ) :
    PolynomiallyBounded (fun N => c * (Nat.log 2 N + 1)) :=
  PolynomiallyBounded.mono_of_le (g := fun N => c * (N + 1)) (by fun_prop) fun N =>
    Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.log_le_self 2 N) 1)

/-! ### 1. Forward direction, Case 1: `EXP ⊄ P/poly` yields a `P/1`-constructive property -/

section ExpBranch


private theorem boundedHalting_notMem_PPolyOn
    (hEXP : ¬ (Complexity.EXP encBits ⊆ PPolyOn encBits)) :
    BoundedHalting ∉ PPolyOn encBits := fun hBH =>
  hEXP fun _ hA => (BoundedHalting.polyTimeHard_EXP _ _ hA).mem_PPolyOn hBH

private theorem exists_ge_pow_lt_complexity_slice {L : Language Bool} (hL : L ∉ PPoly)
    (d M : ℕ) : ∃ n, M ≤ n ∧ n ^ d < complexity interpretation (single (L.slice n)) := by
  by_contra! hall
  let B : ℕ := (Finset.range M).sup fun m => 2 ^ m * (2 * m + 3) + 1
  have hmem : L ∈ PPoly :=
    PolynomiallyBounded.mono_of_le (g := fun n => B + n ^ d) (by fun_prop) fun n => by
      by_cases hn : M ≤ n
      · exact (hall n hn).trans (Nat.le_add_left _ _)
      · push Not at hn
        have hle : complexity interpretation (single (L.slice n)) ≤ B :=
          (complexity_le_two_pow_mul_add_one (L.slice n)).trans
            (Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1) (Finset.mem_range.2 hn))
        exact hle.trans (Nat.le_add_right _ _)
  exact hL hmem

/-- **`EXP ⊄ P/poly` yields a `P/1`-constructive, non-large property useful against `P/poly`.**
Using `BoundedHalting ∈ E` (complete for `EXP`), pick a strictly increasing sequence of hard
lengths `nSeq d` where `BoundedHalting.slice (nSeq d)` requires more than `(nSeq d) ^ d` De Morgan
gates. The singleton property `{BoundedHalting.slice n}` on `n = nSeq d` (and `∅` elsewhere) is
infinitely often nonempty, useful against `P/poly`, decided in polynomial time with a single bit of
advice, and unconditionally not large (`|C n| ≤ 1`). -/
theorem exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn
    (hEXP : ¬ (Complexity.EXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (truthTableLanguage C : Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) ∧
      ¬ IsLarge C := by
  classical
  let L_bh : Language Bool := BoundedHalting
  have hL_not : L_bh ∉ PPoly := fun h =>
    boundedHalting_notMem_PPolyOn hEXP (mem_PPolyOn_encBits_iff.2 h)
  have hex (d M : ℕ) := exists_ge_pow_lt_complexity_slice hL_not d M
  let nSeq : ℕ → ℕ := Nat.rec
    (Classical.choose (hex 0 0))
    (fun d prev => Classical.choose (hex (d + 1) (prev + 1)))
  have hnSeq_step (d : ℕ) : nSeq d < nSeq (d + 1) := by
    have h := (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).1
    exact Nat.lt_of_succ_le h
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ hnSeq_step
  have hnSeq_hard (d : ℕ) :
      nSeq d ^ d < complexity interpretation (single (L_bh.slice (nSeq d))) := by
    cases d with
    | zero => exact (Classical.choose_spec (hex 0 0)).2
    | succ d => exact (Classical.choose_spec (hex (d + 1) (nSeq d + 1))).2
  let C : ∀ n, Set (BooleanFunction n) := fun n =>
    {f | (∃ d, n = nSeq d) ∧ f = L_bh.slice n}
  have hne : ∃ᶠ n in atTop, (C n).Nonempty := by
    rw [frequently_atTop]
    intro N
    exact ⟨nSeq N, hnSeq_mono.id_le N, L_bh.slice (nSeq N), ⟨N, rfl⟩, rfl⟩
  have huseful : IsUseful PPoly C :=
    isUseful_PPoly_of_strictMono_pow_lt hnSeq_mono
      (fun _ ⟨_, h, _⟩ => h)
      (fun d _ ⟨_, hf⟩ => hf ▸ hnSeq_hard d)
  exact ⟨C, hne, huseful,
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one BoundedHalting.mem_E nSeq,
    not_isLarge_singletonSchedule L_bh nSeq⟩

end ExpBranch

/-! ### 2. Forward direction, Case 2: `EXP ⊆ P/poly ∧ NEXP ⊄ P/poly` yields `P/O(log N)` -/

section NexpBranch


/-- Restrict a Boolean function on `m` bits to `r` bits by padding trailing bits with `false`. -/
private def restrictPad (r : ℕ) {m : ℕ} (f : BooleanFunction m) : BooleanFunction r :=
  fun y => f fun i => if hi : i.val < r then y ⟨i.val, hi⟩ else false

/-- Extend a Boolean function on `r` bits to `m ≥ r` bits by reading its first `r` bits. -/
private def extendPad {r m : ℕ} (h : r ≤ m) (f : BooleanFunction r) : BooleanFunction m :=
  fun z => f fun i => z (Fin.castLE h i)

private theorem restrictPad_extendPad {r m : ℕ} (h : r ≤ m) (f : BooleanFunction r) :
    restrictPad r (extendPad h f) = f := by
  funext y
  simp only [restrictPad, extendPad, Fin.val_castLE, Fin.is_lt, ↓reduceDIte, Fin.eta]

private theorem restrictPad_self {r : ℕ} (f : BooleanFunction r) :
    restrictPad r f = f := by
  funext y
  simp only [restrictPad, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- Restricting a Boolean function by padding trailing bits with `false` adds at most `2` De Morgan
gates. -/
private theorem complexity_restrictPad_le (r : ℕ) {m : ℕ} (f : BooleanFunction m) :
    complexity interpretation (single (restrictPad r f)) ≤
      complexity interpretation (single f) + 2 := by
  let ρ : Fin m → Fin r ⊕ Bool := fun i =>
    if hi : i.val < r then .inl ⟨i.val, hi⟩ else .inr false
  have heq : single (restrictPad r f) = single (fun y => f (substitute ρ y)) := by
    congr 1
    funext y
    change f (fun i : Fin m => if hi : i.val < r then y ⟨i.val, hi⟩ else false) = f (substitute ρ y)
    congr 1
    funext i
    simp only [substitute, ρ]
    split_ifs <;> rfl
  rw [heq]
  exact complexity_substitute_le ρ f

/-- Evaluate a single 3-literal clause decoded by `code` at clause address `idx` against a truth
table `T` on `m ≥ r` bits, padding each `r`-bit variable address with `m - r` trailing `false` bits
so it matches `restrictPad`. -/
private def clauseSatPad (code : CircuitCode) (r m : ℕ) (T idx : List Bool) : Bool :=
  let out := evalCircuitOutputs code idx
  let litSat (j : ℕ) : Bool :=
    let off := j * (r + 1)
    let addr := (out.drop off).take r ++ List.replicate (m - r) false
    let sign := out.getD (off + r) false
    MCSP.tableValue T addr == sign
  litSat 0 || litSat 1 || litSat 2

private theorem clauseSatPad_ofFn_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) (idx : BitString q) :
    clauseSatPad D.code r m T (List.ofFn idx) = true ↔
      (SuccinctVerifier.clause D idx).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  rw [SuccinctVerifier.eval_clause_eq_true_iff]
  unfold clauseSatPad
  dsimp only
  rw [evalCircuitOutputs_code]
  have hlit (j : Fin 3) :
      (MCSP.tableValue T
        (((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r ++
          List.replicate (m - r) false) ==
        (List.ofFn (D.eval interpretation idx)).getD (j.val * (r + 1) + r) false) = true ↔
      restrictPad r (MCSP.tableFunction m T)
        (fun i => D.eval interpretation idx (SuccinctVerifier.addressWire r j i)) =
        D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
    rw [beq_iff_eq]
    have haddr :
        ((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r ++
          List.replicate (m - r) false =
        List.ofFn fun i : Fin m =>
          if hi : i.val < r then
            D.eval interpretation idx (SuccinctVerifier.addressWire r j ⟨i.val, hi⟩)
          else false := by
      have htake_len :
          (((List.ofFn (D.eval interpretation idx)).drop (j.val * (r + 1))).take r).length = r := by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := Nat.mul_le_mul_right (r + 1) j.isLt
        rw [Nat.succ_mul] at this
        omega
      refine List.ext_getElem (by
        simp only [List.length_append, htake_len, List.length_replicate, List.length_ofFn]
        omega) fun k h₁ h₂ => ?_
      simp only [List.length_ofFn] at h₂
      by_cases hk : k < r
      · rw [List.getElem_append_left (by omega)]
        simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hk, ↓reduceDIte,
          SuccinctVerifier.addressWire]
      · rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_replicate, List.getElem_ofFn, hk, ↓reduceDIte]
    have hsign :
        (List.ofFn (D.eval interpretation idx)).getD (j.val * (r + 1) + r) false =
          D.eval interpretation idx (SuccinctVerifier.signWire r j) := by
      have hlt : j.val * (r + 1) + r < 3 * (r + 1) := (SuccinctVerifier.signWire r j).isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
      rfl
    rw [haddr, hsign]
    rfl
  rw [Bool.or_eq_true, Bool.or_eq_true]
  have h0 := hlit ⟨0, by decide⟩
  have h1 := hlit ⟨1, by decide⟩
  have h2 := hlit ⟨2, by decide⟩
  dsimp only at h0 h1 h2
  rw [h0, h1, h2]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨⟨0, by decide⟩, h⟩
    · exact ⟨⟨1, by decide⟩, h⟩
    · exact ⟨⟨2, by decide⟩, h⟩
  · rintro ⟨⟨j, hj⟩, h⟩
    interval_cases j
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

private theorem all_clauseSatPad_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) :
    (BitString.enumList q).all (clauseSatPad D.code r m T) = true ↔
      (SuccinctVerifier.toCNF D).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  constructor
  · intro h idx
    exact (clauseSatPad_ofFn_iff hrm D T idx).1
      (h _ (BitString.mem_enumList.2 List.length_ofFn))
  · intro h z hz
    have hlen : z.length = q := BitString.mem_enumList.1 hz
    have hof : List.ofFn (BitString.ofList q z) = z := BitString.ofFn_ofList hlen
    rw [← hof]
    exact (clauseSatPad_ofFn_iff hrm D T _).2 (h _)

private theorem computableInPolyTime_clauseSatPad {γ : Type} {encIn : γ ↪ List Bool}
    {code : γ → CircuitCode} {r m : γ → ℕ} {T idx : γ → List Bool}
    (hcode : ComputableInPolyTime code encIn encCode)
    (hr : ComputableInPolyTime r encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hT : ComputableInPolyTime T encIn encBits)
    (hidx : ComputableInPolyTime idx encIn encBits) :
    ComputableInPolyTime (fun a => clauseSatPad (code a) (r a) (m a) (T a) (idx a))
      encIn encBool := by
  have hout := computableInPolyTime_evalCircuitOutputs hcode hidx
  have hrep : ComputableInPolyTime (fun a => List.replicate (m a - r a) false) encIn encBits :=
    (bitsReplicate false).comp (unary_sub' hm hr)
  have hlit (j : ℕ) : ComputableInPolyTime
      (fun a =>
        MCSP.tableValue (T a)
          (((evalCircuitOutputs (code a) (idx a)).drop (j * (r a + 1))).take (r a) ++
            List.replicate (m a - r a) false) ==
        (evalCircuitOutputs (code a) (idx a)).getD (j * (r a + 1) + r a) false)
      encIn encBool := by
    have hoff : ComputableInPolyTime (fun a => j * (r a + 1)) encIn encUnary :=
      unary_mul' (const j) (unary_add' hr (const 1))
    have haddr : ComputableInPolyTime
        (fun a => ((evalCircuitOutputs (code a) (idx a)).drop (j * (r a + 1))).take (r a) ++
          List.replicate (m a - r a) false) encIn encBits :=
      bitsAppend (bitsTakeWithInput (bitsDropWithInput hout hoff) hr) hrep
    have hval := MCSP.computableInPolyTime_tableValue.comp (hT.prod haddr)
    have hsign := bitsGetDWithInput hout (unary_add' hoff hr) false
    exact hval.beq hsign
  unfold clauseSatPad
  exact bool_or' (bool_or' (hlit 0) (hlit 1)) (hlit 2)

/-- **`NEXP ⊄ P/poly` yields a `P/O(log N)`-constructive property useful against `P/poly`**
(forward direction of [Williams2016, Theorem 1.1] for `P/poly`).
If `EXP ⊄ P/poly`, `exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn` already gives a
`P/1`-constructive property. Otherwise `EXP ⊆ P/poly`, so Karp–Lipton–Meyer gives
`Σ₂^P = EXP ⊆ P/poly`; any `A ∈ NEXP \ P/poly` therefore lacks polynomial-size witness circuits
for its uniform succinct 3-CNF tableau decoder `(q, r, D)`, and hardwiring a strictly increasing
sequence of hard instances `xSeq d ∈ A` into `3 (⌊log₂ N⌋ + 1)` bits of advice produces a
`P/O(log N)`-constructive property useful against `P/poly`. -/
theorem exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) := by
  classical
  by_cases hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits
  · obtain ⟨A, hA_nexp, hA_not⟩ : ∃ A ∈ Complexity.NEXP encBits, A ∉ PPolyOn encBits := by
      by_contra! hall
      exact hNEXP hall
    obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
      MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
    let q : List Bool → ℕ := fun x => @Tableau.clauseBits k State hF (T_tab x)
    let r : List Bool → ℕ := fun x => @Tableau.labelBits k State hF (T_tab x)
    let r' : List Bool → ℕ := fun x => max (r x) x.length
    have hex_dec (x : List Bool) :=
      @Tableau.Decoder.exists_decoder k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
        (hmem x).2.1 (hmem x).1
    let D : ∀ x, Circuit signature (q x) (3 * (r x + 1)) :=
      fun x => Classical.choose (hex_dec x)
    let sb : ℕ := @Tableau.slotBits k State hF
    have hst_pt : ComputableInPolyTime
        (fun x : List Bool => sb + Tableau.colBits (T_tab x) + Tableau.timeBits (T_tab x))
        encBits encUnary :=
      unary_add'
        (unary_add' (const sb) (binary_size.comp (binary_mul' (const 2) hT_pt)))
        (binary_size.comp hT_pt)
    have hq_pt : ComputableInPolyTime q encBits encUnary := unary_add' (const 4) hst_pt
    have hr_pt : ComputableInPolyTime r encBits encUnary := unary_add' (const 2) hst_pt
    have hr'_pt : ComputableInPolyTime r' encBits encUnary := unary_max' hr_pt length_bits
    have hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits encCode :=
      ((@MIP.computableInPolyTime_decoderCode k State hF hDec tm).comp
        ((bitsFrame encBits).prod (hn_pt.prod hT_pt))).of_enc_eq fun x =>
          congrArg encCode (Classical.choose_spec (hex_dec x)).1
    have hqr' (x : List Bool) : q x ≤ r' x + 2 := by
      have hqr : q x = r x + 2 := by
        simp only [q, r, Tableau.clauseBits, Tableau.labelBits]
        omega
      have hrr' : r x ≤ r' x := le_max_left _ _
      omega
    have hA_sat (x : List Bool) : x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable :=
      ((hmem x).2.2).trans
        (@MIP.satisfiable_toCNF_iff_succinctCNF k State hF hDec tm (delimit x) (n_tab x) (T_tab x)
          (hmem x).2.1 (hmem x).1 (D x) (Classical.choose_spec (hex_dec x)).2.2).symm
    -- Failure of polynomial-size padded witnesses via Karp–Lipton–Meyer
    have hhard_exists (d M : ℕ) :
        ∃ x ∈ A, M ≤ r' x ∧
          ∀ f : BooleanFunction (r' x),
            (SuccinctVerifier.toCNF (D x)).eval (restrictPad (r x) f) = true →
              r' x ^ d < complexity interpretation (single f) := by
      by_contra! hall
      obtain ⟨c_r, d_r, hcr⟩ := hr'_pt.polyBounded.exists_le
      let B_M : ℕ := 2 ^ M * (2 * M + 3) + 1
      let s_poly : Polynomial ℕ :=
        (Polynomial.C c_r * (Polynomial.X + 1) ^ d_r) ^ d + Polynomial.C (B_M + 2)
      have hpoly_wit (x : List Bool) (hxA : x ∈ A) :
          ∃ f₀ : BooleanFunction (r x), (SuccinctVerifier.toCNF (D x)).eval f₀ = true ∧
            complexity interpretation (single f₀) ≤ s_poly.eval x.length := by
        by_cases hM : M ≤ r' x
        · obtain ⟨f, hf_sat, hf_le⟩ := hall x hxA hM
          refine ⟨restrictPad (r x) f, hf_sat, ?_⟩
          have hsub := complexity_restrictPad_le (r x) f
          have hr_le : r' x ≤ c_r * (x.length + 1) ^ d_r := by
            simpa only [encBits_apply] using hcr x
          have hpow : r' x ^ d ≤ (c_r * (x.length + 1) ^ d_r) ^ d :=
            Nat.pow_le_pow_left hr_le d
          simp only [s_poly, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
          omega
        · push Not at hM
          obtain ⟨f₀, hf₀⟩ := (hA_sat x).1 hxA
          have hrx_lt : r x < M := lt_of_le_of_lt (le_max_left _ _) hM
          have hcomp : complexity interpretation (single f₀) ≤ B_M :=
            (complexity_le_two_pow_mul_add_one f₀).trans (by
              dsimp only [B_M]
              gcongr)
          refine ⟨f₀, hf₀, ?_⟩
          simp only [s_poly, Polynomial.eval_add, Polynomial.eval_C]
          omega
      let s_fn : List Bool → ℕ := fun x => s_poly.eval x.length
      have hs_pt : ComputableInPolyTime s_fn encBits encUnary :=
        (unary_eval s_poly).comp length_bits
      have hA_eq : A = AlgorithmsToLowerBounds.smallWitnessLanguage D s_fn := by
        ext x
        simp only [AlgorithmsToLowerBounds.smallWitnessLanguage, Set.mem_ofPred_eq]
        constructor
        · intro hxA
          obtain ⟨f₀, hf₀_sat, hf₀_comp⟩ := hpoly_wit x hxA
          obtain ⟨W, hW_comp, hW_size⟩ := complexity_le_iff.1 hf₀_comp
          have hW_eval : (fun y => W.eval interpretation y 0) = f₀ :=
            funext (Circuit.computes_single_iff.1 hW_comp)
          exact ⟨W, hW_size, hW_eval ▸ hf₀_sat⟩
        · rintro ⟨W, -, hW_sat⟩
          exact (hA_sat x).2 ⟨_, hW_sat⟩
      have hA_sig2 : A ∈ SigmaP 2 encBits := by
        rw [hA_eq]
        exact smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt hs_pt hD_pt
      have hEXP_PPoly :
          ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.EXP encBits → L ∈ PPoly :=
        fun L hL => mem_PPolyOn_encBits_iff.1 (hEXP hL)
      rw [← EXP_eq_SigmaP_two_of_EXP_subset_PPoly hEXP_PPoly] at hA_sig2
      exact hA_not (hEXP hA_sig2)
    -- Build a strictly increasing sequence of hard instances
    let xSeq : ℕ → List Bool := Nat.rec
      (Classical.choose (hhard_exists 0 0))
      (fun d prev => Classical.choose (hhard_exists (d + 1) (r' prev + 1)))
    have hxSeq_mem (d : ℕ) : xSeq d ∈ A := by
      cases d with
      | zero => exact (Classical.choose_spec (hhard_exists 0 0)).1
      | succ d => exact (Classical.choose_spec (hhard_exists (d + 1) (r' (xSeq d) + 1))).1
    have hxSeq_mono : StrictMono (fun d => r' (xSeq d)) :=
      strictMono_nat_of_lt_succ fun d =>
        Nat.lt_of_succ_le (Classical.choose_spec (hhard_exists (d + 1) (r' (xSeq d) + 1))).2.1
    have hxSeq_hard (d : ℕ) : ∀ f : BooleanFunction (r' (xSeq d)),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true →
          r' (xSeq d) ^ d < complexity interpretation (single f) := by
      cases d with
      | zero => exact (Classical.choose_spec (hhard_exists 0 0)).2.2
      | succ d => exact (Classical.choose_spec (hhard_exists (d + 1) (r' (xSeq d) + 1))).2.2
    let C : ∀ m, Set (BooleanFunction m) := fun m =>
      if h : ∃ d, m = r' (xSeq d) then
        {f : BooleanFunction m |
          (SuccinctVerifier.toCNF (D (xSeq h.choose))).eval
            (restrictPad (r (xSeq h.choose)) f) = true}
      else ∅
    have hC_at (d : ℕ) (f : BooleanFunction (r' (xSeq d))) :
        f ∈ C (r' (xSeq d)) ↔
          (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true := by
      have hex : ∃ d', r' (xSeq d) = r' (xSeq d') := ⟨d, rfl⟩
      have hd_eq : hex.choose = d := hxSeq_mono.injective hex.choose_spec.symm
      dsimp only [C]
      simp only [hex, ↓reduceDIte]
      change (SuccinctVerifier.toCNF (D (xSeq hex.choose))).eval
        (restrictPad (r (xSeq hex.choose)) f) = true ↔ _
      rw [hd_eq]
    have hne : ∃ᶠ m in atTop, (C m).Nonempty := by
      rw [frequently_atTop]
      intro M
      obtain ⟨f₀, hf₀⟩ := (hA_sat (xSeq M)).1 (hxSeq_mem M)
      refine ⟨r' (xSeq M), hxSeq_mono.id_le M, extendPad (le_max_left _ _) f₀, ?_⟩
      rw [hC_at M, restrictPad_extendPad]
      exact hf₀
    have huseful : IsUseful PPoly C :=
      isUseful_PPoly_of_strictMono_pow_lt hxSeq_mono
        (fun m ⟨f, hf⟩ => by
          dsimp only [C] at hf
          split_ifs at hf with h
          · exact h
          · exact False.elim hf)
        (fun d f hf => hxSeq_hard d f ((hC_at d f).1 hf))
    -- `P/(3 (⌊log₂ N⌋ + 1))` constructivity
    let advLen : ℕ → ℕ := fun N => 3 * (Nat.log 2 N + 1)
    let adv : ℕ → List Bool := fun N =>
      if h : ∃ d, N = 2 ^ r' (xSeq d) then
        let x := xSeq h.choose
        let raw := true :: delimit x
        raw ++ List.replicate (advLen N - raw.length) false
      else List.replicate (advLen N) false
    have hadv_len (N : ℕ) : (adv N).length = advLen N := by
      dsimp only [adv]
      split_ifs with h
      · have hlog : Nat.log 2 N = r' (xSeq h.choose) :=
          (congrArg (Nat.log 2) h.choose_spec).trans (Nat.log_pow one_lt_two _)
        have hxle : (xSeq h.choose).length ≤ r' (xSeq h.choose) := le_max_right _ _
        simp only [List.length_append, List.length_cons, length_delimit, List.length_replicate,
          advLen]
        omega
      · exact List.length_replicate
    let decider : List Bool × List Bool → Bool := fun p =>
      let x := undelimit p.1.tail
      let m := r' x
      p.1.getD 0 false &&
        decide (p.2.length = 2 ^ m) &&
        (BitString.enumList (min (q x) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D x).code (r x) m p.2)
    have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
      let encP := encProd encBits encBits
      have hfst : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
        fst encBits encBits
      have hsnd : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
        snd encBits encBits
      have hx : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.1.tail)
          encP encBits :=
        ComputableInPolyTime.undelimit.comp (bitsTail.comp hfst)
      have hTlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
          encP encUnary :=
        length_bits.comp hsnd
      have hlog : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
          encP encUnary :=
        binary_log_two.comp (unary_to_binary.comp hTlen)
      have hqx := hq_pt.comp hx
      have hrx := hr_pt.comp hx
      have hmx := hr'_pt.comp hx
      have hDx := hD_pt.comp hx
      have hqcap : ComputableInPolyTime
          (fun p : List Bool × List Bool => min (q (undelimit p.1.tail)) (Nat.log 2 p.2.length + 2))
          encP encUnary :=
        unary_min' hqx (unary_add' hlog (const 2))
      have hlist : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            BitString.enumList (min (q (undelimit p.1.tail)) (Nat.log 2 p.2.length + 2)))
          encP (encList encBits) :=
        bitsEnumList_of_polyBounded hqcap
          ⟨fun L => 4 * (L + 1), by fun_prop, fun p => by
            have hTle : p.2.length ≤ (encP p).length := by
              simp only [encP, length_encProd, encBits_apply]
              omega
            calc 2 ^ min (q (undelimit p.1.tail)) (Nat.log 2 p.2.length + 2)
                ≤ 2 ^ (Nat.log 2 p.2.length + 2) :=
                  Nat.pow_le_pow_right two_pos (min_le_right _ _)
              _ = 4 * 2 ^ Nat.log 2 p.2.length := by rw [pow_add]; ring
              _ ≤ 4 * (p.2.length + 1) :=
                  Nat.mul_le_mul_left 4
                    ((Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
                      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)))
              _ ≤ 4 * ((encP p).length + 1) :=
                  Nat.mul_le_mul_left 4 (Nat.add_le_add_right hTle 1)⟩
      have hc1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.getD 0 false)
          encP encBool :=
        bitsGetDWithInput hfst (const 0) false
      have hc2 : ComputableInPolyTime
          (fun p : List Bool × List Bool => decide (p.2.length = 2 ^ r' (undelimit p.1.tail)))
          encP encBool :=
        decide_eq' (unary_to_binary.comp hTlen) (binary_two_pow.comp hmx)
      have hqfst := fst encP encBits
      have hqsnd := snd encP encBits
      have htest : ComputableInPolyTime
          (fun q_in : (List Bool × List Bool) × List Bool =>
            clauseSatPad (D (undelimit q_in.1.1.tail)).code (r (undelimit q_in.1.1.tail))
              (r' (undelimit q_in.1.1.tail)) q_in.1.2 q_in.2)
          (encProd encP encBits) encBool := by
        simpa only [Function.comp_def] using computableInPolyTime_clauseSatPad
          (hDx.comp hqfst) (hrx.comp hqfst) (hmx.comp hqfst) (hsnd.comp hqfst) hqsnd
      have hc3 := allWithInput
        (test := fun (p : List Bool × List Bool) (idx : List Bool) =>
          clauseSatPad (D (undelimit p.1.tail)).code (r (undelimit p.1.tail))
            (r' (undelimit p.1.tail)) p.2 idx) hlist htest
      unfold decider
      exact bool_and' (bool_and' hc1 hc2) hc3
    have hcons : (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => 3 * (Nat.log 2 N + 1)) := by
      refine ⟨adv, hadv_len, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
        fun T => ?_⟩
      change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
      by_cases hex : ∃ d, T.length = 2 ^ r' (xSeq d)
      · have hadv_eq : adv T.length =
            true :: (delimit (xSeq hex.choose) ++
              List.replicate (advLen T.length - (true :: delimit (xSeq hex.choose)).length)
                false) := by
          dsimp only [adv]
          simp only [hex, ↓reduceDIte]
          rfl
        have hhead : (adv T.length).getD 0 false = true := by rw [hadv_eq]; rfl
        have hunf : undelimit (adv T.length).tail = xSeq hex.choose := by
          rw [hadv_eq, List.tail_cons, undelimit_delimit_append]
        have hlen : T.length = 2 ^ r' (xSeq hex.choose) := hex.choose_spec
        have hlog : Nat.log 2 T.length = r' (xSeq hex.choose) :=
          (congrArg (Nat.log 2) hlen).trans (Nat.log_pow one_lt_two _)
        have hmin : min (q (xSeq hex.choose)) (Nat.log 2 T.length + 2) = q (xSeq hex.choose) :=
          min_eq_left (hlog ▸ hqr' (xSeq hex.choose))
        have hdec_len : decide (T.length = 2 ^ r' (xSeq hex.choose)) = true :=
          decide_eq_true hlen
        dsimp only [decider]
        rw [hhead, hunf, hdec_len, hmin]
        simp only [Bool.true_and]
        rw [all_clauseSatPad_iff (le_max_left (r (xSeq hex.choose)) (xSeq hex.choose).length)
          (D (xSeq hex.choose)) T, tableFunction_eq_truthTable_symm hlen, ← hC_at hex.choose]
        constructor
        · rintro ⟨m, hm, hf⟩
          obtain rfl : m = r' (xSeq hex.choose) :=
            Nat.pow_right_injective le_rfl (hm.symm.trans hlen)
          exact hf
        · intro hf
          exact ⟨r' (xSeq hex.choose), hlen, hf⟩
      · have hadv_eq : adv T.length = List.replicate (advLen T.length) false := by
          dsimp only [adv]
          simp only [hex, ↓reduceDIte]
        have hhead : (adv T.length).getD 0 false = false := by
          rw [hadv_eq]
          have hpos : 0 < advLen T.length := by dsimp only [advLen]; omega
          cases hn : advLen T.length with
          | zero => omega
          | succ k => rfl
        dsimp only [decider]
        rw [hhead]
        simp only [Bool.false_and, Bool.false_eq_true, iff_false]
        rintro ⟨m, hm, hf⟩
        dsimp only [C] at hf
        split_ifs at hf with hd
        · obtain ⟨d, rfl⟩ := hd
          exact hex ⟨d, hm⟩
        · exact hf
    exact ⟨C, hne, huseful, 3, hcons⟩
  · obtain ⟨C, hne, huseful, hcons, -⟩ :=
      exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn hEXP
    exact ⟨C, hne, huseful, 1, PWithAdvice_one_subset_log hcons⟩

end NexpBranch

/-! ### 3. Converse direction: useful `P/O(log N)`-constructive property implies `NEXP ⊄ P/poly` -/

section Converse


/-- Extract an accepting input `y` directly from a satisfying assignment `σ` of a decoded
succinct tableau 3-CNF `SuccinctVerifier.toCNF c`, recovering each input bit `y[i]` as
`σ (fun j => (1 + 4 * i).testBit j)`. -/
private theorem extract_input_of_eval_toCNF {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State) {x : List Bool} {n T : ℕ}
    (hn : n < 2 * T) (hx : x.length ≤ n)
    (c : Circuit signature (Tableau.clauseBits k State T) (3 * (Tableau.labelBits k State T + 1)))
    (hc : ∀ idx < 2 ^ Tableau.clauseBits k State T,
      List.ofFn (c.eval interpretation fun i => idx.testBit i) =
        (Tableau.clauseAt tm x n T idx).flatMap
          (Tableau.Decoder.litBits (Tableau.labelBits k State T)))
    {σ : BitString (Tableau.labelBits k State T) → Bool}
    (hσ : (SuccinctVerifier.toCNF c).eval σ = true) :
    let y : List Bool := List.ofFn fun i : Fin n => σ fun j => (1 + 4 * i.val).testBit j.val
    y.length = n ∧ x <+: y ∧
      OutView.ofList (tm.runFrom (tm.initCfg y) T).output = .one true := by
  let Q := Tableau.clauseBits k State T
  let L := Tableau.labelBits k State T
  let σNat : ℕ → Bool := fun v => σ fun i : Fin L => v.testBit i.val
  have hσNat : (Tableau.succinctCNF tm x n T).eval σNat = true := by
    rw [Tableau.succinctCNF, CNF.eval_map_eq_true_iff]
    intro idx hidx
    rw [List.mem_range] at hidx
    have hcl_c : (SuccinctVerifier.clause c (fun i => idx.testBit i)).eval σ = true :=
      (SuccinctVerifier.eval_toCNF_eq_true_iff c σ).1 hσ _
    obtain ⟨r, hr⟩ := (SuccinctVerifier.eval_clause_eq_true_iff c σ _).1 hcl_c
    have hcl_mem : Tableau.clauseAt tm x n T idx ∈ Tableau.succinctCNF tm x n T := by
      simp only [Tableau.succinctCNF, List.mem_map, List.mem_range]
      exact ⟨idx, hidx, rfl⟩
    have hcl_len : (Tableau.clauseAt tm x n T idx).length = 3 :=
      Tableau.length_of_mem_succinctCNF tm hcl_mem
    have hr_lt : r.val < (Tableau.clauseAt tm x n T idx).length := by omega
    have hof := hc idx hidx
    have hlits_len : ∀ l ∈ Tableau.clauseAt tm x n T idx,
        (Tableau.Decoder.litBits L l).length = L + 1 := fun l _ => by
      simp only [Tableau.Decoder.litBits, List.length_append, List.length_ofFn,
        List.length_singleton]
    have haddr (i : Fin L) :
        c.eval interpretation (fun j => idx.testBit j) (SuccinctVerifier.addressWire L r i) =
          ((Tableau.clauseAt tm x n T idx)[r.val]'hr_lt).1.testBit i.val := by
      have hpos : r.val * (L + 1) + i.val < 3 * (Tableau.labelBits k State T + 1) :=
        (SuccinctVerifier.addressWire L r i).isLt
      have hl := congrArg (fun l : List Bool => l[(SuccinctVerifier.addressWire L r i).val]?) hof
      rw [List.getElem?_ofFn] at hl
      dsimp only [SuccinctVerifier.addressWire] at hl
      simp only [hpos, ↓reduceDIte] at hl
      change some _ = ((Tableau.clauseAt tm x n T idx).flatMap (Tableau.Decoder.litBits L))[
          r.val * (L + 1) + i.val]? at hl
      rw [List.getElem?_flatMap_mul_add _ _ _ hlits_len hr_lt (Nat.lt_succ_of_lt i.isLt)] at hl
      dsimp only [Tableau.Decoder.litBits] at hl
      rw [List.getElem?_append_left (by simp only [List.length_ofFn]; exact i.isLt)] at hl
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at hl
      exact Option.some.inj hl
    have hsign :
        c.eval interpretation (fun j => idx.testBit j) (SuccinctVerifier.signWire L r) =
          ((Tableau.clauseAt tm x n T idx)[r.val]'hr_lt).2 := by
      have hpos : r.val * (L + 1) + L < 3 * (Tableau.labelBits k State T + 1) :=
        (SuccinctVerifier.signWire L r).isLt
      have hl := congrArg (fun l : List Bool => l[(SuccinctVerifier.signWire L r).val]?) hof
      rw [List.getElem?_ofFn] at hl
      dsimp only [SuccinctVerifier.signWire] at hl
      simp only [hpos, ↓reduceDIte] at hl
      change some _ = ((Tableau.clauseAt tm x n T idx).flatMap (Tableau.Decoder.litBits L))[
          r.val * (L + 1) + L]? at hl
      rw [List.getElem?_flatMap_mul_add _ _ _ hlits_len hr_lt (Nat.lt_succ_self L)] at hl
      dsimp only [Tableau.Decoder.litBits] at hl
      rw [List.getElem?_append_right (by simp only [List.length_ofFn, le_refl])] at hl
      simp only [List.length_ofFn, Nat.sub_self, List.getElem?_cons_zero] at hl
      exact Option.some.inj hl
    rw [Clause.eval_eq_true_iff]
    refine ⟨(Tableau.clauseAt tm x n T idx)[r.val]'hr_lt, List.getElem_mem hr_lt, ?_⟩
    rw [← hsign, ← hr]
    exact congrArg σ (funext fun i => (haddr i).symm)
  -- Translate `σNat` to `τ` on `tseitinSatCNF`
  let τ : ℕ → Bool := fun w => σNat (Tableau.wireLabel k State n T w)
  have hcb : 2 * T < 2 ^ Tableau.colBits T := Nat.lt_size_self _
  have hpay {p : ℕ} (hp : p < 2 ^ Tableau.colBits T) :
      p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) :=
    hp.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hout_ok :
      (Tableau.Loc.gf (k := k) (State := State) (.out (.one true)) true 7).ColOK T 0 := rfl
  rw [Tableau.succinctCNF, CNF.eval_map_eq_true_iff] at hσNat
  have hfield {j tag p : ℕ} (hj : j < 4) (htag : tag < 4)
      (hp : p < 2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T)) :
      (Tableau.clauseOf tm x n T j tag p).eval σNat = true := by
    have hlt : j + 4 * (tag + 4 * p) < 2 ^ Tableau.clauseBits k State T := by
      unfold Tableau.clauseBits
      have h1 : tag + 4 * p < 2 ^ (2 + (Tableau.slotBits k State + Tableau.colBits T +
          Tableau.timeBits T)) := by
        rw [pow_add]
        omega
      rw [show 4 + (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) =
          2 + (2 + (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T)) by omega,
        pow_add]
      omega
    have hcl := hσNat _ (List.mem_range.2 hlt)
    have hat : Tableau.clauseAt tm x n T (j + 4 * (tag + 4 * p)) =
        Tableau.clauseOf tm x n T j tag p := by
      unfold Tableau.clauseAt
      have h1 : (j + 4 * (tag + 4 * p)) % 4 = j := by omega
      have h2 : (j + 4 * (tag + 4 * p)) / 4 % 4 = tag := by omega
      have h3 : (j + 4 * (tag + 4 * p)) / 16 = p := by omega
      rw [h1, h2, h3]
    rwa [hat] at hcl
  have hτ : (tseitinSatCNF x n (Tableau.gates tm n T) (Tableau.outWire k State n T)).eval τ =
      true := by
    rw [eval_tseitinSatCNF_eq_true_iff]
    refine ⟨?_, fun i hi => ?_, ?_⟩
    · have h := hfield (j := 0) (tag := 3) (p := 0) (by omega) (by omega) (Nat.two_pow_pos _)
      simpa [τ, Tableau.clauseOf, Tableau.outWire, Tableau.wireLabel_wire hout_ok,
        Tableau.outLabel] using h
    · have h := hfield (j := 0) (tag := 1) (p := i) (by omega) (by omega) (hpay (by omega))
      simpa [τ, Tableau.clauseOf, hi, Tableau.wireLabel_of_lt (lt_of_lt_of_le hi hx)] using h
    · rw [eval_tseitinCNF_eq_true_iff]
      intro g hg
      have hlen_g : (Tableau.gates tm n T).length = Tableau.numGates k State T := by
        simp only [Tableau.gates, List.length_map, List.length_range]
      have hget_g : (Tableau.gates tm n T)[g]'hg = Tableau.gateCode tm n T g := by
        simp only [Tableau.gates, List.getElem_map, List.getElem_range]
      rw [hget_g]
      by_cases hg₂ : g < 2
      · have hcode : Tableau.gateCode tm n T g = (.const (decide (g = 1)), []) := by
          simp only [Tableau.gateCode, hg₂, ↓reduceIte]
        have hc_const := (forall_eval_tseitinClause_iff (.const (decide (g = 1)))
          (Tableau.constLabel (decide (g = 1))) 0 0 σNat).1 fun j => by
            have h := hfield (j := j.val) (tag := 0) (p := g)
              (Nat.lt_trans j.isLt (by decide)) (by omega) (hpay (by omega))
            simpa [Tableau.clauseOf, j.isLt, hg₂] using h
        have hw : n + g = n + (decide (g = 1)).toNat := by
          rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;> rfl
        change τ (n + g) = _
        rw [hcode, hw]
        simpa only [τ, Tableau.wireLabel_const, Op.value] using hc_const
      · obtain ⟨t, ht, l, col, hl, hw⟩ := Tableau.exists_wire_eq (k := k) (State := State)
          (n := n) (Nat.le_of_not_lt hg₂) (hlen_g ▸ hg)
        have hwn : n + (Tableau.wire n T t l col - n) = Tableau.wire n T t l col := by
          simp only [Tableau.wire]
          omega
        have hp : l.slot + 2 ^ Tableau.slotBits k State * (col + 2 ^ Tableau.colBits T * t) <
            2 ^ (Tableau.slotBits k State + Tableau.colBits T + Tableau.timeBits T) := by
          have hs := Tableau.slot_lt_two_pow l
          have hcl := lt_of_lt_of_le hl.lt (Tableau.numCols_le_two_pow T)
          have htt := Tableau.lt_two_pow_timeBits ht
          have hinner : col + 2 ^ Tableau.colBits T * t <
              2 ^ (Tableau.colBits T + Tableau.timeBits T) := by
            rw [pow_add]
            nlinarith
          rw [Nat.add_assoc, pow_add]
          nlinarith
        have hpos := (Tableau.forall_eval_posClause_iff tm σNat n T t col l).1 fun j => by
          have h := hfield (j := j.val) (tag := 2)
            (p := l.slot + 2 ^ Tableau.slotBits k State * (col + 2 ^ Tableau.colBits T * t))
            (Nat.lt_trans j.isLt (by decide)) (by omega) hp
          rwa [Tableau.clauseOf_pos tm x j ht hl] at h
        have hval_gate :
            (Tableau.gateAt tm n T t col l).1.value (τ ((Tableau.gateAt tm n T t col l).2.getD 0 0))
              (τ ((Tableau.gateAt tm n T t col l).2.getD 1 0)) =
            if t = 0 then Tableau.initBit tm T col l
            else (Tableau.table tm l).1.value (τ ((Tableau.table tm l).2.1.resolve n T t col))
              (τ ((Tableau.table tm l).2.2.resolve n T t col)) := by
          unfold Tableau.gateAt
          split_ifs with ht0
          · rfl
          · generalize Tableau.table tm l = e
            obtain ⟨op, a, b⟩ := e
            cases op <;> rfl
        have hwin := Tableau.table_inWindow (n := n) hl.lt tm l
        change τ (n + g) = _
        rw [← hw, Tableau.gateCode_wire tm hl, hval_gate, hwn]
        dsimp only [τ]
        rw [Tableau.wireLabel_wire hl, hpos]
        rcases htbl : Tableau.table tm l with ⟨op, left, right⟩
        simp only [htbl] at hwin ⊢
        rw [Tableau.wireLabel_resolve hwin.1, Tableau.wireLabel_resolve hwin.2]
  obtain ⟨hτo, hτx, hτφ⟩ := (eval_tseitinSatCNF_eq_true_iff _ _ _ _ _).1 hτ
  have hy_eq : (List.ofFn fun i : Fin n => σ fun j => (1 + 4 * i.val).testBit j.val) =
      List.ofFn fun i : Fin n => τ i.val := by
    congr 1
    funext i
    simp only [τ, σNat, Tableau.wireLabel_of_lt i.isLt, Tableau.inputLabel]
    rfl
  rw [hy_eq]
  refine ⟨List.length_ofFn, List.prefix_iff_eq_take.2
    (List.ext_getElem (by simp only [List.length_take, List.length_ofFn]; omega)
      fun i h₁ _ => by
        simp only [List.getElem_take, List.getElem_ofFn]
        exact (hτx i h₁).symm), ?_⟩
  have heval_out : evalOutput (List.ofFn fun i : Fin n => τ i.val) (Tableau.gates tm n T)
      (Tableau.outWire k State n T) = true := by
    have hcode_from := Tableau.isCodeFrom_gates tm n T
    have hout_lt : Tableau.outWire k State n T < n + (Tableau.gates tm n T).length := by
      simpa only [Tableau.gates, List.length_map, List.length_range] using
        Tableau.outWire_lt (k := k) (State := State) n T
    rw [evalOutput, ← (eval_tseitinCNF_eq_true_iff_evalCode hcode_from τ).1 hτφ _ hout_lt, hτo]
  have hgate_out := Tableau.evalOutput_gates tm (x := List.ofFn fun i : Fin n => τ i.val)
    (T := T) (by simp only [List.length_ofFn]; exact hn)
  simp only [List.length_ofFn] at hgate_out
  rw [hgate_out, decide_eq_true_iff] at heval_out
  exact heval_out

private theorem testBit_inputLabel_two_pow_add {m k : ℕ} (hk : k < 2 ^ m) (j : ℕ) :
    (1 + 4 * (2 ^ m + k)).testBit j =
      if j = 0 then true
      else if j = 1 then false
      else if j < m + 2 then k.testBit (j - 2)
      else if j = m + 2 then true
      else false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases j with _ | _ | j'
  · simp only [pow_zero, Nat.div_one, ↓reduceIte, decide_eq_true_eq]
    omega
  · simp only [↓reduceIte]
    exact decide_eq_false (by omega)
  · have hdiv : (1 + 4 * (2 ^ m + k)) / 2 ^ (j' + 2) = (2 ^ m + k) / 2 ^ j' := by
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm (2 ^ j') 4, ← Nat.div_div_eq_div_mul,
        show (1 + 4 * (2 ^ m + k)) / 4 = 2 ^ m + k by omega]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_eq_right, Nat.reduceEqDiff,
      Nat.add_lt_add_iff_right]
    rw [hdiv]
    by_cases hlt : j' < m
    · simp only [hlt, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq,
        show j' + 1 + 1 - 2 = j' by omega]
      have hpow : 2 ^ m = 2 ^ j' * (2 * 2 ^ (m - j' - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j'), Nat.mul_add_mod]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : j' = m
      · subst heq
        simp only [↓reduceIte]
        have hq : (2 ^ j' + k) / 2 ^ j' = 1 :=
          Nat.div_eq_of_lt_le (by omega) (by linarith)
        rw [hq]
        decide
      · simp only [heq, ↓reduceIte]
        have hgt : m + 1 ≤ j' := by omega
        have hsmall : 2 ^ m + k < 2 ^ j' := by
          calc 2 ^ m + k < 2 ^ m + 2 ^ m := Nat.add_lt_add_left hk _
            _ = 2 ^ (m + 1) := by rw [pow_succ]; omega
            _ ≤ 2 ^ j' := Nat.pow_le_pow_right two_pos hgt
        rw [Nat.div_eq_of_lt hsmall]
        decide

private theorem exists_poly_witness_succinct_of_NEXP_subset_PPolyOn
    (hNEXP : Complexity.NEXP encBits ⊆ PPolyOn encBits)
    {q r : List Bool → ℕ}
    (D : ∀ u, Circuit signature (q u) (3 * (r u + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun u => (D u).code) encBits encCode)
    (hqr : ∀ u, q u ≤ r u + 2) :
    ∃ s : Polynomial ℕ, ∀ u, (SuccinctVerifier.toCNF (D u)).Satisfiable →
      ∃ σ : BooleanFunction (r u),
        (SuccinctVerifier.toCNF (D u)).eval σ = true ∧
        complexity interpretation (single σ) ≤ s.eval u.length := by
  let encP := encProd encBits encBits
  let ver : List Bool × List Bool → Bool := fun p =>
    (BitString.enumList (min (q p.1) (Nat.log 2 p.2.length + 2))).all
      (clauseSatPad (D p.1).code (r p.1) (r p.1) p.2)
  have hver_pt : ComputableInPolyTime ver encP encBool := by
    have hfst : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) encP encBits :=
      fst encBits encBits
    have hsnd : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) encP encBits :=
      snd encBits encBits
    have hlog := computableInPolyTime_snd_log_length
    have hqcap : ComputableInPolyTime
        (fun p : List Bool × List Bool => min (q p.1) (Nat.log 2 p.2.length + 2))
        encP encUnary :=
      unary_min' (hq_pt.comp hfst) (unary_add' hlog (const 2))
    have hlist : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          BitString.enumList (min (q p.1) (Nat.log 2 p.2.length + 2)))
        encP (encList encBits) :=
      bitsEnumList_of_polyBounded hqcap
        ⟨fun L => 4 * (L + 1), by fun_prop, fun p => by
          have hTle : p.2.length ≤ (encP p).length := by
            simp only [encP, length_encProd, encBits_apply]
            omega
          calc 2 ^ min (q p.1) (Nat.log 2 p.2.length + 2)
              ≤ 2 ^ (Nat.log 2 p.2.length + 2) :=
                Nat.pow_le_pow_right two_pos (min_le_right _ _)
            _ = 4 * 2 ^ Nat.log 2 p.2.length := by rw [pow_add]; ring
            _ ≤ 4 * (p.2.length + 1) :=
                Nat.mul_le_mul_left 4
                  ((Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
                    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)))
            _ ≤ 4 * ((encP p).length + 1) :=
                Nat.mul_le_mul_left 4 (Nat.add_le_add_right hTle 1)⟩
    have hqfst := fst encP encBits
    have hqsnd := snd encP encBits
    have htest : ComputableInPolyTime
        (fun q_in : (List Bool × List Bool) × List Bool =>
          clauseSatPad (D q_in.1.1).code (r q_in.1.1) (r q_in.1.1) q_in.1.2 q_in.2)
        (encProd encP encBits) encBool := by
      simpa only [Function.comp_def] using computableInPolyTime_clauseSatPad
        ((hD_pt.comp hfst).comp hqfst) ((hr_pt.comp hfst).comp hqfst)
        ((hr_pt.comp hfst).comp hqfst) (hsnd.comp hqfst) hqsnd
    exact allWithInput
      (test := fun (p : List Bool × List Bool) (idx : List Bool) =>
        clauseSatPad (D p.1).code (r p.1) (r p.1) p.2 idx) hlist htest
  obtain ⟨Tv, Sv, hTv_poly, -, hTv_O⟩ := hver_pt.exists_computableInO
  obtain ⟨CT, dT, hTv_le⟩ := hTv_poly.exists_le
  obtain ⟨cr, dr, hr_le⟩ := hr_pt.polyBounded.exists_le
  let V : EasyWitness.ExactLengthVerifier :=
    ⟨fun u => 2 ^ r u, ver, Tv, Sv, binary_two_pow.comp hr_pt, hTv_O⟩
  have hV_bound : ∃ B k : ℕ, ∀ u y : List Bool, y.length = V.witnessLen u →
      V.witnessLen u + V.time (u, y) < 2 ^ (B * (u.length + 1) ^ k) := by
    refine ⟨CT + 4 * dT + (dT + 1) * (cr + 2) + 4, dr + 1, fun u y hy => ?_⟩
    have hru : r u ≤ cr * (u.length + 1) ^ dr := by
      simpa only [encBits_apply] using hr_le u
    have hy_len : y.length = 2 ^ r u := hy
    have hprod_le : (encP (u, y)).length + 1 ≤ 2 ^ (u.length + r u + 3) := by
      have h1 : (encP (u, y)).length = 2 * u.length + 1 + 2 ^ r u := by
        simp only [encP, length_encProd, encBits_apply, hy_len]
      have h2 : u.length + 1 ≤ 2 ^ u.length := Nat.lt_two_pow_self
      have h3 : 2 ^ u.length ≤ 2 ^ (u.length + r u) :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
      have h4 : 2 ^ r u ≤ 2 ^ (u.length + r u) :=
        Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _)
      have h5 : 2 ^ (u.length + r u + 3) = 8 * 2 ^ (u.length + r u) := by
        rw [pow_add]; ring
      omega
    have hTv : Tv (u, y) ≤ 2 ^ (CT + dT * (u.length + r u + 3)) := by
      have h1 := hTv_le (u, y)
      have h2 : ((encP (u, y)).length + 1) ^ dT ≤ 2 ^ (dT * (u.length + r u + 3)) := by
        rw [Nat.mul_comm dT, pow_mul]
        exact Nat.pow_le_pow_left hprod_le dT
      have h3 : CT ≤ 2 ^ CT := Nat.lt_two_pow_self.le
      calc Tv (u, y) ≤ CT * ((encP (u, y)).length + 1) ^ dT := h1
        _ ≤ 2 ^ CT * 2 ^ (dT * (u.length + r u + 3)) := Nat.mul_le_mul h3 h2
        _ = 2 ^ (CT + dT * (u.length + r u + 3)) := (pow_add 2 _ _).symm
    have hexp_le : CT + dT * (u.length + r u + 3) + 2 ≤
        (CT + 4 * dT + (dT + 1) * (cr + 2) + 4) * (u.length + 1) ^ (dr + 1) := by
      have hpow1 : 1 ≤ (u.length + 1) ^ (dr + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpowu : u.length + 1 ≤ (u.length + 1) ^ (dr + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero dr) _
      have hpowdr : (u.length + 1) ^ dr ≤ (u.length + 1) ^ (dr + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr)
      have hur : u.length + r u + 3 ≤ (cr + 2) * (u.length + 1) ^ (dr + 1) + 2 := by
        nlinarith only [hru, hpow1, hpowu, hpowdr]
      nlinarith only [hur, hpow1]
    have hsum_exp : max (r u) (CT + dT * (u.length + r u + 3)) + 2 ≤
        (CT + 4 * dT + (dT + 1) * (cr + 2) + 4) * (u.length + 1) ^ (dr + 1) := by
      have hpow1 : 1 ≤ (u.length + 1) ^ (dr + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hpowdr : (u.length + 1) ^ dr ≤ (u.length + 1) ^ (dr + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ dr)
      have hru_fin : r u + 2 ≤
          (CT + 4 * dT + (dT + 1) * (cr + 2) + 4) * (u.length + 1) ^ (dr + 1) := by
        have hcr_le : cr * (u.length + 1) ^ dr ≤ cr * (u.length + 1) ^ (dr + 1) :=
          Nat.mul_le_mul_left cr hpowdr
        nlinarith only [hru, hcr_le, hpow1]
      omega
    have hlt : 2 ^ r u + Tv (u, y) <
        2 ^ (max (r u) (CT + dT * (u.length + r u + 3)) + 2) := by
      have h1 : 2 ^ r u ≤ 2 ^ max (r u) (CT + dT * (u.length + r u + 3)) :=
        Nat.pow_le_pow_right two_pos (le_max_left _ _)
      have h2 : Tv (u, y) ≤ 2 ^ max (r u) (CT + dT * (u.length + r u + 3)) :=
        hTv.trans (Nat.pow_le_pow_right two_pos (le_max_right _ _))
      have h3 : 2 ^ (max (r u) (CT + dT * (u.length + r u + 3)) + 2) =
          4 * 2 ^ max (r u) (CT + dT * (u.length + r u + 3)) := by rw [pow_add]; ring
      have hpos : 0 < 2 ^ max (r u) (CT + dT * (u.length + r u + 3)) := Nat.two_pow_pos _
      omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right two_pos hsum_exp)
  have hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ Complexity.NEXP encBits → L ∈ PPoly :=
    fun L hL => mem_PPolyOn_encBits_iff.1 (hNEXP hL)
  obtain ⟨c, hc⟩ := EasyWitness.easyWitness_of_NEXP_subset_PPoly hN V hV_bound
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ c, fun u ⟨σ₀, hσ₀⟩ => ?_⟩
  let y₀ : List Bool := List.ofFn (MCSP.truthTable (r u) σ₀)
  have hy₀_len : y₀.length = V.witnessLen u := List.length_ofFn
  have hvy₀ : V.verify (u, y₀) = true := by
    change (BitString.enumList (min (q u) (Nat.log 2 y₀.length + 2))).all
      (clauseSatPad (D u).code (r u) (r u) y₀) = true
    have hlog : Nat.log 2 y₀.length = r u := by
      rw [hy₀_len]; exact Nat.log_pow one_lt_two (r u)
    rw [hlog, min_eq_left (hqr u), all_clauseSatPad_iff le_rfl (D u) y₀,
      MCSP.tableFunction_ofFn_truthTable, restrictPad_self]
    exact hσ₀
  obtain ⟨f, hf_comp, hf_ver⟩ := hc u y₀ hy₀_len hvy₀
  have hclog : Nat.clog 2 (V.witnessLen u) = r u := Nat.clog_pow 2 (r u) one_lt_two
  generalize hm : Nat.clog 2 (V.witnessLen u) = m at f hf_comp hf_ver
  obtain rfl : m = r u := hm.symm.trans hclog
  have htake : (List.ofFn (MCSP.truthTable (r u) f)).take (V.witnessLen u) =
      List.ofFn (MCSP.truthTable (r u) f) :=
    List.take_of_length_le (by simp only [List.length_ofFn, V, le_rfl])
  rw [htake] at hf_ver
  have hlogf : Nat.log 2 (List.ofFn (MCSP.truthTable (r u) f)).length = r u := by
    rw [List.length_ofFn]; exact Nat.log_pow one_lt_two (r u)
  change (BitString.enumList
      (min (q u) (Nat.log 2 (List.ofFn (MCSP.truthTable (r u) f)).length + 2))).all
      (clauseSatPad (D u).code (r u) (r u) (List.ofFn (MCSP.truthTable (r u) f))) = true at hf_ver
  rw [hlogf, min_eq_left (hqr u), all_clauseSatPad_iff le_rfl (D u),
    MCSP.tableFunction_ofFn_truthTable, restrictPad_self] at hf_ver
  refine ⟨f, hf_ver, ?_⟩
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] using hf_comp

/-- **Any non-trivial `P/O(log N)`-constructive property useful against `P/poly` implies
`NEXP ⊄ P/poly`** (converse direction of [Williams2016, Theorem 1.1] for `P/poly`).
Compiles the truth-table verifier `V_C` into a uniform succinct tableau 3-CNF family on inputs of
length `2 ^ (m + 1)` placing `frame (advice (2 ^ m))` in the first half and the truth table `T` in
the second half. Under `NEXP ⊆ P/poly`, the Impagliazzo–Kabanets–Wigderson Easy-Witness Lemma
(`EasyWitness.easyWitness_of_NEXP_subset_PPoly`) gives a polynomial-size circuit for some satisfying
tableau assignment `σ`, and coordinate substitution along `inputLabel (2 ^ m + k)` recovers a
polynomial-size circuit for an accepted function `f_T ∈ C m`, contradicting `IsUseful PPoly C`. -/
theorem not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log
    {C : ∀ n, Set (BooleanFunction n)}
    (hne : ∃ᶠ n in atTop, (C n).Nonempty)
    (huseful : IsUseful PPoly C)
    {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) := by
  classical
  intro hNEXP
  obtain ⟨adv, hadv_len, A_C, ⟨V_C, hVC, hVCA⟩, hmem_C⟩ := hcons
  -- Deterministic polynomial-time checker on `y` of length `2 ^ (m + 1)`
  let checkWord : List Bool → Bool := fun y => V_C (undelimit y, y.drop (y.length / 2))
  have hcheck_pt : ComputableInPolyTime checkWord encBits encBool :=
    hVC.comp (ComputableInPolyTime.undelimit.prod
      (bitsDropWithInput id' ((unary_div_const 2).comp length_bits)))
  obtain ⟨d_tm, _, hcheck_deg⟩ := hcheck_pt.exists_degree
  obtain ⟨C_tm, ⟨k_tm, State, hfin, tm, htm⟩, -⟩ := hcheck_deg.inO
  let hF : Fintype State := Fintype.ofFinite State
  let hDec : DecidableEq State := Classical.decEq State
  -- Decode `u` into unary length `m` and advice `α`, and build the uniform succinct tableau 3-CNF
  let mOf : List Bool → ℕ := fun u => (undelimit u).length
  let prefOf : List Bool → List Bool := fun u => delimit (dropDelimited u)
  let nTab : List Bool → ℕ := fun u => max (2 ^ (mOf u + 1)) (prefOf u).length
  let TTab : List Bool → ℕ := fun u => max (C_tm * ((nTab u + 1) ^ d_tm + 1)) (nTab u + 1)
  have hm_pt : ComputableInPolyTime mOf encBits encUnary :=
    length_bits.comp ComputableInPolyTime.undelimit
  have hpref_pt : ComputableInPolyTime prefOf encBits encBits :=
    (bitsFrame encBits).comp ComputableInPolyTime.dropDelimited
  have hn_pt : ComputableInPolyTime nTab encBits encNat :=
    binary_max' (binary_two_pow.comp (unary_add' hm_pt (const 1)))
      (unary_to_binary.comp (length_bits.comp hpref_pt))
  have hT_pt : ComputableInPolyTime TTab encBits encNat :=
    binary_max'
      (binary_mul' (const C_tm)
        (binary_add' (binary_pow' (binary_add' hn_pt (const 1)) (const d_tm)) (const 1)))
      (binary_add' hn_pt (const 1))
  have hpref_le (u : List Bool) : (prefOf u).length ≤ nTab u := le_max_right _ _
  have hn_lt_T (u : List Bool) : nTab u < 2 * TTab u := by
    have h1 : nTab u + 1 ≤ TTab u := le_max_right _ _
    omega
  let q : List Bool → ℕ := fun u => @Tableau.clauseBits k_tm State hF (TTab u)
  let r : List Bool → ℕ := fun u => @Tableau.labelBits k_tm State hF (TTab u)
  have hex_dec (u : List Bool) :=
    @Tableau.Decoder.exists_decoder k_tm State hF hDec tm (prefOf u) (nTab u) (TTab u)
      (hn_lt_T u) (hpref_le u)
  let D : ∀ u, Circuit signature (q u) (3 * (r u + 1)) :=
    fun u => Classical.choose (hex_dec u)
  let sb : ℕ := @Tableau.slotBits k_tm State hF
  have hst_pt : ComputableInPolyTime
      (fun u : List Bool => sb + Tableau.colBits (TTab u) + Tableau.timeBits (TTab u))
      encBits encUnary :=
    unary_add'
      (unary_add' (const sb) (binary_size.comp (binary_mul' (const 2) hT_pt)))
      (binary_size.comp hT_pt)
  have hq_pt : ComputableInPolyTime q encBits encUnary := unary_add' (const 4) hst_pt
  have hr_pt : ComputableInPolyTime r encBits encUnary := unary_add' (const 2) hst_pt
  have hD_pt : ComputableInPolyTime (fun u => (D u).code) encBits encCode :=
    ((@MIP.computableInPolyTime_decoderCode k_tm State hF hDec tm).comp
      (hpref_pt.prod (hn_pt.prod hT_pt))).of_enc_eq fun u =>
        congrArg encCode (Classical.choose_spec (hex_dec u)).1
  have hqr (u : List Bool) : q u ≤ r u + 2 := by
    simp only [q, r, Tableau.clauseBits, Tableau.labelBits]
    omega
  -- Apply the IKW Easy-Witness Lemma to `(q, r, D)`
  obtain ⟨s, hs⟩ := exists_poly_witness_succinct_of_NEXP_subset_PPolyOn hNEXP D
    hq_pt hr_pt hD_pt hqr
  -- Pick a sufficiently large `m` with `(C m).Nonempty`
  let s_m : ℕ → ℕ := fun m => s.eval (2 * m + 1 + c * (m + 1)) + 2
  have hs_m : PolynomiallyBounded s_m := by
    dsimp only [s_m]
    fun_prop
  have hpref_small : ∀ᶠ m in atTop, 2 * (c * (m + 1)) + 1 < 2 ^ m :=
    (show PolynomiallyBounded (fun m => 2 * (c * (m + 1)) + 1) by fun_prop).eventually_lt_two_pow
  obtain ⟨m, ⟨f₀, hf₀⟩, hsmall, hhard⟩ :=
    (hne.and_eventually (hpref_small.and (isUseful_PPoly_iff.1 huseful s_m hs_m))).exists
  let u : List Bool := delimit (List.replicate m true) ++ adv (2 ^ m)
  have hm_u : mOf u = m := by
    simp only [mOf, u, undelimit_delimit_append, List.length_replicate]
  have hα_u : dropDelimited u = adv (2 ^ m) := by
    simp only [u, dropDelimited_delimit_append]
  have hα_len : (adv (2 ^ m)).length = c * (m + 1) := by
    rw [hadv_len (2 ^ m)]
    dsimp only
    rw [Nat.log_pow one_lt_two]
  have hu_len : u.length = 2 * m + 1 + c * (m + 1) := by
    simp only [u, List.length_append, length_delimit, List.length_replicate, hα_len]
  have hpref_u_le : (prefOf u).length ≤ 2 ^ m := by
    simp only [prefOf, hα_u, length_delimit, hα_len]
    omega
  have hn_u : nTab u = 2 ^ (m + 1) := by
    simp only [nTab, hm_u, max_eq_left_iff]
    exact hpref_u_le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ m))
  -- Completeness: `f₀ ∈ C m` witnesses satisfiability of `D u`
  have hu_sat : (SuccinctVerifier.toCNF (D u)).Satisfiable := by
    rw [@MIP.satisfiable_toCNF_iff_succinctCNF k_tm State hF hDec tm (prefOf u) (nTab u) (TTab u)
      (hn_lt_T u) (hpref_le u) (D u) (Classical.choose_spec (hex_dec u)).2.2,
      @Tableau.satisfiable_succinctCNF_iff k_tm State hF hDec tm (nTab u) (TTab u)
        (hn_lt_T u) (prefOf u) (hpref_le u)]
    let T₀ : List Bool := List.ofFn (MCSP.truthTable m f₀)
    let pad : List Bool := List.replicate (2 ^ m - (prefOf u).length) false
    let y₀ : List Bool := prefOf u ++ pad ++ T₀
    have hT₀_len : T₀.length = 2 ^ m := List.length_ofFn
    have hleft_len : (prefOf u ++ pad).length = 2 ^ m := by
      simp only [List.length_append, pad, List.length_replicate]
      omega
    have hy₀_len : y₀.length = nTab u := by
      simp only [y₀, List.length_append, hleft_len, hT₀_len, hn_u, pow_succ]
      omega
    have hcheck_y₀ : checkWord y₀ = true := by
      have hunf_y₀ : undelimit y₀ = adv (2 ^ m) := by
        simp only [y₀, List.append_assoc, prefOf, hα_u, undelimit_delimit_append]
      have hdrop_y₀ : y₀.drop (y₀.length / 2) = T₀ := by
        have hhalf : y₀.length / 2 = (prefOf u ++ pad).length := by
          rw [hy₀_len, hn_u, hleft_len, pow_succ]
          omega
        simp only [y₀, hhalf, List.drop_left]
      simp only [checkWord, hunf_y₀, hdrop_y₀]
      rw [← hVCA, ← hT₀_len, ← hmem_C]
      exact ofFn_mem_truthTableLanguage.2 (by simpa only [Equiv.symm_apply_apply] using hf₀)
    have hrun := (htm y₀).runFrom_of_le (J := TTab u) (by
      have h1 : C_tm * ((nTab u + 1) ^ d_tm + 1) ≤ TTab u := le_max_left _ _
      simpa only [encBits_apply, hy₀_len] using h1)
    simp only [encBits_apply] at hrun
    refine ⟨y₀, hy₀_len, by simp only [y₀, List.append_assoc, List.prefix_append], ?_⟩
    rw [hrun.2]
    change OutView.ofList [checkWord y₀] = .one true
    rw [hcheck_y₀]
    rfl
  -- Obtain a small witness circuit assignment `σ` for `D u`
  obtain ⟨σ, hσ_sat, hσ_comp⟩ := hs u hu_sat
  have hextract := @extract_input_of_eval_toCNF k_tm State hF hDec tm (prefOf u) (nTab u) (TTab u)
    (hn_lt_T u) (hpref_le u) (D u) (Classical.choose_spec (hex_dec u)).2.2 σ hσ_sat
  dsimp only at hextract
  set y : List Bool :=
    List.ofFn fun i : Fin (nTab u) => σ fun j => (1 + 4 * i.val).testBit j.val
  obtain ⟨hy_len, hpref_y, hout_y⟩ := hextract
  have hrun_y := (htm y).runFrom_of_le (J := TTab u) (by
    have h1 : C_tm * ((nTab u + 1) ^ d_tm + 1) ≤ TTab u := le_max_left _ _
    simpa only [encBits_apply, hy_len] using h1)
  simp only [encBits_apply] at hrun_y
  rw [hrun_y.2] at hout_y
  have hcheck_y : checkWord y = true := by
    cases hcw : checkWord y with
    | true => rfl
    | false =>
      change OutView.ofList [checkWord y] = .one true at hout_y
      rw [hcw] at hout_y
      cases hout_y
  -- Recover the accepted truth table `T = y.drop (2 ^ m)` and its Boolean function `f_T ∈ C m`
  let T : List Bool := y.drop (2 ^ m)
  have hT_len : T.length = 2 ^ m := by
    simp only [T, List.length_drop, hy_len, hn_u, pow_succ]
    omega
  have hunf_y : undelimit y = adv (2 ^ m) := by
    obtain ⟨rest, hrest⟩ := hpref_y
    dsimp only [prefOf] at hrest
    rw [← hrest, hα_u, undelimit_delimit_append]
  have hhalf_y : y.length / 2 = 2 ^ m := by
    rw [hy_len, hn_u, pow_succ]
    omega
  have hVC_T : V_C (adv T.length, T) = true := by
    rw [hT_len, ← hunf_y]
    simpa only [checkWord, hhalf_y, T] using hcheck_y
  have hT_mem : T ∈ truthTableLanguage C := (hmem_C T).2 ((hVCA _).2 hVC_T)
  let f_T : BooleanFunction m :=
    (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT_len.symm))
  have hf_T_mem : f_T ∈ C m := by
    obtain ⟨m', hm', hf'⟩ := hT_mem
    obtain rfl : m' = m := Nat.pow_right_injective le_rfl (hm'.symm.trans hT_len)
    exact hf'
  -- Express `f_T` as a pure coordinate substitution of `σ`
  let ρ : Fin (r u) → Fin m ⊕ Bool := fun j =>
    if hj0 : j.val = 0 then .inr true
    else if hj1 : j.val = 1 then .inr false
    else if hj : j.val < m + 2 then .inl ⟨j.val - 2, by omega⟩
    else if j.val = m + 2 then .inr true
    else .inr false
  have hf_T_eq : f_T = fun z => σ (substitute ρ z) := by
    funext z
    simp only [f_T, truthTable_symm_apply, T, List.getElem_drop, y, List.getElem_ofFn]
    congr 1
    funext j
    rw [testBit_inputLabel_two_pow_add (BitString.equivFin m z).isLt j.val]
    dsimp only [substitute, ρ]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, ↓reduceDIte, Sum.elim_inr, id_eq]
    · simp only [hj0, ↓reduceIte, ↓reduceDIte]
      by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceIte, ↓reduceDIte, Sum.elim_inr, id_eq]
      · simp only [hj1, ↓reduceIte, ↓reduceDIte]
        by_cases hjm : j.val < m + 2
        · simp only [hjm, ↓reduceDIte, ↓reduceIte, Sum.elim_inl]
          exact BitString.testBit_equivFin z ⟨j.val - 2, by omega⟩
        · simp only [hjm, ↓reduceDIte, ↓reduceIte]
          split_ifs <;> rfl
  have hf_T_comp : complexity interpretation (single f_T) ≤ s_m m := by
    calc complexity interpretation (single f_T)
        = complexity interpretation (single fun z => σ (substitute ρ z)) := by rw [hf_T_eq]
      _ ≤ complexity interpretation (single σ) + 2 := complexity_substitute_le ρ σ
      _ ≤ s.eval u.length + 2 := Nat.add_le_add_right hσ_comp 2
      _ = s_m m := by rw [hu_len]
  exact (hhard f_T hf_T_mem).not_ge hf_T_comp

end Converse

/-! ### 4. Headline equivalence and necessity of avoiding largeness -/

/-- **Williams's characterization of `NEXP ⊄ P/poly` via constructive useful properties**
[Williams2016, Theorem 1.1] (instantiated at De Morgan `P/poly`):
`NEXP` escapes `P/poly` if and only if there exists an infinitely-often nonempty property
`C : ∀ n, Set (BooleanFunction n)` that is useful against `P/poly` and `P/O(log N)`-constructive
(decided in polynomial time in the truth-table length `N = 2 ^ n` with `c (⌊log₂ N⌋ + 1)` bits of
advice). -/
theorem not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log :
    ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits) ↔
      ∃ C : ∀ n, Set (BooleanFunction n),
        (∃ᶠ n in atTop, (C n).Nonempty) ∧
        IsUseful PPoly C ∧
        ∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
          Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1)) :=
  ⟨exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn,
    fun ⟨_, hne, huseful, _, hcons⟩ =>
      not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log hne huseful hcons⟩

/-- **Necessity of avoiding largeness** (keyed-family form, combining [Williams2016] with
[RazborovRudich1997]): if an exponentially secure keyed family of polynomial-size Boolean functions
exists, then no `P/O(log N)`-constructive property useful against `P/poly` is large (or
`P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log
    {Key : ℕ → Type*} [∀ n, Fintype (Key n)] [∀ n, Nonempty (Key n)]
    {F : ∀ n, Key n → BooleanFunction n} {s : ℕ → ℕ}
    (hs : PolynomiallyBounded s)
    (hF : ∀ n key, complexity interpretation (single (F n key)) ≤ s n)
    (hsecure : Crypto.PRG.IsExponentiallySecure F)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C := by
  have hppoly : truthTableLanguage C ∈ PPoly :=
    PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons
  refine ⟨fun hlarge => ?_, fun hnat => not_isUseful_PPoly_of_isNatural hs hF hsecure hnat huseful⟩
  exact not_isUseful_PPoly_of_isNatural hs hF hsecure ⟨C, fun _ => le_rfl, hlarge, hppoly⟩ huseful

/-- **Necessity of avoiding largeness** (PRG form, combining [Williams2016] with
[RazborovRudich1997] and [GGM1986]): if a subexponentially secure family of length-doubling
generators of polynomial circuit size exists (`Crypto.PRG.IsSubexponentiallySecure G d`;
non-vacuous only for `2 ≤ d`, since `d ≤ 1` is unsatisfiable by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), then no `P/O(log N)`-constructive property
useful against `P/poly` is large (or `P/poly`-natural). -/
theorem not_isLarge_of_useful_PWithAdvice_log_of_generator
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    {C : ∀ n, Set (BooleanFunction n)} (huseful : IsUseful PPoly C) {c : ℕ}
    (hcons : (truthTableLanguage C : Set (List Bool)) ∈
      Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) :
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C := by
  have hppoly : truthTableLanguage C ∈ PPoly :=
    PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons
  refine ⟨fun hlarge => ?_,
    fun hnat => not_isUseful_PPoly_of_isNatural_of_generator hsize hG hnat huseful⟩
  exact not_isUseful_PPoly_of_isNatural_of_generator hsize hG
    ⟨C, fun _ => le_rfl, hlarge, hppoly⟩ huseful

/-- **Constructivity and usefulness hold while largeness must fail**: under `NEXP ⊄ P/poly` and a
subexponentially secure polynomial-size length-doubling PRG
(`Crypto.PRG.IsSubexponentiallySecure G d`; non-vacuous only for `2 ≤ d` by
`Crypto.PRG.not_isSubexponentiallySecure_of_le_one`), there exists an infinitely-often nonempty
property `C` that is useful against `P/poly` and `P/O(log N)`-constructive (hence
`P/poly`-constructive), yet fails `IsLarge` and `IsNatural PPoly` [Williams2016],
[RazborovRudich1997]. -/
theorem exists_useful_constructive_not_isLarge_of_not_NEXP_subset_PPolyOn
    {G : ∀ k, Crypto.PRG.Generator (BitString k) (BitString (2 * k))} {d : ℕ}
    (hsize : PolynomiallyBounded fun k => complexity interpretation ⇑(G k))
    (hG : Crypto.PRG.IsSubexponentiallySecure G d)
    (hNEXP : ¬ (Complexity.NEXP encBits ⊆ PPolyOn encBits)) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      (∃ᶠ n in atTop, (C n).Nonempty) ∧
      IsUseful PPoly C ∧
      (∃ c : ℕ, (truthTableLanguage C : Set (List Bool)) ∈
        Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))) ∧
      truthTableLanguage C ∈ PPoly ∧
      ¬ IsLarge C ∧
      ¬ IsNatural PPoly C := by
  obtain ⟨C, hne, huseful, c, hcons⟩ :=
    exists_useful_PWithAdvice_log_of_not_NEXP_subset_PPolyOn hNEXP
  have hppoly : truthTableLanguage C ∈ PPoly :=
    PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons
  obtain ⟨hnotLarge, hnotNat⟩ :=
    not_isLarge_of_useful_PWithAdvice_log_of_generator hsize hG huseful hcons
  exact ⟨C, hne, huseful, ⟨c, hcons⟩, hppoly, hnotLarge, hnotNat⟩

end Cslib.Circuits.Boolean
