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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Constructivity is unavoidable for `NEXP` lower bounds (Williams 2013/2016)

In the Razborov–Rudich natural proofs framework [RazborovRudich1997], a combinatorial property
`C : ∀ n, Set (BooleanFunction n)` is *natural* against `P/poly` when it satisfies three
conditions: **usefulness** (`NaturalProof.IsUseful PPoly C`), **constructivity** (its truth-table
language `truthTableLanguage C` is efficiently decidable in the truth-table length `N = 2 ^ n`),
and **largeness** (`NaturalProof.IsLarge C`, holding for at least a `2 ^ (-O(n))` fraction of all
`2 ^ 2 ^ n` Boolean functions on `n` inputs).

Ryan Williams [Williams2016] (Theorem 1.1; STOC 2013; arXiv:1212.1891v3, pp. 2, 11, 16) proved that
for typical nonuniform circuit classes—here instantiated at De Morgan `P/poly`—**constructivity and
usefulness are unavoidable** for `NEXP` circuit lower bounds:

$$\mathsf{NEXP} \not\subseteq \mathsf{P/poly} \iff
  \exists C,\ (\exists^\infty n,\ (C\ n).\mathrm{Nonempty}) \;\wedge\;
  \mathrm{IsUseful}\ \mathsf{PPoly}\ C \;\wedge\;
  \exists c,\ \mathrm{truthTableLanguage}\ C \in
    \mathsf{P}/(c \cdot (\lfloor \log_2 N \rfloor + 1)).$$

Here `N = 2 ^ n` is the length of a truth table on `n` variables, so `O(log N) = O(n)` bits of
advice are supplied per input length (`Cslib.Complexity.PWithAdvice`), which lies strictly inside
`P/poly` (`PWithAdvice_subset_PPoly`). Allowing `poly(N) = 2 ^ O(n)` bits of advice
(`P/poly`-constructivity without largeness) would make the right-hand side unconditionally true by
hardwiring a single Shannon-hard truth table per length.

Combined with the Razborov–Rudich natural proofs barrier (`not_isUseful_PPoly_of_isNatural`,
`not_isUseful_PPoly_of_isNatural_of_generator`), this shows that **largeness** is the property
that must be avoided under standard cryptographic assumptions: whenever exponentially secure
polynomial-size keyed function families (or subexponentially secure polynomial-size
length-doubling pseudorandom generators) exist, every `P/O(log N)`-constructive property useful
against `P/poly` fails `IsLarge` and `IsNatural PPoly`.

## Model and scope notes

* Circuit size counts all De Morgan gates (`AND`, `OR`, `NOT`, and constants), matching
  `Cslib.Circuits.Boolean.PPoly` and `Cslib.Circuits.Boolean.NaturalProof`.
* Uniform time is native binary multi-tape Turing machine polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) with exact advice length
  `Cslib.Complexity.PWithAdvice (fun N => c * (Nat.log 2 N + 1))`.
* **Usefulness convention (`a.e.` vs. `i.o.`):** [Williams2016, arXiv:1212.1891v3, p. 2] states
  usefulness in the infinitely-often form (`∀ k, ∃ᶠ n, (C n).Nonempty ∧ ∀ g ∈ SIZE(n^k), g ∉ C n`)
  and notes the almost-everywhere convention in Footnote 10 (p. 9). This formalization follows
  `NaturalProof.IsUseful` (`∀ L ∈ PPoly, ∀ᶠ n, L.slice n ∉ C n`, i.e., `a.e.`-exclusion) paired
  with `∃ᶠ n, (C n).Nonempty` (cf.
  `CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible`). For the existential `↔`
  characterization (`not_NEXP_subset_PPolyOn_iff_exists_useful_PWithAdvice_log`) both conventions
  are equivalent because the forward direction constructs an `a.e.`-useful property; the standalone
  converse `not_NEXP_subset_PPolyOn_of_useful_PWithAdvice_log` takes the stronger `a.e.`-exclusion
  hypothesis `IsUseful PPoly C`.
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
  conversely, any infinitely-often nonempty, `P/O(log N)`-constructive property with
  `IsUseful PPoly C` (`a.e.`-exclusion) implies `NEXP ⊄ P/poly`.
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

/-! ### Shared truth-table, usefulness, and succinct-tableau helpers -/

/-- On truth tables of length `2 ^ m`, `MCSP.tableFunction` agrees with the inverse of
`MCSP.truthTable`. -/
private theorem tableFunction_eq_truthTable_symm {m : ℕ} {T : List Bool} (hT : T.length = 2 ^ m) :
    MCSP.tableFunction m T =
      (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) := by
  have hof : List.ofFn (MCSP.truthTable m
      ((MCSP.truthTable m).symm fun i => T[i.val]'(i.isLt.trans_eq hT.symm))) = T :=
    List.ext_getElem (by simp [hT]) fun i _ _ => by simp
  exact (congrArg (MCSP.tableFunction m) hof.symm).trans (MCSP.tableFunction_ofFn_truthTable m _)

private theorem isUseful_PPoly_of_strictMono_pow_lt {C : ∀ n, Set (BooleanFunction n)}
    {seq : ℕ → ℕ} (hmono : StrictMono seq)
    (hsupp : ∀ n, (C n).Nonempty → ∃ d, n = seq d)
    (hhard : ∀ d, ∀ f ∈ C (seq d), seq d ^ d < complexity interpretation (single f)) :
    IsUseful PPoly C := by
  refine isUseful_PPoly_iff.2 fun s hs => ?_
  obtain ⟨a, k, hsle⟩ := polynomiallyBounded_iff_le.mp hs
  refine (eventually_ge_atTop (max (seq (2 * k + 2)) (max a 2))).mono fun n hn f hf => ?_
  obtain ⟨d, rfl⟩ := hsupp n ⟨f, hf⟩
  have hna : a ≤ seq d := (le_max_left a 2).trans ((le_max_right _ _).trans hn)
  have hn2 : 2 ≤ seq d := (le_max_right a 2).trans ((le_max_right _ _).trans hn)
  have hd : 2 * k + 2 ≤ d := hmono.le_iff_le.1 ((le_max_left _ _).trans hn)
  refine lt_of_le_of_lt ?_ (hhard d f hf)
  calc s (seq d) ≤ a * (seq d + 1) ^ k := hsle (seq d)
    _ ≤ seq d * (2 * seq d) ^ k := Nat.mul_le_mul hna (Nat.pow_le_pow_left (by omega) k)
    _ = 2 ^ k * seq d ^ (k + 1) := by ring
    _ ≤ seq d ^ k * seq d ^ (k + 1) := by gcongr
    _ = seq d ^ (2 * k + 1) := by rw [← pow_add, two_mul, add_assoc]
    _ ≤ seq d ^ d := Nat.pow_le_pow_right (by omega) (by omega)

/-- Any property holding for at most one Boolean function at every input length fails `IsLarge`. -/
theorem not_isLarge_of_ncard_le_one {C : ∀ n, Set (BooleanFunction n)}
    (hcard : ∀ n, (C n).ncard ≤ 1) : ¬ IsLarge C := by
  rintro ⟨c, hc⟩
  obtain ⟨n, hlarge, hlt⟩ :=
    (hc.and (show PolynomiallyBounded (fun n => c * n) by fun_prop).eventually_lt_two_pow).exists
  exact (Nat.pow_lt_pow_right one_lt_two hlt).not_ge
    (hlarge.trans ((Nat.mul_le_mul_left _ (hcard n)).trans_eq (Nat.mul_one _)))

/-- A thinned singleton property along any schedule `nSeq : ℕ → ℕ` has at most one function at
every input length, so it is not large. -/
theorem not_isLarge_singletonSchedule (L : Language Bool) (nSeq : ℕ → ℕ) :
    ¬ IsLarge (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :=
  not_isLarge_of_ncard_le_one fun n =>
    (Set.ncard_le_ncard (s := {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n})
      (t := {L.slice n}) fun _ h => h.2).trans_eq (Set.ncard_singleton _)

/-- For any language `L ∈ E` and schedule `nSeq : ℕ → ℕ`, the thinned singleton property
`{f | (∃ d, n = nSeq d) ∧ f = L.slice n}` is decided in `P/1` (one advice bit flagging
`N = 2 ^ nSeq d`, scanning all `2 ^ m = N` inputs in time `N · 2 ^ O(m) = poly(N)`). -/
theorem truthTableLanguage_singletonSchedule_mem_PWithAdvice_one
    {L : Language Bool} (hL_E : (L : Set (List Bool)) ∈ Complexity.E encBits)
    (nSeq : ℕ → ℕ) :
    (truthTableLanguage (fun n => {f : BooleanFunction n | (∃ d, n = nSeq d) ∧ f = L.slice n}) :
      Set (List Bool)) ∈ Complexity.PWithAdvice (fun _ => 1) := by
  classical
  let C : ∀ n, Set (BooleanFunction n) := fun n => {f | (∃ d, n = nSeq d) ∧ f = L.slice n}
  obtain ⟨k_L, hk_L⟩ := mem_E_iff.mp hL_E
  obtain ⟨g, hg_iff, hgO⟩ := exists_computableInO_of_mem_DTIME hk_L
  let adv : ℕ → List Bool := fun N => [decide (∃ m, N = 2 ^ m ∧ L.slice m ∈ C m)]
  let decider : List Bool × List Bool → Bool := fun p =>
    let m := Nat.log 2 p.2.length
    decide (p.1 = [true]) && decide (p.2.length = 2 ^ m) &&
      (BitString.enumList m).all fun z => decide (MCSP.tableValue p.2 z = g (z.take m))
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := by
    let encP := encProd encBits encBits
    have hm : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
        encP encUnary := by polytime
    have hTlen (p : List Bool × List Bool) : 2 ^ Nat.log 2 p.2.length ≤ (encP p).length + 1 :=
      ((Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ _))).trans
        (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))).trans (by enc_len [encP])
    have _ : ComputableInPolyTime
        (fun p : List Bool × List Bool => BitString.enumList (Nat.log 2 p.2.length))
        encP (encList encBits) :=
      bitsEnumList_of_polyBounded hm ⟨fun len => len + 1, by fun_prop, hTlen⟩
    have _ : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × List Bool => g (q.2.take (Nat.log 2 q.1.2.length)))
        (encProd encP encBits) encBool :=
      ComputableInOWithOutput.computableInPolyTime_take
        (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k_L h)) hgO hm
        ⟨fun len => (len + 1) ^ k_L, by fun_prop, fun p => by
          dsimp only
          rw [Nat.mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (hTlen p) k_L⟩
    polytime [decider]
  refine ⟨adv, fun _ => rfl, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩,
    fun T => ?_⟩
  have hiff {m : ℕ} (hlen : T.length = 2 ^ m) :
      ((MCSP.truthTable m).symm fun i => T[i.val]'(i.isLt.trans_eq hlen.symm)) = L.slice m ↔
        ∀ z ∈ BitString.enumList m, MCSP.tableValue T z = g (z.take m) := by
    rw [← tableFunction_eq_truthTable_symm hlen, funext_iff]
    exact ⟨fun h z hz => by
        have hzlen := BitString.mem_enumList.mp hz
        rw [List.take_of_length_le hzlen.le, ← BitString.ofFn_ofList hzlen]
        exact (h _).trans (Bool.eq_iff_iff.2 (Language.slice_eq_true_iff.trans (hg_iff _))),
      fun h y => (List.take_of_length_le (show (List.ofFn y).length ≤ m by simp) ▸
        h (List.ofFn y) (BitString.mem_enumList.2 List.length_ofFn)).trans
          (Bool.eq_iff_iff.2 ((hg_iff _).symm.trans Language.slice_eq_true_iff.symm))⟩
  change T ∈ truthTableLanguage C ↔ decider (adv T.length, T) = true
  simp only [decider, adv, Bool.and_eq_true, decide_eq_true_eq, List.cons.injEq, and_true,
    List.all_eq_true]
  exact ⟨fun ⟨m, hlen, hm, hf⟩ => ⟨⟨⟨m, hlen, hm, rfl⟩, by rw [hlen, Nat.log_pow one_lt_two]⟩,
      by simpa only [hlen, Nat.log_pow one_lt_two] using (hiff hlen).1 hf⟩,
    fun ⟨⟨⟨m, hlen, hmC⟩, _⟩, hall⟩ => ⟨m, hlen,
      ((hiff hlen).2 (by simpa only [hlen, Nat.log_pow one_lt_two] using hall)).symm ▸ hmC⟩⟩

private theorem polyBounded_log_advice (c : ℕ) :
    PolynomiallyBounded (fun N => c * (Nat.log 2 N + 1)) :=
  PolynomiallyBounded.mono_of_le (g := fun N => c * (N + 1)) (by fun_prop) fun N =>
    Nat.mul_le_mul_left c (Nat.add_le_add_right (Nat.log_le_self 2 N) 1)

/-- Shared uniform succinct tableau decoder builder: given a multi-tape machine `tm` and
polynomial-time prefix/length/time functions `(pref, nTab, TTab)`, constructs the decoder circuit
family `D u` with polynomial-time `clauseBits`, `labelBits`, and `code` certificates together with
the `clauseAt` decoding specification and `SuccinctCNF` satisfiability equivalence. -/
private theorem exists_succinctTableauDecoder {k : ℕ} {State : Type} [Fintype State]
    [DecidableEq State] (tm : MultiTapeTM k Bool State)
    {pref : List Bool → List Bool} {nTab TTab : List Bool → ℕ}
    (hpref_pt : ComputableInPolyTime pref encBits encBits)
    (hn_pt : ComputableInPolyTime nTab encBits encNat)
    (hT_pt : ComputableInPolyTime TTab encBits encNat)
    (hpref_le : ∀ u, (pref u).length ≤ nTab u) (hn_lt_T : ∀ u, nTab u < 2 * TTab u) :
    ∃ D : ∀ u, Circuit signature (Tableau.clauseBits k State (TTab u))
        (3 * (Tableau.labelBits k State (TTab u) + 1)),
      ComputableInPolyTime (fun u => Tableau.clauseBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => Tableau.labelBits k State (TTab u)) encBits encUnary ∧
      ComputableInPolyTime (fun u => (D u).code) encBits encCode ∧
      (∀ u idx, idx < 2 ^ Tableau.clauseBits k State (TTab u) →
        List.ofFn ((D u).eval interpretation fun i => idx.testBit i) =
          (Tableau.clauseAt tm (pref u) (nTab u) (TTab u) idx).flatMap
            (Tableau.Decoder.litBits (Tableau.labelBits k State (TTab u)))) ∧
      ∀ u, (SuccinctVerifier.toCNF (D u)).Satisfiable ↔
        (Tableau.succinctCNF tm (pref u) (nTab u) (TTab u)).Satisfiable := by
  have hex (u : List Bool) :=
    Tableau.Decoder.exists_decoder tm (pref u) (hn_lt_T u) (hpref_le u)
  refine ⟨fun u => Classical.choose (hex u),
    by polytime [Tableau.clauseBits, Tableau.colBits, Tableau.timeBits],
    by polytime [Tableau.labelBits, Tableau.colBits, Tableau.timeBits],
    ((MIP.computableInPolyTime_decoderCode tm).comp
      (hpref_pt.prod (hn_pt.prod hT_pt))).of_enc_eq fun u =>
        congrArg encCode (Classical.choose_spec (hex u)).1,
    fun u => (Classical.choose_spec (hex u)).2.2,
    fun u => MIP.satisfiable_toCNF_iff_succinctCNF tm (hn_lt_T u) (hpref_le u) _
      (Classical.choose_spec (hex u)).2.2⟩

/-! ### 1. Forward direction, Case 1: `EXP ⊄ P/poly` yields a `P/1`-constructive property -/

section ExpBranch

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
  have hL_not : (BoundedHalting : Language Bool) ∉ PPoly := fun h =>
    hEXP fun _ hA => (BoundedHalting.polyTimeHard_EXP _ _ hA).mem_PPolyOn
      (mem_PPolyOn_encBits_iff.2 h)
  have hex (d M : ℕ) : ∃ n, M ≤ n ∧
      n ^ d < complexity interpretation (single (Language.slice BoundedHalting n)) := by
    by_contra! hall
    let B : ℕ := (Finset.range M).sup fun m => 2 ^ m * (2 * m + 3) + 1
    exact hL_not <| PolynomiallyBounded.mono_of_le (g := fun n => B + n ^ d) (by fun_prop) fun n =>
      if hn : M ≤ n then (hall n hn).trans (Nat.le_add_left _ _)
      else ((complexity_le_two_pow_mul_add_one (Language.slice BoundedHalting n)).trans
        (Finset.le_sup (f := fun m => 2 ^ m * (2 * m + 3) + 1)
          (Finset.mem_range.2 (Nat.lt_of_not_ge hn)))).trans (Nat.le_add_right _ _)
  let nSeq : ℕ → ℕ := Nat.rec (hex 0 0).choose fun d prev => (hex (d + 1) (prev + 1)).choose
  have hnSeq_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun d =>
    Nat.lt_of_succ_le (hex (d + 1) (nSeq d + 1)).choose_spec.1
  exact ⟨fun n => {f | (∃ d, n = nSeq d) ∧ f = Language.slice BoundedHalting n},
    frequently_atTop.2 fun N => ⟨nSeq N, hnSeq_mono.id_le N, _, ⟨N, rfl⟩, rfl⟩,
    isUseful_PPoly_of_strictMono_pow_lt hnSeq_mono (fun _ ⟨_, h, _⟩ => h)
      (fun d _ ⟨_, hf⟩ => hf ▸ by cases d <;> exact (hex _ _).choose_spec.2),
    truthTableLanguage_singletonSchedule_mem_PWithAdvice_one BoundedHalting.mem_E nSeq,
    not_isLarge_singletonSchedule BoundedHalting nSeq⟩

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
    restrictPad r (extendPad h f) = f :=
  funext fun y => by simp only [restrictPad, extendPad, Fin.val_castLE, Fin.is_lt, ↓reduceDIte,
    Fin.eta]

/-- Restricting a Boolean function by padding trailing bits with `false` adds at most `2` De Morgan
gates. -/
private theorem complexity_restrictPad_le (r : ℕ) {m : ℕ} (f : BooleanFunction m) :
    complexity interpretation (single (restrictPad r f)) ≤
      complexity interpretation (single f) + 2 := by
  let ρ : Fin m → Fin r ⊕ Bool := fun i =>
    if hi : i.val < r then .inl ⟨i.val, hi⟩ else .inr false
  exact (funext fun y => congrArg f <| funext fun i => by
      dsimp only [substitute, ρ]
      split_ifs <;> rfl :
    restrictPad r f = fun y => f (substitute ρ y)) ▸ complexity_substitute_le ρ f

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
  rw [SuccinctVerifier.eval_clause_eq_true_iff, clauseSatPad, evalCircuitOutputs_code]
  set out := D.eval interpretation idx
  have hlit (j : Fin 3) :
      (MCSP.tableValue T (((List.ofFn out).drop (j.val * (r + 1))).take r ++
          List.replicate (m - r) false) ==
        (List.ofFn out).getD (j.val * (r + 1) + r) false) = true ↔
        restrictPad r (MCSP.tableFunction m T) (fun i => out (SuccinctVerifier.addressWire r j i)) =
          out (SuccinctVerifier.signWire r j) := by
    rw [beq_iff_eq]
    have htake : (((List.ofFn out).drop (j.val * (r + 1))).take r).length = r := by
      have := Nat.mul_le_mul_right (r + 1) j.isLt
      simp only [List.length_take, List.length_drop, List.length_ofFn, Nat.succ_mul] at this ⊢
      omega
    have haddr : ((List.ofFn out).drop (j.val * (r + 1))).take r ++ List.replicate (m - r) false =
        List.ofFn fun i : Fin m =>
          if hi : i.val < r then out (SuccinctVerifier.addressWire r j ⟨i.val, hi⟩) else false :=
      List.ext_getElem (by
          rw [List.length_append, htake, List.length_replicate, List.length_ofFn,
            Nat.add_sub_of_le hrm])
        fun k _ h₂ => by
          simp only [List.length_ofFn] at h₂
          by_cases hk : k < r
          · simp only [List.getElem_append_left (htake.symm ▸ hk), List.getElem_take,
              List.getElem_drop, List.getElem_ofFn, hk, ↓reduceDIte, SuccinctVerifier.addressWire]
          · simp only [List.getElem_append_right (htake.symm ▸ not_lt.1 hk), List.getElem_replicate,
              List.getElem_ofFn, hk, ↓reduceDIte]
    rw [haddr, show (List.ofFn out).getD (j.val * (r + 1) + r) false =
        out (SuccinctVerifier.signWire r j) by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show j.val * (r + 1) + r < 3 * (r + 1) from (SuccinctVerifier.signWire r j).isLt,
        ↓reduceDIte, Option.getD_some, SuccinctVerifier.signWire]]
    rfl
  rw [Bool.or_eq_true, Bool.or_eq_true, hlit ⟨0, by decide⟩, hlit ⟨1, by decide⟩,
    hlit ⟨2, by decide⟩]
  exact ⟨fun h => by
      rcases h with (h | h) | h <;> first | exact ⟨0, h⟩ | exact ⟨1, h⟩ | exact ⟨2, h⟩,
    fun ⟨j, h⟩ => match j with | 0 => .inl (.inl h) | 1 => .inl (.inr h) | 2 => .inr h⟩

private theorem all_clauseSatPad_iff {q r m : ℕ} (hrm : r ≤ m)
    (D : Circuit signature q (3 * (r + 1))) (T : List Bool) :
    (BitString.enumList q).all (clauseSatPad D.code r m T) = true ↔
      (SuccinctVerifier.toCNF D).eval (restrictPad r (MCSP.tableFunction m T)) = true := by
  rw [SuccinctVerifier.eval_toCNF_eq_true_iff, List.all_eq_true]
  exact ⟨fun h idx => (clauseSatPad_ofFn_iff hrm D T idx).1
      (h _ (BitString.mem_enumList.2 List.length_ofFn)),
    fun h z hz => BitString.ofFn_ofList (BitString.mem_enumList.1 hz) ▸
      (clauseSatPad_ofFn_iff hrm D T _).2 (h _)⟩

/-- Shared polynomial-time certificate for checking all clauses of a decoded succinct 3-CNF against
a padded truth table `p.2` when clause indices are capped at `Nat.log 2 p.2.length + 2`. -/
private theorem computableInPolyTime_all_clauseSatPad
    {x : List Bool × List Bool → List Bool} {q r m : List Bool → ℕ}
    {D : ∀ u, Circuit signature (q u) (3 * (r u + 1))}
    (hx : ComputableInPolyTime x (encProd encBits encBits) encBits)
    (hq : ComputableInPolyTime q encBits encUnary)
    (hr : ComputableInPolyTime r encBits encUnary)
    (hm : ComputableInPolyTime m encBits encUnary)
    (hD : ComputableInPolyTime (fun u => (D u).code) encBits encCode) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (BitString.enumList (min (q (x p)) (Nat.log 2 p.2.length + 2))).all
          (clauseSatPad (D (x p)).code (r (x p)) (m (x p)) p.2))
      (encProd encBits encBits) encBool := by
  have _ : ComputableInPolyTime (fun q_in : (List Bool × List Bool) × List Bool =>
      (D (x q_in.1)).code) (encProd (encProd encBits encBits) encBits) encCode := by polytime
  refine allWithInput (bitsEnumList_of_polyBounded (by polytime)
    ⟨fun L => 4 * (L + 1), by fun_prop, fun p => ?_⟩) (by polytime [clauseSatPad])
  dsimp only
  have hTle : p.2.length ≤ (encProd encBits encBits p).length := by enc_len
  have hlog := (Nat.pow_le_pow_right two_pos (Nat.log_mono_right (Nat.le_succ p.2.length))).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))
  have hmin := (Nat.pow_le_pow_right two_pos
    (min_le_right (q (x p)) (Nat.log 2 p.2.length + 2))).trans_eq (pow_add 2 _ 2)
  omega

/-- **Meyer's small-witness failure for succinct 3-CNF `NEXP` verifiers**
([Williams2016, Section 3]): under `EXP ⊆ P/poly`, any language `A ∉ P/poly` with a uniform
polynomial-time succinct 3-CNF decoder `(q, r, D)` has a strictly increasing sequence of instances
`xSeq d ∈ A` whose padded satisfying witnesses
`f : BooleanFunction (max (r (xSeq d)) (xSeq d).length)` require circuit complexity exceeding
`max (r (xSeq d)) (xSeq d).length ^ d`. -/
private theorem exists_hard_witness_of_EXP_subset_PPolyOn
    (hEXP : Complexity.EXP encBits ⊆ PPolyOn encBits)
    {A : Set (List Bool)} (hA_not : A ∉ PPolyOn encBits)
    {q r : List Bool → ℕ} (D : ∀ x, Circuit signature (q x) (3 * (r x + 1)))
    (hq_pt : ComputableInPolyTime q encBits encUnary)
    (hr_pt : ComputableInPolyTime r encBits encUnary)
    (hD_pt : ComputableInPolyTime (fun x => (D x).code) encBits encCode)
    (hA_sat : ∀ x, x ∈ A ↔ (SuccinctVerifier.toCNF (D x)).Satisfiable) :
    ∃ xSeq : ℕ → List Bool,
      StrictMono (fun d => max (r (xSeq d)) (xSeq d).length) ∧
      ∀ d, xSeq d ∈ A ∧ ∀ f : BooleanFunction (max (r (xSeq d)) (xSeq d).length),
        (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true →
          max (r (xSeq d)) (xSeq d).length ^ d < complexity interpretation (single f) := by
  classical
  have hstep (d M : ℕ) :
      ∃ x ∈ A, M ≤ max (r x) x.length ∧ ∀ f : BooleanFunction (max (r x) x.length),
      (SuccinctVerifier.toCNF (D x)).eval (restrictPad (r x) f) = true →
        max (r x) x.length ^ d < complexity interpretation (single f) := by
    by_contra! hall
    obtain ⟨c_r, d_r, hcr⟩ := (unary_max' hr_pt length_bits).polyBounded.exists_le
    let s_poly : Polynomial ℕ :=
      (Polynomial.C c_r * (Polynomial.X + 1) ^ d_r) ^ d + Polynomial.C (2 ^ M * (2 * M + 3) + 3)
    have hA_eq :
        A = AlgorithmsToLowerBounds.smallWitnessLanguage D (fun x => s_poly.eval x.length) :=
      Set.ext fun x => ⟨fun hxA => by
        have hs_eq : s_poly.eval x.length =
            (c_r * (x.length + 1) ^ d_r) ^ d + (2 ^ M * (2 * M + 3) + 3) := by
          simp [s_poly]
        obtain ⟨f₀, hf₀, hcomp⟩ : ∃ f₀ : BooleanFunction (r x),
            (SuccinctVerifier.toCNF (D x)).eval f₀ = true ∧
            complexity interpretation (single f₀) ≤ s_poly.eval x.length := by
          by_cases hM : M ≤ max (r x) x.length
          · obtain ⟨f, hf, hle⟩ := hall x hxA hM
            exact ⟨restrictPad (r x) f, hf, by
              have := complexity_restrictPad_le (r x) f
              have := Nat.pow_le_pow_left (by simpa only [encBits_apply] using hcr x) d
              omega⟩
          · obtain ⟨f₀, hf₀⟩ := (hA_sat x).1 hxA
            have hrx : r x < M := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_not_ge hM)
            have := (complexity_le_two_pow_mul_add_one f₀).trans
              (show _ ≤ 2 ^ M * (2 * M + 3) + 1 by gcongr)
            exact ⟨f₀, hf₀, by omega⟩
        obtain ⟨W, hWc, hWs⟩ := complexity_le_iff.1 hcomp
        exact ⟨W, hWs, (funext (Circuit.computes_single_iff.1 hWc)).symm ▸ hf₀⟩,
      fun ⟨_, _, hW⟩ => (hA_sat x).2 ⟨_, hW⟩⟩
    exact hA_not (hEXP ((EXP_eq_SigmaP_two_of_EXP_subset_PPoly fun _ hL =>
      mem_PPolyOn_encBits_iff.1 (hEXP hL)).symm ▸
        (hA_eq ▸ smallWitnessLanguage_mem_SigmaP_two hq_pt hr_pt (by polytime) hD_pt)))
  let xSeq : ℕ → List Bool := Nat.rec (hstep 0 0).choose fun d prev =>
    (hstep (d + 1) (max (r prev) prev.length + 1)).choose
  refine ⟨xSeq, strictMono_nat_of_lt_succ fun d =>
    Nat.lt_of_succ_le (hstep (d + 1) (max (r (xSeq d)) (xSeq d).length + 1)).choose_spec.2.1,
    fun d => ?_⟩
  cases d <;> exact (hstep _ _).choose_spec.elim fun h1 h2 => ⟨h1, h2.2⟩

/-- **`NEXP ⊄ P/poly` yields a `P/O(log N)`-constructive property useful against `P/poly`**
(forward direction of [Williams2016, Theorem 1.1] for `P/poly`, establishing the stronger
`NaturalProof.IsUseful` `a.e.`-exclusion convention of Footnote 10).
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
  case neg =>
    obtain ⟨C, hne, huseful, hcons, -⟩ :=
      exists_useful_PWithAdvice_one_of_not_EXP_subset_PPolyOn hEXP
    exact ⟨C, hne, huseful, 1, PWithAdvice.mono (by polytime) (fun _ => by omega) hcons⟩
  obtain ⟨A, hA_nexp, hA_not⟩ := Set.not_subset.1 hNEXP
  obtain ⟨k, State, hF, hDec, tm, n_tab, T_tab, hn_pt, hT_pt, -, hmem⟩ :=
    MIP.exists_succinctCNF_of_mem_NEXP hA_nexp
  obtain ⟨D, hq_pt, hr_pt, hD_pt, -, hD_sat⟩ := @exists_succinctTableauDecoder k State hF hDec tm
    delimit n_tab T_tab (by polytime) hn_pt hT_pt (fun x => (hmem x).1) (fun x => (hmem x).2.1)
  let r (x : List Bool) := @Tableau.labelBits k State hF (T_tab x)
  let r' (x : List Bool) := max (r x) x.length
  have hr'_pt : ComputableInPolyTime r' encBits encUnary := unary_max' hr_pt length_bits
  obtain ⟨xSeq, hxSeq_mono, hxSeq_spec⟩ := exists_hard_witness_of_EXP_subset_PPolyOn hEXP hA_not D
    hq_pt hr_pt hD_pt fun x => (hmem x).2.2.trans (hD_sat x).symm
  let C m : Set (BooleanFunction m) := {f | ∃ d, ∃ h : m = r' (xSeq d),
    (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) (h ▸ f)) = true}
  have hC_at d f : f ∈ C (r' (xSeq d)) ↔
      (SuccinctVerifier.toCNF (D (xSeq d))).eval (restrictPad (r (xSeq d)) f) = true :=
    ⟨fun ⟨_, h, hf⟩ => match hxSeq_mono.injective h with | rfl => hf, (⟨d, rfl, ·⟩)⟩
  let adv (N : ℕ) := if h : ∃ d, 2 ^ r' (xSeq d) = N then true :: (delimit (xSeq h.choose) ++
    List.replicate (3 * (Nat.log 2 N + 1) - (true :: delimit (xSeq h.choose)).length) false)
    else List.replicate (3 * (Nat.log 2 N + 1)) false
  have hadv_eq (d : ℕ) : adv (2 ^ r' (xSeq d)) = true :: (delimit (xSeq d) ++
      List.replicate (3 * (r' (xSeq d) + 1) - (true :: delimit (xSeq d)).length) false) := by
    have hex : ∃ d', 2 ^ r' (xSeq d') = 2 ^ r' (xSeq d) := ⟨d, rfl⟩
    rw [show adv _ = _ from dite_eq_left hex, Nat.log_pow one_lt_two,
      hxSeq_mono.injective (Nat.pow_right_injective le_rfl hex.choose_spec)]
  let decider (p : List Bool × List Bool) := let x := undelimit p.1.tail
    p.1.getD 0 false && decide (p.2.length = 2 ^ r' x) &&
      (BitString.enumList (min (@Tableau.clauseBits k State hF (T_tab x))
        (Nat.log 2 p.2.length + 2))).all (clauseSatPad (D x).code (r x) (r' x) p.2)
  have hx_pt : ComputableInPolyTime (fun p : List Bool × List Bool => undelimit p.1.tail)
      (encProd encBits encBits) encBits := by polytime
  have hdec_pt : ComputableInPolyTime decider (encProd encBits encBits) encBool := bool_and'
    (bool_and' (by polytime) (decide_eq' (by polytime) (binary_two_pow.comp (hr'_pt.comp hx_pt))))
    (computableInPolyTime_all_clauseSatPad hx_pt hq_pt hr_pt hr'_pt hD_pt)
  refine ⟨C, frequently_atTop.2 fun M => ?_, isUseful_PPoly_of_strictMono_pow_lt hxSeq_mono
    (fun _ ⟨_, d, h, _⟩ => ⟨d, h⟩) (fun d f hf => (hxSeq_spec d).2 f ((hC_at d f).1 hf)),
    3, adv, fun N => ?_, {p | decider p = true}, ⟨decider, hdec_pt, fun _ => Iff.rfl⟩, fun T => ?_⟩
  · obtain ⟨f₀, hf₀⟩ := (hD_sat (xSeq M)).2 ((hmem (xSeq M)).2.2.1 (hxSeq_spec M).1)
    exact ⟨r' (xSeq M), hxSeq_mono.id_le M, extendPad (le_max_left _ _) f₀,
      (hC_at M _).2 ((restrictPad_extendPad (le_max_left _ _) f₀).symm ▸ hf₀)⟩
  · rcases Classical.em (∃ d, 2 ^ r' (xSeq d) = N) with ⟨d, rfl⟩ | hex
    · simp only [hadv_eq d, Nat.log_pow one_lt_two, List.length_cons, List.length_append,
        length_delimit, List.length_replicate, r']; omega
    · simp [adv, hex]
  · rcases Classical.em (∃ d, 2 ^ r' (xSeq d) = T.length) with ⟨d, hd⟩ | hex
    · dsimp only [Set.mem_ofPred_eq, encBits_apply, decider]
      rw [← hd, hadv_eq d, List.tail_cons, List.getD_cons_zero, undelimit_delimit_append,
        decide_eq_true rfl, Bool.true_and, Bool.true_and, Nat.log_pow one_lt_two,
        min_eq_left (by simp only [Tableau.clauseBits, Tableau.labelBits, r', r]; omega),
        all_clauseSatPad_iff (le_max_left _ _) (D (xSeq d)) T,
        tableFunction_eq_truthTable_symm hd.symm, ← hC_at d]
      exact ⟨fun ⟨_, hm, hf⟩ => Nat.pow_right_injective le_rfl (hm.symm.trans hd.symm) ▸ hf,
        fun hf => ⟨r' (xSeq d), hd.symm, hf⟩⟩
    · refine iff_of_false (fun ⟨_, hm, d, h, _⟩ => hex ⟨d, h ▸ hm.symm⟩) ?_
      simp [decider, adv, hex, List.getD_eq_getElem?_getD]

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
  let τ : ℕ → Bool := fun w => σ fun i => (Tableau.wireLabel k State n T w).testBit i.val
  obtain ⟨hτo, hτx, hτφ⟩ := (eval_tseitinSatCNF_eq_true_iff _ _ _ _ _).1 <|
    Tableau.eval_tseitinSatCNF_comp_wireLabel tm hn hx
      (MIP.eval_succinctCNF_of_eval_toCNF tm hn hx c hc hσ)
  have hy_eq : (List.ofFn fun i : Fin n => σ fun j => (1 + 4 * i.val).testBit j.val) =
      List.ofFn fun i : Fin n => τ i.val :=
    congrArg List.ofFn <| funext fun i => by
      simp [τ, Tableau.wireLabel_of_lt i.isLt, Tableau.inputLabel]
  rw [hy_eq]
  refine ⟨List.length_ofFn, List.prefix_iff_eq_take.2
    (List.ext_getElem (by simp [hx]) fun i h₁ _ => by simpa using (hτx i h₁).symm), ?_⟩
  have hgate_out := Tableau.evalOutput_gates tm (x := List.ofFn fun i : Fin n => τ i.val)
    (T := T) (by simpa using hn)
  exact decide_eq_true_iff.1 ((by simpa using hgate_out) ▸
    (((eval_tseitinCNF_eq_true_iff_evalCode (Tableau.isCodeFrom_gates tm n T) τ).1 hτφ _
      (by simpa only [Tableau.gates, List.length_map, List.length_range] using
        Tableau.outWire_lt (k := k) (State := State) n T)).symm.trans hτo))

private theorem testBit_inputLabel_two_pow_add {m k : ℕ} (hk : k < 2 ^ m) (j : ℕ) :
    (1 + 4 * (2 ^ m + k)).testBit j =
      if 2 ≤ j ∧ j < m + 2 then k.testBit (j - 2) else decide (j = 0 ∨ j = m + 2) := by
  rcases j with _ | _ | j'
  · simp [Nat.testBit_zero]
    omega
  · simp [Nat.testBit_succ, Nat.testBit_zero]
    omega
  · rw [Nat.testBit_succ, Nat.testBit_succ, show (1 + 4 * (2 ^ m + k)) / 2 / 2 = 2 ^ m + k by omega]
    simp only [le_add_iff_nonneg_left, zero_le, true_and, Nat.add_lt_add_iff_right,
      Nat.add_eq_zero_iff, Nat.add_right_cancel_iff]
    split_ifs with hlt
    · exact Nat.testBit_two_pow_add_gt hlt k
    · by_cases heq : j' = m
      · subst heq
        simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hk]
      · simp only [heq, false_or, and_false, decide_false]
        exact Nat.testBit_lt_two_pow <| (Nat.add_lt_add_left hk _).trans_le <|
          (show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by omega) ▸
            Nat.pow_le_pow_right two_pos (by omega : m + 1 ≤ j')

/-- **Any non-trivial `P/O(log N)`-constructive property useful against `P/poly` implies
`NEXP ⊄ P/poly`** (converse direction of [Williams2016, Theorem 1.1] for `P/poly`, taking the
stronger `a.e.`-exclusion hypothesis `NaturalProof.IsUseful PPoly C` of Footnote 10).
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
  let chk (y : List Bool) := V_C (undelimit y, y.drop (y.length / 2))
  obtain ⟨d, _, hd⟩ := (by polytime [chk] : ComputableInPolyTime chk encBits encBool).exists_degree
  obtain ⟨C_tm, ⟨k_tm, State, hfin, tm, htm⟩, -⟩ := hd.inO
  have : Fintype State := Fintype.ofFinite State
  let prefOf (u : List Bool) := delimit (dropDelimited u)
  let nT (u : List Bool) := max (2 ^ ((undelimit u).length + 1)) (prefOf u).length
  let TT (u : List Bool) := max (C_tm * ((nT u + 1) ^ d + 1)) (nT u + 1)
  have hn_pt : ComputableInPolyTime nT encBits encNat := binary_max' (by polytime) (by polytime)
  have hn_lt_T u : nT u < 2 * TT u := by dsimp only [TT]; omega
  obtain ⟨D, hq_pt, hr_pt, hD_pt, hD_spec, hD_sat⟩ := exists_succinctTableauDecoder tm
    (by polytime [prefOf]) hn_pt (binary_max' (by polytime) (by polytime))
    (fun _ => le_max_right _ _) hn_lt_T
  obtain ⟨cW, hs⟩ := EasyWitness.succinctDecoderWitness_of_NEXP_subset_PPoly
    (fun _ hL => mem_PPolyOn_encBits_iff.1 (hNEXP hL)) D hq_pt hr_pt hD_pt
  obtain ⟨m, ⟨f₀, hf₀⟩, hsmall, hhard⟩ := (hne.and_eventually
    ((by fun_prop : PolynomiallyBounded fun m => 2 * (c * (m + 1)) + 1).eventually_lt_two_pow.and
      (isUseful_PPoly_iff.1 huseful (fun m => cW * (2 * m + 1 + c * (m + 1) + 1) ^ cW + 2)
        (by fun_prop)))).exists
  let u := delimit (List.replicate m true) ++ adv (2 ^ m)
  have hα : (adv (2 ^ m)).length = c * (m + 1) := by simp only [hadv_len, Nat.log_pow one_lt_two]
  have hpu : prefOf u = delimit (adv (2 ^ m)) := congrArg delimit (dropDelimited_delimit_append ..)
  have hp : (prefOf u).length ≤ 2 ^ m := by simpa only [hpu, length_delimit, hα] using hsmall.le
  have hnu : nT u = 2 * 2 ^ m := by simp [nT, u, undelimit_delimit_append, pow_succ] at hp ⊢; omega
  have hrun {w} (hw : w.length = nT u) : (tm.runFrom (tm.initCfg w) (TT u)).output = [chk w] :=
    ((htm w).runFrom_of_le (by simpa only [encBits_apply, hw] using le_max_left _ (nT u + 1))).2
  obtain ⟨σ, hσ_sat, hσ_comp⟩ := hs u <| by
    rw [hD_sat u, Tableau.satisfiable_succinctCNF_iff tm (hn_lt_T u) (le_max_right _ _)]
    let T₀ := List.ofFn (MCSP.truthTable m f₀)
    let L₀ := prefOf u ++ List.replicate (2 ^ m - (prefOf u).length) false
    have hy₀ : (L₀ ++ T₀).length = nT u := by simp [L₀, T₀, hnu, two_mul]; omega
    refine ⟨L₀ ++ T₀, hy₀, by simp [L₀, List.append_assoc], ?_⟩
    rw [hrun hy₀, OutView.ofList, show chk (L₀ ++ T₀) = true from (hVCA _).1 <| by
      rw [show (L₀ ++ T₀).length / 2 = L₀.length by simp [L₀, T₀, hp]; omega, List.drop_left]
      have h0 := (hmem_C T₀).1 (ofFn_mem_truthTableLanguage.2 (by simpa using hf₀))
      simpa only [L₀, List.append_assoc, hpu, undelimit_delimit_append, encBits_apply,
        show T₀.length = 2 ^ m from List.length_ofFn] using h0]
  obtain ⟨hy_len, ⟨rest, hrest⟩, hout_y⟩ :=
    extract_input_of_eval_toCNF tm (hn_lt_T u) (le_max_right _ _) (D u) (hD_spec u) hσ_sat
  set y := List.ofFn fun i : Fin (nT u) => σ fun j => (1 + 4 * i.val).testBit j.val
  have hT_len : (y.drop (2 ^ m)).length = 2 ^ m := by simp [hy_len, hnu, two_mul]
  obtain ⟨m', hm', hf'⟩ : y.drop (2 ^ m) ∈ truthTableLanguage C := (hmem_C _).2 <| (hVCA _).2 <| by
    have h1 : chk y = true := OutView.one.inj (by rwa [hrun hy_len] at hout_y)
    simpa only [chk, show y.length / 2 = 2 ^ m by omega, encBits_apply, hT_len,
      show undelimit y = adv (2 ^ m) from hrest ▸ hpu ▸ undelimit_delimit_append _ rest] using h1
  obtain rfl := Nat.pow_right_injective le_rfl (hT_len.symm.trans hm')
  let ρ (j : Fin (Tableau.labelBits k_tm State (TT u))) : Fin m ⊕ Bool :=
    if hj : 2 ≤ j.val ∧ j.val < m + 2 then .inl ⟨j.val - 2, by omega⟩
    else .inr (decide (j.val = 0 ∨ j.val = m + 2))
  refine (hhard _ hf').not_ge <| (show ((MCSP.truthTable m).symm fun i =>
      (y.drop (2 ^ m))[i.val]'(i.isLt.trans_eq hm'.symm)) = fun z => σ (substitute ρ z) from
    funext fun z => by
      simp only [truthTable_symm_apply, List.getElem_drop, y, List.getElem_ofFn]
      exact congrArg σ <| funext fun j => by
        simp only [testBit_inputLabel_two_pow_add (BitString.equivFin m z).isLt, substitute, ρ]
        split_ifs <;> first | rfl | exact BitString.testBit_equivFin z ⟨j.val - 2, by omega⟩) ▸
    (complexity_substitute_le ρ σ).trans (Nat.add_le_add_right
      (by simpa [u, length_delimit, hα] using hσ_comp) 2)

end Converse

/-! ### 4. Headline equivalence and necessity of avoiding largeness -/

/-- **Williams's characterization of `NEXP ⊄ P/poly` via constructive useful properties**
[Williams2016, Theorem 1.1] (`arXiv:1212.1891v3`, pp. 2, 11, 16; instantiated at De Morgan
`P/poly`): `NEXP` escapes `P/poly` if and only if there exists an infinitely-often nonempty
property `C : ∀ n, Set (BooleanFunction n)` that is useful against `P/poly`
(`NaturalProof.IsUseful PPoly C`, the `a.e.`-exclusion convention of Footnote 10, equivalent to
`i.o.`-usefulness inside this existential characterization) and `P/O(log N)`-constructive (decided
in polynomial time in the truth-table length `N = 2 ^ n` with `c (⌊log₂ N⌋ + 1)` bits of advice). -/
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
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C :=
  ⟨fun hlarge => not_isUseful_PPoly_of_isNatural hs hF hsecure
      ⟨C, fun _ => le_rfl, hlarge,
        PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural hs hF hsecure hnat huseful⟩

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
    ¬ IsLarge C ∧ ¬ IsNatural PPoly C :=
  ⟨fun hlarge => not_isUseful_PPoly_of_isNatural_of_generator hsize hG
      ⟨C, fun _ => le_rfl, hlarge,
        PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons⟩ huseful,
    fun hnat => not_isUseful_PPoly_of_isNatural_of_generator hsize hG hnat huseful⟩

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
  obtain ⟨hnotLarge, hnotNat⟩ :=
    not_isLarge_of_useful_PWithAdvice_log_of_generator hsize hG huseful hcons
  exact ⟨C, hne, huseful, ⟨c, hcons⟩, PWithAdvice_subset_PPoly (polyBounded_log_advice c) hcons,
    hnotLarge, hnotNat⟩

end Cslib.Circuits.Boolean
