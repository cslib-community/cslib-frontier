/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
import CslibFrontier.Computability.Complexity.Classes.Promise.Probabilistic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Foundations.Combinatorics.Lautemann
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Languages.Probabilistic.Concentration
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Targeted hitting-set generators, refutation, and PromiseBPP derandomization

This module formalizes the three-way equivalence of [Chen, Tell, and Williams][ChenTellWilliams2023]
(FOCS 2023) between:

1. **Full `PromiseBPP` derandomization:** `PromiseBPP encBits ⊆ PromiseP encBits`
   ([Goldreich][Goldreich2006]);
2. **Targeted hitting-set generators (`TargetedHSGExists`):** every polynomial-time verifier `V`
   with coin polynomial `p` admits a deterministic polynomial-time generator `H` outputting a list
   of `p(|x|)`-bit candidates that hits `V (x, ·)` whenever its acceptance density is at least
   `1 / 2`;
3. **Deterministic single-witness refutation (`SingleWitnessRefuterExists`):** every
   polynomial-time predicate `P_bad` admits a deterministic polynomial-time refuter `R` producing a
   single `p(|x|)`-bit witness satisfying `P_bad (x, R x) = true` whenever `P_bad (x, ·)` has
   density at least `1 / 2` (equivalently refuting any polynomial-time seeded generator `G` via
   `RefutesGenerator`).

The cycle of implications proceeds as follows:

* **`PromiseBPP ⊆ PromiseP → SingleWitnessRefuterExists`
  (`singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP`):** define the promise problem
  `prefixDensityPromise p V` deciding whether the acceptance density of random suffixes extending a
  prefix `pref` is at least `1 / 2 - step / (4 * m)` or at most `1 / 2 - (step + 1) / (4 * m)`,
  prove `prefixDensityPromise p V ∈ PromiseBPP encBits` by independent repeated sampling
  ([Hoeffding][Hoeffding1963]), and run bit-by-bit greedy prefix search using the resulting
  deterministic polynomial-time decider.
* **`SingleWitnessRefuterExists → TargetedHSGExists`
  (`targetedHSGExists_of_singleWitnessRefuterExists`):** wrap the single witness `R x` into a
  singleton candidate list (filtering to length `p(|x|)`).
* **`TargetedHSGExists → PromiseBPP ⊆ PromiseP`
  (`PromiseBPP_subset_PromiseP_of_targetedHSGExists`):** following [Andreev, Clementi, and
  Rolim][AndreevClementiRolim1998] and Lautemann's shift-covering argument [Lautemann1983],
  [AroraBarak09], amplify a
  `PromiseBPP` verifier to error at most `2 ^ (-q(n))` and apply targeted hitting-set generators
  twice—first to eliminate the inner shift-covering quantifier and second to hit a good shift tuple.

We also include the direct `PromiseRP` derandomization
(`PromiseRP_subset_PromiseP_of_targetedHSGExists`), the language corollary
`BPP_eq_P_of_targetedHSGExists`, and the slice-inhabited infinitely-often companions
(`IsFrequentlyTargetedHSG`, `mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG`,
`RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG`).

## Main definitions

* `Cslib.Complexity.IsTargetedHSG`, `Cslib.Complexity.TargetedHSGExists`
* `Cslib.Complexity.IsWitnessRefuter`, `Cslib.Complexity.SingleWitnessRefuterExists`
* `Cslib.Complexity.RefutesGenerator`
* `Cslib.Complexity.PrefixDensityQuery`, `Cslib.Complexity.encPrefixDensityQuery`,
  `Cslib.Complexity.prefixDensityQueryDecoder`
* `Cslib.Complexity.suffixAcceptCount`, `Cslib.Complexity.prefixDensityPromise`
* `Cslib.Complexity.IsFrequentlyTargetedHSG`, `Cslib.Complexity.FrequentlyTargetedHSGExists`

## Main results

* `Cslib.Complexity.prefixDensityPromise_mem_PromiseBPP`
* `Cslib.Complexity.singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP`
* `Cslib.Complexity.targetedHSGExists_of_singleWitnessRefuterExists`
* `Cslib.Complexity.PromiseRP_subset_PromiseP_of_targetedHSGExists`
* `Cslib.Complexity.PromiseBPP_subset_PromiseP_of_targetedHSGExists`
* `Cslib.Complexity.PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation`
* `Cslib.Complexity.BPP_eq_P_of_targetedHSGExists`
* `Cslib.Complexity.mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG`
* `Cslib.Complexity.RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG`

## References

* [A. E. Andreev, A. E. F. Clementi, J. D. P. Rolim, *A New General Derandomization
  Method*][AndreevClementiRolim1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Chen, R. Tell, R. R. Williams, *Derandomization vs Refutation: A Unified Framework for
  Characterizing Derandomization*][ChenTellWilliams2023]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
* [W. Hoeffding, *Probability inequalities for sums of bounded random variables*][Hoeffding1963]
* [C. Lautemann, *BPP and the polynomial hierarchy*][Lautemann1983]
* [M. Sipser, *A complexity theoretic approach to randomness*][Sipser1983]
-/

public section

namespace Cslib.Complexity

open Filter Finset Probability PromiseProblem Turing.MultiTapeTM

/-! ### Core definitions: targeted HSGs, witness refuters, and generator refutation -/

/-- A deterministic polynomial-time generator `H` is a **targeted hitting-set generator** for a
verifier `V` with coin-length polynomial `p` when, on every input `x`, `H x` outputs a list of
`p(|x|)`-bit strings containing at least one accepted string whenever `V (x, ·)` accepts at least
half of all `p(|x|)`-bit strings. -/
@[expose]
def IsTargetedHSG (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (H : List Bool → List (List Bool)) : Prop :=
  ComputableInPolyTime H encBits (encList encBits) ∧
    (∀ x, ∀ r ∈ H x, r.length = p.eval x.length) ∧
    ∀ x, 2 ^ p.eval x.length ≤ 2 * acceptCount V x (p.eval x.length) →
      ∃ r ∈ H x, V (x, r) = true

/-- **Targeted hitting-set generators exist** for every polynomial-time verifier on standard
bitstrings `encBits` [ChenTellWilliams2023]. -/
@[expose]
def TargetedHSGExists : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encProd encBits encBits) encBool →
      ∃ H, IsTargetedHSG p V H

/-- A deterministic polynomial-time algorithm `R` is a **single-witness refuter** for a predicate
`P_bad` with witness-length polynomial `p` when, on every input `x` for which `P_bad (x, ·)` holds
on at least half of all `p(|x|)`-bit strings, `R x` is a `p(|x|)`-bit string satisfying
`P_bad (x, R x) = true`. -/
@[expose]
def IsWitnessRefuter (p : Polynomial ℕ) (P_bad : List Bool × List Bool → Bool)
    (R : List Bool → List Bool) : Prop :=
  ComputableInPolyTime R encBits encBits ∧
    ∀ x, 2 ^ p.eval x.length ≤ 2 * acceptCount P_bad x (p.eval x.length) →
      (R x).length = p.eval x.length ∧ P_bad (x, R x) = true

/-- **Deterministic single-witness refuters exist** for every polynomial-time bad-witness predicate
on standard bitstrings `encBits` [ChenTellWilliams2023]. -/
@[expose]
def SingleWitnessRefuterExists : Prop :=
  ∀ (p : Polynomial ℕ) (P_bad : List Bool × List Bool → Bool),
    ComputableInPolyTime P_bad (encProd encBits encBits) encBool →
      ∃ R, IsWitnessRefuter p P_bad R

/-- A deterministic polynomial-time refuter `R` **refutes a seeded generator `G`** with respect to a
bad-output predicate `P_bad` (with seed-length polynomial `p`) when, on every input `x` for which
at least half of the length-`p(|x|)` seeds `s` yield `P_bad (x, G (x, s)) = true`, `R x` outputs a
bad generator output `w = G (x, s)` witnessed by some length-`p(|x|)` seed `s`. -/
@[expose]
def RefutesGenerator (p : Polynomial ℕ) (G : List Bool × List Bool → List Bool)
    (P_bad : List Bool × List Bool → Bool) (R : List Bool → List Bool) : Prop :=
  ComputableInPolyTime R encBits encBits ∧
    ∀ x,
      2 ^ p.eval x.length ≤
        2 * acceptCount (fun q => P_bad (q.1, G q)) x (p.eval x.length) →
        (∃ s : List Bool, s.length = p.eval x.length ∧ G (x, s) = R x) ∧
          P_bad (x, R x) = true

/-- Every polynomial-time seeded generator `G` and bad-output predicate `P_bad` admits a
deterministic refuter whenever `SingleWitnessRefuterExists` holds. -/
theorem exists_refutesGenerator_of_singleWitnessRefuterExists
    (hRef : SingleWitnessRefuterExists) (p : Polynomial ℕ)
    {G : List Bool × List Bool → List Bool} {P_bad : List Bool × List Bool → Bool}
    (hG : ComputableInPolyTime G (encProd encBits encBits) encBits)
    (hP : ComputableInPolyTime P_bad (encProd encBits encBits) encBool) :
    ∃ R, RefutesGenerator p G P_bad R := by
  have hcomp : ComputableInPolyTime (fun q : List Bool × List Bool => P_bad (q.1, G q))
      (encProd encBits encBits) encBool := by
    polytime
  obtain ⟨R_seed, hR_poly, hR_hit⟩ := hRef p (fun q => P_bad (q.1, G q)) hcomp
  refine ⟨fun x => G (x, R_seed x), by polytime, fun x hx => ?_⟩
  obtain ⟨hlen, hbad⟩ := hR_hit x hx
  exact ⟨⟨R_seed x, hlen, rfl⟩, hbad⟩

/-- Conversely, refuting all polynomial-time seeded generators recovers `SingleWitnessRefuterExists`
(by taking the identity generator `Prod.snd`). -/
theorem singleWitnessRefuterExists_of_forall_refutesGenerator
    (hAll : ∀ (p : Polynomial ℕ) (G : List Bool × List Bool → List Bool)
      (P_bad : List Bool × List Bool → Bool),
      ComputableInPolyTime G (encProd encBits encBits) encBits →
      ComputableInPolyTime P_bad (encProd encBits encBits) encBool →
      ∃ R, RefutesGenerator p G P_bad R) :
    SingleWitnessRefuterExists := by
  intro p P_bad hP
  obtain ⟨R, hR_poly, hR_ref⟩ := hAll p Prod.snd P_bad
    (ComputableInPolyTime.snd encBits encBits) hP
  refine ⟨R, hR_poly, fun x hx => ?_⟩
  obtain ⟨⟨s, hs_len, hs_eq⟩, hbad⟩ := hR_ref x hx
  exact ⟨hs_eq ▸ hs_len, hbad⟩

/-! ### Prefix-density promise problem -/

/-- A query for bit-by-bit prefix search: an input instance `inst`, the random-bit prefix `pref`
fixed so far, and the search step index `step` encoded in unary. -/
structure PrefixDensityQuery where
  /-- The input instance to the verifier. -/
  inst : List Bool
  /-- The prefix of random bits fixed so far. -/
  pref : List Bool
  /-- The prefix-search step index determining the additive density threshold. -/
  step : ℕ
  deriving DecidableEq

/-- Encoding of `PrefixDensityQuery` as the framed tuple `(inst, pref, step)` with `step` in
unary. -/
enc_structure encPrefixDensityQuery : PrefixDensityQuery where
  inst : encBits,
  pref : encBits,
  step : encUnary

/-- Total polynomial-time decoder for `encPrefixDensityQuery`. -/
@[expose]
def prefixDensityQueryDecoder : Decoder encPrefixDensityQuery :=
  (Decoder.bits.pair (Decoder.bits.pair Decoder.unary)).map
    (fun (inst, pref, step) => ⟨inst, pref, step⟩)
    (fun q => (q.inst, q.pref, q.step))
    (fun _ => rfl)
    (fun _ => rfl)

/-- The number of `rem`-bit suffixes `suf` such that `V (inst, pref ++ suf) = true`. -/
@[expose]
def suffixAcceptCount (V : List Bool × List Bool → Bool) (inst pref : List Bool) (rem : ℕ) : ℕ :=
  (Finset.univ.filter fun suf : Fin rem → Bool => V (inst, pref ++ List.ofFn suf) = true).card

private theorem suffixAcceptCount_nil (V : List Bool × List Bool → Bool) (inst : List Bool)
    (m : ℕ) :
    suffixAcceptCount V inst [] m = acceptCount V inst m := by
  simp [suffixAcceptCount, acceptCount]

private theorem suffixAcceptCount_zero (V : List Bool × List Bool → Bool) (inst pref : List Bool) :
    suffixAcceptCount V inst pref 0 = if V (inst, pref) = true then 1 else 0 := by
  unfold suffixAcceptCount
  rw [Finset.univ_unique, Finset.filter_singleton]
  simp only [List.ofFn_zero, List.append_nil]
  split_ifs with h₁ <;> simp_all

private theorem suffixAcceptCount_succ (V : List Bool × List Bool → Bool) (inst pref : List Bool)
    (d : ℕ) :
    suffixAcceptCount V inst pref (d + 1) =
      suffixAcceptCount V inst (pref ++ [true]) d +
        suffixAcceptCount V inst (pref ++ [false]) d := by
  unfold suffixAcceptCount
  simpa only [List.append_assoc, List.singleton_append] using
    BitString.card_filter_ofFn_succ d (fun w => V (inst, pref ++ w) = true)

/-- The **prefix-density promise problem** on standard bitstrings `encBits`: given an encoded
`PrefixDensityQuery` `q = ⟨inst, pref, step⟩` with `|pref| ≤ m` and `step < m` (where
`m = p(|inst|)`), decide whether the acceptance density of random suffixes extending `pref` to
length `m` is at least `1 / 2 - step / (4 * m)` (yes-instance) or at most
`1 / 2 - (step + 1) / (4 * m)` (no-instance), expressed exactly over `ℕ`. -/
@[expose]
def prefixDensityPromise (p : Polynomial ℕ) (V : List Bool × List Bool → Bool) :
    PromiseProblem (List Bool) where
  yes := {u | ∃ q : PrefixDensityQuery, u = encPrefixDensityQuery q ∧
    let m := p.eval q.inst.length
    q.pref.length ≤ m ∧ q.step < m ∧
    (2 * m - q.step) * 2 ^ (m - q.pref.length) ≤
      4 * m * suffixAcceptCount V q.inst q.pref (m - q.pref.length)}
  no := {u | ∃ q : PrefixDensityQuery, u = encPrefixDensityQuery q ∧
    let m := p.eval q.inst.length
    q.pref.length ≤ m ∧ q.step < m ∧
    4 * m * suffixAcceptCount V q.inst q.pref (m - q.pref.length) ≤
      (2 * m - (q.step + 1)) * 2 ^ (m - q.pref.length)}
  disjoint := Set.disjoint_left.2 fun u hyes hno => by
    rcases hyes with ⟨q₁, rfl, _, hstep, hge⟩
    rcases hno with ⟨q₂, heq, _, _, hle⟩
    obtain rfl : q₁ = q₂ := encPrefixDensityQuery.injective heq
    have hpow : 0 < 2 ^ (p.eval q₁.inst.length - q₁.pref.length) := Nat.two_pow_pos _
    have hlt : 2 * p.eval q₁.inst.length - (q₁.step + 1) <
        2 * p.eval q₁.inst.length - q₁.step := by omega
    have hstrict :
        (2 * p.eval q₁.inst.length - (q₁.step + 1)) *
          2 ^ (p.eval q₁.inst.length - q₁.pref.length) <
        (2 * p.eval q₁.inst.length - q₁.step) *
          2 ^ (p.eval q₁.inst.length - q₁.pref.length) :=
      Nat.mul_lt_mul_of_pos_right hlt hpow
    omega

/-! ### `prefixDensityPromise ∈ PromiseBPP encBits` -/

/-- One random suffix trial for an arbitrary bitstring decoded as a `PrefixDensityQuery`. -/
private noncomputable def prefixDensityTrial (p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (u : List Bool) : ProbComp Bool :=
  let q := prefixDensityQueryDecoder.decode u
  (fun suf => V (q.inst, q.pref ++ suf)) <$>
    BitString.sampleList (p.eval q.inst.length - q.pref.length)

private theorem isPPTOn_prefixDensityTrial (p : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    IsPPTOn encBits encBool (prefixDensityTrial p V) := by
  have hdec : ComputableInPolyTime prefixDensityQueryDecoder.decode encBits encPrefixDensityQuery :=
    prefixDensityQueryDecoder.computableInPolyTime
  have hinst : ComputableInPolyTime (fun u => (prefixDensityQueryDecoder.decode u).inst)
      encBits encBits := encPrefixDensityQuery_inst_polyTime hdec
  have hpref : ComputableInPolyTime (fun u => (prefixDensityQueryDecoder.decode u).pref)
      encBits encBits := encPrefixDensityQuery_pref_polyTime hdec
  have hcount : ComputableInPolyTime
      (fun u => p.eval (prefixDensityQueryDecoder.decode u).inst.length -
        (prefixDensityQueryDecoder.decode u).pref.length)
      encBits encUnary := by fun_prop
  have heval : ComputableInPolyTime
      (fun x : List Bool × List Bool =>
        V ((prefixDensityQueryDecoder.decode x.1).inst,
          (prefixDensityQueryDecoder.decode x.1).pref ++ x.2))
      (encProd encBits encBits) encBool := by
    have h1 := hinst.comp (ComputableInPolyTime.fst encBits encBits)
    have h2 := ComputableInPolyTime.bitsAppend
      (hpref.comp (ComputableInPolyTime.fst encBits encBits))
      (ComputableInPolyTime.snd encBits encBits)
    exact hV.comp (h1.prod h2)
  exact IsPPTOn.of_seeded hcount heval

private theorem eval_prefixDensityTrial_true_toReal (p : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (q : PrefixDensityQuery) :
    (ProbComp.eval (prefixDensityTrial p V (encPrefixDensityQuery q)) true).toReal =
      (suffixAcceptCount V q.inst q.pref (p.eval q.inst.length - q.pref.length) : ℝ) /
        2 ^ (p.eval q.inst.length - q.pref.length) := by
  unfold prefixDensityTrial
  rw [prefixDensityQueryDecoder.decode_enc]
  simpa only [suffixAcceptCount, acceptCount] using
    probability_sampleList_verifier
      (V := fun x : PrefixDensityQuery × List Bool => V (x.1.inst, x.1.pref ++ x.2))
      q (p.eval q.inst.length - q.pref.length)

private theorem testProbabilityLT_outcome_le_quarter {p : ProbComp Bool}
    {invTol num denom : ℕ} (hinv : 0 < invTol) (hdenom : 0 < denom) (b : Bool)
    (hbad : ¬ if b then
      (ProbComp.eval p true).toReal ≤ (num : ℝ) / denom + 1 / invTol
      else (num : ℝ) / denom - 1 / invTol ≤ (ProbComp.eval p true).toReal) :
    (ProbComp.eval (OracleComp.testProbabilityLT ((2 + 1) * invTol ^ 2) num denom p) b).toReal ≤
      1 / 4 := by
  have hconc := ProbComp.testProbabilityLT_error_pow 2 invTol num denom hinv hdenom p
  have hsub : ({b} : Set Bool) ⊆
      {below | ¬ if below then
        (ProbComp.eval p true).toReal ≤ (num : ℝ) / denom + 1 / invTol
        else (num : ℝ) / denom - 1 / invTol ≤ (ProbComp.eval p true).toReal} := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact hbad
  have h1 := Probability.PMF.toOuterMeasure_toReal_mono
    (ProbComp.eval (OracleComp.testProbabilityLT ((2 + 1) * invTol ^ 2) num denom p)) hsub
  rw [PMF.toOuterMeasure_apply_singleton] at h1
  calc (ProbComp.eval _ b).toReal
      ≤ (1 / 2 : ℝ) ^ 2 := h1.trans hconc
    _ = 1 / 4 := by norm_num

private theorem prefixDensity_midpoint_gap {m step : ℕ} (hstep : step < m) :
    ((4 * m - 2 * step - 1 : ℕ) : ℝ) / (8 * m : ℕ) + 1 / (16 * m : ℕ) <
      ((2 * m - step : ℕ) : ℝ) / (4 * (m : ℝ)) ∧
    ((2 * m - (step + 1) : ℕ) : ℝ) / (4 * (m : ℝ)) <
      ((4 * m - 2 * step - 1 : ℕ) : ℝ) / (8 * m : ℕ) - 1 / (16 * m : ℕ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hnum : ((4 * m - 2 * step - 1 : ℕ) : ℝ) = 4 * (m : ℝ) - 2 * (step : ℝ) - 1 := by
    have : 2 * step + 1 ≤ 4 * m := by omega
    rw [Nat.sub_sub, Nat.cast_sub this]
    cast_linarith
  have h2m : ((2 * m - step : ℕ) : ℝ) = 2 * (m : ℝ) - (step : ℝ) := by
    rw [Nat.cast_sub (by omega : step ≤ 2 * m)]
    cast_linarith
  have h2m1 : ((2 * m - (step + 1) : ℕ) : ℝ) = 2 * (m : ℝ) - (step : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : step + 1 ≤ 2 * m)]
    cast_linarith
  have hpos : (0 : ℝ) < 1 / (16 * (m : ℝ)) := by positivity
  rw [hnum, h2m, h2m1]
  push_cast
  constructor
  · have hdiff :
        (2 * (m : ℝ) - (step : ℝ)) / (4 * (m : ℝ)) -
          ((4 * (m : ℝ) - 2 * (step : ℝ) - 1) / (8 * (m : ℝ)) + 1 / (16 * (m : ℝ))) =
        1 / (16 * (m : ℝ)) := by
      field_simp
      ring
    linarith
  · have hdiff :
        ((4 * (m : ℝ) - 2 * (step : ℝ) - 1) / (8 * (m : ℝ)) - 1 / (16 * (m : ℝ))) -
          (2 * (m : ℝ) - (step : ℝ) - 1) / (4 * (m : ℝ)) =
        1 / (16 * (m : ℝ)) := by
      field_simp
      ring
    linarith

/-- **Prefix-density estimation lies in `PromiseBPP encBits`**: independently sampling
`3 * (16 * max 1 m) ^ 2` random suffixes of length `m - |pref|` and comparing the empirical
acceptance count against the midpoint threshold `(4 * m - 2 * step - 1) / (8 * m)` decides
`prefixDensityPromise p V` with error at most `1 / 4 < 1 / 3` by Hoeffding's inequality
[Hoeffding1963]. -/
theorem prefixDensityPromise_mem_PromiseBPP (p : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) :
    prefixDensityPromise p V ∈ PromiseBPP encBits := by
  let dec := prefixDensityQueryDecoder.decode
  let mFn (u : List Bool) : ℕ := p.eval (dec u).inst.length
  let invTol (u : List Bool) : ℕ := 16 * max 1 (mFn u)
  let trials (u : List Bool) : ℕ := 3 * (invTol u) ^ 2
  let num (u : List Bool) : ℕ := 4 * mFn u - 2 * (dec u).step - 1
  let denom (u : List Bool) : ℕ := 8 * max 1 (mFn u)
  let test (u : List Bool) : ProbComp Bool :=
    OracleComp.testProbabilityLT (trials u) (num u) (denom u) (prefixDensityTrial p V u)
  let solver (u : List Bool) : ProbComp Bool := Bool.not <$> test u
  have hdec : ComputableInPolyTime dec encBits encPrefixDensityQuery :=
    prefixDensityQueryDecoder.computableInPolyTime
  have hinst : ComputableInPolyTime (fun u => (dec u).inst) encBits encBits :=
    encPrefixDensityQuery_inst_polyTime hdec
  have hstep : ComputableInPolyTime (fun u => (dec u).step) encBits encUnary :=
    encPrefixDensityQuery_step_polyTime hdec
  have hm : ComputableInPolyTime mFn encBits encUnary := by dsimp only [mFn]; fun_prop
  have hmax : ComputableInPolyTime (fun u => max 1 (mFn u)) encBits encUnary :=
    ComputableInPolyTime.unary_max.comp ((ComputableInPolyTime.const 1).prod hm)
  have hinvTol : ComputableInPolyTime invTol encBits encUnary := by dsimp only [invTol]; fun_prop
  have htrials : ComputableInPolyTime trials encBits encUnary := by dsimp only [trials]; fun_prop
  have hnum : ComputableInPolyTime num encBits encUnary := by dsimp only [num]; fun_prop
  have hdenom : ComputableInPolyTime denom encBits encUnary := by dsimp only [denom]; fun_prop
  have hsolver_ppt : IsPPTOn encBits encBool solver :=
    ((isPPTOn_prefixDensityTrial p hV).testProbabilityLT htrials hnum hdenom).map
      ComputableInPolyTime.bool_not
  refine mem_PromiseBPP_iff_exists_isPPTOn.2 ⟨solver, hsolver_ppt, ?_, ?_⟩
  · rintro _ ⟨q, rfl, _, hqstep, hge⟩
    set m := p.eval q.inst.length with hm_def
    have hm_pos : 0 < m := by omega
    have hμ_ge : ((2 * m - q.step : ℕ) : ℝ) / (4 * (m : ℝ)) ≤
        (ProbComp.eval (prefixDensityTrial p V (encPrefixDensityQuery q)) true).toReal := by
      rw [eval_prefixDensityTrial_true_toReal, div_le_div_iff₀ (by positivity) (by positivity)]
      cast_linarith [hge]
    have hlt := (prefixDensity_midpoint_gap hqstep).1.trans_le hμ_ge
    have htest_eq : test (encPrefixDensityQuery q) =
        OracleComp.testProbabilityLT ((2 + 1) * (16 * m) ^ 2) (4 * m - 2 * q.step - 1) (8 * m)
          (prefixDensityTrial p V (encPrefixDensityQuery q)) := by
      simp only [test, trials, invTol, num, denom, mFn, dec, prefixDensityQueryDecoder.decode_enc,
        ← hm_def, Nat.max_eq_right hm_pos]
    have htrue_le : Pr[test (encPrefixDensityQuery q)] ≤ 1 / 4 := by
      rw [htest_eq]
      exact testProbabilityLT_outcome_le_quarter (by positivity) (by positivity) true
        (by simpa only [ite_true, not_le] using hlt)
    change 2 / 3 ≤ Pr[Bool.not <$> test (encPrefixDensityQuery q)]
    rw [ProbComp.probability_not]
    linarith
  · rintro _ ⟨q, rfl, _, hqstep, hle⟩
    set m := p.eval q.inst.length with hm_def
    have hm_pos : 0 < m := by omega
    have hμ_le : (ProbComp.eval (prefixDensityTrial p V (encPrefixDensityQuery q)) true).toReal ≤
        ((2 * m - (q.step + 1) : ℕ) : ℝ) / (4 * (m : ℝ)) := by
      rw [eval_prefixDensityTrial_true_toReal, div_le_div_iff₀ (by positivity) (by positivity)]
      cast_linarith [hle]
    have hlt := hμ_le.trans_lt (prefixDensity_midpoint_gap hqstep).2
    have htest_eq : test (encPrefixDensityQuery q) =
        OracleComp.testProbabilityLT ((2 + 1) * (16 * m) ^ 2) (4 * m - 2 * q.step - 1) (8 * m)
          (prefixDensityTrial p V (encPrefixDensityQuery q)) := by
      simp only [test, trials, invTol, num, denom, mFn, dec, prefixDensityQueryDecoder.decode_enc,
        ← hm_def, Nat.max_eq_right hm_pos]
    have hfalse_le : (ProbComp.eval (test (encPrefixDensityQuery q)) false).toReal ≤ 1 / 4 := by
      rw [htest_eq]
      exact testProbabilityLT_outcome_le_quarter (by positivity) (by positivity) false
        (by simpa only [Bool.false_eq_true, ite_false, not_le] using hlt)
    have hnot_eq : Pr[Bool.not <$> solver (encPrefixDensityQuery q)] =
        Pr[test (encPrefixDensityQuery q)] := by
      change Pr[Bool.not <$> (Bool.not <$> test (encPrefixDensityQuery q))] = _
      rw [Functor.map_map]
      simp
    have hprob_false : Pr[Bool.not <$> test (encPrefixDensityQuery q)] =
        (ProbComp.eval (test (encPrefixDensityQuery q)) false).toReal := by
      simp only [ProbComp.eval_map, PMF.map_apply]
      rw [tsum_fintype, Fintype.sum_bool]
      simp
    rw [hnot_eq]
    linarith [ProbComp.probability_not (test (encPrefixDensityQuery q))]

/-! ### `PromiseBPP ⊆ PromiseP → SingleWitnessRefuterExists` -/

/-- One step of greedy bit-by-bit prefix search using a decider `D` for `prefixDensityPromise`. -/
private def prefixSearchStep (D : List Bool → Bool) (inst pref : List Bool) (k : ℕ) :
    List Bool :=
  if D (encPrefixDensityQuery ⟨inst, pref ++ [false], k⟩) then
    pref ++ [false]
  else
    pref ++ [true]

private theorem prefixSearchStep_invariant {p : Polynomial ℕ}
    {P_bad : List Bool × List Bool → Bool} {D : List Bool → Bool}
    (hD_yes : ∀ u ∈ (prefixDensityPromise p P_bad).yes, D u = true)
    (hD_no : ∀ u ∈ (prefixDensityPromise p P_bad).no, D u = false)
    (x : List Bool) (hx : 2 ^ p.eval x.length ≤ 2 * acceptCount P_bad x (p.eval x.length))
    (k : ℕ) (hk : k ≤ p.eval x.length) :
    let m := p.eval x.length
    let pref := (List.range k).foldl (prefixSearchStep D x) []
    pref.length = k ∧
      (2 * m - k) * 2 ^ (m - k) ≤ 4 * m * suffixAcceptCount P_bad x pref (m - k) := by
  set m := p.eval x.length with hm_def
  induction k with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [List.range_zero, List.foldl_nil, Nat.sub_zero, suffixAcceptCount_nil]
    have hmul := Nat.mul_le_mul_left (2 * m) hx
    linarith
  | succ k ih =>
    obtain ⟨hlen, hdens⟩ := ih (by omega)
    set pref := (List.range k).foldl (prefixSearchStep D x) []
    have hnext : (List.range (k + 1)).foldl (prefixSearchStep D x) [] =
        prefixSearchStep D x pref k := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hnext]
    set d := m - (k + 1)
    have hmk : m - k = d + 1 := by omega
    have hsplit : suffixAcceptCount P_bad x pref (m - k) =
        suffixAcceptCount P_bad x (pref ++ [true]) d +
          suffixAcceptCount P_bad x (pref ++ [false]) d := by
      rw [hmk, suffixAcceptCount_succ]
    have hpow : 2 ^ (m - k) = 2 * 2 ^ d := by rw [hmk, pow_succ']
    let q : PrefixDensityQuery := ⟨x, pref ++ [false], k⟩
    have hq_pref : q.pref.length ≤ m := by
      simp only [q, List.length_append, List.length_singleton, hlen]
      omega
    have hq_step : q.step < m := by
      dsimp only [q]
      omega
    have hq_rem : p.eval q.inst.length - q.pref.length = d := by
      simp only [q, List.length_append, List.length_singleton, hlen]
      omega
    unfold prefixSearchStep
    cases hDq : D (encPrefixDensityQuery q) with
    | true =>
      simp only [q] at hDq
      simp only [ite_true]
      refine ⟨by simp [hlen], ?_⟩
      by_contra hlt
      push Not at hlt
      have hfalse := hD_no _ ⟨q, rfl, hq_pref, hq_step, by simpa only [q, hq_rem] using hlt.le⟩
      simp only [q] at hfalse
      exact Bool.false_ne_true (hfalse.symm.trans hDq)
    | false =>
      simp only [q] at hDq
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨by simp [hlen], ?_⟩
      have hnot_yes : encPrefixDensityQuery q ∉ (prefixDensityPromise p P_bad).yes :=
        fun hyes => Bool.false_ne_true (hDq.symm.trans (hD_yes _ hyes))
      have h0_lt : 4 * m * suffixAcceptCount P_bad x (pref ++ [false]) d <
          (2 * m - k) * 2 ^ d := by
        by_contra hge
        push Not at hge
        exact hnot_yes ⟨q, rfl, hq_pref, hq_step, by simpa only [q, hq_rem] using hge⟩
      rw [hpow, hsplit] at hdens
      have hmono : (2 * m - (k + 1)) * 2 ^ d ≤ (2 * m - k) * 2 ^ d :=
        Nat.mul_le_mul_right _ (by omega)
      linarith

/-- **Deterministic refutation from `PromiseBPP ⊆ PromiseP`** [ChenTellWilliams2023]: if
`PromiseBPP encBits ⊆ PromiseP encBits`, then every polynomial-time predicate `P_bad` admits a
deterministic polynomial-time single-witness refuter. -/
theorem singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP
    (hDerand : PromiseBPP encBits ⊆ PromiseP encBits) :
    SingleWitnessRefuterExists := by
  intro p P_bad hP
  obtain ⟨D, hD_poly, hD_yes, hD_no⟩ :=
    mem_PromiseP_iff.1 (hDerand (prefixDensityPromise_mem_PromiseBPP p hP))
  let R (x : List Bool) : List Bool :=
    (List.range (p.eval x.length)).foldl (prefixSearchStep D x) []
  have hstep_poly : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ =>
        prefixSearchStep D (Prod.fst q.1) (Prod.snd q.1) q.2)
      (encProd (encProd encBits encBits) encUnary) encBits := by
    let encIn := encProd (encProd encBits encBits) encUnary
    have hquery : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          (⟨Prod.fst q.1, Prod.snd q.1 ++ [false], q.2⟩ : PrefixDensityQuery))
        encIn encPrefixDensityQuery :=
      encPrefixDensityQuery_mk_polyTime (by polytime) (by polytime) (by polytime)
    have hcond : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          D (encPrefixDensityQuery ⟨Prod.fst q.1, Prod.snd q.1 ++ [false], q.2⟩))
        encIn encBool :=
      hD_poly.comp
        ((ComputableInPolyTime.of_eq (f := encPrefixDensityQuery) (encOut := encBits)
          fun _ => rfl).comp hquery)
    exact hcond.ite (by polytime) (by polytime)
  have hR_poly : ComputableInPolyTime R encBits encBits := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth (encA := encUnary)
      (encL := encList encUnary) (encB := encBits) (encP := encBits)
      (par := id) (list := fun x => List.range (p.eval x.length)) (init := fun _ => [])
      (step := prefixSearchStep D) ComputableInPolyTime.id' (by fun_prop)
      (ComputableInPolyTime.const []) hstep_poly (growth := fun _ => 1) (.const 1) ?_
    intro x state k _
    simp only [prefixSearchStep, encBits_apply]
    split_ifs <;> simp
  refine ⟨R, hR_poly, fun x hx => ?_⟩
  set m := p.eval x.length with hm_def
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hRx : R x = [] := by simp [R, ← hm_def, hm0]
    rw [hm0, acceptCount_zero] at hx
    split_ifs at hx with htrue
    · exact ⟨by simp [hRx, hm0], by simpa [hRx] using htrue⟩
    · simp at hx
  · obtain ⟨hlen, hdens⟩ := prefixSearchStep_invariant hD_yes hD_no x hx m le_rfl
    rw [Nat.sub_self, pow_zero, mul_one, suffixAcceptCount_zero] at hdens
    refine ⟨hlen, ?_⟩
    split_ifs at hdens with htrue
    · exact htrue
    · omega

/-! ### `SingleWitnessRefuterExists → TargetedHSGExists` and `PromiseRP` derandomization -/

/-- **Targeted HSGs from deterministic refutation**: wrapping a single-witness refuter `R` into a
singleton list (filtering to length `p(|x|)`) yields a targeted hitting-set generator. -/
theorem targetedHSGExists_of_singleWitnessRefuterExists
    (hRef : SingleWitnessRefuterExists) : TargetedHSGExists := by
  intro p V hV
  obtain ⟨R, hR_poly, hR_hit⟩ := hRef p V hV
  let H (x : List Bool) : List (List Bool) :=
    if (R x).length == p.eval x.length then [R x] else []
  have hH_poly : ComputableInPolyTime H encBits (encList encBits) := by
    dsimp only [H]
    have hcond : ComputableInPolyTime (fun x => (R x).length == p.eval x.length)
        encBits encBool := by
      fun_prop
    have hsing : ComputableInPolyTime (fun x => [R x]) encBits (encList encBits) :=
      (ComputableInPolyTime.cons encBits).comp (hR_poly.prod (ComputableInPolyTime.const []))
    exact hcond.ite hsing (ComputableInPolyTime.const [])
  refine ⟨H, hH_poly, fun x r hr => ?_, fun x hx => ?_⟩
  · dsimp only [H] at hr
    split_ifs at hr with hlen
    · simp only [List.mem_singleton] at hr
      subst hr
      exact beq_iff_eq.1 hlen
    · simp at hr
  · obtain ⟨hlen, htrue⟩ := hR_hit x hx
    refine ⟨R x, ?_, htrue⟩
    simp [H, hlen]

/-- **One-sided derandomization from targeted HSGs**: if targeted hitting-set generators exist,
then `PromiseRP encBits ⊆ PromiseP encBits`. -/
theorem PromiseRP_subset_PromiseP_of_targetedHSGExists
    (hHSG : TargetedHSGExists) : PromiseRP encBits ⊆ PromiseP encBits := by
  intro Q hQ
  obtain ⟨p, V, hV, hsol⟩ := mem_PromiseRP_iff.1 hQ
  obtain ⟨H, hH_poly, hH_len, hH_hit⟩ := hHSG p V hV
  refine mem_PromiseP_iff.2 ⟨fun x => (H x).any fun r => V (x, r),
    ComputableInPolyTime.anyWithInput hH_poly hV, fun x hx => ?_, fun x hx => ?_⟩
  · rw [List.any_eq_true]
    exact hH_hit x ((hsol x).1 hx)
  · rw [List.any_eq_false]
    intro r hr
    rw [hsol.exists_certificate.2 x hx r (hH_len x r hr)]
    decide

/-! ### `TargetedHSGExists → PromiseBPP ⊆ PromiseP` via two-round Lautemann shifts -/

private theorem polynomial_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ih₁ ih₂
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab d)

private theorem two_mul_le_two_pow {a : ℕ} (ha : 1 ≤ a) : 2 * a ≤ 2 ^ a := by
  induction a with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have h := ih (by omega)
      rw [pow_succ']
      omega

/-- Total polynomial-time decoder for framed pairs of bitstrings. -/
private def pairBitsDecoder : Decoder (encProd encBits encBits) :=
  Decoder.bits.pair Decoder.bits

/-- The inner Lautemann shift-refutation verifier: given an encoded pair `(x, s)` (representing an
instance `x` and `q(|x|)` shift vectors of `p'(|x|)` bits packed into `s`) and a candidate seed
`r`, test whether every shifted seed `r ⊕ s_i` causes `V'` to reject. -/
private def lautemannInnerVerifier (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (ur : List Bool × List Bool) : Bool :=
  let xs := pairBitsDecoder.decode ur.1
  let m := p'.eval xs.1.length
  let k := q.eval xs.1.length
  !(List.range k).any fun i =>
    V' (xs.1, List.zipWith Bool.xor (BitString.listRow m 0 ur.2) (BitString.listRow m i xs.2))

private theorem computableInPolyTime_lautemannInnerVerifier (q p' : Polynomial ℕ)
    {V' : List Bool × List Bool → Bool}
    (hV' : ComputableInPolyTime V' (encProd encBits encBits) encBool) :
    ComputableInPolyTime (lautemannInnerVerifier q p' V') (encProd encBits encBits) encBool := by
  let encIn := encProd encBits encBits
  have hdec : ComputableInPolyTime (fun ur : List Bool × List Bool => pairBitsDecoder.decode ur.1)
      encIn (encProd encBits encBits) :=
    pairBitsDecoder.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encBits)
  have hx : ComputableInPolyTime (fun ur : List Bool × List Bool =>
      (pairBitsDecoder.decode ur.1).1) encIn encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp hdec
  have hs : ComputableInPolyTime (fun ur : List Bool × List Bool =>
      (pairBitsDecoder.decode ur.1).2) encIn encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp hdec
  have hr : ComputableInPolyTime (fun ur : List Bool × List Bool => ur.2) encIn encBits :=
    ComputableInPolyTime.snd encBits encBits
  have hm : ComputableInPolyTime
      (fun ur : List Bool × List Bool => p'.eval (pairBitsDecoder.decode ur.1).1.length)
      encIn encUnary := by fun_prop
  have hk : ComputableInPolyTime
      (fun ur : List Bool × List Bool => q.eval (pairBitsDecoder.decode ur.1).1.length)
      encIn encUnary := by fun_prop
  have hlist : ComputableInPolyTime
      (fun ur : List Bool × List Bool => List.range (q.eval (pairBitsDecoder.decode ur.1).1.length))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp hk
  let encBody := encProd encIn encUnary
  have hfst : ComputableInPolyTime (fun a : (List Bool × List Bool) × ℕ => a.1)
      encBody encIn := ComputableInPolyTime.fst encIn encUnary
  have hi : ComputableInPolyTime (fun a : (List Bool × List Bool) × ℕ => a.2)
      encBody encUnary := ComputableInPolyTime.snd encIn encUnary
  have hx' := hx.comp hfst
  have hs' := hs.comp hfst
  have hr' := hr.comp hfst
  have hm' := hm.comp hfst
  have hrowR := ComputableInPolyTime.bitsRowWithInput hm' (ComputableInPolyTime.const 0) hr'
  have hrowS := ComputableInPolyTime.bitsRowWithInput hm' hi hs'
  have hxor := ComputableInPolyTime.bitsZipWithInput Bool.xor hrowR hrowS
  have hbody : ComputableInPolyTime
      (fun a : (List Bool × List Bool) × ℕ =>
        V' ((pairBitsDecoder.decode (Prod.fst a.1)).1,
          List.zipWith Bool.xor
            (BitString.listRow (p'.eval (pairBitsDecoder.decode (Prod.fst a.1)).1.length) 0
              (Prod.snd a.1))
            (BitString.listRow (p'.eval (pairBitsDecoder.decode (Prod.fst a.1)).1.length) a.2
              (pairBitsDecoder.decode (Prod.fst a.1)).2)))
      encBody encBool := hV'.comp (hx'.prod hxor)
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.anyWithInput hlist hbody)

private theorem lautemannInnerVerifier_eq_true_iff (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s r : List Bool) :
    lautemannInnerVerifier q p' V' (encProd encBits encBits (x, s), r) = true ↔
      ∀ i : Fin (q.eval x.length),
        V' (x, List.ofFn (BitString.ofList (p'.eval x.length) r +
          BitString.block (BitString.ofList (q.eval x.length * p'.eval x.length) s) i)) =
            false := by
  unfold lautemannInnerVerifier
  rw [pairBitsDecoder.decode_enc]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.not_eq_true]
  constructor
  · intro h i
    have hi := h i.val i.isLt
    rw [BitString.listRow_zero, BitString.listRow_eq_ofFn (count := q.eval x.length) _ i,
      ← BitString.ofFn_add] at hi
    exact hi
  · intro h i hi
    have hi' := h ⟨i, hi⟩
    rw [BitString.listRow_zero, BitString.listRow_eq_ofFn (count := q.eval x.length) _ ⟨i, hi⟩,
      ← BitString.ofFn_add]
    exact hi'

private theorem acceptCount_lautemannInnerVerifier (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s : List Bool) {L : ℕ}
    (hL : p'.eval x.length ≤ L) :
    acceptCount (lautemannInnerVerifier q p' V') (encProd encBits encBits (x, s)) L =
      2 ^ (L - p'.eval x.length) *
        (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
          ∀ i : Fin (q.eval x.length),
            V' (x, List.ofFn (r +
              BitString.block (BitString.ofList (q.eval x.length * p'.eval x.length) s) i)) =
              false).card := by
  set m := p'.eval x.length
  set k := q.eval x.length
  set shifts := BitString.block (BitString.ofList (k * m) s)
  unfold acceptCount
  have h1 : (Finset.univ.filter fun r : BitString L =>
      lautemannInnerVerifier q p' V' (encProd encBits encBits (x, s), List.ofFn r) = true) =
      Finset.univ.filter fun r : BitString L =>
        ∀ i : Fin k,
          V' (x, List.ofFn (BitString.ofList m ((List.ofFn r).take m) + shifts i)) = false := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      lautemannInnerVerifier_eq_true_iff, BitString.ofList_take]
    rfl
  rw [h1, BitString.card_filter_take hL (fun w =>
    ∀ i : Fin k, V' (x, List.ofFn (BitString.ofList m w + shifts i)) = false)]
  congr 2
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.ofList_ofFn]

private theorem lautemann_yes_acceptCount_ge (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (H₁ : List Bool → List (List Bool))
    (x : List Bool) (hm_lt : p'.eval x.length < q.eval x.length * q.eval x.length)
    (hS_err : 2 ^ q.eval x.length *
      (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
        V' (x, List.ofFn r) = false).card ≤ 2 ^ p'.eval x.length) :
    let W := lautemannInnerVerifier q p' V'
    let U (xs : List Bool × List Bool) : Bool :=
      !(H₁ (encProd encBits encBits xs)).any fun r => W (encProd encBits encBits xs, r)
    2 ^ (q * p').eval x.length ≤ 2 * acceptCount U x ((q * p').eval x.length) := by
  intro W U
  set m := p'.eval x.length
  set k := q.eval x.length
  set S_err : Finset (BitString m) := Finset.univ.filter fun r => V' (x, List.ofFn r) = false
  have hbad_flat :
      2 * (Finset.univ.filter fun s : BitString (k * m) =>
        ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card ≤ 2 ^ (k * m) := by
    have heq : (Finset.univ.filter fun s : BitString (k * m) =>
        ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card =
        (Finset.univ.filter fun u : Fin k → BitString m =>
          ∃ r : BitString m, ∀ i : Fin k, r + u i ∈ S_err).card :=
      Finset.card_equiv BitString.blocksEquiv fun s => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.blocksEquiv_apply]
    rw [heq]
    exact BitString.two_mul_card_filter_exists_forall_add_mem_le S_err hS_err hm_lt
  have hsum :
      (Finset.univ.filter fun s : BitString (k * m) =>
          ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card +
        (Finset.univ.filter fun s : BitString (k * m) =>
          ¬ ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card =
        2 ^ (k * m) := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hgood_sub :
      (Finset.univ.filter fun s : BitString (k * m) =>
        ¬ ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err) ⊆
      Finset.univ.filter fun s : BitString (k * m) => U (x, List.ofFn s) = true := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_forall] at hs ⊢
    simp only [U, Bool.not_eq_true', List.any_eq_false]
    intro r _
    rw [Bool.not_eq_true]
    by_contra hW_true
    rw [Bool.not_eq_false] at hW_true
    have hW_all := (lautemannInnerVerifier_eq_true_iff q p' V' x (List.ofFn s) r).1 hW_true
    obtain ⟨i, hi⟩ := hs (BitString.ofList m r)
    have hfalse := hW_all i
    simp only [BitString.ofList_ofFn] at hfalse
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hfalse⟩)
  have hgood_le :
      (Finset.univ.filter fun s : BitString (k * m) =>
        ¬ ∃ r : BitString m, ∀ i : Fin k, r + BitString.block s i ∈ S_err).card ≤
        acceptCount U x (k * m) :=
    Finset.card_le_card hgood_sub
  have hmul : (q * p').eval x.length = k * m := Polynomial.eval_mul
  rw [hmul]
  omega

private theorem lautemann_no_inner_acceptCount_ge (q p' : Polynomial ℕ)
    (V' : List Bool × List Bool → Bool) (x s : List Bool)
    (hk_pos : 1 ≤ q.eval x.length)
    (hS_bad : 2 ^ q.eval x.length *
      (Finset.univ.filter fun r : BitString (p'.eval x.length) =>
        V' (x, List.ofFn r) = true).card ≤ 2 ^ p'.eval x.length) :
    let u := encProd encBits encBits (x, s)
    2 ^ p'.eval u.length ≤
      2 * acceptCount (lautemannInnerVerifier q p' V') u (p'.eval u.length) := by
  intro u
  set m := p'.eval x.length
  set k := q.eval x.length
  set L := p'.eval u.length
  have hm_le_L : m ≤ L := polynomial_eval_mono p' (by
    simpa only [u, encBits_apply] using length_le_encProd_left encBits encBits (x, s))
  set S_bad : Finset (BitString m) := Finset.univ.filter fun r => V' (x, List.ofFn r) = true
  have hcover := BitString.two_mul_card_filter_exists_add_mem_le S_bad hS_bad
    (two_mul_le_two_pow hk_pos) (BitString.block (BitString.ofList (k * m) s))
  have hsum :
      (Finset.univ.filter fun r : BitString m =>
          ∃ i : Fin k, r + BitString.block (BitString.ofList (k * m) s) i ∈ S_bad).card +
        (Finset.univ.filter fun r : BitString m =>
          ¬ ∃ i : Fin k, r + BitString.block (BitString.ofList (k * m) s) i ∈ S_bad).card =
        2 ^ m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hgood_r_eq :
      (Finset.univ.filter fun r : BitString m =>
        ¬ ∃ i : Fin k, r + BitString.block (BitString.ofList (k * m) s) i ∈ S_bad) =
      Finset.univ.filter fun r : BitString m =>
        ∀ i : Fin k,
          V' (x, List.ofFn (r + BitString.block (BitString.ofList (k * m) s) i)) = false := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, S_bad, Bool.not_eq_true]
  have hhalf_m :
      2 ^ m ≤ 2 * (Finset.univ.filter fun r : BitString m =>
        ∀ i : Fin k,
          V' (x, List.ofFn (r + BitString.block (BitString.ofList (k * m) s) i)) = false).card := by
    rw [← hgood_r_eq]
    omega
  rw [acceptCount_lautemannInnerVerifier q p' V' x s hm_le_L]
  have hpow_split : 2 ^ L = 2 ^ (L - m) * 2 ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm_le_L]
  rw [hpow_split, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left (2 ^ (L - m)) hhalf_m

/-- **Full `PromiseBPP` derandomization from targeted HSGs** ([AndreevClementiRolim1998],
[ChenTellWilliams2023]; via Lautemann's shift-covering argument [Lautemann1983], [AroraBarak09]):
if targeted hitting-set generators exist, then `PromiseBPP encBits ⊆ PromiseP encBits`. -/
theorem PromiseBPP_subset_PromiseP_of_targetedHSGExists
    (hHSG : TargetedHSGExists) : PromiseBPP encBits ⊆ PromiseP encBits := by
  intro Q hQ
  obtain ⟨p₀, V₀, hV₀, hQ₀⟩ := mem_PromiseBPP_iff.1 hQ
  let q : Polynomial ℕ := 12 * p₀ + 1
  let p' : Polynomial ℕ := 12 * q * p₀
  let V' : List Bool × List Bool → Bool := Complexity.repeatMajority encBits (6 * q) p₀ V₀
  have hV'_poly : ComputableInPolyTime V' (encProd encBits encBits) encBool :=
    computableInPolyTime_repeatMajority hV₀ (6 * q) p₀
  have hQ' : Q.SolvesWithErrorExponent encBits q p' V' := hQ₀.repeatMajority q
  let W := lautemannInnerVerifier q p' V'
  have hW_poly : ComputableInPolyTime W (encProd encBits encBits) encBool :=
    computableInPolyTime_lautemannInnerVerifier q p' hV'_poly
  obtain ⟨H₁, hH₁_poly, _, hH₁_hit⟩ := hHSG p' W hW_poly
  let U (xs : List Bool × List Bool) : Bool :=
    !(H₁ (encProd encBits encBits xs)).any fun r => W (encProd encBits encBits xs, r)
  have hencProd : ComputableInPolyTime
      (fun xs : List Bool × List Bool => encProd encBits encBits xs)
      (encProd encBits encBits) encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hU_poly : ComputableInPolyTime U (encProd encBits encBits) encBool := by
    have hH₁_xs : ComputableInPolyTime (fun xs : List Bool × List Bool =>
        H₁ (encProd encBits encBits xs)) (encProd encBits encBits) (encList encBits) :=
      hH₁_poly.comp hencProd
    have hW_xs : ComputableInPolyTime
        (fun a : (List Bool × List Bool) × List Bool => W (encProd encBits encBits a.1, a.2))
        (encProd (encProd encBits encBits) encBits) encBool := by
      polytime
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hH₁_xs hW_xs)
  obtain ⟨H₂, hH₂_poly, _, hH₂_hit⟩ := hHSG (q * p') U hU_poly
  refine mem_PromiseP_iff.2 ⟨fun x => (H₂ x).any fun s => U (x, s),
    ComputableInPolyTime.anyWithInput hH₂_poly hU_poly, ?_, ?_⟩
  · intro x hx
    have hm_lt : p'.eval x.length < q.eval x.length * q.eval x.length := by
      have hk_eq : q.eval x.length = 12 * p₀.eval x.length + 1 := by simp [q]
      have hm_eq : p'.eval x.length = 12 * q.eval x.length * p₀.eval x.length := by simp [p']
      rw [hm_eq, hk_eq]
      nlinarith
    rw [List.any_eq_true]
    exact hH₂_hit x (lautemann_yes_acceptCount_ge q p' V' H₁ x hm_lt ((hQ' x).1 hx))
  · intro x hx
    have hk_pos : 1 ≤ q.eval x.length := by simp [q]
    rw [List.any_eq_false]
    intro s _
    rw [Bool.not_eq_true]
    obtain ⟨r, hr_mem, hr_hit⟩ := hH₁_hit (encProd encBits encBits (x, s))
      (lautemann_no_inner_acceptCount_ge q p' V' x s hk_pos ((hQ' x).2 hx))
    simp only [U, Bool.not_eq_false', List.any_eq_true]
    exact ⟨r, hr_mem, hr_hit⟩

/-! ### Main 3-way equivalence and `BPP = P` corollary -/

/-- **Chen–Tell–Williams three-way equivalence** [ChenTellWilliams2023]: on standard bitstrings
`encBits`, full `PromiseBPP` derandomization (`PromiseBPP encBits ⊆ PromiseP encBits`), existence
of targeted hitting-set generators (`TargetedHSGExists`), and existence of deterministic
single-witness refuters (`SingleWitnessRefuterExists`) are all equivalent. -/
theorem PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation :
    (PromiseBPP encBits ⊆ PromiseP encBits ↔ TargetedHSGExists) ∧
      (TargetedHSGExists ↔ SingleWitnessRefuterExists) := by
  have h1 : PromiseBPP encBits ⊆ PromiseP encBits → SingleWitnessRefuterExists :=
    singleWitnessRefuterExists_of_PromiseBPP_subset_PromiseP
  have h2 : SingleWitnessRefuterExists → TargetedHSGExists :=
    targetedHSGExists_of_singleWitnessRefuterExists
  have h3 : TargetedHSGExists → PromiseBPP encBits ⊆ PromiseP encBits :=
    PromiseBPP_subset_PromiseP_of_targetedHSGExists
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨fun h => h1 (h3 h), h2⟩⟩

/-- **`BPP = P` from targeted HSGs**: if targeted hitting-set generators exist, then
`BPP encBits = P encBits`. -/
theorem BPP_eq_P_of_targetedHSGExists (hHSG : TargetedHSGExists) :
    BPP encBits = P encBits := by
  refine Set.Subset.antisymm (fun A hA => ?_) P_subset_BPP
  exact ofSet_mem_PromiseP.1
    (PromiseBPP_subset_PromiseP_of_targetedHSGExists hHSG (ofSet_mem_PromiseBPP.2 hA))

/-! ### Infinitely-often (`i.o.`) targeted hitting-set generators -/

/-- A deterministic polynomial-time generator `H` is an **infinitely-often targeted hitting-set
generator** for a verifier `V` with coin-length polynomial `p` when `H x` always outputs strings of
length `p(|x|)` and, for infinitely many input lengths `N`, hits `V (x, ·)` on every length-`N`
input `x` whose acceptance density is at least `1 / 2`. -/
@[expose]
def IsFrequentlyTargetedHSG (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (H : List Bool → List (List Bool)) : Prop :=
  ComputableInPolyTime H encBits (encList encBits) ∧
    (∀ x, ∀ r ∈ H x, r.length = p.eval x.length) ∧
    ∃ᶠ N : ℕ in atTop, ∀ x : List Bool, x.length = N →
      2 ^ p.eval x.length ≤ 2 * acceptCount V x (p.eval x.length) →
        ∃ r ∈ H x, V (x, r) = true

/-- Every targeted hitting-set generator is in particular an infinitely-often targeted
hitting-set generator. -/
theorem IsTargetedHSG.isFrequentlyTargetedHSG {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {H : List Bool → List (List Bool)}
    (hH : IsTargetedHSG p V H) : IsFrequentlyTargetedHSG p V H := by
  obtain ⟨hpoly, hlen, hhit⟩ := hH
  exact ⟨hpoly, hlen,
    Filter.Eventually.frequently (Filter.Eventually.of_forall fun _ x _ hx => hhit x hx)⟩

/-- **Infinitely-often targeted hitting-set generators exist** for every polynomial-time verifier on
standard bitstrings `encBits`. -/
@[expose]
def FrequentlyTargetedHSGExists : Prop :=
  ∀ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    ComputableInPolyTime V (encProd encBits encBits) encBool →
      ∃ H, IsFrequentlyTargetedHSG p V H

/-- **Per-verifier infinitely-often `PromiseRP` derandomization**: if `V` is a polynomial-time
one-sided-error solver for `Q` with coin-length polynomial `p`, `H` is an infinitely-often targeted
hitting-set generator for `(p, V)`, and `Q.yes ∪ Q.no` is nonempty at all sufficiently large input
lengths (`hinh`), then `Q` lies in slice-inhabited `i.o.-PromiseP`
(`Q ∈ InfinitelyOftenPromise encBits (P encBits)`). -/
theorem mem_InfinitelyOftenPromise_P_of_solvesWithOneSidedError_isFrequentlyTargetedHSG
    {Q : PromiseProblem (List Bool)} {p : Polynomial ℕ}
    {V : List Bool × List Bool → Bool} {H : List Bool → List (List Bool)}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool)
    (hQ : Q.SolvesWithOneSidedError encBits p V)
    (hH : IsFrequentlyTargetedHSG p V H)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ x : List Bool, (x ∈ Q.yes ∨ x ∈ Q.no) ∧ x.length = N) :
    Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  obtain ⟨hH_poly, hH_len, hH_freq⟩ := hH
  let f : List Bool → Bool := fun x => (H x).any fun r => V (x, r)
  refine ⟨{x | f x = true},
    ⟨f, ComputableInPolyTime.anyWithInput hH_poly hV, fun _ => Iff.rfl⟩,
    (hH_freq.and_eventually hinh).mono fun N ⟨hN, hN_inh⟩ =>
      ⟨by simpa only [encBits_apply] using hN_inh, fun x hx => ⟨fun hxy => ?_, fun hxn => ?_⟩⟩⟩
  · simp only [Set.mem_ofPred_eq, f, List.any_eq_true]
    exact hN x (by simpa only [encBits_apply] using hx) ((hQ x).1 hxy)
  · simp only [Set.mem_ofPred_eq, f, Bool.not_eq_true, List.any_eq_false]
    intro r hr
    exact hQ.exists_certificate.2 x hxn r (hH_len x r hr)

/-- **Infinitely-often `PromiseRP` derandomization from infinitely-often targeted HSGs**: if every
polynomial-time verifier admits an infinitely-often targeted hitting-set generator, then every
`Q ∈ PromiseRP encBits` whose promise domain is eventually slice-inhabited lies in
`InfinitelyOftenPromise encBits (P encBits)`. -/
theorem mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG
    (hHSG : FrequentlyTargetedHSGExists)
    {Q : PromiseProblem (List Bool)} (hQ : Q ∈ PromiseRP encBits)
    (hinh : ∀ᶠ N : ℕ in atTop, ∃ x : List Bool, (x ∈ Q.yes ∨ x ∈ Q.no) ∧ x.length = N) :
    Q ∈ InfinitelyOftenPromise encBits (P encBits) := by
  obtain ⟨p, V, hV, hsol⟩ := mem_PromiseRP_iff.1 hQ
  obtain ⟨H, hH⟩ := hHSG p V hV
  exact mem_InfinitelyOftenPromise_P_of_solvesWithOneSidedError_isFrequentlyTargetedHSG
    hV hsol hH hinh

/-- **Infinitely-often `RP ⊆ i.o.-P` on canonical bitstrings (`encBits`)** from infinitely-often
targeted hitting-set generators: discharges slice nonemptiness unconditionally via
`List.replicate N false`. -/
theorem RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG
    (hHSG : FrequentlyTargetedHSGExists)
    {A : Set (List Bool)} (hA : A ∈ RP encBits) :
    A ∈ InfinitelyOften encBits (P encBits) :=
  ofSet_mem_InfinitelyOftenPromise.1 <|
    mem_InfinitelyOftenPromise_P_of_isFrequentlyTargetedHSG hHSG (ofSet_mem_PromiseRP.2 hA)
      (Eventually.of_forall fun N =>
        ⟨List.replicate N false, Classical.em _, List.length_replicate⟩)

end Cslib.Complexity
