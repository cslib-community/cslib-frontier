/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Cslib.Computability.Circuit.Complexity
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Complexity.Classes.BPP.TargetedHSGRefutation
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Languages.Slice
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Decoding
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization.CircuitPRG
import CslibFrontier.Computability.Complexity.Classes.BPP.HardnessTradeoffs
import CslibFrontier.Computability.Complexity.Classes.BPP.WorstCaseHardness
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Black-box Nisan–Wigderson targeted HSGs from `E`/`FP` De Morgan hardness and dense SAT finder

This module connects worst-case De Morgan circuit lower bounds in `E` and `FP` to the targeted
hitting-set / refutation framework of [Chen, Tell, and Williams][ChenTellWilliams2023]
(`TargetedHSGRefutation.lean`):

1. **Exponential `E` and `FP` De Morgan hardness ⇒ black-box NW targeted HSGs (all lengths and
   infinitely often):**
   * `targetedHSGExists_of_eventually_two_pow_le_complexity`: composing
     `PromiseBPP_subset_PromiseP_of_eventually_two_pow_le_complexity` ([ImpagliazzoWigderson1997],
     [SudanTrevisanVadhan2001], [NisanWigderson1994]) with the three-way equivalence of
     [ChenTellWilliams2023] derives `TargetedHSGExists`, `SingleWitnessRefuterExists`,
     `PromiseBPP encBits ⊆ PromiseP encBits`, and `BPP encBits = P encBits` from eventual
     exponential worst-case De Morgan hardness in `E encBits`.
   * `frequentlyTargetedHSGExists_of_frequently_two_pow_le_complexity`: applies the shared
     infinitely-often Nisan–Wigderson generator (`exists_io_nw_generator`) to obtain
     `FrequentlyTargetedHSGExists` and `RP encBits ⊆ InfinitelyOften encBits (P encBits)` from
     infinitely-often exponential worst-case De Morgan hardness in `E encBits`.
   * `targetedHSGExists_of_FP_deMorgan_hard` and `frequentlyTargetedHSGExists_of_FP_deMorgan_hard`:
     specialize both endpoints to any `F ∈ FP` whose `n`-variable truth tables
     `ttSlice F (List.replicate (2 ^ n) false)` require De Morgan circuit size at least
     `2 ^ (γ * n)` (`0 < γ`; non-vacuous for `0 < γ < 1`), by reducing `F` to a language in
     `E encBits` via `setOf_mem_E_of_computableInPolyTime_pad`. Unlike [ChenTell2021]'s uniform
     non-black-box instance-wise reconstruction, these theorems take non-uniform hardness and use
     black-box Nisan–Wigderson reconstruction.
2. **White-box `Search-BPP ⊆ FP` dense SAT witness finder:**
   `SingleWitnessRefuterExists` yields a deterministic polynomial-time algorithm finding a
   satisfying assignment for every De Morgan circuit (`Boolean.encCircuit 1`) accepting at least
   half of its `2 ^ n` inputs (`exists_polyTime_deMorgan_dense_sat_finder_of_refutation`).

## Main definitions

* `Cslib.Complexity.ttSlice`: truth table on `⌊log₂ |y|⌋` bits extracted from `F y`.

## Main results

* `Cslib.Complexity.targetedHSGExists_of_eventually_two_pow_le_complexity`: eventual exponential
  worst-case De Morgan hardness in `E` implies `TargetedHSGExists`, `SingleWitnessRefuterExists`,
  `PromiseBPP encBits ⊆ PromiseP encBits`, and `BPP encBits = P encBits`.
* `Cslib.Complexity.targetedHSGExists_of_FP_deMorgan_hard`: `FP` truth-table specialization on
  `List.replicate (2 ^ n) false` slices.
* `Cslib.Complexity.frequentlyTargetedHSGExists_of_frequently_two_pow_le_complexity`:
  infinitely-often exponential worst-case De Morgan hardness in `E` implies
  `FrequentlyTargetedHSGExists` and `RP encBits ⊆ InfinitelyOften encBits (P encBits)`.
* `Cslib.Complexity.frequentlyTargetedHSGExists_of_FP_deMorgan_hard`: infinitely-often `FP`
  truth-table specialization on `List.replicate (2 ^ n) false` slices.
* `Cslib.Complexity.exists_polyTime_deMorgan_dense_sat_finder_of_refutation`:
  `SingleWitnessRefuterExists` implies a polynomial-time dense De Morgan SAT witness finder.

## References

* [L. Chen, R. Tell, *Hardness vs Randomness, Revised: Uniform, Non-Black-Box, and
  Instance-Wise*][ChenTell2021]
* [L. Chen, R. Tell, R. R. Williams, *Derandomization vs Refutation: A Unified Framework for
  Characterizing Derandomization*][ChenTellWilliams2023]
* [R. Impagliazzo, A. Wigderson, *P = BPP if E requires exponential circuits: Derandomizing the
  XOR lemma*][ImpagliazzoWigderson1997]
* [N. Nisan, A. Wigderson, *Hardness vs. Randomness*][NisanWigderson1994]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Filter Finset

/-! ### Truth-table slicing and reduction from `FP` truth tables to `E` -/

/-- Truth table on `Nat.log 2 y.length` bits extracted from the output bitstring `F y` via
little-endian bit indexing `BitString.equivFin`. -/
def ttSlice (F : List Bool → List Bool) (y : List Bool) :
    BooleanFunction (Nat.log 2 y.length) :=
  fun i => (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false

/-- Unfolding rule for `ttSlice`. -/
@[simp]
theorem ttSlice_apply (F : List Bool → List Bool) (y : List Bool)
    (i : BitString (Nat.log 2 y.length)) :
    ttSlice F y i = (F y).getD (BitString.equivFin (Nat.log 2 y.length) i).val false := by
  rfl

/-- Language associated to `F : List Bool → List Bool` by evaluating `F` on `0 ^ (2 ^ |w|)` and
reading bit `lsbValue w`. -/
private def fpTableLanguage (F : List Bool → List Bool) : Language Bool :=
  {w | (F (List.replicate (2 ^ w.length) false)).getD (BitString.lsbValue w) false = true}

private theorem fpTableLanguage_mem_E {F : List Bool → List Bool}
    (hF : ComputableInPolyTime F encBits encBits) :
    (fpTableLanguage F : Set (List Bool)) ∈ E encBits := by
  let Ψ : List Bool × ℕ → Bool := fun p =>
    (F (List.replicate p.2 false)).getD (BitString.boundedBinaryValue p.2 p.1.reverse) false
  have hΨ : ComputableInPolyTime Ψ (encProd encBits encUnary) encBool := by
    polytime [Ψ]
  have heq :
      (fpTableLanguage F : Set (List Bool)) = {y : List Bool | Ψ (y, 2 ^ y.length) = true} := by
    ext w
    change (F (List.replicate (2 ^ w.length) false)).getD (BitString.lsbValue w) false = true ↔
      Ψ (w, 2 ^ w.length) = true
    simp only [Ψ, BitString.boundedBinaryValue_eq, ← BitString.lsbValue_eq_binaryValue_reverse,
      Nat.min_eq_right (BitString.lsbValue_lt w).le]
  exact heq ▸ setOf_mem_E_of_computableInPolyTime_pad hΨ

private theorem complexity_fpTableLanguage_slice (F : List Bool → List Bool) (n : ℕ) :
    complexity Boolean.interpretation (single ((fpTableLanguage F).slice n)) =
      complexity Boolean.interpretation (single (ttSlice F (List.replicate (2 ^ n) false))) := by
  have hlen : Nat.log 2 (List.replicate (2 ^ n) false).length = n := by
    rw [List.length_replicate, Nat.log_pow one_lt_two]
  have hcast : ∀ {m : ℕ} (hm : m = n),
      complexity Boolean.interpretation (single ((fpTableLanguage F).slice n)) =
        complexity Boolean.interpretation (single fun i : BitString m =>
          (F (List.replicate (2 ^ n) false)).getD (BitString.equivFin m i).val false) := by
    rintro m rfl
    congr 2
    funext i
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change (F (List.replicate (2 ^ (List.ofFn i).length) false)).getD
        (BitString.lsbValue (List.ofFn i)) false = true ↔ _
    rw [List.length_ofFn, BitString.lsbValue_ofFn]
  exact hcast hlen

/-! ### Exponential `E` and `FP` De Morgan hardness ⇒ targeted HSGs (all lengths and i.o.) -/

/-- **Exponential worst-case De Morgan hardness in `E` ⇒ `TargetedHSGExists` and refutation**:
if some language `L ∈ E encBits` has slices requiring non-uniform De Morgan circuit size at least
`2 ^ (γ * n)` for all sufficiently large `n` (`γ > 0`; instances with `γ ≥ 1` are vacuous since
every `n`-bit Boolean function has De Morgan circuit size `O(2 ^ n / n)`, so the non-vacuous
regime is `0 < γ < 1`), then `TargetedHSGExists`, `SingleWitnessRefuterExists`,
`PromiseBPP encBits ⊆ PromiseP encBits`, and `BPP encBits = P encBits` all hold (composing
[ImpagliazzoWigderson1997], [SudanTrevisanVadhan2001], [NisanWigderson1994], and
[ChenTellWilliams2023]). -/
theorem targetedHSGExists_of_eventually_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity Boolean.interpretation (single (L.slice n))) :
    TargetedHSGExists ∧ SingleWitnessRefuterExists ∧
      PromiseBPP encBits ⊆ PromiseP encBits ∧ BPP encBits = P encBits := by
  have hP : PromiseBPP encBits ⊆ PromiseP encBits :=
    PromiseBPP_subset_PromiseP_of_eventually_two_pow_le_complexity hL hγ hard encBits
  have hT : TargetedHSGExists :=
    PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation.1.1 hP
  exact ⟨hT, PromiseBPP_subset_PromiseP_iff_targetedHSG_iff_refutation.2.1 hT, hP,
    BPP_eq_P_of_targetedHSGExists hT⟩

/-- **Non-uniform De Morgan hardness of `F ∈ FP` truth tables ⇒ `TargetedHSGExists` and
refutation**: if `F ∈ FP` outputs truth tables `ttSlice F (List.replicate (2 ^ n) false)`
requiring non-uniform De Morgan circuit size at least `2 ^ (γ * n)` for all sufficiently large `n`
(`γ > 0`; non-vacuous for `0 < γ < 1`), then `TargetedHSGExists`, `SingleWitnessRefuterExists`,
`PromiseBPP encBits ⊆ PromiseP encBits`, and `BPP encBits = P encBits` hold via black-box
Nisan–Wigderson reconstruction (reducing `F` to a language in `E encBits` on `0 ^ (2 ^ n)` slices;
distinct from [ChenTell2021]'s uniform non-black-box instance-wise reconstruction). -/
theorem targetedHSGExists_of_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hhard : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤
        complexity Boolean.interpretation (single (ttSlice F (List.replicate (2 ^ n) false)))) :
    TargetedHSGExists ∧ SingleWitnessRefuterExists ∧
      PromiseBPP encBits ⊆ PromiseP encBits ∧ BPP encBits = P encBits :=
  targetedHSGExists_of_eventually_two_pow_le_complexity (fpTableLanguage_mem_E hF) hγ
    (hhard.mono fun n hn => by rwa [complexity_fpTableLanguage_slice])

/-- **Infinitely-often exponential worst-case De Morgan hardness in `E` ⇒
`FrequentlyTargetedHSGExists`**: if some language `L ∈ E encBits` has slices requiring
non-uniform De Morgan circuit size at least `2 ^ (γ * n)` for infinitely many `n` (`γ > 0`;
instances with `γ ≥ 1` are vacuous since every `n`-bit Boolean function has De Morgan circuit size
`O(2 ^ n / n)`, so the non-vacuous regime is `0 < γ < 1`), then `FrequentlyTargetedHSGExists` and
`RP encBits ⊆ InfinitelyOften encBits (P encBits)` hold via the infinitely-often Nisan–Wigderson
generator (`exists_io_nw_generator`). -/
theorem frequentlyTargetedHSGExists_of_frequently_two_pow_le_complexity
    {L : Language Bool} (hL : (L : Set (List Bool)) ∈ E encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hard : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤ complexity Boolean.interpretation (single (L.slice n))) :
    FrequentlyTargetedHSGExists ∧ RP encBits ⊆ InfinitelyOften encBits (P encBits) := by
  have hFT : FrequentlyTargetedHSGExists := by
    intro p V hV
    obtain ⟨c, a, hca⟩ := exists_complexity_verifierTest_le (enc := encBits) p hV
    obtain ⟨gen, seedFn, hgen_pt, hseed_pt, hseed_poly, hgen_len, hfreq⟩ :=
      exists_io_nw_generator (V := V) hL hγ hard encBits List.length
        ComputableInPolyTime.length_bits (fun _ => True) p (fun N => c * (N + 1) ^ a) (by fun_prop)
        fun x _ => by
          have h := (hca x).2 (p.eval x.length) le_rfl
          simp only [encBits_apply] at h
          have htake : (fun y : BitString (p.eval x.length) =>
              V (x, (List.ofFn y).take (p.eval x.length))) =
              (fun y : BitString (p.eval x.length) => V (x, List.ofFn y)) := by
            funext y
            rw [List.take_of_length_le (by simp)]
          rw [htake] at h
          exact h.trans (Nat.le_add_right _ 2)
    refine ⟨fun x => (BitString.enumList (seedFn x)).map (gen x),
      ComputableInPolyTime.mapWithInput
        (ComputableInPolyTime.bitsEnumList_of_polyBounded hseed_pt hseed_poly) hgen_pt,
      fun x r hr => ?_,
      hfreq.mono fun N hN x hx hdens => ?_⟩
    · obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr
      exact hgen_len x z
    · have hgap := hN x hx trivial
      rw [hx] at hdens
      have hreal_dense : (1 / 2 : ℝ) ≤ (acceptCount V x (p.eval N) : ℝ) / (2 : ℝ) ^ p.eval N := by
        rw [le_div_iff₀ (by positivity)]
        cast_linarith
      have hpos : (0 : ℝ) <
          (#{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} : ℝ) /
            (2 : ℝ) ^ seedFn x := by
        rcases abs_sub_lt_iff.1 hgap with ⟨_, hlt⟩
        linarith
      have hcard : 0 < #{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} := by
        by_contra h0
        have h0' : #{z : BitString (seedFn x) | V (x, gen x (List.ofFn z)) = true} = 0 := by omega
        rw [h0', Nat.cast_zero, zero_div] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨z, hz⟩ := Finset.card_pos.1 hcard
      exact ⟨gen x (List.ofFn z),
        List.mem_map.2 ⟨List.ofFn z, BitString.mem_enumList.2 List.length_ofFn, rfl⟩,
        (Finset.mem_filter.1 hz).2⟩
  exact ⟨hFT, fun _ hA => RP_subset_InfinitelyOften_P_of_isFrequentlyTargetedHSG hFT hA⟩

/-- **Infinitely-often non-uniform De Morgan hardness of `F ∈ FP` truth tables ⇒
`FrequentlyTargetedHSGExists`**: if `F ∈ FP` outputs truth tables
`ttSlice F (List.replicate (2 ^ n) false)` requiring non-uniform De Morgan circuit size at least
`2 ^ (γ * n)` for infinitely many `n` (`γ > 0`; non-vacuous for `0 < γ < 1`), then
`FrequentlyTargetedHSGExists` and `RP encBits ⊆ InfinitelyOften encBits (P encBits)` hold via
black-box Nisan–Wigderson reconstruction (reducing `F` to `E encBits` on `0 ^ (2 ^ n)` slices;
distinct from [ChenTell2021]'s uniform non-black-box instance-wise reconstruction). -/
theorem frequentlyTargetedHSGExists_of_FP_deMorgan_hard
    {F : List Bool → List Bool} (hF : ComputableInPolyTime F encBits encBits)
    {γ : ℝ} (hγ : 0 < γ)
    (hio : ∃ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (γ * n) ≤
        complexity Boolean.interpretation (single (ttSlice F (List.replicate (2 ^ n) false)))) :
    FrequentlyTargetedHSGExists ∧ RP encBits ⊆ InfinitelyOften encBits (P encBits) :=
  frequentlyTargetedHSGExists_of_frequently_two_pow_le_complexity (fpTableLanguage_mem_E hF) hγ
    (hio.mono fun n hn => by rwa [complexity_fpTableLanguage_slice])

/-! ### White-box `Search-BPP ⊆ FP` dense SAT witness finder -/

private def denseCircuitDecoder : Decoder (encProd encUnary Boolean.encCode) :=
  Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list (Decoder.pair Boolean.decOp (Decoder.list Decoder.nat)))
      (Decoder.list Decoder.nat))

private def denseSatEval : List Bool × List Bool → Bool := fun (x, w) =>
  let dec := denseCircuitDecoder.decode x
  Boolean.evalOutput (List.take dec.1 (w ++ List.replicate dec.1 false)) dec.2.1
    (dec.2.2.getD 0 0)

private theorem denseSatEval_encCircuit (c : Σ n, Circuit Boolean.signature n 1)
    (w : List Bool) :
    denseSatEval (Boolean.encCircuit 1 c, w) =
      c.2.eval Boolean.interpretation (BitString.ofList c.1 w) 0 := by
  simp only [denseSatEval, Boolean.encCircuit_apply, denseCircuitDecoder.decode_enc]
  exact (Circuit.eval_ofList_eq_evalOutput c.2 w 0).symm

private theorem computableInPolyTime_denseSatEval :
    ComputableInPolyTime denseSatEval (encProd encBits encBits) encBool := by
  have _ := denseCircuitDecoder.computableInPolyTime
  polytime [denseSatEval]

/-- **White-box `Search-BPP ⊆ FP` dense SAT witness finder**: under `SingleWitnessRefuterExists`,
there exists a deterministic polynomial-time algorithm `R` mapping any De Morgan circuit
`c = ⟨n, C⟩` (`Boolean.encCircuit 1`) to a length-`n` assignment satisfying `C` whenever `C`
accepts at least half of its `2 ^ n` inputs (`2 ^ n ≤ 2 * C.satCount`). -/
theorem exists_polyTime_deMorgan_dense_sat_finder_of_refutation
    (href : SingleWitnessRefuterExists) :
    ∃ R : (Σ n, Circuit Boolean.signature n 1) → List Bool,
      ComputableInPolyTime R (Boolean.encCircuit 1) encBits ∧
        ∀ c : Σ n, Circuit Boolean.signature n 1,
          2 ^ c.1 ≤ 2 * c.2.satCount Boolean.interpretation →
            (R c).length = c.1 ∧
              c.2.eval Boolean.interpretation (BitString.ofList c.1 (R c)) 0 = true := by
  obtain ⟨R_raw, hR_comp, hR_spec⟩ :=
    href Polynomial.X denseSatEval computableInPolyTime_denseSatEval
  refine ⟨fun c => (R_raw (Boolean.encCircuit 1 c)).take c.1, ?_, fun c hdense => ?_⟩
  · have harity : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 => c.1)
        (Boolean.encCircuit 1) encUnary :=
      (ComputableInPolyTime.fst _ _).comp (Boolean.computableInPolyTime_arity_code 1)
    have hbits : ComputableInPolyTime (fun c : Σ n, Circuit Boolean.signature n 1 =>
        Boolean.encCircuit 1 c) (Boolean.encCircuit 1) encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    polytime
  · let x := Boolean.encCircuit 1 c
    have hcx : c.1 ≤ x.length := Boolean.le_length_encCircuit c
    have htake_eval : acceptCount denseSatEval x x.length =
        #{r : BitString x.length |
          c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.take c.1 (List.ofFn r)))
            0 = true} :=
      congrArg Finset.card (Finset.filter_congr fun r _ => by
        rw [denseSatEval_encCircuit, BitString.ofList_take])
    have heqv_card :
        #{u : BitString c.1 |
            c.2.eval Boolean.interpretation (BitString.ofList c.1 (List.ofFn u)) 0 = true} =
          c.2.satCount Boolean.interpretation :=
      congrArg Finset.card (Finset.filter_congr fun u _ => by rw [BitString.ofList_ofFn])
    have hpow : 2 ^ Polynomial.eval x.length Polynomial.X ≤
        2 * acceptCount denseSatEval x (Polynomial.eval x.length Polynomial.X) := by
      simp only [Polynomial.eval_X, htake_eval,
        BitString.card_filter_take hcx
          (fun u => c.2.eval Boolean.interpretation (BitString.ofList c.1 u) 0 = true),
        heqv_card]
      calc 2 ^ x.length = 2 ^ (x.length - c.1) * 2 ^ c.1 := by
            rw [← pow_add, Nat.sub_add_cancel hcx]
        _ ≤ 2 ^ (x.length - c.1) * (2 * c.2.satCount Boolean.interpretation) :=
            Nat.mul_le_mul_left _ hdense
        _ = 2 * (2 ^ (x.length - c.1) * c.2.satCount Boolean.interpretation) := by ring
    obtain ⟨hlen, hsat⟩ := hR_spec x hpow
    simp only [Polynomial.eval_X] at hlen
    rw [denseSatEval_encCircuit, ← BitString.ofList_take] at hsat
    exact ⟨by rw [List.length_take, hlen, min_eq_left hcx], hsat⟩

/-! ### Checked boundary witnesses -/

/-- Concrete `ttSlice` little-endian indexing witness. -/
private example :
    ttSlice id [true, false, true, true] ![false, false] = true ∧
    ttSlice id [true, false, true, true] ![true, false] = false ∧
    ttSlice id [true, false, true, true] ![false, true] = true := by
  decide

end Cslib.Complexity
