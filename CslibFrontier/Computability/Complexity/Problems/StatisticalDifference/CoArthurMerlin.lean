/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.SetLowerBound
public import CslibFrontier.Computability.Complexity.Classes.NoninteractiveZeroKnowledge
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Overlap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.StatisticalDistance.BindBad
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith

/-!
# Certifying overlap between two circuit output distributions and `NISZK ⊆ coAM ⊆ Σ₂ᵖ`

This module provides an intermediate step toward the coAM direction of
[Sahai and Vadhan, Corollary 4.5][SahaiVadhan2003]: a co-Arthur–Merlin protocol for every total
language in `ReducibleToSD`
(`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.Reducible`). It is not the
containment for interactive statistical zero knowledge; the interactive `SZK` definition and the
Sahai–Vadhan completeness equivalence remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

For each possible output, two independent affine hashes test whether both circuits have
preimages mapping to zero. The level selector gives weight `2 ^ j` to hashes with `j` output
bits. Four preimages certify the two tests. After polarization, the number of certified
strings separates near from far samplers by a factor of two. The Goldwasser–Sipser set
lower bound protocol gives an AM protocol for the complement.

Using uniform circuit compilation and Sahai–Vadhan polarization, this module also reduces the
complement of every language in `NISZK` (non-interactive statistical zero knowledge in the
common random string model of [Dixon, Gayen, Pavan and Vinodchandran,
Definitions 2.2–2.3][DixonGayenPavanVinodchandran2020]) to `StatisticalDifference (2 / 3) (5 / 12)`
and hence to `ReducibleToSD`, yielding `NISZK ⊆ coAM` and `NISZK ⊆ Σ₂ᵖ` (Goldreich–Sahai–Vadhan,
1999, combined with [SahaiVadhan2003], [Babai1985], and [BabaiMoran1988]).

## Main results

* `Cslib.Complexity.reducibleToSD_subset_coAM`: intermediate step placing every total language in
  `ReducibleToSD` (reducing in polynomial time to `StatisticalDifference (2 / 3) (1 / 3)`) in
  `coAM`.
* `Cslib.Complexity.NISZK_subset_coAM`: every language in `NISZK` belongs to `coAM`.
* `Cslib.Complexity.NISZK_subset_SigmaP_two`: `NISZK ⊆ Σ₂ᵖ`, via `NISZK ⊆ coAM` and `AM ⊆ Π₂ᵖ`.

## References

* [A. Sahai and S. Vadhan, *A complete problem for statistical zero knowledge*,
  Corollary 4.5][SahaiVadhan2003]
* [S. Goldwasser and M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [P. Dixon, S. Gayen, A. Pavan, N. V. Vinodchandran, *Perfect Zero Knowledge: New Upperbounds
  and Relativized Separations*][DixonGayenPavanVinodchandran2020]
* [L. Babai, *Trading group theory for randomness*][Babai1985]
* [L. Babai, S. Moran, *Arthur–Merlin games: a randomized proof system, and a hierarchy of
  complexity classes*][BabaiMoran1988]
-/

namespace Cslib.Complexity.SDInstance

open Cslib Cslib.BitString.LinearHash Circuits Circuits.Boolean Finset Turing.MultiTapeTM

private abbrev hashWidth (n : ℕ) := n * n + n

private def groundWidth (x : SDInstance) :=
  x.outputs + ((x.inputs + 1) + ((hashWidth x.inputs + hashWidth x.inputs) + 6))

private def certWidth (n : ℕ) := (n + n) + (n + n)

private def preimageCheck (code : CircuitCode) (j n : ℕ) (y seed u : List Bool) : Bool :=
  decide (evalCircuitOutputs code u = y) && hashZero j n (seed.take (j * n + j)) u

private def pairCheck (x : SDInstance) (j : ℕ) (y seed w : List Bool) : Bool :=
  preimageCheck x.left.code j x.inputs y seed (w.take x.inputs) &&
    preimageCheck x.right.code j x.inputs y seed (w.drop x.inputs)

private def hasWitness (x : SDInstance) (w : List Bool) : Bool :=
  let n := x.inputs
  let M := hashWidth n
  let g := w.take x.groundWidth
  let cert := w.drop x.groundWidth
  let y := g.take x.outputs
  let tagSeeds := g.drop x.outputs
  let tag := tagSeeds.take (n + 1)
  let seeds := (tagSeeds.drop (n + 1)).take (M + M)
  let j := n - tag.idxOf true
  tag.any id && (pairCheck x j y (seeds.take M) (cert.take (n + n)) &&
    pairCheck x j y (seeds.drop M) (cert.drop (n + n)))

private theorem computableInPolyTime_hasWitness {α : Type} {enc : α ↪ List Bool}
    {x : α → SDInstance} {w : α → List Bool} (hx : ComputableInPolyTime x enc encSDInstance)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => hasWitness (x a) (w a)) enc encBool := by
  have h := computableInPolyTime_parts hx
  have := h.fst'.fst'
  have := h.fst'.snd'
  have := h.snd'.fst'
  have := h.snd'.snd'
  polytime [hasWitness, pairCheck, preimageCheck, groundWidth, hashWidth]

private theorem exists_append (n m : ℕ) (P : List Bool → Prop) :
    (∃ z : BitString (n + m), P (List.ofFn z)) ↔
      ∃ u : BitString n, ∃ v : BitString m, P (List.ofFn u ++ List.ofFn v) := by
  rw [(Fin.appendEquiv n m).surjective.exists]
  change (∃ p : BitString n × BitString m, P (List.ofFn (Fin.append p.1 p.2))) ↔ _
  simp only [Prod.exists, List.ofFn_fin_append]

private def hits (x : SDInstance) (y : BitString x.outputs) (j : ℕ) :=
  commonHashHits j {r | x.left.eval interpretation r = y}
    {r | x.right.eval interpretation r = y}

private theorem exists_pairCheck (x : SDInstance) (y : BitString x.outputs) (j : ℕ)
    (r : BitString (hashWidth x.inputs)) :
    (∃ w : BitString (x.inputs + x.inputs), pairCheck x j (List.ofFn y) (List.ofFn r)
      (List.ofFn w) = true) ↔ r ∈ x.hits y j := by
  rw [exists_append _ _ (fun w => pairCheck x j (List.ofFn y) (List.ofFn r) w = true)]
  simp only [pairCheck, preimageCheck, List.take_left' List.length_ofFn,
    List.drop_left' List.length_ofFn, Bool.and_eq_true, decide_eq_true_eq,
    evalCircuitOutputs_code, List.ofFn_inj, hits, commonHashHits, mem_filter, mem_univ, true_and]
  aesop

private theorem exists_hasWitness (x : SDInstance) (y : BitString x.outputs)
    (tag : BitString (x.inputs + 1)) (r s : BitString (hashWidth x.inputs)) (pad : BitString 6) :
    (∃ w : BitString (certWidth x.inputs), hasWitness x
      ((List.ofFn y ++ (List.ofFn tag ++ ((List.ofFn r ++ List.ofFn s) ++ List.ofFn pad))) ++
        List.ofFn w) = true) ↔
      (List.ofFn tag).any id = true ∧
        r ∈ x.hits y (x.inputs - (List.ofFn tag).idxOf true) ∧
        s ∈ x.hits y (x.inputs - (List.ofFn tag).idxOf true) := by
  unfold certWidth
  rw [exists_append _ _ (fun w => hasWitness x ((List.ofFn y ++ (List.ofFn tag ++
    ((List.ofFn r ++ List.ofFn s) ++ List.ofFn pad))) ++ w) = true)]
  have hground : (List.ofFn y ++ (List.ofFn tag ++ ((List.ofFn r ++ List.ofFn s) ++
      List.ofFn pad))).length = x.groundWidth := by simp [groundWidth]; omega
  have hseeds : (List.ofFn r ++ List.ofFn s).length =
      hashWidth x.inputs + hashWidth x.inputs := by simp
  simp only [hasWitness, List.take_left' hground, List.drop_left' hground,
    List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    List.take_left' hseeds, Bool.and_eq_true, ← exists_pairCheck]
  aesop

private theorem card_witnessSet (x : SDInstance) :
    #{g : BitString x.groundWidth | ∃ w : BitString (certWidth x.inputs),
      hasWitness x (List.ofFn g ++ List.ofFn w) = true} =
      ∑ y : BitString x.outputs, ∑ tag : BitString (x.inputs + 1),
        ∑ r : BitString (hashWidth x.inputs), ∑ s : BitString (hashWidth x.inputs),
          ∑ _ : BitString 6, if (List.ofFn tag).any id = true ∧
            r ∈ x.hits y (x.inputs - (List.ofFn tag).idxOf true) ∧
            s ∈ x.hits y (x.inputs - (List.ofFn tag).idxOf true) then 1 else 0 := by
  classical
  let F := fun g : List Bool => if ∃ w : BitString (certWidth x.inputs),
    hasWitness x (g ++ List.ofFn w) = true then 1 else 0
  rw [card_filter]
  change (∑ g : BitString x.groundWidth, F (List.ofFn g)) = _
  unfold groundWidth
  rw [BitString.sum_ofFn_append x.outputs _ F]
  apply sum_congr rfl
  intro y _
  rw [BitString.sum_ofFn_append _ _ (fun v => F (List.ofFn y ++ v))]
  apply sum_congr rfl
  intro tag _
  let G := fun v => F (List.ofFn y ++ (List.ofFn tag ++ v))
  rw [BitString.sum_ofFn_append _ 6 G, BitString.sum_ofFn_append _ _ (fun seeds =>
    ∑ pad : BitString 6, G (seeds ++ List.ofFn pad))]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro pad _
  simp only [G, F, exists_hasWitness]

private theorem sum_pair_tests (m n H : ℕ) (P : BitString m → ℕ → BitString H → Prop)
    [∀ y j r, Decidable (P y j r)] :
    (∑ y : BitString m, ∑ t : BitString (n + 1), ∑ r : BitString H, ∑ s : BitString H,
      ∑ _ : BitString 6, if (List.ofFn t).any id ∧ P y (n - (List.ofFn t).idxOf true) r ∧
        P y (n - (List.ofFn t).idxOf true) s then 1 else 0) =
      64 * ∑ y : BitString m, ∑ j ∈ range (n + 1), 2 ^ j * #{r | P y j r} ^ 2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← BitString.sum_ofFn_first_true n (fun j => #{r | P y j r} ^ 2), mul_sum]
  apply sum_congr rfl
  intro t _
  by_cases ht : (List.ofFn t).any id
  · simp only [ht, true_and, ite_true, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← mul_sum]
    rw [pow_two, card_filter, sum_mul]
    norm_num only [Nat.cast_id, Nat.reducePow]
    apply congrArg (fun z : ℕ => 64 * z)
    apply sum_congr rfl
    intro r _
    by_cases hr : P y (n - (List.ofFn t).idxOf true) r
    · simp only [hr, true_and, ite_true, one_mul]
    · simp only [hr, false_and, ite_false, zero_mul, sum_const_zero]
  · simp only [ht, Bool.false_eq_true, false_and, ite_false, sum_const_zero, mul_zero]

private theorem card_eq_mul_affineOverlapCount (x : SDInstance) :
    #{g : BitString x.groundWidth | ∃ w : BitString (certWidth x.inputs),
      hasWitness x (List.ofFn g ++ List.ofFn w) = true} = 64 * x.affineOverlapCount := by
  rw [card_witnessSet, sum_pair_tests _ _ _ (fun y j r => r ∈ x.hits y j)]
  have he (y : BitString x.outputs) (j : ℕ) :
      univ.filter (fun r => r ∈ x.hits y j) = x.hits y j := filter_mem_eq_of_subset (subset_univ _)
  simp_rw [he]
  rfl

end Cslib.Complexity.SDInstance

namespace Cslib.Complexity.NISZKToSD

open Cslib Cslib.Probability Circuits Circuits.Boolean Finset Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

variable {α : Type} {enc : α ↪ List Bool}

private def sdConst (b : Bool) : SDInstance :=
  ⟨0, 1, Circuit.oneGate (Op.const b) Fin.elim0, Circuit.oneGate (Op.const false) Fin.elim0⟩

private theorem outputDist_oneGate_const (b : Bool) :
    (Circuit.oneGate (σ := signature) (n := 0) (Op.const b) Fin.elim0).outputDist interpretation =
      PMF.pure (fun _ : Fin 1 => b) := by
  rw [Circuit.outputDist, show (Circuit.oneGate (σ := signature) (n := 0)
    (Op.const b) Fin.elim0).eval interpretation =
    Function.const _ (fun _ : Fin 1 => b) from funext fun _ => funext fun _ => rfl, PMF.map_const]

private theorem distance_sdConst_true : (sdConst true).distance = 1 := by
  dsimp only [SDInstance.distance, sdConst]
  rw [outputDist_oneGate_const, outputDist_oneGate_const, PMF.dist_pure_left,
    PMF.pure_apply_of_ne _ _ (fun h => Bool.false_ne_true (congrFun h 0).symm), ENNReal.toReal_zero,
    sub_zero]

private theorem distance_sdConst_false : (sdConst false).distance = 0 := by
  dsimp only [SDInstance.distance, sdConst]
  exact dist_self _

private def repeatWidth : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | t + 1, c, m => c + repeatWidth t c m

private theorem repeatWidth_eq (t c m : ℕ) : repeatWidth t c m = t * c + m := by
  induction t with
  | zero => simp [repeatWidth]
  | succ t ih => simp only [repeatWidth, ih, Nat.succ_mul]; omega

private def firstSample (S : CRSTranscriptSimulator enc) :
    ℕ → α → List Bool → Option CRSTranscript
  | 0, _, _ => none
  | t + 1, a, u =>
    let c := S.coinLength.eval (enc a).length
    (S.sample (a, u.take c)).elim (firstSample S t a (u.drop c)) some

private theorem computableInPolyTime_firstSample (S : CRSTranscriptSimulator enc) (t : ℕ) :
    ComputableInPolyTime (fun p : α × List Bool => firstSample S t p.1 p.2)
      (encProd enc encBits) (encSilentOption encCRSTranscript) := by
  induction t with
  | zero => exact ComputableInPolyTime.const none
  | succ t ih =>
    have hsample := S.computableInPolyTime_sample
    have hc : ComputableInPolyTime (fun p : α × List Bool => S.coinLength.eval (enc p.1).length)
        (encProd enc encBits) encUnary := by polytime
    have htake : ComputableInPolyTime
        (fun p : α × List Bool => S.sample (p.1, p.2.take (S.coinLength.eval (enc p.1).length)))
        (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
    have hdrop : ComputableInPolyTime
        (fun p : α × List Bool =>
          firstSample S t p.1 (p.2.drop (S.coinLength.eval (enc p.1).length)))
        (encProd enc encBits) (encSilentOption encCRSTranscript) := by polytime
    have hsome : ComputableInPolyTime
        (fun q : (α × List Bool) × CRSTranscript => some q.2)
        (encProd (encProd enc encBits) encCRSTranscript) (encSilentOption encCRSTranscript) :=
      (ComputableInPolyTime.optionSome encCRSTranscript).comp
        (ComputableInPolyTime.snd _ encCRSTranscript)
    exact ComputableInPolyTime.optionElimWithInput htake hdrop hsome

private noncomputable def firstSampleDist (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α)
    (m : ℕ) : PMF (Option CRSTranscript) :=
  (PMF.uniformOfFintype (BitString (repeatWidth t (S.coinLength.eval (enc a).length) m))).map
    fun x => firstSample S t a (List.ofFn x)

private theorem firstSampleDist_zero (S : CRSTranscriptSimulator enc) (a : α) (m : ℕ) :
    firstSampleDist S 0 a m = PMF.pure none := by
  dsimp only [firstSampleDist, firstSample]
  exact PMF.map_const _ none

private theorem firstSampleDist_succ (S : CRSTranscriptSimulator enc) (t : ℕ) (a : α) (m : ℕ) :
    firstSampleDist S (t + 1) a m =
      (S.runRaw a).bind fun o =>
        o.elim (firstSampleDist S t a m) (fun tr => PMF.pure (some tr)) := by
  let c := S.coinLength.eval (enc a).length
  let w := repeatWidth t c m
  have hreparam : firstSampleDist S (t + 1) a m =
      (PMF.uniformOfFintype (BitString c × BitString w)).map fun p =>
        firstSample S (t + 1) a (List.ofFn p.1 ++ List.ofFn p.2) := by
    change (PMF.uniformOfFintype (BitString (c + w))).map
        (fun x => firstSample S (t + 1) a (List.ofFn x)) = _
    relabel_uniform ← (Fin.appendEquiv c w) with p
    exact congrArg (firstSample S (t + 1) a) (List.ofFn_fin_append p.1 p.2)
  rw [hreparam, ← Probability.PMF.uniformOfFintype_prod, PMF.map_bind,
    CRSTranscriptSimulator.runRaw, PMF.bind_map]
  congr 1 with u : 1
  rw [PMF.map_comp]
  have hstep : ∀ v : BitString w,
      firstSample S (t + 1) a (List.ofFn u ++ List.ofFn v) =
        (S.sample (a, List.ofFn u)).elim (firstSample S t a (List.ofFn v)) some := fun v => by
    simp only [firstSample, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]
  simp only [Function.comp_def, hstep]
  cases h : S.sample (a, List.ofFn u) with
  | none => rfl
  | some tr => exact PMF.map_const _ (some tr)

private theorem firstSampleDist_apply_some (S : CRSTranscriptSimulator enc) (a : α)
    (habort : S.runRaw a none ≤ 1 / 2) (t m : ℕ) (tr : CRSTranscript) :
    (1 - (S.runRaw a none) ^ t) * S.conditioned a habort tr =
      firstSampleDist S t a m (some tr) := by
  induction t with
  | zero =>
    rw [pow_zero, tsub_self, zero_mul, firstSampleDist_zero,
      PMF.pure_apply_of_ne _ _ (Option.some_ne_none tr)]
  | succ t ih =>
    rw [firstSampleDist_succ, PMF.bind_apply, tsum_option_eq]
    have hnone : Option.elim none (firstSampleDist S t a m)
        (fun x => PMF.pure (some x)) (some tr) = firstSampleDist S t a m (some tr) := rfl
    have hsome : (∑' x : CRSTranscript, S.runRaw a (some x) *
        (Option.elim (some x) (firstSampleDist S t a m)
          (fun y => PMF.pure (some y))) (some tr)) = S.runRaw a (some tr) := by
      rw [tsum_eq_single tr]
      · simp only [Option.elim_some, PMF.pure_apply_self, mul_one]
      · intro x hx
        simp only [Option.elim_some,
          PMF.pure_apply_of_ne _ _ ((Option.some_injective _).ne hx.symm), mul_zero]
    rw [hnone, hsome, ← ih]
    have hqle : S.runRaw a none ≤ 1 := habort.trans (by norm_num)
    have hqne : S.runRaw a none ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hqle
    have h1q0 : 1 - S.runRaw a none ≠ 0 :=
      (tsub_pos_iff_lt.mpr (habort.trans_lt (by norm_num))).ne'
    have h1qtop : 1 - S.runRaw a none ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
    have hraw : S.runRaw a (some tr) = (1 - S.runRaw a none) * S.conditioned a habort tr := by
      rw [CRSTranscriptSimulator.conditioned_apply, mul_comm (1 - _), mul_assoc,
        ENNReal.inv_mul_cancel h1q0 h1qtop, mul_one]
    rw [hraw, ← mul_assoc, ← add_mul]
    congr 1
    have hqt : (S.runRaw a none) ^ t ≤ 1 := pow_le_one₀ zero_le hqle
    have hqt1 : (S.runRaw a none) ^ (t + 1) ≤ 1 := pow_le_one₀ zero_le hqle
    have htop1 : (1 : ℝ≥0∞) - (S.runRaw a none) ^ (t + 1) ≠ ⊤ :=
      ENNReal.sub_ne_top ENNReal.one_ne_top
    have htop2 : S.runRaw a none * (1 - (S.runRaw a none) ^ t) + (1 - S.runRaw a none) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hqne (ENNReal.sub_ne_top ENNReal.one_ne_top),
        h1qtop⟩
    rw [← ENNReal.toReal_eq_toReal_iff' htop1 htop2]
    ennreal_to_real
    ring

private theorem closeTo_firstSampleDist (S : CRSTranscriptSimulator enc) (a : α)
    (habort : S.runRaw a none ≤ 1 / 2) (t m : ℕ) :
    CloseTo (firstSampleDist S t a m) ((S.conditioned a habort).map some)
      ((S.runRaw a none) ^ t) := by
  refine CloseTo.of_one_sub_mul_le fun o => ?_
  cases o with
  | none =>
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr (fun _ => by
      simp only [reduceCtorEq, ite_false]), mul_zero]
    exact zero_le
  | some tr =>
    rw [Probability.PMF.map_apply_of_injective _ (Option.some_injective _),
      firstSampleDist_apply_some S a habort t m tr]

private def isValidTranscript (P : CRSProtocol enc) (a : α) (t : CRSTranscript) : Bool :=
  decide (t.commonString.length = P.commonLength.eval (enc a).length) &&
    decide (t.proof.length = P.proofLength.eval (enc a).length) &&
      P.verify (a, t.commonString ++ t.proof)

private def postList (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) : List Bool :=
  let m := P.commonLength.eval (enc a).length
  o.elim (List.replicate (m + 1) false) fun t =>
    if isValidTranscript P a t then true :: t.commonString else List.replicate (m + 1) false

private theorem length_postList (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) :
    (postList P a o).length = P.commonLength.eval (enc a).length + 1 := by
  cases o with
  | none => simp only [postList, Option.elim_none, List.length_replicate]
  | some t =>
    dsimp only [postList, Option.elim_some]
    split_ifs with h
    · simp only [isValidTranscript, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [List.length_cons, h.1.1]
    · simp only [List.length_replicate]

private theorem computableInPolyTime_postList (P : CRSProtocol enc)
    (S : CRSTranscriptSimulator enc) :
    ComputableInPolyTime (fun p : α × List Bool => postList P p.1 (firstSample S 4 p.1 p.2))
      (encProd enc encBits) encBits := by
  have hfirst := computableInPolyTime_firstSample S 4
  have hver := P.computableInPolyTime_verify
  have hfallback : ComputableInPolyTime
      (fun p : α × List Bool => List.replicate (P.commonLength.eval (enc p.1).length + 1) false)
      (encProd enc encBits) encBits := by polytime
  have hbody : ComputableInPolyTime
      (fun q : (α × List Bool) × CRSTranscript =>
        if isValidTranscript P q.1.1 q.2 then true :: q.2.commonString
        else List.replicate (P.commonLength.eval (enc q.1.1).length + 1) false)
      (encProd (encProd enc encBits) encCRSTranscript) encBits := by
    have hcond : ComputableInPolyTime
        (fun q : (α × List Bool) × CRSTranscript => isValidTranscript P q.1.1 q.2)
        (encProd (encProd enc encBits) encCRSTranscript) encBool := by
      polytime [isValidTranscript]
    have hthen : ComputableInPolyTime
        (fun q : (α × List Bool) × CRSTranscript => true :: q.2.commonString)
        (encProd (encProd enc encBits) encCRSTranscript) encBits := by polytime
    have helse : ComputableInPolyTime
        (fun q : (α × List Bool) × CRSTranscript =>
          List.replicate (P.commonLength.eval (enc q.1.1).length + 1) false)
        (encProd (encProd enc encBits) encCRSTranscript) encBits := by polytime
    exact hcond.ite' hthen helse
  exact ComputableInPolyTime.optionElimWithInput hfirst hfallback hbody

private def postBitString (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) :
    BitString (P.commonLength.eval (enc a).length + 1) :=
  BitString.ofList (P.commonLength.eval (enc a).length + 1) (postList P a o)

private theorem ofFn_postBitString (P : CRSProtocol enc) (a : α) (o : Option CRSTranscript) :
    List.ofFn (postBitString P a o) = postList P a o :=
  BitString.ofFn_ofList (length_postList P a o)

private theorem transcript_map_postBitString_closeTo (P : CRSProtocol enc) {a : α}
    (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true) :
    CloseTo ((P.transcript a).map (fun t => postBitString P a (some t)))
      ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
        (Fin.cons true)) (1 / 3) := by
  let m := P.commonLength.eval (enc a).length
  let g : CRSTranscript → BitString (m + 1) :=
    fun t => BitString.ofList (m + 1) (true :: t.commonString)
  have hgood : ∀ t ∈ (P.transcript a).support, t ∉ {t : CRSTranscript | t.accepted = false} →
      postBitString P a (some t) = g t := by
    intro t ht hnbad
    supp_cases ht [CRSProtocol.transcript] with ⟨common, proof, _, rfl⟩
    have htrue : P.verify (a, List.ofFn common ++ List.ofFn proof) = true := by
      simpa only [Set.mem_ofPred_eq, Bool.not_eq_false] using hnbad
    have hval : isValidTranscript P a
        ⟨List.ofFn common, List.ofFn proof, P.verify (a, List.ofFn common ++ List.ofFn proof)⟩ =
        true := by
      simp only [isValidTranscript, List.length_ofFn, decide_true, Bool.true_and, htrue]
    simp only [postBitString, postList, Option.elim_some, hval, ↓reduceIte, g]
    rfl
  have hclose := CloseTo.map_of_bad (P.transcript a) {t | t.accepted = false}
    (fun t => postBitString P a (some t)) g hgood
  have hmap_g : (P.transcript a).map g =
      (PMF.uniformOfFintype (BitString m)).map (Fin.cons true) := by
    dsimp only [CRSProtocol.transcript]
    rw [PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1 with common : 1
    rw [PMF.map_comp]
    have hconst : (g ∘ fun proof : Fin (P.proofLength.eval (enc a).length) → Bool =>
        CRSTranscript.mk (List.ofFn common) (List.ofFn proof)
          (P.verify (a, List.ofFn common ++ List.ofFn proof))) =
        Function.const _ (Fin.cons (α := fun _ => Bool) true common) := by
      funext proof
      simp only [Function.comp_def, g, Function.const_apply]
      apply List.ofFn_injective
      rw [BitString.ofFn_ofList (by simp only [List.length_cons, List.length_ofFn]; rfl),
        List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
    rw [hconst, PMF.map_const]
    rfl
  have hbad : (P.transcript a).toOuterMeasure {t | t.accepted = false} ≤ 1 / 3 := by
    have hmem : (P.transcript a).toOuterMeasure {t | t.accepted = false} =
        ((P.transcript a).map CRSTranscript.accepted) false := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmem]
    have hsum : ((P.transcript a).map CRSTranscript.accepted) false +
        ((P.transcript a).map CRSTranscript.accepted) true = 1 := by
      have h1 := ((P.transcript a).map CRSTranscript.accepted).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool, add_comm] at h1
      exact h1
    have hne : ((P.transcript a).map CRSTranscript.accepted) false ≠ ⊤ := PMF.apply_ne_top _ _
    have hne' : ((P.transcript a).map CRSTranscript.accepted) true ≠ ⊤ := PMF.apply_ne_top _ _
    ennreal_to_real at hsum hacc ⊢
    linarith
  rw [hmap_g] at hclose
  exact hclose.mono hbad

private theorem dist_le_of_yes (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    {ε : ℝ≥0} (hacc : 2 / 3 ≤ ((P.transcript a).map CRSTranscript.accepted) true)
    (habort : S.runRaw a none ≤ 1 / 2)
    (hsim : CloseTo (S.conditioned a habort) (P.transcript a) ε)
    (hε : (ε : ℝ) ≤ 1 / 48) :
    dist ((firstSampleDist S 4 a (P.commonLength.eval (enc a).length)).map (postBitString P a))
      ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
        (Fin.cons true)) ≤ 5 / 12 := by
  have h1 : CloseTo (firstSampleDist S 4 a (P.commonLength.eval (enc a).length))
      ((S.conditioned a habort).map some) (1 / 16) := by
    refine (closeTo_firstSampleDist S a habort 4 _).mono ?_
    calc (S.runRaw a none) ^ 4 ≤ (1 / 2 : ℝ≥0∞) ^ 4 := by gcongr
      _ = 1 / 16 := by
        rw [one_div, one_div, ← ENNReal.inv_pow]
        norm_num
  have h2 : CloseTo (((S.conditioned a habort).map some).map (postBitString P a))
      ((P.transcript a).map (fun t => postBitString P a (some t))) (1 / 48) := by
    have h2' : CloseTo ((S.conditioned a habort).map some)
        ((P.transcript a).map some) (1 / 48) := by
      refine (hsim.map some).mono ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_le_ofReal hε).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
    simpa only [PMF.map_comp, Function.comp_def] using h2'.map (postBitString P a)
  have h123 : CloseTo ((firstSampleDist S 4 a (P.commonLength.eval (enc a).length)).map
      (postBitString P a))
      ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
        (Fin.cons true)) (ENNReal.ofReal (5 / 12)) := by
    game_trans using [h1.map (postBitString P a), h2, transcript_map_postBitString_closeTo P hacc]
    have heq : (1 / 16 : ℝ≥0∞) + 1 / 48 + 1 / 3 = ENNReal.ofReal (5 / 12) := by
      rw [← ENNReal.toReal_eq_toReal_iff' (by simp) ENNReal.ofReal_ne_top]
      rw [ENNReal.toReal_ofReal (by norm_num)]
      ennreal_to_real
      norm_num
    exact heq.le
  exact (closeTo_ofReal_iff_dist_le (by norm_num)).mp h123

private theorem le_dist_of_no (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc) {a : α}
    (hsound : BoundedErrorAt enc P.commonLength (arthurMerlinSlice enc P.proofLength P.verify)
      a false) :
    (2 / 3 : ℝ) ≤
      dist ((firstSampleDist S 4 a (P.commonLength.eval (enc a).length)).map (postBitString P a))
        ((PMF.uniformOfFintype (BitString (P.commonLength.eval (enc a).length))).map
          (Fin.cons true)) := by
  classical
  let m := P.commonLength.eval (enc a).length
  let p := P.proofLength.eval (enc a).length
  let E : Set (BitString (m + 1)) :=
    {y | y 0 = true ∧
      ¬∃ w : BitString p, P.verify (a, List.ofFn (Fin.tail y) ++ List.ofFn w) = true}
  have hzero : ((firstSampleDist S 4 a m).map (postBitString P a)).toOuterMeasure E = 0 := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
    intro o
    have hnot : o ∉ postBitString P a ⁻¹' E := by
      rintro ⟨hhead, hno⟩
      cases o with
      | none =>
        have h0 : (postBitString P a none) 0 = false := by
          dsimp only [postBitString, BitString.ofList, postList, Option.elim_none]
          simp only [Fin.val_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate,
            Nat.zero_lt_succ, ↓reduceIte, Option.getD_some]
        exact Bool.false_ne_true (h0.symm.trans hhead)
      | some t =>
        by_cases hv : isValidTranscript P a t = true
        · have hparts := hv
          simp only [isValidTranscript, Bool.and_eq_true, decide_eq_true_eq] at hparts
          have htail : List.ofFn (Fin.tail (postBitString P a (some t))) = t.commonString := by
            have := ofFn_postBitString P a (some t)
            rw [List.ofFn_succ] at this
            simp only [postList, Option.elim_some, hv, ↓reduceIte, List.cons.injEq] at this
            exact this.2
          refine hno ⟨BitString.ofList p t.proof, ?_⟩
          rw [htail, BitString.ofFn_ofList hparts.1.2]
          exact hparts.2
        · have h0 : (postBitString P a (some t)) 0 = false := by
            dsimp only [postBitString, BitString.ofList, postList, Option.elim_some]
            rw [ite_eq_right hv]
            simp only [Fin.val_zero, List.getD_eq_getElem?_getD, List.getElem?_replicate,
              Nat.zero_lt_succ, ↓reduceIte, Option.getD_some]
          exact Bool.false_ne_true (h0.symm.trans hhead)
    simp only [Set.indicator_of_notMem hnot]
  have hunif : (2 / 3 : ℝ≥0∞) ≤
      ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true)).toOuterMeasure E := by
    rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype]
    have hcard : Fintype.card (BitString m) = 2 ^ m := BitString.card
    have hfilt : (univ.filter fun r : BitString m => r ∈ Fin.cons true ⁻¹' E) =
        univ.filter fun r : BitString m =>
          arthurMerlinSlice enc P.proofLength P.verify (a, List.ofFn r) = false := by
      refine filter_congr fun r _ => ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, true_and,
        arthurMerlinSlice, decide_eq_false_iff_not, E]
      rfl
    rw [hcard, hfilt, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (by simp) (by simp),
      mul_comm, ← mul_div_assoc, ENNReal.div_le_iff (by norm_num) (by norm_num),
      mul_comm _ (2 : ℝ≥0∞), mul_comm _ (3 : ℝ≥0∞)]
    exact_mod_cast hsound
  have hclose : CloseTo ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true))
      ((firstSampleDist S 4 a m).map (postBitString P a))
      (ENNReal.ofReal (dist ((firstSampleDist S 4 a m).map (postBitString P a))
        ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true)))) :=
    (closeTo_iff_ofReal_dist_le.mpr le_rfl).symm
  have hE := hclose E
  rw [hzero, zero_add] at hE
  have hle : ENNReal.ofReal (2 / 3) ≤
      ENNReal.ofReal (dist ((firstSampleDist S 4 a m).map (postBitString P a))
        ((PMF.uniformOfFintype (BitString m)).map (Fin.cons true))) := by
    refine le_trans ?_ (hunif.trans hE)
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle

private theorem finite_short_inputs (enc : α ↪ List Bool) (n₀ : ℕ) :
    {a : α | (enc a).length < n₀}.Finite := by
  have hwords : {w : List Bool | w.length < n₀}.Finite := by
    have hsub : {w : List Bool | w.length < n₀} ⊆
        ⋃ k ∈ Finset.range n₀, Set.range (List.ofFn : BitString k → List Bool) := by
      intro w hw
      rw [Set.mem_iUnion₂]
      exact ⟨w.length, Finset.mem_range.mpr hw, BitString.ofList w.length w,
        BitString.ofFn_ofList rfl⟩
    exact ((Finset.range n₀).finite_toSet.biUnion fun k _ => Set.finite_range _).subset hsub
  exact hwords.preimage enc.injective.injOn

private theorem outputDist_simCircuit (P : CRSProtocol enc) (S : CRSTranscriptSimulator enc)
    (a : α) (C : Circuit signature (repeatWidth 4 (S.coinLength.eval (enc a).length)
      (P.commonLength.eval (enc a).length)) (P.commonLength.eval (enc a).length + 1))
    (heval : ∀ x j, C.eval interpretation x j =
      (postList P a (firstSample S 4 a (List.ofFn x))).getD j.val false) :
    C.outputDist interpretation =
      (firstSampleDist S 4 a (P.commonLength.eval (enc a).length)).map (postBitString P a) := by
  rw [Circuit.outputDist, firstSampleDist, PMF.map_comp]
  congr 1 with x : 1
  funext j
  exact heval x j

private theorem outputDist_unifCircuit (c m : ℕ)
    (C : Circuit signature (repeatWidth 4 c m) (m + 1))
    (heval : ∀ x j, C.eval interpretation x j =
      (true :: (List.ofFn x).drop (4 * c)).getD j.val false) :
    C.outputDist interpretation =
      (PMF.uniformOfFintype (BitString m)).map (Fin.cons true) := by
  have hN4 : repeatWidth 4 c m = 4 * c + m := repeatWidth_eq 4 c m
  have hfn : ∀ x : BitString (repeatWidth 4 c m),
      C.eval interpretation x =
        Fin.cons (α := fun _ => Bool) true (BitString.ofList m ((List.ofFn x).drop (4 * c))) := by
    intro x
    funext j
    rw [heval x j]
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero, List.getD_cons_zero, Fin.cons_zero]
    | succ k => rfl
  rw [Circuit.outputDist, show C.eval interpretation = _ from funext hfn]
  let e : BitString (4 * c) × BitString m ≃ BitString (repeatWidth 4 c m) :=
    (Fin.appendEquiv (4 * c) m).trans (Equiv.piCongrLeft' _ (finCongr hN4.symm))
  have hrel : (PMF.uniformOfFintype (BitString (repeatWidth 4 c m))).map
      (fun x => Fin.cons (α := fun _ => Bool) true
        (BitString.ofList m ((List.ofFn x).drop (4 * c)))) =
      (PMF.uniformOfFintype (BitString (4 * c) × BitString m)).map
        (fun p => Fin.cons (α := fun _ => Bool) true p.2) := by
    relabel_uniform ← e with p
    rcases p with ⟨z, r⟩
    have hof : List.ofFn (e (z, r)) = List.ofFn z ++ List.ofFn r := by
      dsimp only [e, Equiv.trans_apply, Fin.appendEquiv_apply]
      rw [← List.ofFn_fin_append]
      refine List.ext_getElem (by simp only [List.length_ofFn, hN4]) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply,
        Fin.cast_mk]
      rfl
    simp only [hof, List.drop_left' List.length_ofFn, BitString.ofList_ofFn]
  rw [hrel, show (fun p : BitString (4 * c) × BitString m =>
      Fin.cons (α := fun _ => Bool) true p.2) =
    Fin.cons (α := fun _ => Bool) true ∘ Prod.snd from rfl, ← PMF.map_comp,
    Probability.PMF.uniformOfFintype_prod_map_snd]

private theorem compl_mem_ReducibleToSD_of_mem_NISZK {A : Set α} (hA : A ∈ NISZK enc) :
    Aᶜ ∈ ReducibleToSD enc := by
  classical
  obtain ⟨P, S, error, ⟨hcomp, hsound⟩, hneg, hsim⟩ := hA
  have hev := hneg.eventually_le_inv_polynomial (p := fun _ => 48)
    (by fun_prop) (fun _ => by decide)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨n₀, hn₀⟩ := hev
  let shortCompl : Set α := {a : α | (enc a).length < n₀ ∧ a ∉ A}
  have hshortFin : shortCompl.Finite := (finite_short_inputs enc n₀).subset fun _ h => h.1
  let shortList : List (List Bool) := hshortFin.toFinset.toList.map enc
  let N (a : α) : ℕ := repeatWidth 4 (S.coinLength.eval (enc a).length)
    (P.commonLength.eval (enc a).length)
  let M (a : α) : ℕ := P.commonLength.eval (enc a).length + 1
  have hN : ComputableInPolyTime N enc encUnary := by
    have hNeq : N = fun a => 4 * S.coinLength.eval (enc a).length +
        P.commonLength.eval (enc a).length := funext fun a => repeatWidth_eq 4 _ _
    rw [hNeq]
    polytime
  have hM : ComputableInPolyTime M enc encUnary := by polytime
  obtain ⟨C₁, hC₁code, hC₁eval⟩ := CircuitValue.exists_uniformCircuitFamily hN hM
    (computableInPolyTime_postList P S)
  have hF₂ : ComputableInPolyTime
      (fun p : α × List Bool => true :: p.2.drop (4 * S.coinLength.eval (enc p.1).length))
      (encProd enc encBits) encBits := by polytime
  obtain ⟨C₂, hC₂code, hC₂eval⟩ := CircuitValue.exists_uniformCircuitFamily hN hM hF₂
  let mainInst (a : α) : SDInstance := ⟨N a, M a, C₁ a, C₂ a⟩
  let red (a : α) : SDInstance :=
    if decide ((enc a).length < n₀) then sdConst (decide (enc a ∈ shortList)) else mainInst a
  have hred : ComputableInPolyTime red enc encSDInstance := by
    have hmain : ComputableInPolyTime mainInst enc encSDInstance :=
      (by polytime : ComputableInPolyTime (fun a => ((N a, M a), ((C₁ a).code, (C₂ a).code)))
        enc (encProd (encProd encUnary encUnary) (encProd encCode encCode))).of_enc_eq
        fun a => encSDInstance_apply (mainInst a)
    have hcond : ComputableInPolyTime (fun a => decide ((enc a).length < n₀)) enc encBool := by
      polytime
    have hmem : ComputableInPolyTime (fun a => decide (enc a ∈ shortList)) enc encBool := by
      have henc : ComputableInPolyTime (fun a : α => enc a) enc encBits := .of_eq fun _ => rfl
      fun_prop
    exact hcond.ite' ((ComputableInPolyTime.of_finite sdConst).comp hmem) hmain
  refine (mem_PromiseReducibleToSD_iff_polyTimeReducible (hi := 2 / 3) (lo := 5 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr ⟨red, hred, ?_, ?_⟩
  · intro a ha
    rw [mem_yes_statisticalDifference]
    by_cases hlt : (enc a).length < n₀
    · have hmem : enc a ∈ shortList := by
        simp only [shortList, List.mem_map, Set.Finite.mem_toFinset, Finset.mem_toList]
        exact ⟨a, ⟨hlt, ha⟩, rfl⟩
      have hred_eq : red a = sdConst true := by
        simp only [red, hlt, decide_true, ↓reduceIte, hmem]
      rw [hred_eq, distance_sdConst_true]
      norm_num
    · have hred_eq : red a = mainInst a :=
        ite_eq_right (by simp only [decide_eq_true_eq]; exact hlt)
      rw [hred_eq]
      dsimp only [SDInstance.distance, mainInst]
      rw [outputDist_simCircuit P S a (C₁ a) (hC₁eval a),
        outputDist_unifCircuit _ _ (C₂ a) (hC₂eval a)]
      exact le_dist_of_no P S (hsound a ha)
  · intro a ha
    rw [mem_no_statisticalDifference (by norm_num)]
    have ha' : a ∈ A := Set.notMem_compl_iff.mp ha
    by_cases hlt : (enc a).length < n₀
    · have hnot : enc a ∉ shortList := by
        simp only [shortList, List.mem_map, Set.Finite.mem_toFinset, Finset.mem_toList,
          not_exists, not_and]
        intro b hb heq
        exact hb.2 (enc.injective heq ▸ ha')
      have hred_eq : red a = sdConst false := by
        simp only [red, hlt, decide_true, ↓reduceIte, hnot, decide_false]
      rw [hred_eq, distance_sdConst_false]
      norm_num
    · have hred_eq : red a = mainInst a :=
        ite_eq_right (by simp only [decide_eq_true_eq]; exact hlt)
      rw [hred_eq]
      dsimp only [SDInstance.distance, mainInst]
      rw [outputDist_simCircuit P S a (C₁ a) (hC₁eval a),
        outputDist_unifCircuit _ _ (C₂ a) (hC₂eval a)]
      obtain ⟨habort, hclose⟩ := hsim a ha'
      have hε : (error (enc a).length : ℝ) ≤ 1 / 48 := by
        simpa only [Nat.cast_ofNat] using hn₀ (enc a).length (Nat.le_of_not_lt hlt)
      exact dist_le_of_yes P S (hcomp a ha') habort hclose hε

end Cslib.Complexity.NISZKToSD


namespace Cslib.Complexity

open Cslib Turing.MultiTapeTM
open SDInstance

/-- Intermediate step toward the coAM direction of [Sahai and Vadhan,
Corollary 4.5][SahaiVadhan2003] (not the interactive `SZK ⊆ coAM` containment, which remains open
under [#3205](https://github.com/cslib-community/cslib-frontier/issues/3205)): every total language
polynomial-time reducible to `StatisticalDifference (2 / 3) (1 / 3)` belongs to `coAM`.

After polarizing to thresholds `2047 / 2048` and `1 / 2048`, weighted affine-hash overlap tests
separate close and far samplers by a factor of two, giving an Arthur–Merlin protocol for the
complement via the Goldwasser–Sipser set lower bound protocol. -/
public theorem reducibleToSD_subset_coAM {α : Type} {enc : α ↪ List Bool} :
    ReducibleToSD enc ⊆ coAM enc := by
  intro A hA
  obtain ⟨f, hf, hyes, hno⟩ :=
    (mem_PromiseReducibleToSD_iff_polyTimeReducible (hi := 2047 / 2048) (lo := 1 / 2048)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hA
  have h := computableInPolyTime_parts hf
  have := h.fst'.fst'
  have := h.fst'.snd'
  change Aᶜ ∈ AM enc
  refine mem_AM_of_card_certifiedSet_of_length
    (N := fun a => (f a).groundWidth)
    (c := fun a => certWidth (f a).inputs)
    (R := fun p => hasWitness (f p.1) p.2)
    (K := fun a => 2 ^ ((f a).inputs + hashWidth (f a).inputs + hashWidth (f a).inputs))
    (by polytime [groundWidth, hashWidth])
    (by polytime [certWidth])
    (computableInPolyTime_hasWitness (by polytime) (by polytime))
    (by polytime [hashWidth]) (fun a => Nat.two_pow_pos _) ?_ ?_
  · intro a ha
    rw [card_eq_mul_affineOverlapCount (f a)]
    exact le_mul_affineOverlapCount_of_close ((mem_no_statisticalDifference
      (by norm_num : (1 / 2048 : ℝ) < 2047 / 2048)).mp (hno ha))
  · intro a ha
    rw [card_eq_mul_affineOverlapCount (f a)]
    exact mul_affineOverlapCount_le_of_far (mem_yes_statisticalDifference.mp
      (hyes (Set.notMem_compl_iff.mp ha)))

/-- **`NISZK ⊆ coAM`** (Goldreich–Sahai–Vadhan, 1999; [SahaiVadhan2003]): for any language in
`NISZK`, its complement reduces in polynomial time to `StatisticalDifference (2 / 3) (5 / 12)`
via four-trial simulator sampling and Sahai–Vadhan polarization, hence lies in `AM` by
`reducibleToSD_subset_AM`. -/
public theorem NISZK_subset_coAM {α : Type} {enc : α ↪ List Bool} :
    NISZK enc ⊆ coAM enc := fun _ hA =>
  reducibleToSD_subset_AM (NISZKToSD.compl_mem_ReducibleToSD_of_mem_NISZK hA)

/-- **`NISZK ⊆ Σ₂ᵖ`**: from `NISZK ⊆ coAM` (`NISZK_subset_coAM`), `AM ⊆ Π₂ᵖ`
(`AM_subset_PiP_two`, [Babai1985], [BabaiMoran1988]), and quantifier duality
(`compl_mem_PiP_iff`). -/
public theorem NISZK_subset_SigmaP_two {α : Type} {enc : α ↪ List Bool} :
    NISZK enc ⊆ SigmaP 2 enc := fun _ hA =>
  compl_mem_PiP_iff.mp (AM_subset_PiP_two (NISZK_subset_coAM hA))

end Cslib.Complexity
