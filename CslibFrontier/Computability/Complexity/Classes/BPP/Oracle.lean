/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.RelaxedError
import CslibFrontier.Computability.Complexity.Classes.RepeatedTrials
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Data.BitString.WordCount
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded-error probabilistic polynomial time relative to a language oracle

`BPPWithOracle A enc` relativizes `Cslib.Complexity.BPP` by replacing `ComputableInPolyTime` with
`ComputableInPolyTimeWithOracle A`, mirroring `PWithOracle`, `NPWithOracle`, and `PPWithOracle`
[Arora and Barak, Sections 3.4 & 7.1][AroraBarak09].

Ignoring the random tape embeds `P^A ⊆ BPP^A` (`Cslib.Complexity.PWithOracle_subset_BPPWithOracle`),
and ignoring the oracle embeds `BPP ⊆ BPP^A` (`Cslib.Complexity.BPP_subset_BPPWithOracle`).
For Zachos's lowness theorem `BPP^{BPP} = BPP` (`Cslib.Complexity.BPPWithOracle_eq_BPP`)
[Zachos1988], [AroraBarak09]: given `A ∈ BPP encBits` and `L ∈ BPPWithOracle A enc`, extract the
deterministic finite oracle machine behind the `BPP^A` verifier via
`Cslib.Probability.IsOraclePPTOn.exists_fin_run_pure_false` (clock `N = Tpoly(|enc a|)`), and
replace each oracle query `q` (of length `≤ N`) by a majority vote of `12 (N + 4)` runs of `A`'s
`BPP` decider on independent blocks of a second random string `s`. By a union bound over the `N`
clock steps, for every fixed `(a, r)` the simulated run matches the true `A`-oracle run on at least
`15 / 16` of the strings `s`, giving overall accuracy at least `(2 / 3) · (15 / 16) = 5 / 8`, which
amplifies back to `BPP` via `Cslib.Complexity.boundedErrorAt_repeatMajority_sq`.

## Main definitions

* `Cslib.Complexity.BPPWithOracle`: bounded-error probabilistic polynomial time relative to an
  oracle language `A`.

## Main results

* `Cslib.Complexity.PWithOracle_subset_BPPWithOracle`: `P^A ⊆ BPP^A`.
* `Cslib.Complexity.BPP_subset_BPPWithOracle`: `BPP ⊆ BPP^A` for every oracle `A`.
* `Cslib.Complexity.BPPWithOracle_eq_BPP`: Zachos (1988) lowness `BPP^A = BPP` for `A ∈ BPP`.

## References

* [S. Zachos, *Probabilistic Quantifiers and Games*][Zachos1988]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Sections 3.4,
  7.1
-/

public section

namespace Cslib.Complexity

open Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

variable {α : Type}

/-- **Bounded-error probabilistic polynomial time relative to a language oracle**
[Arora and Barak, Section 7.1][AroraBarak09]: `Cslib.Complexity.BPP` with `ComputableInPolyTime`
replaced by `ComputableInPolyTimeWithOracle A`, as `PWithOracle` relativizes `P`. -/
@[expose] def BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      DecidesWithBoundedError enc p V L}

/-- **`P^A ⊆ BPP^A`**: a deterministic oracle decider is a bounded-error oracle verifier ignoring
its random string, of length `0`. -/
theorem PWithOracle_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    PWithOracle A enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨0, fun x => f x.1, hf.preprocess (.fst enc encBits),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp [BoundedErrorAt, (hL a).mp ha]
  · have : f a = false := by simpa [hL a] using ha
    simp [BoundedErrorAt, this]

/-- Every problem in `BPP` is in `BPP` relative to any oracle `A`. -/
theorem BPP_subset_BPPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    BPP enc ⊆ BPPWithOracle A enc :=
  fun _ ⟨p, V, hV, hL⟩ => ⟨p, V, hV.computableInPolyTimeWithOracle A, hL⟩

/-! ### Zachos (1988) oracle lowness (`BPP^{BPP} = BPP`) -/

/-- If two Boolean oracles agree on every pending request encountered during the first `N` steps
of `machine`'s coin-fixed run, then both oracles yield identical configurations after `N` steps. -/
private theorem iterate_answerStep_eq_of_forall_lt {k : ℕ} {Control Operation : Type}
    [DecidableEq Operation] (machine : MultiTapePTM k Bool Control Operation)
    (g₁ g₂ : List Bool → Bool) (init : FiniteConfig k Bool Control Operation) (N : ℕ)
    (hagree : ∀ i < N,
      g₂ (machine.pendingRequest ((machine.answerStep (fun q => [g₁ q.2]))^[i] init)) =
        g₁ (machine.pendingRequest ((machine.answerStep (fun q => [g₁ q.2]))^[i] init))) :
    (machine.answerStep (fun q => [g₂ q.2]))^[N] init =
      (machine.answerStep (fun q => [g₁ q.2]))^[N] init := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hprev := ih fun i hi => hagree i (Nat.lt_succ_of_lt hi)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hprev,
      machine.answerStep_bit g₂, machine.answerStep_bit g₁, hagree N (Nat.lt_succ_self N)]

/-- Second random-tape length polynomial for simulating an oracle `A ∈ BPP` over `Tpoly n` steps:
`12 * (Tpoly n + 4) * pA (Tpoly n)`. -/
private noncomputable def simSpoly (Tpoly pA : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 12 * (Tpoly + Polynomial.C 4) * pA.comp Tpoly

/-- Amplified oracle simulation using `2 * 6 * (Tpoly n + 4)` majority rows of width
`pA (Tpoly n)` drawn from the second random string `par.2`. -/
private def simOracle (Tpoly pA : Polynomial ℕ) (VA : List Bool × List Bool → Bool)
    (par : ℕ × List Bool) (q : List Bool) : Bool :=
  let N := Tpoly.eval par.1
  let M := pA.eval N
  let R := 6 * (N + 4)
  decide (R < (List.range (2 * R)).countP fun j =>
    VA (q, (BitString.listRow M j par.2).take (pA.eval q.length)))

private theorem computableInPolyTime_simOracle (Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fun z : (ℕ × List Bool) × List Bool => simOracle Tpoly pA VA z.1 z.2)
      (encProd (encProd encUnary encBits) encBits) encBool := by
  have hM : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => pA.eval (Tpoly.eval z.1.1))
      (encProd (encProd encUnary encBits) encBits) encUnary := by polytime
  have hR : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => 6 * (Tpoly.eval z.1.1 + 4))
      (encProd (encProd encUnary encBits) encBits) encUnary := by polytime
  have hrange : ComputableInPolyTime
      (fun z : (ℕ × List Bool) × List Bool => List.range (2 * (6 * (Tpoly.eval z.1.1 + 4))))
      (encProd (encProd encUnary encBits) encBits) (encList encUnary) := by polytime
  have htest : ComputableInPolyTime
      (fun u : ((ℕ × List Bool) × List Bool) × ℕ =>
        VA (u.1.2,
          (BitString.listRow (pA.eval (Tpoly.eval u.1.1.1)) u.2 u.1.1.2).take
            (pA.eval u.1.2.length)))
      (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBool := by
    have hrow : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ =>
          BitString.listRow (pA.eval (Tpoly.eval u.1.1.1)) u.2 u.1.1.2)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encBits :=
      ComputableInPolyTime.bitsRowWithInput (hM.comp (by polytime)) (by polytime) (by polytime)
    have hqlen : ComputableInPolyTime
        (fun u : ((ℕ × List Bool) × List Bool) × ℕ => pA.eval u.1.2.length)
        (encProd (encProd (encProd encUnary encBits) encBits) encUnary) encUnary := by polytime
    exact hVA.comp ((by polytime : ComputableInPolyTime
      (fun u : ((ℕ × List Bool) × List Bool) × ℕ => u.1.2) _ encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput hrow hqlen))
  exact ComputableInPolyTime.unary_lt' hR
    (ComputableInPolyTime.countPWithInput (encA := encUnary) hrange htest)

open Classical in
/-- Single-query amplification bound: `simOracle` errs with probability at most
`2 ^ (-(Tpoly.eval n + 4))` on every query `q` of length at most `Tpoly.eval n`. -/
private theorem simOracle_error_bound {A : Set (List Bool)} {Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    (n : ℕ) (q : List Bool) (hq : q.length ≤ Tpoly.eval n) :
    2 ^ (Tpoly.eval n + 4) *
      (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
        simOracle Tpoly pA VA (n, List.ofFn s) q = !decide (q ∈ A)).card ≤
      2 ^ (simSpoly Tpoly pA).eval n := by
  set N := Tpoly.eval n
  set M := pA.eval N
  set R := 6 * (N + 4)
  set gq := decide (q ∈ A)
  have hS : (simSpoly Tpoly pA).eval n = 2 * R * M := by
    simp only [simSpoly, R, M, N, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_comp]
    ring
  have hq_le_M : pA.eval q.length ≤ M := Polynomial.monotone_eval pA hq
  have hgood_single : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M =>
        VA (q, (List.ofFn u).take (pA.eval q.length)) = gq).card := by
    have hdec : BoundedErrorAt encBits pA VA q gq := by
      by_cases hqA : q ∈ A
      · simpa only [gq, decide_eq_true hqA] using (hVA_dec q).1 hqA
      · simpa only [gq, decide_eq_false hqA] using (hVA_dec q).2 hqA
    exact BitString.mul_two_pow_le_mul_card_filter_take hq_le_M
      (fun w => VA (q, w) = gq) hdec
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := M) (e := N + 4)
    (R := R) rfl (fun u : BitString M => VA (q, (List.ofFn u).take (pA.eval q.length)) = gq)
    hgood_single
  rw [hS]
  refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans hmaj
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  have hcount :
      (List.range (2 * R)).countP
          (fun j => VA (q, (BitString.listRow M j (List.ofFn s)).take (pA.eval q.length))) =
        (univ.filter fun j : Fin (2 * R) =>
          VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true).card := by
    rw [List.countP_range_eq_card_filter]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    rw [BitString.listRow_eq_ofFn (count := 2 * R) M j (List.ofFn s), BitString.ofList_ofFn]
  have hsim_eq : simOracle Tpoly pA VA (n, List.ofFn s) q =
      decide (R < (univ.filter fun j : Fin (2 * R) =>
        VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true).card) := by
    simpa only [simOracle, N, M, R] using congrArg (fun t => decide (R < t)) hcount
  rw [hsim_eq] at hs
  cases hb : gq
  · rw [hb, Bool.not_false, decide_eq_true_iff] at hs
    have hpart := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin (2 * R))))
      (fun j => VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true)
    have hflip :
        (univ.filter fun j : Fin (2 * R) =>
          ¬VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = true) =
        (univ.filter fun j : Fin (2 * R) =>
          VA (q, (List.ofFn (BitString.block s j)).take (pA.eval q.length)) = false) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
    rw [hflip, card_univ, Fintype.card_fin] at hpart
    omega
  · rw [hb, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
    exact hs

/-- Simulated `BPP` verifier obtained by running `machine` for `Tpoly(|enc x.1|)` steps on
`(x.1, x.2.take (p(|enc x.1|)))`, answering every oracle query via `simOracle` using
`x.2.drop (p(|enc x.1|))`. -/
private def simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    (VA : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let n := (enc x.1).length
  let r := x.2.take (p.eval n)
  let s := x.2.drop (p.eval n)
  let step := machine.answerStep fun q => [simOracle Tpoly pA VA (n, s) q.2]
  let init := FiniteConfig.init machine.initial (encProd enc encBits (x.1, r))
  (step^[Tpoly.eval n] init).tapes.output.headD false

private theorem computableInPolyTime_simVerifier {k m : ℕ} (enc : α ↪ List Bool)
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p Tpoly pA : Polynomial ℕ)
    {VA : List Bool × List Bool → Bool}
    (hVA : ComputableInPolyTime VA (encProd encBits encBits) encBool) :
    ComputableInPolyTime (simVerifier enc machine p Tpoly pA VA) (encProd enc encBits) encBool := by
  have hgSim := computableInPolyTime_simOracle Tpoly pA hVA
  let stepSim : (ℕ × List Bool) → FiniteConfig k Bool (Fin m) Unit →
      FiniteConfig k Bool (Fin m) Unit :=
    fun par cfg => machine.answerStep (fun q => [simOracle Tpoly pA VA par q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd (encProd encUnary encBits) encFiniteConfig) encFiniteConfig := by
    refine (ComputableInPolyTime.ite (encC := encBool)
      ((ComputableInPolyTime.of_finite Option.isSome).comp
        (machine.pendingQuery_pt.comp (.snd _ _)))
      (machine.receiveBit_pt.comp ((ComputableInPolyTime.snd _ _).prod
        (hgSim.comp ((ComputableInPolyTime.fst _ _).prod
          (machine.pendingRequest_pt.comp (.snd _ _))))))
      (machine.localStep_pt.comp (.snd _ _))).of_enc_eq fun u => ?_
    exact congrArg encFiniteConfig
      (machine.answerStep_bit (fun q => simOracle Tpoly pA VA u.1 q) u.2)
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have halen : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.encoding_length enc).comp (.fst _ _)
  have hplen : ComputableInPolyTime (fun x : α × List Bool => p.eval (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval p).comp halen
  have hpar : ComputableInPolyTime
      (fun x : α × List Bool => ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)))
      (encProd enc encBits) (encProd encUnary encBits) :=
    halen.prod (ComputableInPolyTime.bitsDropWithInput (.snd _ _) hplen)
  have hcount : ComputableInPolyTime (fun x : α × List Bool => Tpoly.eval (enc x.1).length)
      (encProd enc encBits) encUnary :=
    (ComputableInPolyTime.unary_eval Tpoly).comp halen
  let inputWord : α × List Bool → List Bool :=
    fun x => encProd enc encBits (x.1, x.2.take (p.eval (enc x.1).length))
  have hword : ComputableInPolyTime inputWord (encProd enc encBits) encBits :=
    ((ComputableInPolyTime.fst enc encBits).prod
      (ComputableInPolyTime.bitsTakeWithInput (.snd _ _) hplen)).of_enc_eq fun _ => rfl
  have hinit : ComputableInPolyTime
      (fun x : α × List Bool =>
        FiniteConfig.init (k := k) (Oracle := Unit) machine.initial (inputWord x))
      (encProd enc encBits) encFiniteConfig :=
    ComputableInPolyTime.finiteConfig_init hword machine.initial
  let Bpoly : Polynomial ℕ :=
    Polynomial.C cf * (2 * Polynomial.X + 1 + p + Tpoly + 2)
  have hB : PolyBounded (fun x : α × List Bool => (encProd enc encBits x).length)
      (fun x : α × List Bool => Bpoly.eval (encProd enc encBits x).length) := by
    have hBpt : ComputableInPolyTime
        (fun x : α × List Bool => Bpoly.eval (encProd enc encBits x).length)
        (encProd enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval Bpoly).comp
        (ComputableInPolyTime.encoding_length (encProd enc encBits))
    exact hBpt.polyBounded
  have hiter := ComputableInPolyTime.iterateWith hpar hcount hinit hstepSim hB
    fun x i hi => by
      have hsb := machine.spaceBound_iterate_answerStep
        (fun q => simOracle Tpoly pA VA ((enc x.1).length, x.2.drop (p.eval (enc x.1).length)) q)
        (inputWord x) i
      have hlen_le : (enc x.1).length ≤ (encProd enc encBits x).length := by
        simp only [length_encProd]; omega
      have hword_le : (inputWord x).length ≤
          2 * (enc x.1).length + 1 + p.eval (enc x.1).length := by
        simp only [inputWord, length_encProd, encBits_apply, List.length_take]
        exact Nat.add_le_add_left (Nat.min_le_left _ _) _
      have hp_le : p.eval (enc x.1).length ≤ p.eval (encProd enc encBits x).length :=
        Polynomial.monotone_eval p hlen_le
      have hT_le : Tpoly.eval (enc x.1).length ≤ Tpoly.eval (encProd enc encBits x).length :=
        Polynomial.monotone_eval Tpoly hlen_le
      refine (hcf _ _ _ _ hsb).trans ?_
      simp only [Bpoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      exact Nat.mul_le_mul_left cf (by omega)
  have hout : ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output.headD false)
      encFiniteConfig encBool := by fun_prop
  exact hout.comp hiter

open Classical in
/-- Per-`(a, r)` simulation accuracy: `simVerifier` agrees with the true `A`-oracle output on at
least `15 / 16` of the second random strings `s`. -/
private theorem simVerifier_match_bound {A : Set (List Bool)} {k m : ℕ} {enc : α ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {p Tpoly pA : Polynomial ℕ}
    {VA : List Bool × List Bool → Bool} (hVA_dec : DecidesWithBoundedError encBits pA VA A)
    {a : α} (r : BitString (p.eval (enc a).length)) {v : Bool}
    (htrue_out :
      ((machine.answerStep fun q => [decide (q.2 ∈ A)])^[Tpoly.eval (enc a).length]
        (FiniteConfig.init machine.initial
          (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false = v) :
    15 * 2 ^ (simSpoly Tpoly pA).eval (enc a).length ≤
      16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval (enc a).length) =>
        simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card := by
  let n := (enc a).length
  let N := Tpoly.eval n
  let gA : List Bool → Bool := fun w => decide (w ∈ A)
  let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial
    (encProd enc encBits (a, List.ofFn r))
  have hWsim_app (s : BitString ((simSpoly Tpoly pA).eval n)) :
      simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) =
        ((machine.answerStep (fun q => [simOracle Tpoly pA VA (n, List.ofFn s) q.2]))^[N]
          init).tapes.output.headD false := by
    simp only [simVerifier, n, N, init,
      List.take_left' (List.length_ofFn (f := r)),
      List.drop_left' (List.length_ofFn (f := r))]
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i.val] init)
  have hqAt_len (i : Fin N) : (qAt i).length ≤ N :=
    (machine.length_pendingRequest_le (machine.spaceBound_iterate_answerStep gA _ i.val)).trans
      i.isLt.le
  have hbad_sub :
      (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
          ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v) ⊆
        univ.biUnion fun i : Fin N =>
          univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hagree : ∀ i < N,
        simOracle Tpoly pA VA (n, List.ofFn s)
          (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) =
        gA (machine.pendingRequest ((machine.answerStep (fun q => [gA q.2]))^[i] init)) := by
      intro i hi
      have hi' := hall ⟨i, hi⟩
      cases hb : gA (qAt ⟨i, hi⟩) <;>
        cases hv : simOracle Tpoly pA VA (n, List.ofFn s) (qAt ⟨i, hi⟩) <;>
        simp_all [qAt]
    have hcfg := iterate_answerStep_eq_of_forall_lt machine gA
      (fun q => simOracle Tpoly pA VA (n, List.ofFn s) q) init N hagree
    exact hs <| by
      rw [hWsim_app s]
      exact (congrArg (fun c => c.tapes.output.headD false) hcfg).trans htrue_out
  have hunion :
      2 ^ (N + 4) *
        (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
          ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card ≤
        2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := by
    calc 2 ^ (N + 4) *
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card
        ≤ 2 ^ (N + 4) * ∑ i : Fin N,
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i)).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin N, 2 ^ (N + 4) *
            (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
              simOracle Tpoly pA VA (n, List.ofFn s) (qAt i) = !gA (qAt i)).card := mul_sum ..
      _ ≤ ∑ _i : Fin N, 2 ^ (simSpoly Tpoly pA).eval n :=
          sum_le_sum fun i _ => simOracle_error_bound hVA_dec n (qAt i) (hqAt_len i)
      _ = N * 2 ^ (simSpoly Tpoly pA).eval n := by
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h16 :
      16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
        ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card ≤
        2 ^ (simSpoly Tpoly pA).eval n := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos N)
    calc 2 ^ N * (16 * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card)
        = 2 ^ (N + 4) * (univ.filter fun s : BitString ((simSpoly Tpoly pA).eval n) =>
            ¬simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v).card := by
          rw [pow_add]; ring
      _ ≤ 2 ^ N * 2 ^ (simSpoly Tpoly pA).eval n := hunion
  have hsum := card_filter_add_card_filter_not
    (s := (univ : Finset (BitString ((simSpoly Tpoly pA).eval n))))
    (fun s => simVerifier enc machine p Tpoly pA VA (a, List.ofFn r ++ List.ofFn s) = v)
  rw [card_univ, BitString.card] at hsum
  dsimp only [n] at hsum h16
  omega

private theorem simVerifier_weak_bound {enc : α ↪ List Bool} {p Spoly : Polynomial ℕ}
    {V Wsim : α × List Bool → Bool} {a : α} {b : Bool}
    (hb : BoundedErrorAt enc p V a b)
    (hsim_match : ∀ r : BitString (p.eval (enc a).length),
      15 * 2 ^ Spoly.eval (enc a).length ≤
        16 * (univ.filter fun s : BitString (Spoly.eval (enc a).length) =>
          Wsim (a, List.ofFn r ++ List.ofFn s) = V (a, List.ofFn r)).card) :
    2 * 2 ^ (p + Spoly).eval (enc a).length ≤
      (Polynomial.C 8 : Polynomial ℕ).eval (enc a).length *
        (2 * (univ.filter fun x : Fin ((p + Spoly).eval (enc a).length) → Bool =>
          Wsim (a, List.ofFn x) = b).card - 2 ^ (p + Spoly).eval (enc a).length) := by
  set mr := p.eval (enc a).length
  set ms := Spoly.eval (enc a).length
  have hlen : (p + Spoly).eval (enc a).length = mr + ms := Polynomial.eval_add
  rw [hlen, Polynomial.eval_C]
  have hsplit :
      (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card =
        ∑ r : Fin mr → Bool,
          (univ.filter fun s : Fin ms → Bool => Wsim (a, List.ofFn r ++ List.ofFn s) = b).card := by
    have h := BitString.card_filter_ofFn_add mr ms (fun u v => Wsim (a, u ++ v) = b)
    convert h using 2
    ext x
    simp only [mem_filter, mem_univ, true_and, List.take_append_drop]
  have hsum_ge :
      15 * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card ≤
        16 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card := by
    rw [hsplit, mul_sum]
    calc 15 * 2 ^ ms * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card
        = ∑ _r ∈ univ.filter (fun r : Fin mr → Bool => V (a, List.ofFn r) = b),
            15 * 2 ^ ms := by
          rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ univ.filter (fun r : Fin mr → Bool => V (a, List.ofFn r) = b),
            16 * (univ.filter fun s : Fin ms → Bool =>
              Wsim (a, List.ofFn r ++ List.ofFn s) = b).card := by
          refine sum_le_sum fun r hr => ?_
          have hVr : V (a, List.ofFn r) = b := (mem_filter.mp hr).2
          simpa only [hVr] using hsim_match r
      _ ≤ ∑ r : Fin mr → Bool,
            16 * (univ.filter fun s : Fin ms → Bool =>
              Wsim (a, List.ofFn r ++ List.ofFn s) = b).card :=
          sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h30 : 30 * 2 ^ (mr + ms) ≤
      48 * (univ.filter fun x : Fin (mr + ms) → Bool => Wsim (a, List.ofFn x) = b).card := by
    rw [pow_add]
    calc 30 * (2 ^ mr * 2 ^ ms)
        = 15 * 2 ^ ms * (2 * 2 ^ mr) := by ring
      _ ≤ 15 * 2 ^ ms *
            (3 * (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) :=
          Nat.mul_le_mul_left _ hb
      _ = 3 * (15 * 2 ^ ms *
            (univ.filter fun r : Fin mr → Bool => V (a, List.ofFn r) = b).card) := by ring
      _ ≤ 3 * (16 * (univ.filter fun x : Fin (mr + ms) → Bool =>
            Wsim (a, List.ofFn x) = b).card) := Nat.mul_le_mul_left 3 hsum_ge
      _ = 48 * (univ.filter fun x : Fin (mr + ms) → Bool =>
            Wsim (a, List.ofFn x) = b).card := by ring
  omega

/-- **`BPP^{BPP} = BPP`** [Zachos1988], [AroraBarak09]: any oracle in `BPP` adds zero power to
`BPP`, for every instance encoding. -/
theorem BPPWithOracle_eq_BPP {A : Set (List Bool)} (hA : A ∈ BPP encBits) (enc : α ↪ List Bool) :
    BPPWithOracle A enc = BPP enc := by
  classical
  refine Set.Subset.antisymm ?_ (BPP_subset_BPPWithOracle A enc)
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨pA, VA, hVA, hVA_dec⟩ := hA
  obtain ⟨program, hcert, hprogram⟩ := hV
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  let Tpoly : Polynomial ℕ := Polynomial.C c * (2 * Polynomial.X + 1 + p + 1) ^ d
  let Spoly : Polynomial ℕ := simSpoly Tpoly pA
  let Wsim : α × List Bool → Bool := simVerifier enc machine p Tpoly pA VA
  have hWsim : ComputableInPolyTime Wsim (encProd enc encBits) encBool :=
    computableInPolyTime_simVerifier enc machine p Tpoly pA hVA
  have hsim_match (a : α) (r : BitString (p.eval (enc a).length)) :
      15 * 2 ^ Spoly.eval (enc a).length ≤
        16 * (univ.filter fun s : BitString (Spoly.eval (enc a).length) =>
          Wsim (a, List.ofFn r ++ List.ofFn s) = V (a, List.ofFn r)).card := by
    have hclock : c * ((encProd enc encBits (a, List.ofFn r)).length + 1) ^ d =
        Tpoly.eval (enc a).length := by
      simp only [Tpoly, length_encProd, encBits_apply, List.length_ofFn,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have htrue_out :
        ((machine.answerStep (fun q => [decide (q.2 ∈ A)]))^[Tpoly.eval (enc a).length]
          (FiniteConfig.init machine.initial
            (encProd enc encBits (a, List.ofFn r)))).tapes.output.headD false =
          V (a, List.ofFn r) := by
      have hr := hrun (a, List.ofFn r) (languageOracle A)
      rw [hprogram (a, List.ofFn r), machine.interpret_run_pure_false, hclock] at hr
      have hlo : languageOracle A = (fun q : Unit × List Bool => [decide (q.2 ∈ A)]) :=
        funext fun _ => rfl
      rw [hlo] at hr
      have hr' := congrArg (fun w => w.headD false) hr
      simpa only [encBool_apply, List.headD_cons] using hr'
    exact simVerifier_match_bound machine hVA_dec r htrue_out
  refine ⟨2 * (Polynomial.C 8) ^ 2 * (p + Spoly),
    repeatMajority enc ((Polynomial.C 8) ^ 2) (p + Spoly) Wsim,
    computableInPolyTime_repeatMajority hWsim _ _, fun a => ?_⟩
  exact ⟨fun ha => boundedErrorAt_repeatMajority_sq
      (simVerifier_weak_bound ((hL a).1 ha) (hsim_match a)),
    fun ha => boundedErrorAt_repeatMajority_sq
      (simVerifier_weak_bound ((hL a).2 ha) (hsim_match a))⟩

end Cslib.Complexity
