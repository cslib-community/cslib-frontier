/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
public import CslibFrontier.Foundations.Data.BitString.List
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Zachos oracle-simulation replay and majority-amplification helpers

Internal replay, polynomial-time `answerStep`, single-query majority amplification, and `N`-query
union-bound lemmas shared by `CslibFrontier.Computability.Complexity.Classes.BPP.Oracle`
(`BPP^{BPP} = BPP`) and `CslibFrontier.Computability.Complexity.Classes.BPP.Exp`
(`P^{BPQP} ⊆ BPQP`).

## Main results

* `Cslib.Complexity.BPP.Internal.answerStep_headD_of_interpret_run`: converts a coin-fixed
  `machine.run` equality against a Boolean oracle into an `answerStep` output-bit equality.
* `Cslib.Complexity.BPP.Internal.majorityListRows_error_bound`: single-query majority
  amplification bound over `2 * R` blocks of width `M`.
* `Cslib.Complexity.BPP.Internal.computableInPolyTime_iterate_answerStep_output`: polynomial-time
  realization of `count x` steps of `machine.answerStep` with a parameterized Boolean oracle.
* `Cslib.Complexity.BPP.Internal.answerStep_sim_match_bound`: `N`-step union bound showing the
  simulated run matches the true oracle output on at least `15 / 16` of coin strings.
-/

public section

namespace Cslib.Complexity.BPP.Internal

open Finset _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

/-- Converts a coin-fixed `machine.run` equality returning `encBool v` under a Boolean oracle `g`
into the corresponding `answerStep`-iteration output-bit equality. -/
theorem answerStep_headD_of_interpret_run {k m N : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (g : List Bool → Bool) (w : List Bool) {v : Bool}
    (hrun : OracleComp.interpret (m := Id) (fun q : Unit × List Bool => [g q.2])
      (machine.run (pure false) (fun op word => OracleComp.query (op, word)) N w) = encBool v) :
    ((machine.answerStep fun q => [g q.2])^[N]
      (FiniteConfig.init machine.initial w)).tapes.output.headD false = v := by
  rw [machine.interpret_run_pure_false] at hrun
  simpa only [encBool_apply, List.headD_cons] using congrArg (fun l => l.headD false) hrun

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

/-- Single-query majority amplification bound over `2 * R` blocks of width `M` (`R = 6 * e`) drawn
via `BitString.listRow`: if a single `M`-bit draw matches `target` with probability at least
`2 / 3`, the majority vote errs with probability at most `2 ^ (-e)`. -/
theorem majorityListRows_error_bound {e R M : ℕ} (hR : R = 6 * e)
    {f : List Bool → Bool} {target : Bool}
    (hgood : 2 * 2 ^ M ≤
      3 * (univ.filter fun u : BitString M => f (List.ofFn u) = target).card) :
    2 ^ e * (univ.filter fun s : BitString (2 * R * M) =>
      decide (R < (List.range (2 * R)).countP fun j => f (BitString.listRow M j (List.ofFn s))) =
        !target).card ≤
      2 ^ (2 * R * M) := by
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := M) (e := e)
    (R := R) hR (fun u : BitString M => f (List.ofFn u) = target) hgood
  refine (Nat.mul_le_mul_left _ (card_le_card fun s hs => ?_)).trans hmaj
  simp only [mem_filter, mem_univ, true_and] at hs ⊢
  have hcount :
      (List.range (2 * R)).countP (fun j => f (BitString.listRow M j (List.ofFn s))) =
        (univ.filter fun j : Fin (2 * R) => f (List.ofFn (BitString.block s j)) = true).card := by
    rw [List.countP_range_eq_card_filter]
    refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
    rw [BitString.listRow_eq_ofFn (count := 2 * R) M j (List.ofFn s), BitString.ofList_ofFn]
  rw [hcount] at hs
  cases hb : target
  · rw [hb, Bool.not_false, decide_eq_true_iff] at hs
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
      (fun j => f (List.ofFn (BitString.block s j)) = true)
    have hflip :
        (univ.filter fun j : Fin (2 * R) => ¬f (List.ofFn (BitString.block s j)) = true) =
        (univ.filter fun j : Fin (2 * R) => f (List.ofFn (BitString.block s j)) = false) := by
      ext j; simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true]
    rw [hflip, card_univ, Fintype.card_fin] at hpart
    omega
  · rw [hb, Bool.not_true, decide_eq_false_iff_not, not_lt] at hs
    exact hs

/-- One step of `machine.answerStep` with a polynomial-time parameterized Boolean oracle is
polynomial-time on `(par, cfg)`. -/
private theorem computableInPolyTime_answerStep_bit {k m : ℕ} {Par : Type} {ePar : Par ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {ora : Par → List Bool → Bool}
    (hora : ComputableInPolyTime (fun z : Par × List Bool => ora z.1 z.2)
      (encProd ePar encBits) encBool) :
    ComputableInPolyTime
      (fun u : Par × FiniteConfig k Bool (Fin m) Unit =>
        machine.answerStep (fun q => [ora u.1 q.2]) u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig := by
  have _ := machine.pendingQuery_pt
  have _ := machine.receiveBit_pt
  have _ := machine.pendingRequest_pt
  have _ := machine.localStep_pt
  have _ : ComputableInPolyTime (Option.isSome (α := Unit × Fin m)) (encFinite _) encBool :=
    .of_finite _
  refine (by realize_ppt : ComputableInPolyTime
    (fun u : Par × FiniteConfig k Bool (Fin m) Unit =>
      if (machine.pendingQuery u.2).isSome then
        machine.receiveBit (u.2, ora u.1 (machine.pendingRequest u.2))
      else machine.localStep u.2)
    (encProd ePar encFiniteConfig) encFiniteConfig).of_enc_eq fun u =>
      congrArg encFiniteConfig (machine.answerStep_bit (fun q => ora u.1 q) u.2)

/-- Running `machine.answerStep` with a polynomial-time parameterized Boolean oracle for `count x`
steps from `initWord x` and reading the first output bit is polynomial-time whenever
`(initWord x).length + i + 1 + 1 ≤ stepBound.eval (eX x).length` for every `i ≤ count x`. -/
theorem computableInPolyTime_iterate_answerStep_output
    {k m : ℕ} {X Par : Type} {eX : X ↪ List Bool} {ePar : Par ↪ List Bool}
    (machine : MultiTapePTM k Bool (Fin m) Unit)
    {par : X → Par} {count : X → ℕ} {initWord : X → List Bool} {ora : Par → List Bool → Bool}
    (hpar : ComputableInPolyTime par eX ePar)
    (hcount : ComputableInPolyTime count eX encUnary)
    (hinitWord : ComputableInPolyTime initWord eX encBits)
    (hora : ComputableInPolyTime (fun z : Par × List Bool => ora z.1 z.2)
      (encProd ePar encBits) encBool)
    (stepBound : Polynomial ℕ)
    (hbound : ∀ x i, i ≤ count x →
      (initWord x).length + i + 1 + 1 ≤ stepBound.eval (eX x).length) :
    ComputableInPolyTime
      (fun x =>
        ((machine.answerStep fun q => [ora (par x) q.2])^[count x]
          (FiniteConfig.init machine.initial (initWord x))).tapes.output.headD false)
      eX encBool := by
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  let stepSim : Par → FiniteConfig k Bool (Fin m) Unit → FiniteConfig k Bool (Fin m) Unit :=
    fun p cfg => machine.answerStep (fun q => [ora p q.2]) cfg
  have hstepSim : ComputableInPolyTime
      (fun u : Par × FiniteConfig k Bool (Fin m) Unit => stepSim u.1 u.2)
      (encProd ePar encFiniteConfig) encFiniteConfig :=
    computableInPolyTime_answerStep_bit machine hora
  have hB : PolyBounded (fun x => (eX x).length)
      (fun x => (Polynomial.C cf * stepBound).eval (eX x).length) :=
    PolyBounded.of_polynomiallyBounded_comp
      (p := fun n => (Polynomial.C cf * stepBound).eval n) (by fun_prop) PolyBounded.self
  have hiter := ComputableInPolyTime.iterateWith (par := par) (count := count)
    (init := fun x => FiniteConfig.init machine.initial (initWord x)) (step := stepSim)
    hpar hcount (ComputableInPolyTime.finiteConfig_init hinitWord machine.initial)
    hstepSim hB fun x i hi => by
      have hsb := machine.spaceBound_iterate_answerStep (fun q => ora (par x) q) (initWord x) i
      refine (hcf _ _ _ _ hsb).trans ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      exact Nat.mul_le_mul_left cf (hbound x i hi)
  exact (by realize_ppt : ComputableInPolyTime
    (fun cfg : FiniteConfig k Bool (Fin m) Unit => cfg.tapes.output.headD false)
    encFiniteConfig encBool).comp hiter

/-- Union bound over `N` steps of `machine` starting from `initWord`: if a randomized Boolean oracle
`simOra s` disagrees with `gA` on each query `q` of length `≤ N` on at most a `2 ^ -(N + 4)`
fraction of coin strings `s : BitString S`, then the simulated `N`-step output matches the true
`gA`-oracle output `v` on at least `15 / 16` of coin strings `s`. -/
theorem answerStep_sim_match_bound {k m N S : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (initWord : List Bool)
    (gA : List Bool → Bool) (simOra : BitString S → List Bool → Bool)
    (simOut : BitString S → Bool) {v : Bool}
    (hsimOut : ∀ s : BitString S, simOut s =
      ((machine.answerStep fun q => [simOra s q.2])^[N]
        (FiniteConfig.init machine.initial initWord)).tapes.output.headD false)
    (htrue_out :
      ((machine.answerStep fun q => [gA q.2])^[N]
        (FiniteConfig.init machine.initial initWord)).tapes.output.headD false = v)
    (herr : ∀ q : List Bool, q.length ≤ N →
      2 ^ (N + 4) * (univ.filter fun s : BitString S => simOra s q = !gA q).card ≤ 2 ^ S) :
    15 * 2 ^ S ≤ 16 * (univ.filter fun s : BitString S => simOut s = v).card := by
  let init := FiniteConfig.init (k := k) (Oracle := Unit) machine.initial initWord
  let qAt (i : Fin N) : List Bool :=
    machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i.val] init)
  have hbad_sub :
      (univ.filter fun s : BitString S => ¬simOut s = v) ⊆
        univ.biUnion fun i : Fin N =>
          univ.filter fun s : BitString S => simOra s (qAt i) = !gA (qAt i) := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    by_contra hall
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists] at hall
    have hagree : ∀ i < N,
        simOra s (machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i] init)) =
          gA (machine.pendingRequest ((machine.answerStep fun q => [gA q.2])^[i] init)) := by
      intro i hi
      have hi' := hall ⟨i, hi⟩
      cases hb : gA (qAt ⟨i, hi⟩) <;> cases hv : simOra s (qAt ⟨i, hi⟩) <;> simp_all [qAt]
    have hcfg := iterate_answerStep_eq_of_forall_lt machine gA (simOra s) init N hagree
    exact hs ((hsimOut s).trans ((congrArg (fun c => c.tapes.output.headD false) hcfg).trans
      htrue_out))
  have hunion :
      2 ^ (N + 4) * (univ.filter fun s : BitString S => ¬simOut s = v).card ≤ 2 ^ N * 2 ^ S :=
    calc 2 ^ (N + 4) * (univ.filter fun s : BitString S => ¬simOut s = v).card
        ≤ 2 ^ (N + 4) * ∑ i : Fin N,
            (univ.filter fun s : BitString S => simOra s (qAt i) = !gA (qAt i)).card :=
          Nat.mul_le_mul_left _ ((card_le_card hbad_sub).trans card_biUnion_le)
      _ = ∑ i : Fin N, 2 ^ (N + 4) *
            (univ.filter fun s : BitString S => simOra s (qAt i) = !gA (qAt i)).card := mul_sum ..
      _ ≤ ∑ _i : Fin N, 2 ^ S := sum_le_sum fun i _ =>
          herr (qAt i) ((machine.length_pendingRequest_le
            (machine.spaceBound_iterate_answerStep gA _ i.val)).trans i.isLt.le)
      _ = N * 2 ^ S := by simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ 2 ^ N * 2 ^ S := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have h16 : 16 * (univ.filter fun s : BitString S => ¬simOut s = v).card ≤ 2 ^ S :=
    Nat.le_of_mul_le_mul_left (by
      calc 2 ^ N * (16 * _) = 2 ^ (N + 4) * _ := by rw [pow_add]; ring
        _ ≤ 2 ^ N * 2 ^ S := hunion) (Nat.two_pow_pos N)
  rw [card_filter_eq_sub, card_univ, BitString.card]
  omega

end Cslib.Complexity.BPP.Internal
