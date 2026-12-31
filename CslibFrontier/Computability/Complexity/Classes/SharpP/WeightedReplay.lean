/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
public import CslibFrontier.Probability.AdaptiveWeights
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# GapP weights for finite oracle replay

An instruction-indexed transcript supplies a Boolean reply at each machine instruction. Query
instructions use a GapP numerator, while local instructions assign zero weight to `true`.
Each pair of branch weights sums to a per-instance GapP denominator `D a`. Summing the accepting
transcript products gives an ordinary GapP function by uniform indexed products and uniform
Boolean sums. AWPP lowness uses the dyadic denominator `D a = 2 ^ R a`; the exact `SPP` simulation
uses `D a = 1`, and the `LWPP` simulation uses a length-dependent product of targets.

For a support test, the two gaps need not sum to a common denominator. It suffices that the
correct reply has a nonzero gap and the other has gap zero. Squaring gives positive weights for
correct replies, even when the supplied gaps are negative.

## Main definitions

* `weightedReplay`: the accepting integer weight of a clocked native oracle computation.

## Main results

* `GapP.weightedReplay_mem`: polynomial-time input, a unary clock and a GapP denominator give
  ordinary GapP membership, uniformly for every GapP request numerator.
* `weightedReplay_map_exact`: exact evaluation of `weightedReplay` along any ring homomorphism
  `φ : ℤ →+* R` when query weights match the `φ (D a)`-scaled oracle indicator on short queries.
* `SharpPWithOracle.exists_clock_weightedReplay`: unified clocked `GapP` simulation of any
  `SharpPWithOracle` function along a ring homomorphism `φ : ℤ →+* R`.
* `ComputableInPolyTimeWithOracle.exists_nonneg_GapP_of_answer_gaps`: square signed reply gaps
  to construct a nonnegative ordinary `GapP` function positive exactly when the program accepts.

## References

* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003].
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM
open Probability.AdaptiveWeights Finset

variable {α : Type} {enc : α ↪ List Bool}
variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]

/-- Encode an input and a reply transcript followed by its unary instruction index. -/
private abbrev encWeightedReplayIndex (enc : α ↪ List Bool) :
    ((α × List Bool) × ℕ) ↪ List Bool :=
  encProd (encProd enc encBits) encUnary

private theorem replaySum_mem [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation)
    {input : α → List Bool} {T : α → ℕ}
    {weight : α → FiniteConfig k Bool Control Operation → Bool → ℤ}
    (hinput : ComputableInPolyTime input enc encBits)
    (hT : ComputableInPolyTime T enc encUnary)
    (hfactor : (fun x : (α × List Bool) × ℕ =>
      weight x.1.1 (machine.replayPrefix (input x.1.1) x.1.2 x.2)
        (x.1.2.getD x.2 false)) ∈ GapP (encWeightedReplayIndex enc)) :
    (fun a => ∑ w : Fin (T a) → Bool,
      (∏ i ∈ range (List.ofFn w).length,
        weight a (machine.replayPrefix (input a) (List.ofFn w) i)
          ((List.ofFn w).getD i false)) *
        (if (machine.replayOutput (input a) (List.ofFn w)).headD false then 1 else 0)) ∈
        GapP enc := by
  have hprod := GapP.prod_range_mem hfactor
    (r := fun x : α × List Bool => x.2.length) (by polytime)
  have hmask : (fun x : α × List Bool =>
      if (machine.replayOutput (input x.1) x.2).headD false then (1 : ℤ) else 0) ∈
      GapP (encProd enc encBits) := GapP.ite_mem (by polytime) GapP.one_mem GapP.zero_mem
  exact GapP.sum_bits_mem (GapP.mul_mem hprod hmask) hT

/-- Total accepting weight of the instruction-indexed replay tree with per-instance integer
denominator `D a`. Query instructions use the request numerator `H (a, w)`, while local
instructions assign zero weight to `true` and weight `D a` to the canonical padding bit
`false`. -/
def weightedReplay (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) (D : α → ℤ) (H : α × List Bool → ℤ) (a : α) : ℤ :=
  acceptWeight (D a)
    (fun cfg => if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0)
    machine.replyStep (fun cfg => cfg.tapes.output.headD false) (T a)
    (FiniteConfig.init machine.initial (input a))

/-- A finite oracle computation with a GapP denominator and GapP request numerators has an
ordinary GapP accepting weight. The clock is computed in unary; no oracle closure axiom or
positivity assumption on the numerators is needed. -/
theorem GapP.weightedReplay_mem [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation)
    {input : α → List Bool} {T : α → ℕ} {D : α → ℤ} {H : α × List Bool → ℤ}
    (hinput : Turing.MultiTapeTM.ComputableInPolyTime input enc encBits)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T enc encUnary)
    (hD : D ∈ GapP enc)
    (hH : H ∈ GapP (encProd enc encBits)) :
    weightedReplay machine input T D H ∈ GapP enc := by
  have _ := machine.replayPrefix_isQuery_pt
  have _ := machine.replayPrefix_pendingRequest_pt
  let p : (α × List Bool) × ℕ → ℤ := fun x =>
    let cfg := machine.replayPrefix (input x.1.1) x.1.2 x.2
    if (machine.pendingQuery cfg).isSome then H (x.1.1, machine.pendingRequest cfg) else 0
  have hp : p ∈ GapP (encWeightedReplayIndex enc) :=
    GapP.ite_mem (by polytime) (GapP.comp_mem hH (by polytime)) GapP.zero_mem
  have hdenom : (fun x : (α × List Bool) × ℕ => D x.1.1) ∈
      GapP (encWeightedReplayIndex enc) :=
    GapP.comp_mem hD (by polytime)
  have hfactor := GapP.ite_mem (c := fun x : (α × List Bool) × ℕ => x.1.2.getD x.2 false)
    (by polytime) hp (GapP.sub_mem' hdenom hp)
  convert replaySum_mem machine
    (weight := fun a => branchWeight (D a) (fun cfg =>
      if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0))
    hinput hT hfactor using 1
  funext a
  simp only [weightedReplay, acceptWeight_eq_sum, pathWeight_eq_prod]
  exact sum_congr rfl fun _ _ => rfl

open Classical in
/-- Replay a polynomial-time Boolean oracle computation using two ordinary GapP functions for
the query replies. The correct reply has nonzero gap (of either sign) and the wrong reply has gap
zero. Squaring these gaps makes the replay nonnegative and positive exactly when the real run
accepts.
Requests are computed from the preceding guessed replies. The uniform unary clock pays for
the number of instructions, and prefix replay has polynomial time even on incorrect replies. -/
theorem ComputableInPolyTimeWithOracle.exists_nonneg_GapP_of_answer_gaps
    {A : Set (List Bool)} {V : α → Bool} (hV : ComputableInPolyTimeWithOracle A V enc encBool)
    {yes no : List Bool → ℤ} (hy : yes ∈ GapP encBits) (hn : no ∈ GapP encBits)
    (hs : ∀ w, if w ∈ A then yes w ≠ 0 ∧ no w = 0 else no w ≠ 0 ∧ yes w = 0) :
    ∃ G ∈ GapP enc, (∀ a, 0 ≤ G a) ∧ ∀ a, 0 < G a ↔ V a = true := by
  obtain ⟨k, m, machine, p, hout⟩ := hV.exists_replayOutput
  let T (a : α) := p.eval (enc a).length
  let replyGap (cfg : FiniteConfig k Bool (Fin m) Unit) (b : Bool) : ℤ :=
    if (machine.pendingQuery cfg).isSome then
      if b then yes (machine.pendingRequest cfg) else no (machine.pendingRequest cfg)
    else if b then 0 else 1
  let weight := fun cfg b => replyGap cfg b * replyGap cfg b
  let G (a : α) := acceptWeightWith weight machine.replyStep
    (fun cfg => cfg.tapes.output.headD false) (T a) (FiniteConfig.init machine.initial (enc a))
  have hG : G ∈ GapP enc := by
    have hreplay : ComputableInPolyTime
        (fun x : (α × List Bool) × ℕ => ((enc x.1.1, x.1.2), x.2))
        (encWeightedReplayIndex enc) encReplayArgs := by polytime
    have hquery := machine.replayPrefix_isQuery_pt.comp hreplay
    have hreq := machine.replayPrefix_pendingRequest_pt.comp hreplay
    have hb : ComputableInPolyTime (fun x : (α × List Bool) × ℕ => x.1.2.getD x.2 false)
        (encWeightedReplayIndex enc) encBool := by polytime
    have hfactor := GapP.ite_mem hquery
      (GapP.ite_mem hb (GapP.comp_mem hy hreq) (GapP.comp_mem hn hreq))
      (GapP.ite_mem hb GapP.zero_mem GapP.one_mem)
    convert replaySum_mem machine (input := enc) (T := T) (weight := fun _ => weight)
      (.of_eq fun _ => rfl) (by polytime [T]) (GapP.mul_mem hfactor hfactor) using 1
    funext a
    dsimp only [G]
    rw [acceptWeightWith_eq_sum_prod]
    exact sum_congr rfl fun _ _ => rfl
  let g (w : List Bool) := decide (w ∈ A)
  let answer (cfg : FiniteConfig k Bool (Fin m) Unit) :=
    if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false
  have hs_cfg (cfg) : 0 < weight cfg (answer cfg) ∧ weight cfg (!(answer cfg)) = 0 := by
    by_cases hq : (machine.pendingQuery cfg).isSome
    · by_cases hw : machine.pendingRequest cfg ∈ A <;>
        simpa [answer, weight, replyGap, g, hq, hw] using hs (machine.pendingRequest cfg)
    · simp [answer, weight, replyGap, hq]
  have hstep : (fun cfg => machine.replyStep cfg (answer cfg)) =
      machine.answerStep (fun q => [g q.2]) := funext (machine.replyStep_oracleBit g)
  have heval (a : α) := acceptWeightWith_support (weight := weight) machine.replyStep
    (fun cfg => cfg.tapes.output.headD false) answer
    (fun cfg => (hs_cfg cfg).1) (fun cfg => (hs_cfg cfg).2) (T a)
    (FiniteConfig.init machine.initial (enc a))
  refine ⟨G, hG, fun a => (heval a).1, fun a => ?_⟩
  have ho : machine.replayOutput (enc a) (machine.oracleReplies g (T a) (enc a)) =
      encBool (V a) := hout a
  rw [MultiTapePTM.replayOutput, machine.replayConfig_oracleReplies] at ho
  have hhead : ((machine.answerStep (fun q => [g q.2]))^[T a]
      (FiniteConfig.init machine.initial (enc a))).tapes.output.headD false = V a := by
    simpa only [encBool_apply, List.headD_cons] using
      congrArg (fun w : List Bool => w.headD false) ho
  simpa only [hstep, hhead] using (heval a).2

open Classical in
/-- If `φ (H (a, w))` equals `φ (D a)` on members of `A` and `0` on nonmembers for every query `w`
of length strictly less than the clock `T a`, then `φ (weightedReplay machine input T D H a)` equals
`φ (D a) ^ T a` times the accepting indicator of the deterministic oracle computation. -/
theorem weightedReplay_map_exact {A : Set (List Bool)} {R : Type*} [Ring R] (φ : ℤ →+* R)
    (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) (D : α → ℤ) (H : α × List Bool → ℤ) (a : α)
    (hw : ∀ w, w.length < T a → φ (H (a, w)) = if w ∈ A then φ (D a) else 0) :
    φ (weightedReplay machine input T D H a) =
      φ (D a) ^ T a * (if (OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (T a) (input a))).headD false then 1 else 0) := by
  let g : List Bool → Bool := fun w => decide (w ∈ A)
  let p := fun cfg =>
    if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0
  let answer := fun cfg =>
    if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false
  have hstep : (fun cfg => machine.replyStep cfg (answer cfg)) =
      machine.answerStep (fun q => [g q.2]) := funext (machine.replyStep_oracleBit g)
  have hp : ∀ i < T a,
      φ (p ((fun cfg => machine.replyStep cfg (answer cfg))^[i]
        (FiniteConfig.init machine.initial (input a)))) =
        if answer ((fun cfg => machine.replyStep cfg (answer cfg))^[i]
          (FiniteConfig.init machine.initial (input a))) then φ (D a) else 0 := by
    intro i hi
    dsimp only [p, answer, g]
    rw [hstep]
    set cfg := (machine.answerStep (fun q => [g q.2]))^[i]
      (FiniteConfig.init machine.initial (input a))
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hlen : (machine.pendingRequest cfg).length < T a :=
        (machine.length_pendingRequest_le
          (machine.spaceBound_iterate_answerStep g (input a) i)).trans_lt hi
      simp only [hq, ↓reduceIte, hw _ hlen, decide_eq_true_eq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_zero]
  rw [machine.interpret_run_pure_false, funext (languageOracle_apply A)]
  simpa only [weightedReplay, p, hstep, g] using
    map_acceptWeight_exact φ machine.replyStep (fun cfg => cfg.tapes.output.headD false)
      answer (T a) (FiniteConfig.init machine.initial (input a)) hp

/-- Every `c ∈ SharpPWithOracle A enc` admits a unary polynomial-time length-dependent clock
`τ : ℕ → ℕ` such that, for any `GapP` denominator `D` and `GapP` query numerator `H` (which may
depend on `τ`), some `g ∈ GapP enc` satisfies `φ (g a) = φ (D a) ^ τ (enc a).length * (c a : R)`
whenever `φ (H (a, w))` equals the `φ (D a)`-scaled indicator of `A` on all queries `w` of length
strictly less than `τ (enc a).length`. -/
theorem SharpPWithOracle.exists_clock_weightedReplay
    {A : Set (List Bool)} {c : α → ℕ} {R : Type*} [Ring R] (φ : ℤ →+* R)
    (hc : c ∈ SharpPWithOracle A enc) :
    ∃ τ : ℕ → ℕ, ComputableInPolyTime τ encUnary encUnary ∧
      ∀ {D : α → ℤ} {H : α × List Bool → ℤ},
        D ∈ GapP enc → H ∈ GapP (encProd enc encBits) →
          ∃ g ∈ GapP enc, ∀ a : α,
            (∀ w, w.length < τ (enc a).length →
              φ (H (a, w)) = open Classical in if w ∈ A then φ (D a) else 0) →
            φ (g a) = φ (D a) ^ τ (enc a).length * (c a : R) := by
  obtain ⟨p, V, ⟨program, hprogram, hV⟩, hc_eq⟩ := hc
  obtain ⟨k, m, machine, c₀, d₀, hrun⟩ := hprogram.exists_fin_run_pure_false
  let r : α → ℕ := fun a => p.eval (enc a).length
  let τ : ℕ → ℕ := fun n => c₀ * (2 * n + 1 + p.eval n + 1) ^ d₀
  have hr : ComputableInPolyTime r enc encUnary := by polytime [r]
  have hτ : ComputableInPolyTime τ encUnary encUnary := by polytime [τ]
  refine ⟨τ, hτ, fun {D H} hD hH => ?_⟩
  let F := weightedReplay machine (encProd enc encBits) (fun x => τ (enc x.1).length)
    (fun x => D x.1) (fun x => H (x.1.1, x.2))
  have hF : F ∈ GapP (encProd enc encBits) :=
    GapP.weightedReplay_mem machine (by fun_prop) (by polytime)
      (GapP.comp_mem hD (by fun_prop)) (GapP.comp_mem hH (by fun_prop))
  refine ⟨fun a => ∑ w : Fin (r a) → Bool, F (a, List.ofFn w), GapP.sum_bits_mem hF hr,
    fun a hw => ?_⟩
  have hF_eval (w : Fin (r a) → Bool) :
      φ (F (a, List.ofFn w)) =
        φ (D a) ^ τ (enc a).length * (if V (a, List.ofFn w) then 1 else 0) := by
    have hout : OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (τ (enc a).length) (encProd enc encBits (a, List.ofFn w))) =
        encBool (V (a, List.ofFn w)) := by
      simpa only [τ, r, length_encProd, encBits_apply, List.length_ofFn, hV] using
        hrun (a, List.ofFn w) (languageOracle A)
    simpa only [F, hout, encBool_apply, List.headD_cons] using
      weightedReplay_map_exact (A := A) φ machine (encProd enc encBits)
        (fun x => τ (enc x.1).length) (fun x => D x.1) (fun x => H (x.1.1, x.2))
        (a, List.ofFn w) hw
  simp only [map_sum, hF_eval, ← mul_sum, hc_eq a, acceptCount, r, ← Finset.sum_boole]

end Cslib.Complexity
