/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.Space
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Binary-counter exponential iteration on fair-coin multitape machines

When `count : α → ℕ` is computable in polynomial time in binary (`encNat`), pairing a binary
countdown counter with a polynomially bounded state inside `iterateWhile` gives one finite-control
`MultiTapePTM` halting in `C * ((count a + 1) * (|input a| + 1) ^ E)` steps and
`C * (|input a| + 1) ^ E` workspace.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle
open _root_.Turing _root_.Turing.MultiTapeMachine _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapePTM

namespace ExpIterateInternal

private structure ClosedRunSpec {k : ℕ} {State : Type} (M : MultiTapePTM k Bool State)
    (x : List Bool) (time space : ℕ) (law : PMF (List Bool)) : Prop where
  halted : ∀ final ∈ (ProbComp.eval (M.runClosedConfigFrom time (M.initialConfig x))).support,
    final.tapes.state = none
  eval_eq : ProbComp.eval (M.runClosed time x) = law
  runsInSpace : M.toNTM.RunsInSpace x space

private def EnvelopeWitness {α : Type} (inp : α → List Bool) (count : α → ℕ)
    (target : α → PMF (List Bool)) : Prop :=
  ∃ (K : ℕ) (Control : Type) (_ : Finite Control)
    (machine : MultiTapePTM K Bool Control) (C E : ℕ),
    ∀ a,
      let T := C * ((count a + 1) * ((inp a).length + 1) ^ E)
      let S := C * ((inp a).length + 1) ^ E
      (∀ final ∈ (ProbComp.eval
          (machine.runClosedConfigFrom T (machine.initialConfig (inp a)))).support,
          final.tapes.state = none) ∧
        ProbComp.eval (machine.runClosed T (inp a)) = target a ∧
        machine.toNTM.RunsInSpace (inp a) S

private theorem runsInSpace_toNTM_of_computesTidily {k : ℕ} {State : Type} {x : List Bool}
    {t : ℕ} {prog : ProbOracleComp (fun _ : Empty × List Bool => List Bool) (List Bool)}
    {M : MultiTapePTM k Bool State} (h : M.ComputesTidily x t prog) :
    M.toNTM.RunsInSpace x (k * (2 * t + 1)) := by
  intro path
  apply MultiTapeNTM.RunPath.InWindow.space_le
  rintro _ ⟨idx, rfl⟩ j
  obtain ⟨coins, _, hcoins⟩ := M.exists_runPath_toNTM_iff.mp
    ⟨path.toRunPath.take idx, RelSeries.head_take _ _, rfl, RelSeries.last_take _ _⟩
  rw [← hcoins, path.head_eq, initCfg_toNTM, ← tapes_runClosedConfigFromCoins]
  exact workTapePos_runsWords_mem_window M (h []) (M.initialConfig x)
    (Cfg.init_eq_wordsCfg M.initial x) coins j

private theorem ClosedRunSpec.of_computesTidily_pure {k : ℕ} {State : Type} {x out : List Bool}
    {time : ℕ} {M : MultiTapePTM k Bool State}
    (h : M.ComputesTidily x time (encBits <$> pure out)) :
    ClosedRunSpec M x time (k * (2 * time + 1)) (PMF.pure out) := by
  have h' : M.ComputesTidily x time (ProbOracleComp.sample (pure out)) := by
    simpa only [coe_encBits, id_eq, map_pure, ProbOracleComp.sample_pure] using h
  simpa only [ProbComp.eval_pure] using
    (⟨h'.closed_halted, h'.eval_runClosed_sample, runsInSpace_toNTM_of_computesTidily h'⟩ :
      ClosedRunSpec M x time _ _)

private theorem exists_comp_closed {α : Type} {k₀ k₁ : ℕ} {S₀ S₁ : Type} [Finite S₀] [Finite S₁]
    (M₀ : MultiTapePTM k₀ Bool S₀) (M₁ : MultiTapePTM k₁ Bool S₁)
    (inp : α → List Bool) (t₀ t₁ s₀ s₁ bnd : α → ℕ)
    (μ₀ : α → PMF (List Bool)) (μ₁ : α → List Bool → PMF (List Bool))
    (h₀ : ∀ a, ClosedRunSpec M₀ (inp a) (t₀ a) (s₀ a) (μ₀ a))
    (h₁ : ∀ a w, w ∈ (μ₀ a).support →
      w.length ≤ bnd a ∧ ClosedRunSpec M₁ w (t₁ a) (s₁ a) (μ₁ a w)) :
    ∃ (K : ℕ) (Control : Type) (_ : Finite Control) (M : MultiTapePTM K Bool Control),
      ∀ a, ClosedRunSpec M (inp a) (t₀ a + (t₀ a + 4 + t₁ a))
        ((k₁ + k₀ + 2) * (2 * max (max (s₀ a) (s₁ a)) (bnd a + 2) + 1))
        ((μ₀ a).bind (μ₁ a)) := by
  refine ⟨k₁ + k₀ + 2, _, inferInstance, M₁.comp M₀ true, fun a => ?_⟩
  have hnext (w) (hw : w ∈ (ProbComp.eval (M₀.runClosed (t₀ a) (inp a))).support) :=
    h₁ a w ((h₀ a).eval_eq ▸ hw)
  have hhalt := comp_halted M₀ M₁ true (inp a) (t₀ a) (t₁ a) (h₀ a).halted
    (fun w hw => (hnext w hw).2.halted)
  refine ⟨hhalt, ?_, runsInSpace_toNTM_comp M₀ M₁ true (h₀ a).halted (h₀ a).runsInSpace
    (fun w hw => (hnext w hw).1) (fun w hw => (hnext w hw).2.runsInSpace)⟩
  rw [eval_comp M₀ M₁ true (inp a) (t₀ a) (t₁ a) (h₀ a).halted
    (fun w hw => (hnext w hw).2.halted), Probability.PMF.monad_bind_eq_bind, (h₀ a).eval_eq]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun w hw => (h₁ a w hw).2.eval_eq

private theorem exists_envelope_closed {α : Type} {kFull : ℕ} {FullControl : Type}
    [Finite FullControl] (fullM : MultiTapePTM kFull Bool FullControl)
    (inp : α → List Bool) (count fullTime fullSpace polyFactor : α → ℕ)
    (target : α → PMF (List Bool))
    (hpolyFactor : PolyBounded (fun a => (inp a).length) polyFactor)
    (hfullSpacePoly : PolyBounded (fun a => (inp a).length) fullSpace)
    (hraw_le : ∀ a, fullTime a ≤ (count a + 1) * polyFactor a)
    (hfullM : ∀ a, ClosedRunSpec fullM (inp a) (fullTime a) (fullSpace a) (target a)) :
    EnvelopeWitness inp count target := by
  obtain ⟨ct, dt, hct⟩ := hpolyFactor.exists_le
  obtain ⟨cs, ds, hcs⟩ := hfullSpacePoly.exists_le
  let C : ℕ := max ct cs + 1
  let E : ℕ := max dt ds
  refine ⟨kFull, FullControl, inferInstance, fullM, C, E, fun a => ?_⟩
  obtain ⟨hhalt_raw, heval_raw, hspace_raw⟩ := hfullM a
  have hfull_le_T : fullTime a ≤ C * ((count a + 1) * ((inp a).length + 1) ^ E) :=
    ((hraw_le a).trans (Nat.mul_le_mul_left _ ((hct a).trans
      (Nat.mul_le_mul ((le_max_left ct cs).trans (Nat.le_succ _))
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left dt ds)))))).trans_eq
      (Nat.mul_left_comm ..)
  have hfull_le_S : fullSpace a ≤ C * ((inp a).length + 1) ^ E :=
    (hcs a).trans (Nat.mul_le_mul ((le_max_right ct cs).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right dt ds)))
  refine ⟨?_, ?_, fun p => (hspace_raw p).trans hfull_le_S⟩
  · rw [fullM.eval_runClosedConfigFrom_eq_of_halted _ hfull_le_T hhalt_raw]
    exact hhalt_raw
  · rw [fullM.eval_runClosed_eq_of_halted _ hfull_le_T hhalt_raw, heval_raw]

private theorem iterate_countdown {σ β : Type} (encode : ℕ → σ → β)
    (step : σ → FunctionOracleComp Empty σ) (wordStep : β → FunctionOracleComp Empty β)
    (hstep : ∀ c state, wordStep (encode (c + 1) state) = encode c <$> step state)
    (c count : ℕ) (state : σ) :
    OracleComp.iterate count wordStep (encode (c + count) state) =
      encode c <$> OracleComp.iterate count step state := by
  induction count generalizing state with
  | zero => simp only [Nat.add_zero, OracleComp.iterate_zero, map_pure]
  | succ count ih =>
    rw [OracleComp.iterate_succ_bind, OracleComp.iterate_succ_bind, ← Nat.add_assoc, hstep,
      bind_map_left, map_bind]
    simp only [ih]

private theorem length_triple_encode {α σ : Type} (input : α ↪ List Bool)
    (stateEncoding : σ ↪ List Bool) (c : ℕ) (a : α) (state : σ) :
    (encProd encNat (encProd input stateEncoding) (c, (a, state))).length =
      2 * (encNat c).length + 1 + (2 * (input a).length + 1 + (stateEncoding state).length) := by
  rw [encProd_apply, List.length_append, length_delimit, encProd_apply, List.length_append,
    length_delimit]

private theorem binary_time_arith (c tp r b te : ℕ) :
    let loop := (c + 1) * (r + 10 * b + 23) + 8 * b + 17
    let mid := tp + (tp + 4 + loop)
    mid + (mid + 4 + te) ≤
      (c + 1) * (4 * tp + 4 * (r + 10 * b + 23) + 16 * b + te + 46) := by
  let A := r + 10 * b + 23
  let B := 4 * tp + 16 * b + te + 46
  have h1 : B ≤ (c + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos c)
  have h2 : 2 * ((c + 1) * A) ≤ (c + 1) * (4 * A) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (c + 1), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hsum : (tp + (tp + 4 + ((c + 1) * A + 8 * b + 17))) +
      ((tp + (tp + 4 + ((c + 1) * A + 8 * b + 17))) + 4 + te) = 2 * ((c + 1) * A) + B := by
    dsimp only [A, B]
    omega
  have hrhs : 4 * A + B = 4 * tp + 4 * (r + 10 * b + 23) + 16 * b + te + 46 := by
    dsimp only [A, B]
    omega
  calc _ = 2 * ((c + 1) * A) + B := hsum
    _ ≤ (c + 1) * (4 * A) + (c + 1) * B := Nat.add_le_add h2 h1
    _ = (c + 1) * (4 * A + B) := (Nat.mul_add ..).symm
    _ = _ := by rw [hrhs]

section BinaryLoop

variable {α σ : Type} {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}
  {initial : α → σ} {count : α → ℕ} {step : α → σ → ProbComp σ}
  {invariant : α → ℕ → σ → Prop} {size : α → ℕ}

private structure LoopInv (input : α ↪ List Bool) (stateEncoding : σ ↪ List Bool)
    (initial : α → σ) (count : α → ℕ) (step : α → σ → ProbComp σ)
    (invariant : α → ℕ → σ → Prop) (size : α → ℕ) : Prop where
  base : ∀ a, invariant a 0 (initial a)
  preserve : ∀ a i state, i < count a → invariant a i state →
    ∀ next ∈ (ProbComp.eval (step a state)).support, invariant a (i + 1) next
  bound : ∀ a i state, i ≤ count a → invariant a i state → (stateEncoding state).length ≤ size a

private def binBound (input : α ↪ List Bool) (count size : α → ℕ) (a : α) : ℕ :=
  2 * (encNat (count a)).length + 1 + (2 * (input a).length + 1 + size a)

private def binBody (input : α ↪ List Bool) (stateEncoding : σ ↪ List Bool)
    (step : α → σ → ProbComp σ) (pair : ℕ × (α × σ)) : FunctionOracleComp Empty (List Bool) :=
  if pair.1 = 0 then pure []
  else (fun next => encProd encNat (encProd input stateEncoding)
    (pair.1 - 1, (pair.2.1, next))) <$> ProbOracleComp.sample (step pair.2.1 pair.2.2)

private theorem binEnc_length_le
    (hinv : LoopInv input stateEncoding initial count step invariant size)
    {a : α} {c n : ℕ} {state : σ} (hc : c ≤ count a) (hn : n ≤ count a)
    (hs : invariant a n state) :
    (encProd encNat (encProd input stateEncoding) (c, (a, state))).length ≤
      binBound input count size a := by
  have hbits : (encNat c).length ≤ (encNat (count a)).length := by
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hc
  have hst := hinv.bound a n state hn hs
  have hlen := length_triple_encode input stateEncoding c a state
  dsimp only [binBound]
  omega

private theorem binaryLoop_preserve
    (hinv : LoopInv input stateEncoding initial count step invariant size)
    (a : α) {n : ℕ} (hn : n < count a) {state : σ} (hstate : invariant a n state)
    {OracleState : Type} (oracle : Empty × List Bool → StateT OracleState PMF (List Bool))
    {s s' : OracleState} {next : List Bool}
    (hnext : (next, s') ∈
      (ProbOracleComp.runWith oracle (binBody input stateEncoding step (count a - n, (a, state)))
        s).support) :
    (∃ state', next = encProd encNat (encProd input stateEncoding) (count a - (n + 1), (a, state'))
      ∧ invariant a (n + 1) state') ∧ next ≠ [] := by
  have hpos : count a - n ≠ 0 := by omega
  simp only [binBody, hpos, ↓reduceIte] at hnext
  obtain ⟨final, hfinal, rfl⟩ :=
    OracleComp.mem_supportWith_map_iff.mp (ProbOracleComp.mem_support_of_mem oracle hnext)
  have hsupp := (ProbOracleComp.support_sample (step a state)).subset hfinal
  refine ⟨⟨final, by rw [Nat.sub_sub], hinv.preserve a n state hn hstate final hsupp⟩, ?_⟩
  simp only [encProd_apply, ne_eq]
  cases encNat (count a - (n + 1)) <;>
    simp only [delimit_nil, delimit_cons, List.cons_append, List.cons_ne_nil, not_false_eq_true]

private theorem binaryLoopSpec {kB cB dB : ℕ} {Body : Type}
    (bodyM : MultiTapePTM kB Bool Body)
    (hinv : LoopInv input stateEncoding initial count step invariant size)
    (hbodyM : ∀ pair : ℕ × (α × σ),
      bodyM.ComputesTidily (encProd encNat (encProd input stateEncoding) pair)
        (cB * ((encProd encNat (encProd input stateEncoding) pair).length + 1) ^ dB)
        (encBits <$> binBody input stateEncoding step pair)) (a : α) :
    let encode := encProd encNat (encProd input stateEncoding)
    let b := binBound input count size a
    let roundTime := cB * (b + 1) ^ dB
    ClosedRunSpec (bodyM.iterateWhile true) (encode (count a, (a, initial a)))
      ((count a + 1) * (roundTime + 10 * b + 23) + 8 * b + 17)
      ((kB + 1 + 2) * (2 * (roundTime + 10 * b + 22) + 1))
      ((ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map
        (fun final => encode (0, (a, final)))) := by
  classical
  intro encode b roundTime
  let wordStep := Function.extend encode (binBody input stateEncoding step) (fun _ => pure [])
  have hwordStep (pair) : wordStep (encode pair) = binBody input stateEncoding step pair :=
    encode.injective.extend_apply ..
  let inv n word := ∃ state, word = encode (count a - n, (a, state)) ∧ invariant a n state
  have hbase' : inv 0 (encode (count a, (a, initial a))) :=
    ⟨initial a, by simp only [Nat.sub_zero], hinv.base a⟩
  have hlength : ∀ n ≤ count a, ∀ w, inv n w → w.length ≤ b := by
    rintro n hn _ ⟨state, rfl, hs⟩
    exact binEnc_length_le hinv (Nat.sub_le _ _) hn hs
  have hround : ∀ n < count a, ∀ w, inv n w → bodyM.ComputesTidily w roundTime (wordStep w) := by
    rintro n hn _ ⟨state, rfl, hs⟩
    rw [hwordStep]
    exact ((hbodyM _).mono (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left
      (Nat.add_le_add_right (hlength n hn.le _ ⟨state, rfl, hs⟩) 1) dB))).congr
      fun _ _ _ => by simp only [coe_encBits, id_map]
  have hpreserve' : ∀ n < count a, ∀ w, inv n w → ∀ (OS : Type) (oracle : _) (s s' : OS) w',
      (w', s') ∈ (ProbOracleComp.runWith oracle (wordStep w) s).support →
      inv (n + 1) w' ∧ w' ≠ [] := by
    rintro n hn _ ⟨state, rfl, hs⟩ _ oracle _ _ _ hnext
    rw [hwordStep] at hnext
    exact binaryLoop_preserve hinv a hn hs oracle hnext
  have hlast : ∀ w, inv (count a) w → bodyM.ComputesTidily w roundTime (pure []) := by
    rintro _ ⟨state, rfl, hs⟩
    exact ((hbodyM _).mono (Nat.mul_le_mul_left cB (Nat.pow_le_pow_left
      (Nat.add_le_add_right (hlength (count a) le_rfl _ ⟨state, rfl, hs⟩) 1) dB))).congr
      fun _ _ _ => by simp only [binBody, Nat.sub_self, ↓reduceIte, coe_encBits, id_map]
  have hloop := iterate_countdown (fun c s => encode (c, (a, s)))
    (fun s => ProbOracleComp.sample (step a s)) wordStep
    (fun c state => by
      rw [hwordStep]
      simp only [binBody, encode, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel])
    0 (count a) (initial a)
  have hword_sample : OracleComp.iterate (count a) wordStep (encode (count a, (a, initial a))) =
      ProbOracleComp.sample ((fun final => encode (0, (a, final))) <$>
        OracleComp.iterate (count a) (step a) (initial a)) := by
    rw [Nat.zero_add] at hloop
    rw [hloop, ProbOracleComp.sample_map, ProbOracleComp.sample,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_iterate]
    simp only [ProbOracleComp.sample, ← OracleComp.substitute_eq_interpret]
  rw [← ProbComp.eval_map]
  have ht := hword_sample ▸
    ComputesTidily.iterateWhile true inv hbase' hround hpreserve' hlast hlength
  exact ⟨ht.closed_halted, ht.eval_runClosed_sample,
    RunsInSpace.iterateWhile true inv hbase' hround hpreserve' hlast hlength⟩

private theorem exists_binary_pipeline {kB kp ke cB dB cp dp ce de : ℕ}
    {Body Prepare Extract : Type} [Finite Body] [Finite Prepare] [Finite Extract]
    (bodyM : MultiTapePTM kB Bool Body) (prepM : MultiTapePTM kp Bool Prepare)
    (extM : MultiTapePTM ke Bool Extract)
    (hcount : ComputableInPolyTime count input encNat)
    (hsize : PolyBounded (fun a => (input a).length) size)
    (hinv : LoopInv input stateEncoding initial count step invariant size)
    (hinv_final : ∀ a state,
      state ∈ (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).support →
      invariant a (count a) state)
    (hbodyM : ∀ pair : ℕ × (α × σ),
      bodyM.ComputesTidily (encProd encNat (encProd input stateEncoding) pair)
        (cB * ((encProd encNat (encProd input stateEncoding) pair).length + 1) ^ dB)
        (encBits <$> binBody input stateEncoding step pair))
    (hprepM : ∀ a, prepM.ComputesTidily (input a) (cp * ((input a).length + 1) ^ dp)
      (encBits <$> pure (encProd encNat (encProd input stateEncoding) (count a, (a, initial a)))))
    (hextM : ∀ p : ℕ × (α × σ),
      extM.ComputesTidily (encProd encNat (encProd input stateEncoding) p)
        (ce * ((encProd encNat (encProd input stateEncoding) p).length + 1) ^ de)
        (encBits <$> pure (stateEncoding p.2.2))) :
    EnvelopeWitness input count
      (fun a => (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map
        stateEncoding) := by
  classical
  let encode := encProd encNat (encProd input stateEncoding)
  let tp a := cp * ((input a).length + 1) ^ dp
  let bound a := binBound input count size a
  let roundTime a := cB * (bound a + 1) ^ dB
  let loopTime a := (count a + 1) * (roundTime a + 10 * bound a + 23) + 8 * bound a + 17
  let te a := ce * (bound a + 1) ^ de
  let μLoop a := (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map
    (fun final => encode (0, (a, final)))
  obtain ⟨kMid, MidControl, _, midM, hmidM⟩ :=
    exists_comp_closed prepM (bodyM.iterateWhile true) input tp loopTime
      (fun a => kp * (2 * tp a + 1))
      (fun a => (kB + 1 + 2) * (2 * (roundTime a + 10 * bound a + 22) + 1)) bound
      (fun a => PMF.pure (encode (count a, (a, initial a)))) (fun a _ => μLoop a)
      (fun a => ClosedRunSpec.of_computesTidily_pure (hprepM a))
      (fun a w hw => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hw
        exact ⟨binEnc_length_le hinv le_rfl (Nat.zero_le _) (hinv.base a),
          binaryLoopSpec bodyM hinv hbodyM a⟩)
  let decodeOut := Function.extend encode (fun p => stateEncoding p.2.2) (fun _ => [])
  have hdecodeOut (a : α) (final : σ) : decodeOut (encode (0, (a, final))) = stateEncoding final :=
    encode.injective.extend_apply ..
  let midSpace a := ((kB + 1 + 2) + kp + 2) *
    (2 * max (max (kp * (2 * tp a + 1))
      ((kB + 1 + 2) * (2 * (roundTime a + 10 * bound a + 22) + 1))) (bound a + 2) + 1)
  obtain ⟨kFull, FullControl, _, fullM, hfullM⟩ :=
    exists_comp_closed midM extM input (fun a => tp a + (tp a + 4 + loopTime a)) te midSpace
      (fun a => ke * (2 * te a + 1)) bound μLoop (fun _ w => PMF.pure (decodeOut w))
      (fun a => by simpa only [PMF.pure_bind] using hmidM a)
      (fun a w hw => by
        obtain ⟨final, hfinal, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        have hlen := binEnc_length_le hinv (Nat.zero_le _) le_rfl (hinv_final a final hfinal)
        have h0 := (hextM (0, (a, final))).mono
          (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) de))
        exact ⟨hlen, hdecodeOut a final ▸ ClosedRunSpec.of_computesTidily_pure h0⟩)
  let fullSpace a :=
    (ke + kMid + 2) * (2 * max (max (midSpace a) (ke * (2 * te a + 1))) (bound a + 2) + 1)
  exact exists_envelope_closed fullM input count _ fullSpace
    (fun a => 4 * tp a + 4 * (roundTime a + 10 * bound a + 23) + 16 * bound a + te a + 46)
    (fun a => (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map stateEncoding)
    (by
      dsimp only [roundTime, te, tp, bound, binBound]
      growth_poly)
    (by
      dsimp only [fullSpace, midSpace, roundTime, te, tp, bound, binBound]
      growth_poly)
    (fun a => binary_time_arith (count a) (tp a) (roundTime a) (bound a) (te a))
    (fun a => by
      obtain ⟨hhalt_raw, heval_raw, hspace_raw⟩ := hfullM a
      refine ⟨hhalt_raw, ?_, hspace_raw⟩
      rw [heval_raw, PMF.bind_map]
      congr 1 with final : 1
      dsimp only [Function.comp_def]
      rw [hdecodeOut])

end BinaryLoop

end ExpIterateInternal

/-! ### Binary-counter exponential iteration -/

section BinaryIterate

variable {α σ : Type} {input : α ↪ List Bool} {stateEncoding : σ ↪ List Bool}

/-- **Captured-input binary-counter iteration in polynomial workspace.** The loop step may capture
the original input `a : α`. -/
theorem IsPPTOn.exists_multiTapePTM_iterateWith_binary {initial : α → σ} {count : α → ℕ}
    {step : α → σ → ProbComp σ}
    (hcount : ComputableInPolyTime count input encNat)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsPPTOn (encProd input stateEncoding) stateEncoding (fun pair => step pair.1 pair.2))
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ (ProbComp.eval (step a state)).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    (∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (C E : ℕ),
      ∀ a,
        let T := C * ((count a + 1) * ((input a).length + 1) ^ E)
        let S := C * ((input a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom T (machine.initialConfig (input a)))).support,
            final.tapes.state = none) ∧
          ProbComp.eval (machine.runClosed T (input a)) =
            (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).map stateEncoding ∧
          machine.toNTM.RunsInSpace (input a) S) ∧
      ∀ a state,
        state ∈ (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).support →
        invariant a (count a) state := by
  have hinv_final : ∀ a state,
      state ∈ (ProbComp.eval (OracleComp.iterate (count a) (step a) (initial a))).support →
      invariant a (count a) state :=
    fun a => ProbComp.iterate_invariant (count a) (step a) (initial a) (invariant a) (hbase a)
      (fun i hi state hs => hpreserve a i state hi hs)
  refine ⟨?_, hinv_final⟩
  let encode : ℕ × (α × σ) ↪ List Bool := encProd encNat (encProd input stateEncoding)
  have hostep : IsTidyOraclePPTOn (encProd input stateEncoding) stateEncoding
      (fun pair => ProbOracleComp.sample (step pair.1 pair.2)) :=
    (hstep.isOraclePPTOn (Operation := Empty)).oraclePhase
  have hbody : IsTidyOraclePPTOn (Operation := Empty) encode encBits
      (ExpIterateInternal.binBody input stateEncoding step) := by
    apply IsTidyOraclePPTOn.ite (by polytime)
    · exact IsTidyOraclePPTOn.of_computableInPolyTime (by polytime)
    · exact (hostep.preprocess (prepare := Prod.snd) (by polytime)).map_with
        (ComputableInPolyTime.encoding_comp (output := encode) (by polytime))
  obtain ⟨_, kB, Body, _, bodyM, cB, dB, hbodyM⟩ := hbody
  obtain ⟨_, kp, Prepare, _, prepM, cp, dp, hprepM⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
      (ComputableInPolyTime.encoding_comp (output := encode)
        (by polytime : ComputableInPolyTime (fun a => (count a, (a, initial a))) input encode))
  obtain ⟨_, ke, Extract, _, extM, ce, de, hextM⟩ :=
    IsTidyOraclePPTOn.of_computableInPolyTime (Operation := Empty)
      (ComputableInPolyTime.encoding_comp (output := stateEncoding)
        (by polytime : ComputableInPolyTime (fun p : ℕ × (α × σ) => p.2.2) encode stateEncoding))
  exact ExpIterateInternal.exists_binary_pipeline bodyM prepM extM hcount hsize
    ⟨hbase, hpreserve, hbound⟩ hinv_final hbodyM hprepM hextM

/-- **Closed binary-counter iteration in polynomial workspace.** If `count : α → ℕ` is computable in
polynomial time in **binary** (`encNat`), `initial` is computable in polynomial time, `step` is
strict PPT, and an invariant bounds the encoded size of every reachable state by a polynomial in
`|input a|`, then one finite-control fair-coin `MultiTapePTM` halts on every branch within
`C * ((count a + 1) * ((input a).length + 1) ^ E)` steps, realizes `OracleComp.iterate (count a)
step (initial a)` under `stateEncoding`, and runs in polynomial workspace
`C * ((input a).length + 1) ^ E` independent of `count a`. -/
theorem IsPPTOn.exists_multiTapePTM_iterate_binary {initial : α → σ} {count : α → ℕ}
    {step : σ → ProbComp σ}
    (hcount : ComputableInPolyTime count input encNat)
    (hinitial : ComputableInPolyTime initial input stateEncoding)
    (hstep : IsPPTOn stateEncoding stateEncoding step)
    (invariant : α → ℕ → σ → Prop) (hbase : ∀ a, invariant a 0 (initial a))
    (hpreserve : ∀ a i state, i < count a → invariant a i state →
      ∀ next ∈ (ProbComp.eval (step state)).support, invariant a (i + 1) next)
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i state, i ≤ count a → invariant a i state →
      (stateEncoding state).length ≤ size a) :
    (∃ (K : ℕ) (Control : Type) (_ : Finite Control)
      (machine : MultiTapePTM K Bool Control) (C E : ℕ),
      ∀ a,
        let T := C * ((count a + 1) * ((input a).length + 1) ^ E)
        let S := C * ((input a).length + 1) ^ E
        (∀ final ∈ (ProbComp.eval
            (machine.runClosedConfigFrom T (machine.initialConfig (input a)))).support,
            final.tapes.state = none) ∧
          ProbComp.eval (machine.runClosed T (input a)) =
            (ProbComp.eval (OracleComp.iterate (count a) step (initial a))).map stateEncoding ∧
          machine.toNTM.RunsInSpace (input a) S) ∧
      ∀ a state, state ∈ (ProbComp.eval (OracleComp.iterate (count a) step (initial a))).support →
        invariant a (count a) state :=
  IsPPTOn.exists_multiTapePTM_iterateWith_binary hcount hinitial
    (hstep.preprocess (prepare := Prod.snd) (by polytime))
    invariant hbase hpreserve hsize hbound

end BinaryIterate

end Cslib.Probability
