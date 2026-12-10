/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Probabilistic.Sampling.F4
import CslibFrontier.Crypto.Protocols.VOLE.CircuitPrivacy
import CslibFrontier.Crypto.Protocols.VOLE.CircuitSound
import CslibFrontier.Crypto.Protocols.VOLE.NativePPT
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Native VOLE and VOLE circuit tests
-/

/-! Native clients charge growing lists and retain private coins across cached-share reads. -/

namespace CslibFrontierTests.Crypto.VOLENative

open Cslib Cslib.Probability Cslib.Interactive Cslib.Interactive.Spec
  Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.Native Turing.MultiTapeTM

abbrev State := Bool × Share Bool × List Bool
abbrev Result := State × Share Bool

def stateEncoding : State ↪ List Bool :=
  encProd encBool (encProd (encShare encBool) (encList encBool))

def resultEncoding : Result ↪ List Bool := encProd stateEncoding (encShare encBool)

noncomputable def receiver : Receiver Bool Input (List Bool) State Result where
  init _ share := do
    let coin ← ProbComp.uniform Bool
    return (coin, share, [])
  challenge input share state d := pure
    (List.replicate input.gates.length
      (state.1 ^^ share.key ^^ share.tags.getD 0 false ^^ d.getD 0 false),
      (state.1, state.2.1, d))
  receive _ share state reply :=
    pure (state.1, state.2.1, [reply.1, reply.2, share.key] ++ share.tags ++ state.2.2)
  terminal _ share state := pure (state, share)

-- One native certificate covers every wire count and every encoded (even malformed) layout.
theorem receiver_simulator_ppt :
    IsPPTOn encInput (encView encBool resultEncoding)
      (simulate (ProbComp.uniform Bool) receiver id (fun _ _ d => d)) := by
  apply isPPTOn_simulate _ _ id (fun _ _ d => d) encInput (encList encBool)
    stateEncoding resultEncoding
  · exact isPPTOn_uniform_bool _
  · exact ComputableInPolyTime.of_finite _
  · exact ComputableInPolyTime.of_finite _
  · exact ComputableInPolyTime.of_finite _
  · exact .id'
  · fun_prop
  · unfold receiver stateEncoding
    ppt
  · unfold receiver stateEncoding
    ppt
  · unfold receiver stateEncoding
    ppt
  · unfold receiver resultEncoding stateEncoding
    ppt

-- The same program simulates every satisfying circuit, including noninjective wire maps.
example {n m : ℕ} (left right output : Fin m → Fin n) (w : Fin n → Bool)
    (hw : ∀ i, w (left i) * w (right i) = w (output i)) :
    (maskedMulCheckReceiverView left right output
      (receiver.strategy n List.ofFn (Fin.val (n := m))) w
      (inputOfMaps left right output)).map viewToLists =
        ProbComp.eval (simulate (ProbComp.uniform Bool) receiver id (fun _ _ d => d)
          (inputOfMaps left right output)) := by
  simpa only [Receiver.mapFirst_id] using receiverView_eq_eval_simulate left right output
    (ProbComp.uniform Bool) (ProbComp.eval_uniform _) receiver id (fun _ _ d => d)
    (inputOfMaps left right output) rfl w hw

example (m : ℕ) :
    (maskedMulCheckReceiverView (fun _ : Fin m => (0 : Fin 1)) (fun _ => 0) (fun _ => 0)
      (receiver.strategy 1 List.ofFn (Fin.val (n := m))) (fun _ => true)
      (inputOfMaps (fun _ : Fin m => (0 : Fin 1)) (fun _ => 0) (fun _ => 0))).map viewToLists =
      ProbComp.eval (simulate (ProbComp.uniform Bool) receiver id (fun _ _ d => d)
        ⟨1, List.replicate m ⟨0, 0, 0⟩⟩) := by
  simpa [inputOfMaps] using receiverView_eq_eval_simulate
    (fun _ : Fin m => (0 : Fin 1)) (fun _ => 0) (fun _ => 0)
    (ProbComp.uniform Bool) (ProbComp.eval_uniform _) receiver id (fun _ _ d => d) _ rfl
    (fun _ => true) (fun _ => rfl)

example :
    (maskedMulCheckReceiverView (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 Fin.elim0
      (receiver.strategy 0 List.ofFn (Fin.val (n := 0))) Fin.elim0 ⟨0, []⟩).map viewToLists =
      ProbComp.eval
        (simulate (ProbComp.uniform Bool) receiver id (fun _ _ d => d) ⟨0, []⟩) := by
  simpa [inputOfMaps] using receiverView_eq_eval_simulate
    (Fin.elim0 : Fin 0 → Fin 0) Fin.elim0 Fin.elim0 (ProbComp.uniform Bool)
    (ProbComp.eval_uniform _) receiver id (fun _ _ d => d) _ rfl
    Fin.elim0 (fun i => Fin.elim0 i)

-- Both short and long callback replies are normalized into the actual transmitted vector.
example : weights 3 [true] = [true, false, false] ∧
    weights 1 [false, true] = [false] := by decide

-- A huge binary gate index uses the default, rather than requiring that many wires.
example : checkValue ⟨1, [⟨2 ^ 100, 0, 0⟩]⟩
    ⟨true, [true, false]⟩ [false] [true] = true := by decide

-- The private coin, receiver key, raw tag and correction all affect the chosen weight.
example :
    receiver.challenge ⟨1, [⟨0, 0, 0⟩]⟩ ⟨false, []⟩ (false, ⟨false, []⟩, []) [false] ≠
      receiver.challenge ⟨1, [⟨0, 0, 0⟩]⟩ ⟨false, []⟩ (true, ⟨false, []⟩, []) [false] := by
  simp [receiver]

-- Every run retains the initial coin and share while the terminal phase reads the cache again.
example (input : Input) (view : View Bool Result)
    (hv : view ∈ (ProbComp.eval
      (simulate (ProbComp.uniform Bool) receiver id (fun _ _ d => d) input)).support) :
    view.result.1.2.1 = view.share ∧ view.result.2 = view.share ∧
      view.result.1.2.2 = [view.reply.1, view.reply.2, view.share.key] ++
        view.share.tags ++ view.corrections ∧
      view.weights = List.replicate input.gates.length
        (view.result.1.1 ^^ view.share.key ^^ view.share.tags.getD 0 false ^^
          view.corrections.getD 0 false) := by
  simp only [simulate, id_eq, receiver, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hv
  rcases hv with ⟨delta, _, q, _, state, ⟨coin, _, rfl⟩, d, _, chosen, rfl,
    a, _, processed, rfl, result, rfl, rfl⟩
  refine ⟨rfl, rfl, rfl, ?_⟩
  apply List.ext_getElem (by simp [weights])
  intro i hi hi'
  have hi0 : i < input.gates.length := by
    simpa only [weights, List.length_map, List.length_range] using hi
  simp [weights, hi0]

def constantReceiver : Receiver Bool Input (List Bool) Unit Unit where
  init _ _ := pure ()
  challenge _ _ _ _ := pure ([true], ())
  receive _ _ _ _ := pure ()
  terminal _ _ _ := pure ()

private def leftWire : Fin 1 → Fin 2 := fun _ => 0
private def outWire : Fin 1 → Fin 2 := fun _ => 1
private def falseWitness : Fin 2 → Bool := ![true, false]
private def falseView :
    (Bool × (Fin 3 → Bool)) × Transcript (maskedMulCheckSpec Bool (Fin 1) 2) × Unit :=
  ((true, fun _ => false), (falseWitness, (fun _ => true), (false, false), ()), ())

private theorem falseView_real : falseView ∈
    (maskedMulCheckReceiverView leftWire leftWire outWire
      (constantReceiver.strategy 2 List.ofFn (Fin.val (n := 1)))
      falseWitness (inputOfMaps leftWire leftWire outWire)).support := by
  have hrun : maskedMulCheckReceiverView leftWire leftWire outWire
      (constantReceiver.strategy 2 List.ofFn (Fin.val (n := 1))) falseWitness
      (inputOfMaps leftWire leftWire outWire) = (voleIdealDist Bool 3).map (fun c =>
        (c.receiverView, (voleCommitWitness falseWitness (Fin.init c.u), (fun _ => true),
          maskedMulCheckReply leftWire leftWire outWire falseWitness c.u c.v (fun _ => true),
            ()), ())) := by
    rw [maskedMulCheckReceiverView_eq_run, voleWorld_eval]
    simp [Receiver.strategy, constantReceiver, maskedMulCheck, qsMaskedCheck, liftProver,
      liftVerifier, runAgainst, ProverStrategy.hoist, VerifierStrategy.hoist,
      maskedMulCheckSpec, qsMaskedCheckSpec, threeMoveSpec, ProbOracleComp.query,
      ProbOracleComp.sample, OracleComp.sumHandler, VOLECorrelation.senderView,
      maskedMulCheckReply_eq_qsMaskedCheckReply, PMF.map, Function.comp_def]
    rfl
  rw [hrun]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨voleSample (fun _ => false) (fun _ => false) true,
    (mem_support_voleIdealDist_iff _).mpr (valid_voleSample _ _ _), ?_⟩
  decide

-- Encoding retains the distinguishing rejecting transcript of a false multiplication witness.
example :
    (maskedMulCheckReceiverView leftWire leftWire outWire
      (constantReceiver.strategy 2 List.ofFn (Fin.val (n := 1)))
      falseWitness (inputOfMaps leftWire leftWire outWire)).map viewToLists ≠
      ProbComp.eval (simulate (ProbComp.uniform Bool) constantReceiver id (fun _ _ d => d)
        (inputOfMaps leftWire leftWire outWire)) := by
  intro heq
  rw [eval_simulate leftWire leftWire outWire (ProbComp.uniform Bool) (ProbComp.eval_uniform _)
    constantReceiver id (fun _ _ d => d) (inputOfMaps leftWire leftWire outWire) rfl,
    Receiver.mapFirst_id] at heq
  have hinj : Function.Injective
      (viewToLists (F := Bool) (Result := Unit) (n := 2) (m := 1)) := by
    rintro ⟨⟨delta, q⟩, ⟨d, r, reply, ⟨⟩⟩, ⟨⟩⟩
      ⟨⟨delta', q'⟩, ⟨d', r', reply', ⟨⟩⟩, ⟨⟩⟩ h
    simpa only [viewToLists, View.mk.injEq, Share.mk.injEq, List.ofFn_inj, Prod.mk.injEq,
      and_true] using h
  have hv := falseView_real
  rw [PMF.map_injective hinj heq] at hv
  have hcheck := maskedMulCheckReceiverSimulate_accepts leftWire leftWire outWire
    (constantReceiver.strategy 2 List.ofFn (Fin.val (n := 1)))
    (inputOfMaps leftWire leftWire outWire) hv
  have hfalse : ¬ MaskedMulCheckAccepts leftWire leftWire outWire falseView.1 falseView.2.1 := by
    decide
  exact hfalse hcheck


-- Extra public data is runtime input, not a circuit-sized object hidden in a fixed callback.
abbrev Context := Input × List Bool
abbrev FirstMessage := List Bool × List Bool

def contextEncoding : Context ↪ List Bool := encProd encInput (encList encBool)
def firstEncoding : FirstMessage ↪ List Bool := encProd (encList encBool) (encList encBool)

def contextFirst (input : Context) (share : Share Bool) (d : List Bool) : FirstMessage :=
  (d, input.2 ++ [share.key])

noncomputable def contextReceiver : Receiver Bool Context FirstMessage State Result where
  init input share := receiver.init input.1 share
  challenge input share state message :=
    receiver.challenge input.1 share state (message.2 ++ message.1)
  receive input share state reply := receiver.receive input.1 share state reply
  terminal input share state := receiver.terminal input.1 share state

-- All input/context lengths and both first-message components are included in the certificate.
example : IsPPTOn contextEncoding (encView encBool resultEncoding)
    (simulate (ProbComp.uniform Bool) contextReceiver Prod.fst contextFirst) := by
  apply isPPTOn_simulate _ _ Prod.fst contextFirst contextEncoding firstEncoding
    stateEncoding resultEncoding
  · exact isPPTOn_uniform_bool _
  · exact ComputableInPolyTime.of_finite _
  · exact ComputableInPolyTime.of_finite _
  · exact ComputableInPolyTime.of_finite _
  · unfold contextEncoding
    fun_prop
  · unfold contextFirst contextEncoding firstEncoding
    polytime
  · unfold contextReceiver receiver contextEncoding stateEncoding
    ppt
  · unfold contextReceiver receiver contextEncoding firstEncoding stateEncoding
    ppt
  · unfold contextReceiver receiver contextEncoding stateEncoding
    ppt
  · unfold contextReceiver receiver contextEncoding resultEncoding stateEncoding
    ppt

-- The actual cached-world law carries an arbitrary extra word through every callback.
example {n m : ℕ} (left right output : Fin m → Fin n) (w : Fin n → Bool)
    (hw : ∀ i, w (left i) * w (right i) = w (output i)) (extra : List Bool) :
    (maskedMulCheckReceiverView left right output
      ((contextReceiver.mapFirst contextFirst).strategy n List.ofFn (Fin.val (n := m))) w
      (inputOfMaps left right output, extra)).map viewToLists =
        ProbComp.eval (simulate (ProbComp.uniform Bool) contextReceiver Prod.fst contextFirst
          (inputOfMaps left right output, extra)) :=
  receiverView_eq_eval_simulate left right output _ (ProbComp.eval_uniform _)
    contextReceiver Prod.fst contextFirst _ rfl w hw

-- Equal layouts with different extra data really choose different weights.
example :
    (contextReceiver.mapFirst contextFirst).challenge (⟨1, [⟨0, 0, 0⟩]⟩, [false])
      ⟨false, []⟩ (false, ⟨false, []⟩, []) [] ≠
    (contextReceiver.mapFirst contextFirst).challenge (⟨1, [⟨0, 0, 0⟩]⟩, [true])
      ⟨false, []⟩ (false, ⟨false, []⟩, []) [] := by
  simp [Receiver.mapFirst, contextReceiver, contextFirst, receiver]

-- The transformed first message, initial coin, and repeated cached shares survive processing.
example (input : Context) (view : View Bool Result)
    (hv : view ∈ (ProbComp.eval
      (simulate (ProbComp.uniform Bool) contextReceiver Prod.fst contextFirst input)).support) :
    view.result.1.2.1 = view.share ∧ view.result.2 = view.share ∧
      view.result.1.2.2 = [view.reply.1, view.reply.2, view.share.key] ++
        view.share.tags ++ (input.2 ++ [view.share.key]) ++ view.corrections := by
  simp only [simulate, contextReceiver, contextFirst, receiver, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hv
  rcases hv with ⟨delta, _, q, _, state, ⟨coin, _, rfl⟩, d, _, chosen, rfl,
    a, _, processed, rfl, result, rfl, rfl⟩
  simp [List.append_assoc]

-- Extensionality and compositional polynomial-time certificates for `Gate`, `Input`, `Share`,
-- and `View`.
example (g₁ g₂ : Gate) (hl : g₁.left = g₂.left) (hr : g₁.right = g₂.right)
    (ho : g₁.output = g₂.output) : g₁ = g₂ := by
  ext <;> assumption

example (i₁ i₂ : Input) (hw : i₁.wires = i₂.wires) (hg : i₁.gates = i₂.gates) : i₁ = i₂ := by
  ext1 <;> assumption

example (s₁ s₂ : Share Bool) (hk : s₁.key = s₂.key) (ht : s₁.tags = s₂.tags) : s₁ = s₂ := by
  ext1 <;> assumption

example (v₁ v₂ : View Bool Bool) (hs : v₁.share = v₂.share)
    (hc : v₁.corrections = v₂.corrections) (hw : v₁.weights = v₂.weights)
    (hr : v₁.reply = v₂.reply) (ho : v₁.result = v₂.result) : v₁ = v₂ := by
  ext1 <;> assumption

example : ComputableInPolyTime
    (fun g : Gate => (⟨g.right, g.output, g.left⟩ : Gate)) encGate encGate := by
  fun_prop

example : ComputableInPolyTime
    (fun i : Input => (⟨i.wires, i.gates⟩ : Input)) encInput encInput := by
  fun_prop

example : ComputableInPolyTime
    (fun v : View Bool Bool =>
      (⟨⟨v.share.key, v.share.tags⟩, v.weights, v.corrections, v.reply, v.result⟩ :
        View Bool Bool))
    (encView encBool encBool) (encView encBool encBool) := by
  fun_prop

/-! The record encodings keep the former tuple words. -/

example {F : Type} (eF : F ↪ List Bool) (s : Share F) :
    encShare eF s = encProd eF (encList eF) (s.key, s.tags) :=
  rfl

example {F Result : Type} (eF : F ↪ List Bool) (eResult : Result ↪ List Bool)
    (v : View F Result) :
    encView eF eResult v =
      encProd (encShare eF) (encProd (encList eF) (encProd (encList eF)
        (encProd (encProd eF eF) eResult)))
        (v.share, v.corrections, v.weights, v.reply, v.result) :=
  rfl

end CslibFrontierTests.Crypto.VOLENative

/-! Public output binding, linear-only rejection, repeated wires and role-local stateful clients. -/

namespace CslibFrontierTests.Crypto.VOLECircuit

open Cslib Cslib.Circuits Cslib.Probability Cslib.Interactive Cslib.Interactive.Spec
  Cslib.Crypto.Protocols.VOLE
open scoped ENNReal Matrix

private abbrev F := QuadraticAlgebra (ZMod 2) 1 1
private def theta : F := ⟨0, 1⟩
private def square (K : Type) : Circuit (arithSignature K) (1 + 0) 1 :=
  Circuit.oneGate .mul (fun _ => 0)
private def double (K : Type) : Circuit (arithSignature K) (1 + 0) 1 :=
  Circuit.oneGate .add (fun _ => 0)
private def constant (K : Type) (a : K) : Circuit (arithSignature K) (0 + 0) 1 :=
  Circuit.oneGate (.const a) Fin.elim0

private theorem f4_error : (Fintype.card F : ℝ≥0∞)⁻¹ +
    (1 - (Fintype.card F : ℝ≥0∞)⁻¹) * (2 / (Fintype.card F : ℝ≥0∞)) = 5 / 8 := by
  rw [F4.card]
  norm_num only [Nat.cast_ofNat]
  apply (ENNReal.toReal_eq_toReal_iff _ _).mp ?_ |>.resolve_right ?_
  · rw [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_sub_of_le]
    all_goals norm_num [ENNReal.inv_le_one, ENNReal.toReal_inv, ENNReal.toReal_div]
    exact ENNReal.mul_ne_top (ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top))
      (ENNReal.div_ne_top (by norm_num) (by norm_num))
  · simp

-- A concrete field with exact two-bit sampling has a strictly subunit soundness error.
private theorem f4_sound {p k m : ℕ} (C : Circuit (arithSignature F) (p + k) m) :
    (circuitCheck C).verifier.Sound (voleWorld F (((p + k) + C.size) + 1))
      {statement | ∃ w, C.eval (arithInterpretation F) (Fin.append statement.1 w) = statement.2}
      Set.univ (5 / 8) := by
  simpa only [f4_error] using circuitCheck_sound C

private theorem square_false : ¬ ∃ w : Fin 0 → F,
    (square F).eval (arithInterpretation F) (Fin.append (fun _ => 1) w) = fun _ => 0 := by
  rintro ⟨w, h⟩
  have h0 := congrFun h 0
  change (1 : F) * 1 = 0 at h0
  simp at h0

-- Internally honest multiplication does not authorize a false public output.
example : (∀ i : CircuitMulGate (square F),
    circuitTrace (square F) (fun _ => 1) Fin.elim0 (circuitMulInput (square F) i 0) *
      circuitTrace (square F) (fun _ => 1) Fin.elim0 (circuitMulInput (square F) i 1) =
        circuitTrace (square F) (fun _ => 1) Fin.elim0 (circuitMulOutput (square F) i)) ∧
    ¬ ∃ w : Fin 0 → F,
      (square F).eval (arithInterpretation F) (Fin.append (fun _ => 1) w) = fun _ => 0 :=
  ⟨circuitTrace_mul _ _ _, square_false⟩

-- Repeated inputs add their coefficients; in characteristic two the double circuit is zero.
private theorem double_false : ¬ ∃ w : Fin 0 → F,
    (double F).eval (arithInterpretation F) (Fin.append (fun _ => theta) w) = fun _ => 1 := by
  rintro ⟨w, h⟩
  have h0 := congrFun h 0
  change theta + theta = 1 at h0
  exact (by decide : theta + theta ≠ 1) h0

example : IsEmpty (CircuitMulGate (double F)) := by
  refine ⟨fun i => ?_⟩
  rcases i with ⟨i, hi⟩
  fin_cases i
  contradiction

example : ¬ ∃ w : Fin 0 → F,
    (constant F theta).eval (arithInterpretation F) (Fin.append Fin.elim0 w) = fun _ => 0 := by
  rintro ⟨w, h⟩
  have h0 := congrFun h 0
  change theta = 0 at h0
  exact (by decide : theta ≠ 0) h0

-- Non-prime-subfield arithmetic and shared input wire exercise honest completeness.
example : (square F).eval (arithInterpretation F)
    (Fin.append (fun _ => theta) Fin.elim0) = fun _ => theta + 1 := by
  funext i
  fin_cases i
  change theta * theta = theta + 1
  decide


private abbrev SenderM := ProbOracleComp (voleSenderSpec F 3)
private abbrev ReceiverM (K : Type) :=
  ProbOracleComp (voleReceiverSpec K (1 + 0 + (square K).size + 1))
private abbrev Share (K : Type) := K × (Fin 3 → K)
private abbrev First (K : Type) := (Fin 2 → K) × ((Fin 1 ⊕ Fin 1 ⊕ Fin 1) → K)
private abbrev ReceiverView (K : Type) :=
  Bool × Share K × Share K × Share K × First K × K × (K × K)

-- The sender's retained private coin changes its commitment and later weight-dependent reply.
private noncomputable def cheatingSender :
    SenderM (ProverStrategy SenderM (circuitCheckSpec (square F)) Bool) := do
  let share ← ProbOracleComp.query ()
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  return (show SenderM (_ × ((CircuitMulGate (square F) → F) → SenderM
    (SenderM ((F × F) × Bool)))) from pure
    (((fun _ => if coin then theta else 1), (fun _ => share.2 0)), fun r => do
      let again ← ProbOracleComp.query ()
      return (show SenderM ((F × F) × Bool) from do
        let last ← ProbOracleComp.query ()
        return ((r ⟨⟨0, by simp [square]⟩, rfl⟩ + again.1 0, last.2 1), coin))))

example : ((voleWorld F 3).eval
    ((circuitCheck (square F)).verifier.execute
      ((fun _ => 1), (fun _ => 0)) cheatingSender)).toOuterMeasure
       {result | result.2.1 = some ()} ≤ 5 / 8 := by
  have h := f4_sound (square F) ((fun _ => 1), (fun _ => 0)) square_false Bool cheatingSender
  have event (x : Option Unit) : (∃ x' : Unit, x = some x') ↔ x = some () := by
    constructor
    · rintro ⟨⟨⟩, hx⟩
      exact hx
    · exact fun hx => ⟨(), hx⟩
  simpa only [Set.mem_univ, true_and, event, square, Circuit.size_oneGate, Nat.reduceAdd] using h

-- Linear-only false statements are covered even when the multiplication challenge is empty.
example {α : Type} (P : SenderM (ProverStrategy SenderM (circuitCheckSpec (double F)) α)) :
    ((voleWorld F 3).eval
      ((circuitCheck (double F)).verifier.execute
        ((fun _ => theta), (fun _ => 1)) P)).toOuterMeasure
       {result | result.2.1 = some ()} ≤ 5 / 8 := by
  have h := f4_sound (double F) ((fun _ => theta), (fun _ => 1)) double_false α P
  have event (x : Option Unit) : (∃ x' : Unit, x = some x') ↔ x = some () := by
    constructor
    · rintro ⟨⟨⟩, hx⟩
      exact hx
    · exact fun hx => ⟨(), hx⟩
  simpa only [Set.mem_univ, true_and, event, double, Circuit.size_oneGate, Nat.reduceAdd] using h

private noncomputable def coinReceiver {K : Type} [CommRing K] (z : K) :
    ReceiverM K (VerifierStrategy (ReceiverM K) (circuitCheckSpec (square K))
      (ReceiverView K)) := do
  let share ← ProbOracleComp.query ()
  let coin ← ProbOracleComp.sample (ProbComp.uniform Bool)
  return fun first => do
    let weight := if coin then share.1 + share.2 0 + first.1 0 + first.2 (.inl 0) + z
      else first.2 (.inr (.inr 0))
    return (show ReceiverM K ((CircuitMulGate (square K) → K) ×
      VerifierStrategy (ReceiverM K) [.prover (K × K) (OracleInterface.full (K × K))]
        (ReceiverView K)) from pure ((fun _ => weight), fun reply => do
          let after ← ProbOracleComp.query ()
          return (show ReceiverM K (ReceiverView K) from do
            let terminal ← ProbOracleComp.query ()
            return (coin, share, after, terminal, first, weight, reply))))

-- The complete stateful transcript law over F4 uses nontrivial multiplication θ²=θ+1.
example (z : F) :
    circuitReceiverView (square F) ((fun _ => theta), (fun _ => theta + 1))
      coinReceiver Fin.elim0 z =
    ProbComp.eval (circuitReceiverSimulate (square F)
      ((fun _ => theta), (fun _ => theta + 1)) coinReceiver z) := by
  apply circuitReceiverView_eq_simulate
  funext i
  fin_cases i
  change theta * theta = theta + 1
  decide

-- Privacy and completeness retain their ring scope, including zero divisors.
example (z : ZMod 4) :
    circuitReceiverView (square (ZMod 4)) ((fun _ => 2), (fun _ => 0))
      coinReceiver Fin.elim0 z =
    ProbComp.eval (circuitReceiverSimulate (square (ZMod 4))
      ((fun _ => 2), (fun _ => 0)) coinReceiver z) := by
  apply circuitReceiverView_eq_simulate
  funext i
  fin_cases i
  change (2 : ZMod 4) * 2 = 0
  decide

example : (circuitCheck (square (ZMod 4))).Complete (voleWorld (ZMod 4) 3)
    (fun statement w => (square (ZMod 4)).eval (arithInterpretation (ZMod 4))
      (Fin.append statement.1 w) = statement.2) Accept 0 := circuitCheck_complete _

-- A circuit with no gates and no outputs has a true relation and an empty multiplication set.
example {K : Type} [CommRing K] [Fintype K] [DecidableEq K] :
    (circuitCheck (Circuit.wiring (arithSignature K) (Fin.elim0 : Fin 0 → Fin (0 + 0)))).Complete
      (voleWorld K 1)
      (fun statement w =>
        (Circuit.wiring (arithSignature K) (Fin.elim0 : Fin 0 → Fin (0 + 0))).eval
          (arithInterpretation K) (Fin.append statement.1 w) = statement.2) Accept 0 :=
  circuitCheck_complete _


-- Two designated outputs must both agree, even when they share a single input wire.
example : ¬ ∃ w : Fin 0 → F,
    (Circuit.wiring (arithSignature F) (fun _ : Fin 2 => (0 : Fin (1 + 0)))).eval
      (arithInterpretation F) (Fin.append (fun _ => 1) w) = ![1, 0] := by
  rintro ⟨w, h⟩
  have h1 := congrFun h 1
  change (1 : F) = 0 at h1
  exact one_ne_zero h1

private def zeroReceiver (_ : Unit) :
    ReceiverM F (VerifierStrategy (ReceiverM F) (circuitCheckSpec (square F)) Unit) :=
  pure (fun _ => pure (show ReceiverM F ((CircuitMulGate (square F) → F) ×
    VerifierStrategy (ReceiverM F) [.prover (F × F) (OracleInterface.full (F × F))] Unit) from
      pure ((fun _ => 0), fun _ => pure (show ReceiverM F Unit from pure ()))))

private def falseView : (F × (Fin (1 + 0 + (square F).size + 1) → F)) ×
    Transcript (circuitCheckSpec (square F)) × Unit :=
  ((1, fun _ => 0), (((fun _ => 1), (fun _ => 0)), (fun _ => 0), (0, 0), ()), ())

private theorem falseView_real : falseView ∈
    (circuitReceiverView (square F) ((fun _ => 1), (fun _ => 0))
      zeroReceiver Fin.elim0 ()).support := by
  have hrun : circuitReceiverView (square F) ((fun _ => 1), (fun _ => 0))
      zeroReceiver Fin.elim0 () = (voleIdealDist F (1 + 0 + (square F).size + 1)).map (fun c =>
        (c.receiverView, ((voleCommitWitness (circuitTrace (square F) (fun _ => 1) Fin.elim0)
          (Fin.init c.u), circuitLinearCoeffs (square F) *ᵥ Fin.init c.v), (fun _ => 0),
          maskedMulCheckReply (fun i => circuitMulInput (square F) i 0)
            (fun i => circuitMulInput (square F) i 1) (circuitMulOutput (square F))
            (circuitTrace (square F) (fun _ => 1) Fin.elim0) c.u c.v (fun _ => 0), ()), ())) := by
    unfold circuitReceiverView
    rw [voleWorld_eval]
    simp [zeroReceiver, circuitCheck, liftProver, liftVerifier, runAgainst, ProverStrategy.hoist,
      VerifierStrategy.hoist, circuitCheckSpec, threeMoveSpec, ProbOracleComp.query,
      OracleComp.sumHandler, VOLECorrelation.senderView, PMF.map, Function.comp_def]
  rw [hrun, PMF.mem_support_map_iff]
  refine ⟨voleSample (fun _ => 0) (fun _ => 0) 1,
    (mem_support_voleIdealDist_iff _).mpr (valid_voleSample _ _ _), ?_⟩
  have htrace : circuitTrace (square F) (fun _ => 1) Fin.elim0 = fun _ => 1 := by
    funext i
    change Fin 2 at i
    fin_cases i <;> decide
  have hzero : Fin.init (fun _ : Fin (1 + 0 + (square F).size + 1) => (0 : F)) = 0 := rfl
  simp only [Nat.add_zero, VOLECorrelation.receiverView, voleSample, mul_one, add_zero,
    voleCommitWitness, htrace, hzero, sub_zero, Matrix.mulVec_zero, maskedMulCheckReply,
    Fin.isValue, zero_mul, Finset.sum_const_zero, falseView, Prod.mk.injEq, true_and, and_true]
  rfl

-- The simulation equality fails for a false public output, despite internally correct gates.
example : circuitReceiverView (square F) ((fun _ => 1), (fun _ => 0))
    zeroReceiver Fin.elim0 () ≠
      ProbComp.eval (circuitReceiverSimulate (square F)
        ((fun _ => 1), (fun _ => 0)) zeroReceiver ()) := by
  intro heq
  have hv := falseView_real
  rw [heq] at hv
  have hlinear := circuitReceiverSimulate_linear (square F)
    ((fun _ => 1), (fun _ => 0)) zeroReceiver () hv (.inr (.inr 0))
  have hfalse : ¬ (circuitLinearCoeffs (square F) *ᵥ
      voleAdjustReceiver (Fin.init falseView.1.2) falseView.2.1.1.1 falseView.1.1)
        (.inr (.inr 0)) =
      circuitLinearTargets (square F) (fun _ => 1) (fun _ => 0) (.inr (.inr 0)) *
        falseView.1.1 + falseView.2.1.1.2 (.inr (.inr 0)) := by decide
  exact hfalse hlinear

end CslibFrontierTests.Crypto.VOLECircuit
