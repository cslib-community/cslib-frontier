/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.MachineLearning.UniformLearning.CircuitLowerBounds.BPE
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.Linarith

/-!
# Exact learning (`MQ + EQ`) yields almost-everywhere subexponential deterministic lower bounds

This module formalizes the deterministic exact-learning-to-lower-bound diagonalization of
Klivans–Kothari–Oliveira [KlivansKothariOliveira2013] (CCC 2013, pp. 86–97; full version ECCC
TR13-129, Section 3.2, Theorem 8), which sharpened Fortnow–Klivans's `EXP^NP` exact-learning lower
bound [FortnowKlivans2009] (JCSS 2009, Vol. 75(1), pp. 27–36, Section 3, Theorem 1) to explicit
`DTIME` diagonalization: if a slice concept class `C_slice : ∀ n, Set (BooleanFunction n)` admits
a deterministic improper exact learner with membership (`MQ`) and equivalence (`EQ`) queries running
in subexponential time `2 ^ Nat.nthRoot r n` (`r ≥ 2`), then there is a language
`L ∈ DTIME (2 ^ Nat.nthRoot (r - 1) n) ∩ E` such that `∀ᶠ n, L.slice n ∉ C_slice n`.

The proof runs the learner on `encUnary n` against a deterministic adversarial oracle that keeps a
chronological table `M : List (List Bool × Bool)` of committed `(input, value)` pairs:

* On an `MQ` query `q` of length `n`, return the committed value if `q` is already in `M`, else
  commit `(q, false)` at the end of `M` and return `[false]`.
* On an `EQ` query encoding a valid `n`-input De Morgan circuit `H`, search `M` in chronological
  order for a committed counterexample; if `H` agrees with all of `M`, find the first index
  `i ≤ M.length` whose `n`-bit string `lowBits n i` is absent from `M`, commit
  `(lowBits n i, !H(lowBits n i))` at the end of `M`, and return `true :: lowBits n i`.
* After `T n` steps, if the learner's output encodes a valid `n`-input circuit `H_final` agreeing
  with all of `M`, commit one final fresh counterexample defeating `H_final`.

Because `M` grows strictly by appending fresh keys and `EQ` searches `M` chronologically, every
step of the adversarial simulation agrees identically with a fixed stateless `ValidExactOracle`
for the resulting truth function `f_n`, while the final commit guarantees `H_final` fails on `f_n`.

## Main definitions

* `Cslib.Complexity.ExactQueryOp`: the two oracle channels (`mq`, `eq`) of Angluin's model.
* `Cslib.Complexity.ValidExactOracle`: stateless soundness contract for `(MQ, EQ)` oracles.
* `Cslib.Complexity.ExactLearnableInDTIME`: deterministic improper `MQ + EQ` learnability on native
  `MultiTapePTM` machines.

## Main results

* `Cslib.Complexity.exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable`: subexponential
  deterministic `MQ + EQ` learning (`2 ^ Nat.nthRoot r n`, `r ≥ 2`) implies an almost-everywhere
  circuit lower bound in `DTIME (2 ^ Nat.nthRoot (r - 1) n) ⊆ E`.

## References

* [D. Angluin, *Queries and concept learning*][Angluin1988]
* [L. Fortnow, A. R. Klivans, *Efficient learning algorithms yield circuit lower bounds*]
  [FortnowKlivans2009]
* [A. R. Klivans, P. Kothari, I. C. Oliveira, *Constructing hard functions from learning
  algorithms*][KlivansKothariOliveira2013]
-/

public section

namespace Cslib.Complexity

open Filter Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

/-! ### Exact `MQ + EQ` oracle model -/

/-- The two oracle channels of Angluin's exact learning model: membership queries (`mq`) and
equivalence queries (`eq`) [Angluin1988]. -/
inductive ExactQueryOp : Type
  | mq
  | eq
  deriving DecidableEq

instance : Fintype ExactQueryOp where
  elems := {.mq, .eq}
  complete := fun x => by cases x <;> simp

/-- Stateless soundness specification of an `(MQ, EQ)` oracle for a target Boolean function
`f : BooleanFunction n`:
* `MQ(q)` returns `[f (ofList n q)]` when `|q| = n`, and `[false]` otherwise.
* `EQ(encCircuit 1 ⟨n, H⟩)` returns `[false]` when `H` computes `f`, and `true :: List.ofFn z`
  for some counterexample `z` with `H(z) ≠ f z` otherwise.
* Malformed `EQ` requests return `[false]`. -/
@[expose] def ValidExactOracle (n : ℕ) (f : BooleanFunction n)
    (ans : ExactQueryOp × List Bool → List Bool) : Prop :=
  (∀ q : List Bool,
    ans (.mq, q) = if q.length = n then [f (BitString.ofList n q)] else [false]) ∧
  (∀ H : Circuit signature n 1,
    (∀ x : BitString n, H.eval interpretation x 0 = f x) →
      ans (.eq, encCircuit 1 ⟨n, H⟩) = [false]) ∧
  (∀ H : Circuit signature n 1,
    (∃ x : BitString n, H.eval interpretation x 0 ≠ f x) →
      ∃ z : BitString n, ans (.eq, encCircuit 1 ⟨n, H⟩) = true :: List.ofFn z ∧
        H.eval interpretation z 0 ≠ f z) ∧
  (∀ w : List Bool, (∀ H : Circuit signature n 1, w ≠ encCircuit 1 ⟨n, H⟩) →
    ans (.eq, w) = [false])

/-- **Deterministic improper `MQ + EQ` exact learnability in time `T`:** a single finite-state
deterministic oracle `MultiTapePTM` (coins fixed to `false`) with `ExactQueryOp` channels whose
output tape after `T n` steps against every `ValidExactOracle n f` equals an encoded De Morgan
circuit `encCircuit 1 ⟨n, H⟩` computing `f`, for every `f ∈ C_slice n` and all sufficiently large
`n`. (No explicit `.state = none` halting guard is required on the `T n`-step configuration, which
keeps the learning hypothesis strictly more general.) -/
@[expose] def ExactLearnableInDTIME (C_slice : ∀ n, Set (BooleanFunction n)) (T : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State ExactQueryOp),
    ∀ᶠ n : ℕ in atTop, ∀ f ∈ C_slice n, ∀ ans : ExactQueryOp × List Bool → List Bool,
      ValidExactOracle n f ans →
      ∃ H : Circuit signature n 1,
        OracleComp.interpret (m := Id) ans
          (machine.run (pure false) (fun op w => OracleComp.query (op, w)) (T n) (encUnary n)) =
          encCircuit 1 ⟨n, H⟩ ∧
        H.Computes interpretation (single f)

/-! ### Strict partial decoder for De Morgan circuit codes -/

section BoolCircuitDecoder

open ComputableInPolyTime

attribute [local irreducible] encNat encUnary

/-- Polynomial-time partial decoder for `encProd encUnary Boolean.encCode`. -/
private def partialDecoderBoolPair :
    PartialDecoder (encProd encUnary Boolean.encCode) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary) Boolean.partialDecoderCode

/-- Strict polynomial-time validator and decoder for `n`-input 1-output De Morgan circuits:
returns `some H.code` iff `w = encCircuit 1 ⟨n, H⟩` for some `H : Circuit signature n 1`. -/
def decodeValidBoolCircuit (n : ℕ) (w : List Bool) :
    Option (List (Boolean.Op × List ℕ) × List ℕ) :=
  match partialDecoderBoolPair.decode w with
  | none => none
  | some (m, gates, outs) =>
    if m = n ∧ codeCheck signature m gates = true ∧ outs.length = 1 ∧
        outs.all (· < m + gates.length) = true then
      some (gates, outs)
    else none

theorem decodeValidBoolCircuit_encCircuit {n : ℕ} (H : Circuit signature n 1) :
    decodeValidBoolCircuit n (encCircuit 1 ⟨n, H⟩) = some H.code := by
  unfold decodeValidBoolCircuit
  rw [encCircuit_apply, partialDecoderBoolPair.decode_enc]
  have hcc : codeCheck signature n H.code.1 = true :=
    codeCheck_eq_true_iff.mpr H.isCodeFrom_code
  have hlen : H.code.2.length = 1 := by simp [Circuit.code]
  have hall : H.code.2.all (· < n + H.code.1.length) = true := by
    rw [List.all_eq_true]
    intro o ho
    simp only [Circuit.code, List.mem_ofFn] at ho
    obtain ⟨j, rfl⟩ := ho
    rw [Circuit.length_code_fst, decide_eq_true_eq]
    exact (H.outputs j).toNat_lt
  simp only [true_and, hcc, hlen, hall, ↓reduceIte]

theorem exists_circuit_of_decodeValidBoolCircuit_eq_some {n : ℕ} {w : List Bool}
    {code : List (Boolean.Op × List ℕ) × List ℕ}
    (h : decodeValidBoolCircuit n w = some code) :
    ∃ H : Circuit signature n 1, w = encCircuit 1 ⟨n, H⟩ ∧ H.code = code := by
  unfold decodeValidBoolCircuit at h
  cases hdec : partialDecoderBoolPair.decode w with
  | none => simp only [hdec, reduceCtorEq] at h
  | some p =>
    rcases p with ⟨m, gates, outs⟩
    simp only [hdec] at h
    split_ifs at h with hcond
    · obtain ⟨rfl, hcc, hlen, hall⟩ := hcond
      obtain rfl : (gates, outs) = code := Option.some.inj h
      have hw : w = encProd encUnary Boolean.encCode (m, (gates, outs)) :=
        ((partialDecoderBoolPair.decode_eq_some_iff w (m, (gates, outs))).mp hdec).symm
      have hsome : (Circuit.ofCode (σ := signature) m 1 (gates, outs)).isSome := by
        refine Circuit.isSome_ofCode_iff.mpr ⟨codeCheck_eq_true_iff.mp hcc, hlen, ?_⟩
        intro o ho
        exact decide_eq_true_iff.mp ((List.all_eq_true.mp hall) o ho)
      refine ⟨(Circuit.ofCode (σ := signature) m 1 (gates, outs)).get hsome, ?_, ?_⟩
      · rw [encCircuit_apply, Circuit.code_of_ofCode_eq_some (Option.some_get hsome).symm]
        exact hw
      · exact Circuit.code_of_ofCode_eq_some (Option.some_get hsome).symm

theorem decodeValidBoolCircuit_eq_none_of_not_enc {n : ℕ} {w : List Bool}
    (h : ∀ H : Circuit signature n 1, w ≠ encCircuit 1 ⟨n, H⟩) :
    decodeValidBoolCircuit n w = none := by
  cases hdec : decodeValidBoolCircuit n w with
  | none => rfl
  | some code =>
    obtain ⟨H, hw, -⟩ := exists_circuit_of_decodeValidBoolCircuit_eq_some hdec
    exact absurd hw (h H)

theorem computableInPolyTime_decodeValidBoolCircuit :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeValidBoolCircuit p.1 p.2)
      (encProd encUnary encBits) (encOption Boolean.encCode) := by
  let eP := encProd encUnary Boolean.encCode
  have harity : ComputableInPolyTime signature.Arity Boolean.encOp encNat := by
    have h0 : ComputableInPolyTime (fun op : Boolean.Op => decide (op = .const false))
        Boolean.encOp encBool := decide_eq' id' (const (encOut := Boolean.encOp) (.const false))
    have h1 : ComputableInPolyTime (fun op : Boolean.Op => decide (op = .const true))
        Boolean.encOp encBool := decide_eq' id' (const (encOut := Boolean.encOp) (.const true))
    have h2 : ComputableInPolyTime (fun op : Boolean.Op => decide (op = .not))
        Boolean.encOp encBool := decide_eq' id' (const (encOut := Boolean.encOp) .not)
    refine (ite h0 (const (encOut := encNat) 0)
      (ite h1 (const (encOut := encNat) 0)
        (ite h2 (const (encOut := encNat) 1) (const (encOut := encNat) 2)))).of_enc_eq fun op => ?_
    cases op with
    | const b => cases b <;> rfl
    | _ => rfl
  have hcheck : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) =>
        decide (u.2.1 = u.1.1) &&
          codeCheck signature u.2.1 u.2.2.1 &&
          decide (u.2.2.2.length = 1) &&
          u.2.2.2.all (· < u.2.1 + u.2.2.1.length))
      (encProd (encProd encUnary encBits) eP) encBool := by
    have hn : ComputableInPolyTime
        (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) => u.1.1)
        (encProd (encProd encUnary encBits) eP) encUnary :=
      (fst encUnary encBits).comp (fst _ _)
    have hm : ComputableInPolyTime
        (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) => u.2.1)
        (encProd (encProd encUnary encBits) eP) encUnary :=
      (fst encUnary Boolean.encCode).comp (snd _ _)
    have hgates : ComputableInPolyTime
        (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) => u.2.2.1)
        (encProd (encProd encUnary encBits) eP) (encList Boolean.encGate) :=
      (fst (encList Boolean.encGate) (encList encNat)).comp
        ((snd encUnary Boolean.encCode).comp (snd _ _))
    have houts : ComputableInPolyTime
        (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) => u.2.2.2)
        (encProd (encProd encUnary encBits) eP) (encList encNat) :=
      (snd (encList Boolean.encGate) (encList encNat)).comp
        ((snd encUnary Boolean.encCode).comp (snd _ _))
    have hmeq := decide_eq' hm hn
    have hcc := Circuits.computableInPolyTime_codeCheck harity hm hgates
    have hlen1 := decide_eq' ((length_list encNat).comp houts) (const 1)
    have hbound : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ))) × ℕ =>
          decide (r.2 < r.1.2.1 + r.1.2.2.1.length))
        (encProd (encProd (encProd encUnary encBits) eP) encNat) encBool :=
      binary_lt' (snd _ _)
        (unary_to_binary.comp (unary_add' (hm.comp (fst _ _))
          ((length_list _).comp (hgates.comp (fst _ _)))))
    exact bool_and' (bool_and' (bool_and' hmeq hcc) hlen1) (allWithInput houts hbound)
  have hdec := partialDecoderBoolPair.computable.comp (snd encUnary encBits)
  have hsome_opt : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) =>
        (some u.2.2 : Option (List (Boolean.Op × List ℕ) × List ℕ)))
      (encProd (encProd encUnary encBits) eP) (encOption Boolean.encCode) := by
    have hc : ComputableInPolyTime
        (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) => u.2.2)
        (encProd (encProd encUnary encBits) eP) Boolean.encCode :=
      (snd encUnary Boolean.encCode).comp (snd _ _)
    exact (show ComputableInPolyTime Option.some Boolean.encCode (encOption Boolean.encCode) by
      fun_prop).comp hc
  have hres := optionElimWithInput (encC := encOption Boolean.encCode)
    (body := fun p q => if (decide (q.1 = p.1) && codeCheck signature q.1 q.2.1 &&
        decide (q.2.2.length = 1) && q.2.2.all (· < q.1 + q.2.1.length)) = true
      then some q.2 else none)
    hdec (const (encOut := encOption Boolean.encCode) none)
    (ComputableInPolyTime.ite hcheck hsome_opt
      (const (encOut := encOption Boolean.encCode) none))
  refine hres.of_enc_eq fun p => ?_
  unfold decodeValidBoolCircuit
  dsimp only [Function.comp_apply]
  cases partialDecoderBoolPair.decode p.2 with
  | none => rfl
  | some q =>
    rcases q with ⟨m, gates, outs⟩
    dsimp only [Option.elim_some]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      apply h2
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      simp only [decide_eq_true_eq]
      exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2.1⟩, h1.2.2.2⟩
    · exfalso
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h2
      simp only [decide_eq_true_eq] at h2
      exact h1 ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩
    · rfl

end BoolCircuitDecoder

/-! ### Adversarial `MQ + EQ` simulator -/

/-- Evaluate the single output wire of a decoded De Morgan circuit code on bitstring `z`. -/
@[expose] def evalCodeBit (code : List (Boolean.Op × List ℕ) × List ℕ) (z : List Bool) : Bool :=
  Boolean.evalOutput z code.1 (code.2.headD 0)

theorem evalCodeBit_circuit {n : ℕ} (H : Circuit signature n 1) (x : BitString n) :
    evalCodeBit H.code (List.ofFn x) = H.eval interpretation x 0 := by
  rw [evalCodeBit, Circuit.eval_eq_evalOutput]
  simp [Circuit.code]

/-- Find the first `i ≤ M.length` whose `n`-bit string `lowBits n i` is absent from `M`. -/
private def findFresh (n : ℕ) (M : List (List Bool × Bool)) : List Bool :=
  match (List.range (M.length + 1)).find?
      (fun i => !M.any fun p => decide (p.1 = BitString.lowBits n i)) with
  | some i => BitString.lowBits n i
  | none => List.replicate n false

private theorem length_findFresh (n : ℕ) (M : List (List Bool × Bool)) :
    (findFresh n M).length = n := by
  unfold findFresh
  split
  · exact BitString.length_lowBits n _
  · exact List.length_replicate

private theorem findFresh_not_mem {n : ℕ} {M : List (List Bool × Bool)} (hM : M.length < 2 ^ n) :
    ∀ p ∈ M, p.1 ≠ findFresh n M := by
  have hex : ∃ i ∈ List.range (M.length + 1),
      (!M.any fun p => decide (p.1 = BitString.lowBits n i)) = true := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (M.length + 1)).image (BitString.lowBits n) ⊆
        (M.map Prod.fst).toFinset := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have hi' : i ∈ List.range (M.length + 1) := List.mem_range.mpr (Finset.mem_range.mp hi)
      have hne : (!M.any fun p => decide (p.1 = BitString.lowBits n i)) = false :=
        Bool.eq_false_iff.mpr (hall i hi')
      simp only [Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq] at hne
      obtain ⟨p, hp, hpeq⟩ := hne
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hpeq⟩)
    have hinj : Set.InjOn (BitString.lowBits n) (Finset.range (M.length + 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp ha) hM
      have hb' : b < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp hb) hM
      have := congrArg ofBits hab
      rwa [ofBits_lowBits ha', ofBits_lowBits hb'] at this
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hle : (M.map Prod.fst).toFinset.card ≤ M.length :=
      (List.toFinset_card_le _).trans (by simp)
    omega
  unfold findFresh
  cases hfind : (List.range (M.length + 1)).find?
      (fun i => !M.any fun p => decide (p.1 = BitString.lowBits n i)) with
  | none =>
    obtain ⟨i, hi, htrue⟩ := hex
    exact absurd ((List.find?_eq_none.mp hfind) i hi) (by simp [htrue])
  | some i =>
    have htrue := List.find?_some hfind
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at htrue
    intro p hp
    exact htrue p hp

/-- Lookup `x` in an association list `M` by searching chronologically. -/
private def tableLookup (M : List (List Bool × Bool)) (x : List Bool) : Option Bool :=
  (M.find? fun p => decide (p.1 = x)).map Prod.snd

private theorem tableLookup_append_of_some {M₁ M₂ : List (List Bool × Bool)} {x : List Bool}
    {b : Bool} (h : tableLookup M₁ x = some b) :
    tableLookup (M₁ ++ M₂) x = some b := by
  unfold tableLookup at h ⊢
  cases hf : M₁.find? (fun p => decide (p.1 = x)) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some] at h
    rw [List.find?_append, hf]
    simp [h]

private theorem tableLookup_append_fresh {M : List (List Bool × Bool)} {z : List Bool} {b : Bool}
    (hfresh : ∀ p ∈ M, p.1 ≠ z) :
    tableLookup (M ++ [(z, b)]) z = some b := by
  unfold tableLookup
  rw [List.find?_append]
  have hnone : M.find? (fun p => decide (p.1 = z)) = none :=
    List.find?_eq_none.mpr fun p hp => by simp [hfresh p hp]
  rw [hnone]
  simp

/-- One step of the adversarial `(MQ, EQ)` simulator on `(cfg, M)`. -/
private def advStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) (n : ℕ)
    (st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) :
    FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool) :=
  match machine.pendingQuery st.1 with
  | none => (machine.localStep st.1, st.2)
  | some (.mq, next) =>
    let q := (st.1.channels .mq).1
    if q.length = n then
      match tableLookup st.2 q with
      | some b => (st.1.receive .mq next [b], st.2)
      | none => (st.1.receive .mq next [false], st.2 ++ [(q, false)])
    else
      (st.1.receive .mq next [false], st.2)
  | some (.eq, next) =>
    let w := (st.1.channels .eq).1
    match decodeValidBoolCircuit n w with
    | none => (st.1.receive .eq next [false], st.2)
    | some code =>
      match st.2.find? fun p => evalCodeBit code p.1 != p.2 with
      | some p => (st.1.receive .eq next (true :: p.1), st.2)
      | none =>
        let z := findFresh n st.2
        (st.1.receive .eq next (true :: z), st.2 ++ [(z, !evalCodeBit code z)])

/-- Final commitment defeating the learner's output hypothesis if it still agrees with `M`. -/
private def advFinalize (n : ℕ) (out : List Bool) (M : List (List Bool × Bool)) :
    List (List Bool × Bool) :=
  match decodeValidBoolCircuit n out with
  | none => M
  | some code =>
    match M.find? fun p => evalCodeBit code p.1 != p.2 with
    | some _ => M
    | none =>
      let z := findFresh n M
      M ++ [(z, !evalCodeBit code z)]

/-- Invariant maintained by `advStep`: all keys in `M` have length `n`, are pairwise distinct,
`M.length ≤ steps`, and the machine configuration respects `SpaceBound n steps (n + 1)`. -/
private structure AdvInv {k : ℕ} {State : Type} (n steps : ℕ)
    (st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) : Prop where
  space : FiniteConfig.SpaceBound n steps (n + 1) st.1
  len_le : st.2.length ≤ steps
  key_len : ∀ p ∈ st.2, p.1.length = n
  nodup : (st.2.map Prod.fst).Nodup

private theorem advInv_step {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n steps : ℕ}
    {st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)}
    (h : AdvInv n steps st) (hbound : steps < 2 ^ n) :
    AdvInv n (steps + 1) (advStep machine n st) ∧
      ∃ extra, (advStep machine n st).2 = st.2 ++ extra := by
  have hlen_le := h.len_le
  unfold advStep
  cases hpq : machine.pendingQuery st.1 with
  | none =>
    dsimp only
    refine ⟨⟨?_, Nat.le_succ_of_le hlen_le, h.key_len, h.nodup⟩, [], by simp⟩
    unfold MultiTapePTM.localStep
    unfold MultiTapePTM.pendingQuery at hpq
    cases hs : st.1.tapes.state with
    | none => exact h.space.mono le_rfl (Nat.le_succ _) le_rfl
    | some ctrl =>
      simp only [hs, Option.map_some] at hpq ⊢
      cases htr : machine.tr ctrl st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
          st.1.answerSymbols false with
      | step action sym move => exact h.space.step action sym move
      | query op next => simp [htr] at hpq
  | some q =>
    rcases q with ⟨op, next⟩
    cases op with
    | mq =>
      dsimp only
      split_ifs with hlen
      · cases hl : tableLookup st.2 (st.1.channels .mq).1 with
        | some b =>
          dsimp only
          exact ⟨⟨h.space.receive .mq next [b] (by simp), Nat.le_succ_of_le hlen_le, h.key_len,
            h.nodup⟩, [], by simp⟩
        | none =>
          dsimp only
          have hfresh : ∀ p ∈ st.2, p.1 ≠ (st.1.channels .mq).1 := by
            intro p hp heq
            unfold tableLookup at hl
            rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
            exact absurd (hl p hp) (by simp [heq])
          refine ⟨⟨h.space.receive .mq next [false] (by simp), by simp; omega, ?_, ?_⟩,
            [((st.1.channels .mq).1, false)], rfl⟩
          · intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact h.key_len p hp
            · exact hlen
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨h.nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_map] at ha
            obtain ⟨p, hp, rfl⟩ := ha
            rw [List.mem_singleton] at hb
            exact hfresh p hp (heq.trans hb)
      · exact ⟨⟨h.space.receive .mq next [false] (by simp), Nat.le_succ_of_le hlen_le, h.key_len,
          h.nodup⟩, [], by simp⟩
    | eq =>
      dsimp only
      cases hdec : decodeValidBoolCircuit n (st.1.channels .eq).1 with
      | none =>
        dsimp only
        exact ⟨⟨h.space.receive .eq next [false] (by simp), Nat.le_succ_of_le hlen_le, h.key_len,
          h.nodup⟩, [], by simp⟩
      | some code =>
        dsimp only
        cases hfind : st.2.find? (fun p => evalCodeBit code p.1 != p.2) with
        | some p =>
          dsimp only
          have hpmem : p ∈ st.2 := List.mem_of_find?_eq_some hfind
          refine ⟨⟨h.space.receive .eq next (true :: p.1) (by simp [h.key_len p hpmem]),
            Nat.le_succ_of_le hlen_le, h.key_len, h.nodup⟩, [], by simp⟩
        | none =>
          dsimp only
          have hfresh := findFresh_not_mem (lt_of_le_of_lt hlen_le hbound)
          refine ⟨⟨h.space.receive .eq next (true :: findFresh n st.2)
            (by simp [length_findFresh]), by simp; omega, ?_, ?_⟩,
            [(findFresh n st.2, !evalCodeBit code (findFresh n st.2))], rfl⟩
          · intro p hp
            rw [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact h.key_len p hp
            · exact length_findFresh n st.2
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨h.nodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_map] at ha
            obtain ⟨p, hp, rfl⟩ := ha
            rw [List.mem_singleton] at hb
            exact hfresh p hp (heq.trans hb)

private theorem advInv_iterate {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) (n : ℕ) :
    ∀ i, i ≤ 2 ^ n →
      AdvInv n i
        ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨?_, by simp, by simp, by simp⟩
    change FiniteConfig.SpaceBound n 0 (n + 1) (FiniteConfig.init machine.initial (encUnary n))
    simpa only [encUnary_apply, List.length_replicate] using
      FiniteConfig.spaceBound_init machine.initial (encUnary n) (n + 1)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (advInv_step machine (ih (Nat.le_of_succ_le hi)) (Nat.lt_of_succ_le hi)).1

private theorem advStep_table_prefix {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n T : ℕ} (hT : T ≤ 2 ^ n) :
    ∀ i ≤ T, ∃ extra,
      ((advStep machine n)^[T] (FiniteConfig.init machine.initial (encUnary n), [])).2 =
        ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])).2 ++
          extra := by
  intro i hi
  induction T with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact ⟨[], by simp⟩
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨[], by simp⟩
    · obtain ⟨e₁, he₁⟩ := ih (Nat.le_of_succ_le hT) (Nat.le_of_lt_succ hlt)
      obtain ⟨e₂, he₂⟩ := (advInv_step machine (advInv_iterate machine n T (Nat.le_of_succ_le hT))
        (Nat.lt_of_succ_le hT)).2
      rw [Function.iterate_succ_apply', he₂, he₁, List.append_assoc]
      exact ⟨e₁ ++ e₂, rfl⟩

private theorem advFinalize_spec {n : ℕ} {out : List Bool} {M : List (List Bool × Bool)}
    (hM : M.length < 2 ^ n) (hkey : ∀ p ∈ M, p.1.length = n) (hnodup : (M.map Prod.fst).Nodup) :
    (∃ extra, advFinalize n out M = M ++ extra) ∧
    (∀ p ∈ advFinalize n out M, p.1.length = n) ∧
    ((advFinalize n out M).map Prod.fst).Nodup ∧
    ∀ H : Circuit signature n 1, out = encCircuit 1 ⟨n, H⟩ →
      ∃ z : BitString n,
        H.eval interpretation z 0 ≠
          (tableLookup (advFinalize n out M) (List.ofFn z)).getD false := by
  have hdef (M' : List (List Bool × Bool)) (hnd : (M'.map Prod.fst).Nodup)
      {p : List Bool × Bool} (hp : p ∈ M') :
      tableLookup M' p.1 = some p.2 := by
    unfold tableLookup
    cases hf : M'.find? (fun q => decide (q.1 = p.1)) with
    | none => exact absurd ((List.find?_eq_none.mp hf) p hp) (by simp)
    | some q =>
      have hqmem : q ∈ M' := List.mem_of_find?_eq_some hf
      have hqtrue := List.find?_some hf
      have hqeq : q.1 = p.1 := decide_eq_true_eq.mp hqtrue
      have hpq : q = p := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqmem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hij : i = j :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using hqeq))
        subst hij; rfl
      simp [hpq]
  unfold advFinalize
  cases hdec : decodeValidBoolCircuit n out with
  | none =>
    dsimp only
    refine ⟨⟨[], by simp⟩, hkey, hnodup, fun H hout => ?_⟩
    rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
    cases hdec
  | some code =>
    dsimp only
    cases hfind : M.find? (fun p => evalCodeBit code p.1 != p.2) with
    | some p =>
      dsimp only
      have hpmem : p ∈ M := List.mem_of_find?_eq_some hfind
      have hnetrue := List.find?_some hfind
      have hne : evalCodeBit code p.1 ≠ p.2 := bne_iff_ne.mp hnetrue
      refine ⟨⟨[], by simp⟩, hkey, hnodup, fun H hout => ?_⟩
      rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
      obtain rfl : H.code = code := Option.some.inj hdec
      refine ⟨BitString.ofList n p.1, ?_⟩
      rw [BitString.ofFn_ofList (hkey p hpmem), hdef M hnodup hpmem, Option.getD_some,
        ← evalCodeBit_circuit, BitString.ofFn_ofList (hkey p hpmem)]
      exact hne
    | none =>
      dsimp only
      have hfresh := findFresh_not_mem hM
      have hkey' : ∀ p ∈ M ++ [(findFresh n M, !evalCodeBit code (findFresh n M))],
          p.1.length = n := by
        intro p hp
        rw [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hkey p hp
        · exact length_findFresh n M
      have hnodup' :
          ((M ++ [(findFresh n M, !evalCodeBit code (findFresh n M))]).map Prod.fst).Nodup := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_map] at ha
        obtain ⟨p, hp, rfl⟩ := ha
        rw [List.mem_singleton] at hb
        exact hfresh p hp (heq.trans hb)
      refine ⟨⟨[(findFresh n M, !evalCodeBit code (findFresh n M))], rfl⟩, hkey', hnodup',
        fun H hout => ?_⟩
      rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
      obtain rfl : H.code = code := Option.some.inj hdec
      refine ⟨BitString.ofList n (findFresh n M), ?_⟩
      rw [BitString.ofFn_ofList (length_findFresh n M),
        tableLookup_append_fresh hfresh, Option.getD_some,
        ← evalCodeBit_circuit, BitString.ofFn_ofList (length_findFresh n M)]
      cases evalCodeBit H.code (findFresh n M) <;> decide

/-- Stateless oracle derived from the completed adversarial table `M_done`, agreeing step-for-step
with the online adversarial simulation. -/
private noncomputable def statelessAdvOracle (n : ℕ) (M_done : List (List Bool × Bool)) :
    ExactQueryOp × List Bool → List Bool
  | (.mq, q) => if q.length = n then [(tableLookup M_done q).getD false] else [false]
  | (.eq, w) =>
    match decodeValidBoolCircuit n w with
    | none => [false]
    | some code =>
      match M_done.find? fun p => evalCodeBit code p.1 != p.2 with
      | some p => true :: p.1
      | none =>
        open Classical in
        if h : ∃ z : BitString n,
            evalCodeBit code (List.ofFn z) ≠ (tableLookup M_done (List.ofFn z)).getD false then
          true :: List.ofFn h.choose
        else [false]

private theorem validExactOracle_statelessAdvOracle {n : ℕ} {M_done : List (List Bool × Bool)}
    (hkey : ∀ p ∈ M_done, p.1.length = n) (hnodup : (M_done.map Prod.fst).Nodup) :
    ValidExactOracle n (fun x : BitString n => (tableLookup M_done (List.ofFn x)).getD false)
      (statelessAdvOracle n M_done) := by
  have hdef {p : List Bool × Bool} (hp : p ∈ M_done) : tableLookup M_done p.1 = some p.2 := by
    unfold tableLookup
    cases hf : M_done.find? (fun q => decide (q.1 = p.1)) with
    | none => exact absurd ((List.find?_eq_none.mp hf) p hp) (by simp)
    | some q =>
      have hqmem : q ∈ M_done := List.mem_of_find?_eq_some hf
      have hqtrue := List.find?_some hf
      have hqeq : q.1 = p.1 := decide_eq_true_eq.mp hqtrue
      have hpq : q = p := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hqmem
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        have hij : i = j :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨i, by simp [hi]⟩) (a₂ := ⟨j, by simp [hj]⟩) (by simpa using hqeq))
        subst hij; rfl
      simp [hpq]
  refine ⟨fun q => ?_, fun H hH => ?_, fun H hH => ?_, fun w hw => ?_⟩
  · simp only [statelessAdvOracle]
    split_ifs with hq
    · rw [BitString.ofFn_ofList hq]
    · rfl
  · simp only [statelessAdvOracle, decodeValidBoolCircuit_encCircuit]
    have hnone : M_done.find? (fun p => evalCodeBit H.code p.1 != p.2) = none := by
      refine List.find?_eq_none.mpr fun p hp => ?_
      have hx := hH (BitString.ofList n p.1)
      dsimp only at hx
      rw [← evalCodeBit_circuit, BitString.ofFn_ofList (hkey p hp), hdef hp,
        Option.getD_some] at hx
      simp [hx]
    rw [hnone]
    have hnoex : ¬∃ z : BitString n,
        evalCodeBit H.code (List.ofFn z) ≠ (tableLookup M_done (List.ofFn z)).getD false := by
      rintro ⟨z, hz⟩
      rw [evalCodeBit_circuit] at hz
      exact hz (hH z)
    simp [hnoex]
  · simp only [statelessAdvOracle, decodeValidBoolCircuit_encCircuit]
    cases hf : M_done.find? (fun p => evalCodeBit H.code p.1 != p.2) with
    | some p =>
      have hpmem : p ∈ M_done := List.mem_of_find?_eq_some hf
      have hnetrue := List.find?_some hf
      have hne : evalCodeBit H.code p.1 ≠ p.2 := bne_iff_ne.mp hnetrue
      refine ⟨BitString.ofList n p.1, by rw [BitString.ofFn_ofList (hkey p hpmem)], ?_⟩
      rw [← evalCodeBit_circuit, BitString.ofFn_ofList (hkey p hpmem), hdef hpmem,
        Option.getD_some]
      exact hne
    | none =>
      have hex : ∃ z : BitString n,
          evalCodeBit H.code (List.ofFn z) ≠ (tableLookup M_done (List.ofFn z)).getD false := by
        obtain ⟨x, hx⟩ := hH
        exact ⟨x, by rwa [evalCodeBit_circuit]⟩
      simp only [hex, ↓reduceDIte]
      refine ⟨hex.choose, rfl, ?_⟩
      have hc := hex.choose_spec
      rwa [evalCodeBit_circuit] at hc
  · simp only [statelessAdvOracle, decodeValidBoolCircuit_eq_none_of_not_enc hw]

/-- Every step of `advStep` produces the exact same machine configuration as `machine.answerStep`
against the stateless oracle `statelessAdvOracle n M_done`. -/
private theorem advStep_iterate_fst_eq_answerStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n T : ℕ} (hT : T + 1 ≤ 2 ^ n) :
    let finalSt := (advStep machine n)^[T] (FiniteConfig.init machine.initial (encUnary n), [])
    let M_done := advFinalize n finalSt.1.tapes.output finalSt.2
    ∀ i ≤ T,
      ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])).1 =
        (machine.answerStep (statelessAdvOracle n M_done))^[i]
          (FiniteConfig.init machine.initial (encUnary n)) := by
  intro finalSt M_done i hi
  have hinvT := advInv_iterate machine n T (by omega)
  obtain ⟨⟨efin, hefin⟩, -, hnodup_done, -⟩ :=
    advFinalize_spec (out := finalSt.1.tapes.output)
      (lt_of_le_of_lt hinvT.len_le (by omega)) hinvT.key_len hinvT.nodup
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    set st := (advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])
    have hcfg : st.1 = (machine.answerStep (statelessAdvOracle n M_done))^[i]
        (FiniteConfig.init machine.initial (encUnary n)) := ih (Nat.le_of_succ_le hi)
    rw [← hcfg]
    obtain ⟨esuff, hesuff⟩ := advStep_table_prefix machine (by omega : T ≤ 2 ^ n) (i + 1) hi
    have hM_done_eq : M_done = (advStep machine n st).2 ++ (esuff ++ efin) := by
      change advFinalize n finalSt.1.tapes.output finalSt.2 = _
      rw [hefin, hesuff, List.append_assoc, Function.iterate_succ_apply']
    have hinv_i := advInv_iterate machine n i (by omega)
    -- Show `(advStep machine n st).1 = machine.answerStep (statelessAdvOracle n M_done) st.1`
    unfold advStep MultiTapePTM.answerStep MultiTapePTM.pendingQuery MultiTapePTM.localStep
    cases hst : st.1.tapes.state with
    | none => rfl
    | some ctrl =>
      simp only [Option.map_some]
      cases htr : machine.tr ctrl st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
          st.1.answerSymbols false with
      | step action sym move => rfl
      | query op next =>
        cases op with
        | mq =>
          simp only [statelessAdvOracle]
          split_ifs with hq
          · cases hl : tableLookup st.2 (st.1.channels .mq).1 with
            | some b =>
              have hstepM : (advStep machine n st).2 = st.2 := by
                simp only [advStep, MultiTapePTM.pendingQuery, hst, Option.map_some, htr, hq,
                  ↓reduceIte, hl]
              rw [hstepM] at hM_done_eq
              rw [hM_done_eq, tableLookup_append_of_some hl, Option.getD_some]
            | none =>
              have hfresh : ∀ p ∈ st.2, p.1 ≠ (st.1.channels .mq).1 := by
                intro p hp heq
                unfold tableLookup at hl
                rw [Option.map_eq_none_iff, List.find?_eq_none] at hl
                exact absurd (hl p hp) (by simp [heq])
              have hstepM :
                  (advStep machine n st).2 = st.2 ++ [((st.1.channels .mq).1, false)] := by
                simp only [advStep, MultiTapePTM.pendingQuery, hst, Option.map_some, htr, hq,
                  ↓reduceIte, hl]
              rw [hstepM] at hM_done_eq
              rw [hM_done_eq, tableLookup_append_of_some (tableLookup_append_fresh hfresh),
                Option.getD_some]
          · rfl
        | eq =>
          simp only [statelessAdvOracle]
          cases hdec : decodeValidBoolCircuit n (st.1.channels .eq).1 with
          | none => rfl
          | some code =>
            dsimp only
            cases hf : st.2.find? (fun p => evalCodeBit code p.1 != p.2) with
            | some p =>
              have hstepM : (advStep machine n st).2 = st.2 := by
                simp only [advStep, MultiTapePTM.pendingQuery, hst, Option.map_some, htr, hdec, hf]
              rw [hstepM] at hM_done_eq
              simp only [hM_done_eq, List.find?_append, hf, Option.some_or]
            | none =>
              have hstepM : (advStep machine n st).2 =
                  st.2 ++ [(findFresh n st.2, !evalCodeBit code (findFresh n st.2))] := by
                simp only [advStep, MultiTapePTM.pendingQuery, hst, Option.map_some, htr, hdec, hf]
              rw [hstepM] at hM_done_eq
              simp only [hM_done_eq, List.append_assoc, List.find?_append, hf]
              simp

/-! ### Polynomial-time padded adversarial evaluator -/

section AdvPolyTime

open ComputableInPolyTime


private theorem computableInPolyTime_findFresh :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => findFresh p.1 p.2)
      (encProd encUnary (encList (encProd encBits encBool))) encBits := by
  let eM := encList (encProd encBits encBool)
  let eIn := encProd encUnary eM
  have hrange : ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) =>
      List.range (p.2.length + 1)) eIn (encList encUnary) := by
    have hlen : ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => p.2.length + 1)
        eIn encUnary := by
      have := (length_list (encProd encBits encBool)).comp (snd encUnary eM)
      fun_prop
    exact ComputableInPolyTime.range.comp hlen
  have htest : ComputableInPolyTime
      (fun u : (ℕ × List (List Bool × Bool)) × ℕ =>
        !u.1.2.any fun q => decide (q.1 = BitString.lowBits u.1.1 u.2))
      (encProd eIn encUnary) encBool := by
    have hM : ComputableInPolyTime
        (fun u : (ℕ × List (List Bool × Bool)) × ℕ => u.1.2) (encProd eIn encUnary) eM :=
      (snd encUnary eM).comp (fst _ _)
    have hlb : ComputableInPolyTime
        (fun u : (ℕ × List (List Bool × Bool)) × ℕ => BitString.lowBits u.1.1 u.2)
        (encProd eIn encUnary) encBits :=
      ComputableInPolyTime.bitsLow
        ((fst encUnary eM).comp (fst _ _)) (unary_to_binary.comp (snd _ _))
    have hpred : ComputableInPolyTime
        (fun v : ((ℕ × List (List Bool × Bool)) × ℕ) × (List Bool × Bool) =>
          decide (v.2.1 = BitString.lowBits v.1.1.1 v.1.2))
        (encProd (encProd eIn encUnary) (encProd encBits encBool)) encBool :=
      decide_eq' ((fst encBits encBool).comp (snd _ _)) (hlb.comp (fst _ _))
    exact bool_not.comp (anyWithInput hM hpred)
  have hfind := findWithInput
    (test := fun (p : ℕ × List (List Bool × Bool)) (i : ℕ) =>
      !p.2.any fun q => decide (q.1 = BitString.lowBits p.1 i))
    hrange htest
  have hsome : ComputableInPolyTime
      (fun u : (ℕ × List (List Bool × Bool)) × ℕ => BitString.lowBits u.1.1 u.2)
      (encProd eIn encUnary) encBits :=
    ComputableInPolyTime.bitsLow
      ((fst encUnary eM).comp (fst _ _)) (unary_to_binary.comp (snd _ _))
  have hnone : ComputableInPolyTime
      (fun p : ℕ × List (List Bool × Bool) => List.replicate p.1 false) eIn encBits :=
    (bitsReplicate false).comp (fst encUnary eM)
  exact (optionElimWithInput (body := fun p i => BitString.lowBits p.1 i)
    hfind hnone hsome).of_enc_eq fun p => by
      unfold findFresh
      cases (List.range (p.2.length + 1)).find?
          (fun i => !p.2.any fun q => decide (q.1 = BitString.lowBits p.1 i)) <;> rfl

private theorem computableInPolyTime_tableLookup :
    ComputableInPolyTime (fun p : List (List Bool × Bool) × List Bool => tableLookup p.1 p.2)
      (encProd (encList (encProd encBits encBool)) encBits) (encOption encBool) := by
  let eM := encList (encProd encBits encBool)
  have hfind := findWithInput
    (test := fun (p : List (List Bool × Bool) × List Bool) (q : List Bool × Bool) =>
      decide (q.1 = p.2))
    (fst eM encBits)
    ((decide_eq' ((fst encBits encBool).comp (snd _ _))
      ((snd eM encBits).comp (fst _ _))).of_enc_eq fun _ => rfl)
  exact (optionMapWithInput (f := fun _ (q : List Bool × Bool) => q.2) hfind
    (((snd encBits encBool).comp (snd _ _)).of_enc_eq fun _ => rfl)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_evalCodeBit :
    ComputableInPolyTime
      (fun p : (List (Boolean.Op × List ℕ) × List ℕ) × List Bool => evalCodeBit p.1 p.2)
      (encProd Boolean.encCode encBits) encBool := by
  have hgates := (fst (encList Boolean.encGate) (encList encNat)).comp
    (fst Boolean.encCode encBits)
  have hout := (listGetD (encA := encNat) 0).comp
    (((snd (encList Boolean.encGate) (encList encNat)).comp
      (fst Boolean.encCode encBits)).prod (const 0))
  exact (Boolean.computableInPolyTime_evalOutput
      (snd Boolean.encCode encBits) hgates hout).of_enc_eq fun p => by
      simp only [evalCodeBit, List.headD_eq_getD, Function.comp_apply]

private theorem computableInPolyTime_advStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State ExactQueryOp) :
    ComputableInPolyTime
      (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
        advStep machine u.1 u.2)
      (encProd encUnary (encProd encFiniteConfig (encList (encProd encBits encBool))))
      (encProd encFiniteConfig (encList (encProd encBits encBool))) := by
  let eCfg := encFiniteConfig (k := k) (State := State) (Oracle := ExactQueryOp)
  let eM := encList (encProd encBits encBool)
  let eSt := encProd eCfg eM
  let eIn := encProd encUnary eSt
  have hn : ComputableInPolyTime
      (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) => u.1)
      eIn encUnary := fst _ _
  have hcfg : ComputableInPolyTime
      (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) => u.2.1)
      eIn eCfg := (fst eCfg eM).comp (snd _ _)
  have hM : ComputableInPolyTime
      (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) => u.2.2)
      eIn eM := (snd eCfg eM).comp (snd _ _)
  refine finite_cases
    (tag := fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
      machine.pendingQuery u.2.1)
    (branch := fun pq u => match pq with
      | none => (machine.localStep u.2.1, u.2.2)
      | some (.mq, next) =>
        let q := (u.2.1.channels .mq).1
        if q.length = u.1 then
          match tableLookup u.2.2 q with
          | some b => (u.2.1.receive .mq next [b], u.2.2)
          | none => (u.2.1.receive .mq next [false], u.2.2 ++ [(q, false)])
        else (u.2.1.receive .mq next [false], u.2.2)
      | some (.eq, next) =>
        let w := (u.2.1.channels .eq).1
        match decodeValidBoolCircuit u.1 w with
        | none => (u.2.1.receive .eq next [false], u.2.2)
        | some code =>
          match u.2.2.find? fun p : List Bool × Bool => evalCodeBit code p.1 != p.2 with
          | some p => (u.2.1.receive .eq next (true :: p.1), u.2.2)
          | none =>
            let z := findFresh u.1 u.2.2
            (u.2.1.receive .eq next (true :: z), u.2.2 ++ [(z, !evalCodeBit code z)]))
    (machine.pendingQuery_pt.comp hcfg) ?_
  rintro (_ | ⟨op, next⟩)
  · exact (machine.localStep_pt.comp hcfg).prod hM
  · cases op with
    | mq =>
      have hq : ComputableInPolyTime
          (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
            (u.2.1.channels .mq).1) eIn encBits := by fun_prop
      have hcond := decide_eq' (length_bits.comp hq) hn
      have hlook := computableInPolyTime_tableLookup.comp (hM.prod hq)
      have hnone : ComputableInPolyTime
          (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
            (u.2.1.receive .mq next [false], u.2.2 ++ [((u.2.1.channels .mq).1, false)]))
          eIn eSt :=
        (finiteConfig_receive hcfg (const [false]) .mq next).prod
          ((listAppend (encProd encBits encBool)).comp
            (hM.prod ((ComputableInPolyTime.cons (encProd encBits encBool)).comp
              ((hq.prod (const false)).prod (const [])))))
      have hsome : ComputableInPolyTime
          (fun v : (ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool))) ×
              Bool =>
            (v.1.2.1.receive .mq next [v.2], v.1.2.2))
          (encProd eIn encBool) eSt :=
        (finiteConfig_receive (hcfg.comp (fst _ _))
          ((snd eIn encBool).of_enc_eq fun v => (encBool_apply v.2).symm) .mq next).prod
          (hM.comp (fst _ _))
      have helse : ComputableInPolyTime
          (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
            (u.2.1.receive .mq next [false], u.2.2)) eIn eSt :=
        (finiteConfig_receive hcfg (const [false]) .mq next).prod hM
      exact (ite hcond
        (optionElimWithInput (body := fun u b => (u.2.1.receive .mq next [b], u.2.2))
          hlook hnone hsome)
        helse).of_enc_eq fun u => by
        dsimp only [Function.comp_apply]
        simp only [decide_eq_true_eq]
        split_ifs <;> cases tableLookup u.2.2 (u.2.1.channels .mq).1 <;> rfl
    | eq =>
      have hw : ComputableInPolyTime
          (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
            (u.2.1.channels .eq).1) eIn encBits := by fun_prop
      have hdec := computableInPolyTime_decodeValidBoolCircuit.comp (hn.prod hw)
      have hnone_dec : ComputableInPolyTime
          (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
            (u.2.1.receive .eq next [false], u.2.2)) eIn eSt :=
        (finiteConfig_receive hcfg (const [false]) .eq next).prod hM
      have hsome_dec : ComputableInPolyTime
          (fun v : (ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool))) ×
              (List (Boolean.Op × List ℕ) × List ℕ) =>
            match v.1.2.2.find? fun p => evalCodeBit v.2 p.1 != p.2 with
            | some p => (v.1.2.1.receive .eq next (true :: p.1), v.1.2.2)
            | none =>
              let z := findFresh v.1.1 v.1.2.2
              (v.1.2.1.receive .eq next (true :: z), v.1.2.2 ++ [(z, !evalCodeBit v.2 z)]))
          (encProd eIn Boolean.encCode) eSt := by
        let eV := encProd eIn Boolean.encCode
        have hv_n := hn.comp (fst eIn Boolean.encCode)
        have hv_cfg := hcfg.comp (fst eIn Boolean.encCode)
        have hv_M := hM.comp (fst eIn Boolean.encCode)
        have hv_code := snd eIn Boolean.encCode
        have hfind := findWithInput
          (test := fun v (p : List Bool × Bool) => evalCodeBit v.2 p.1 != p.2)
          hv_M
          ((ComputableInPolyTime.bne
            (computableInPolyTime_evalCodeBit.comp
              ((hv_code.comp (fst _ _)).prod ((fst encBits encBool).comp (snd _ _))))
            ((snd encBits encBool).comp (snd _ _))).of_enc_eq fun _ => rfl)
        have hfresh := computableInPolyTime_findFresh.comp (hv_n.prod hv_M)
        have hfresh_bit := bool_not.comp (computableInPolyTime_evalCodeBit.comp
          (hv_code.prod hfresh))
        have hnone_f : ComputableInPolyTime
            (fun v : (ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool))) ×
                (List (Boolean.Op × List ℕ) × List ℕ) =>
              (v.1.2.1.receive .eq next (true :: findFresh v.1.1 v.1.2.2),
                v.1.2.2 ++ [(findFresh v.1.1 v.1.2.2, !evalCodeBit v.2 (findFresh v.1.1 v.1.2.2))]))
            eV eSt :=
          (finiteConfig_receive hv_cfg (bitsAppend (const [true]) hfresh) .eq next).prod
            ((listAppend (encProd encBits encBool)).comp
              (hv_M.prod ((ComputableInPolyTime.cons (encProd encBits encBool)).comp
                ((hfresh.prod hfresh_bit).prod (const [])))))
        have hsome_f : ComputableInPolyTime
            (fun r : ((ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool))) ×
                (List (Boolean.Op × List ℕ) × List ℕ)) × (List Bool × Bool) =>
              (r.1.1.2.1.receive .eq next (true :: r.2.1), r.1.1.2.2))
            (encProd eV (encProd encBits encBool)) eSt :=
          (finiteConfig_receive (hv_cfg.comp (fst _ _))
            (bitsAppend (const [true]) ((fst encBits encBool).comp (snd _ _))) .eq next).prod
            (hv_M.comp (fst _ _))
        exact (optionElimWithInput
          (body := fun v p => (v.1.2.1.receive .eq next (true :: p.1), v.1.2.2))
          hfind hnone_f hsome_f).of_enc_eq fun v => by
          dsimp only [Function.comp_apply]
          cases v.1.2.2.find? (fun p => evalCodeBit v.2 p.1 != p.2) <;> rfl
      exact (optionElimWithInput
        (body := fun u code =>
          match u.2.2.find? fun p => evalCodeBit code p.1 != p.2 with
          | some p => (u.2.1.receive .eq next (true :: p.1), u.2.2)
          | none =>
            let z := findFresh u.1 u.2.2
            (u.2.1.receive .eq next (true :: z), u.2.2 ++ [(z, !evalCodeBit code z)]))
        hdec hnone_dec hsome_dec).of_enc_eq fun u => by
        dsimp only [Function.comp_apply]
        cases decodeValidBoolCircuit u.1 (u.2.1.channels .eq).1 <;> rfl

private theorem computableInPolyTime_advFinalize :
    ComputableInPolyTime
      (fun u : (ℕ × List Bool) × List (List Bool × Bool) => advFinalize u.1.1 u.1.2 u.2)
      (encProd (encProd encUnary encBits) (encList (encProd encBits encBool)))
      (encList (encProd encBits encBool)) := by
  let eM := encList (encProd encBits encBool)
  let eIn := encProd (encProd encUnary encBits) eM
  have hn : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × List (List Bool × Bool) => u.1.1) eIn encUnary :=
    (fst encUnary encBits).comp (fst _ _)
  have hout : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × List (List Bool × Bool) => u.1.2) eIn encBits :=
    (snd encUnary encBits).comp (fst _ _)
  have hM : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × List (List Bool × Bool) => u.2) eIn eM :=
    snd (encProd encUnary encBits) eM
  have hdec := computableInPolyTime_decodeValidBoolCircuit.comp (hn.prod hout)
  have hsome_dec : ComputableInPolyTime
      (fun v : ((ℕ × List Bool) × List (List Bool × Bool)) ×
          (List (Boolean.Op × List ℕ) × List ℕ) =>
        match v.1.2.find? fun p => evalCodeBit v.2 p.1 != p.2 with
        | some _ => v.1.2
        | none =>
          let z := findFresh v.1.1.1 v.1.2
          v.1.2 ++ [(z, !evalCodeBit v.2 z)])
      (encProd eIn Boolean.encCode) eM := by
    let eV := encProd eIn Boolean.encCode
    have hv_n := hn.comp (fst eIn Boolean.encCode)
    have hv_M := hM.comp (fst eIn Boolean.encCode)
    have hv_code := snd eIn Boolean.encCode
    have hfind := findWithInput
      (test := fun v (p : List Bool × Bool) => evalCodeBit v.2 p.1 != p.2)
      hv_M
      ((ComputableInPolyTime.bne
        (computableInPolyTime_evalCodeBit.comp
          ((hv_code.comp (fst _ _)).prod ((fst encBits encBool).comp (snd _ _))))
        ((snd encBits encBool).comp (snd _ _))).of_enc_eq fun _ => rfl)
    have hfresh := computableInPolyTime_findFresh.comp (hv_n.prod hv_M)
    have hfresh_bit := bool_not.comp (computableInPolyTime_evalCodeBit.comp (hv_code.prod hfresh))
    have hnone_f := (listAppend (encProd encBits encBool)).comp
      (hv_M.prod ((ComputableInPolyTime.cons (encProd encBits encBool)).comp
        ((hfresh.prod hfresh_bit).prod (const []))))
    exact (optionElimWithInput (body := fun v _ => v.1.2) hfind hnone_f
      ((hv_M.comp (fst _ _)).of_enc_eq fun _ => rfl)).of_enc_eq fun v => by
      dsimp only [Function.comp_apply]
      cases v.1.2.find? (fun p => evalCodeBit v.2 p.1 != p.2) <;> rfl
  exact (optionElimWithInput
    (body := fun u code =>
      match u.2.find? fun p => evalCodeBit code p.1 != p.2 with
      | some _ => u.2
      | none =>
        let z := findFresh u.1.1 u.2
        u.2 ++ [(z, !evalCodeBit code z)])
    hdec hM hsome_dec).of_enc_eq fun u => by
    unfold advFinalize
    dsimp only [Function.comp_apply]
    cases decodeValidBoolCircuit u.1.1 u.1.2 <;> rfl

/-- Padded diagonal evaluator: on `(x, T)`, runs the adversarial simulator for `T` steps at length
`n = x.length`, finalizes against the output hypothesis, and returns `M_done[x]`. -/
private def advEval {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State ExactQueryOp)
    (p : List Bool × ℕ) : Bool :=
  let n := p.1.length
  let finalSt := (advStep machine n)^[p.2] (FiniteConfig.init machine.initial (encUnary n), [])
  let M_done := advFinalize n finalSt.1.tapes.output finalSt.2
  (tableLookup M_done p.1).getD false

private theorem computableInPolyTime_advEval {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State ExactQueryOp) :
    ComputableInPolyTime (advEval machine) (encProd encBits encUnary) encBool := by
  let eCfg := encFiniteConfig (k := k) (State := State) (Oracle := ExactQueryOp)
  let eM := encList (encProd encBits encBool)
  let eSt := encProd eCfg eM
  obtain ⟨cf, hcf⟩ :=
    length_encFiniteConfig_le (k := k) (State := State) (Oracle := ExactQueryOp)
  have hpar := length_bits.comp (fst encBits encUnary)
  have hcount := snd encBits encUnary
  have hinit : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (FiniteConfig.init (k := k) (Oracle := ExactQueryOp) machine.initial (encUnary p.1.length),
          ([] : List (List Bool × Bool))))
      (encProd encBits encUnary) eSt :=
    (finiteConfig_init ((bitsReplicate true).comp hpar) machine.initial).prod (const [])
  have hstep := computableInPolyTime_advStep machine
  -- Storage bound on `advStep^[i]` for any `i ≤ p.2`
  have hsb_uncond (n : ℕ) (i : ℕ) :
      FiniteConfig.SpaceBound n i (n + 1)
          ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])).1 ∧
        ((advStep machine n)^[i]
          (FiniteConfig.init machine.initial (encUnary n), [])).2.length ≤ i ∧
        ∀ q ∈ ((advStep machine n)^[i]
          (FiniteConfig.init machine.initial (encUnary n), [])).2, q.1.length = n := by
    induction i with
    | zero =>
      refine ⟨?_, by simp, by simp⟩
      change FiniteConfig.SpaceBound n 0 (n + 1) (FiniteConfig.init machine.initial (encUnary n))
      simpa only [encUnary_apply, List.length_replicate] using
        FiniteConfig.spaceBound_init machine.initial (encUnary n) (n + 1)
    | succ i ih =>
      obtain ⟨hsp, hlen, hkey⟩ := ih
      rw [Function.iterate_succ_apply']
      set st := (advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])
      unfold advStep
      cases hpq : machine.pendingQuery st.1 with
      | none =>
        dsimp only
        refine ⟨?_, Nat.le_succ_of_le hlen, hkey⟩
        unfold MultiTapePTM.localStep
        unfold MultiTapePTM.pendingQuery at hpq
        cases hs : st.1.tapes.state with
        | none => exact hsp.mono le_rfl (Nat.le_succ _) le_rfl
        | some ctrl =>
          simp only [hs, Option.map_some] at hpq ⊢
          cases htr : machine.tr ctrl st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
              st.1.answerSymbols false with
          | step action sym move => exact hsp.step action sym move
          | query op next => simp [htr] at hpq
      | some q =>
        rcases q with ⟨op, next⟩
        cases op with
        | mq =>
          dsimp only
          split_ifs with hql
          · cases tableLookup st.2 (st.1.channels .mq).1 with
            | some b => exact ⟨hsp.receive .mq next [b] (by simp), Nat.le_succ_of_le hlen, hkey⟩
            | none =>
              refine ⟨hsp.receive .mq next [false] (by simp), by simp; omega, fun q hq => ?_⟩
              rw [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact hkey q hq
              · exact hql
          · exact ⟨hsp.receive .mq next [false] (by simp), Nat.le_succ_of_le hlen, hkey⟩
        | eq =>
          dsimp only
          cases decodeValidBoolCircuit n (st.1.channels .eq).1 with
          | none =>
            dsimp only
            exact ⟨hsp.receive .eq next [false] (by simp), Nat.le_succ_of_le hlen, hkey⟩
          | some code =>
            dsimp only
            cases hf : st.2.find? (fun p => evalCodeBit code p.1 != p.2) with
            | some p =>
              dsimp only
              exact ⟨hsp.receive .eq next (true :: p.1)
                (by simp [hkey p (List.mem_of_find?_eq_some hf)]), Nat.le_succ_of_le hlen, hkey⟩
            | none =>
              dsimp only
              refine ⟨hsp.receive .eq next (true :: findFresh n st.2)
                (by simp [length_findFresh]), by simp; omega, fun q hq => ?_⟩
              rw [List.mem_append, List.mem_singleton] at hq
              rcases hq with hq | rfl
              · exact hkey q hq
              · exact length_findFresh n st.2
  let Bpoly : Polynomial ℕ :=
    Polynomial.C (2 * cf + 6) * (Polynomial.X + 2) ^ 2
  have hB : PolyBounded (fun p : List Bool × ℕ => (encProd encBits encUnary p).length)
      (fun p : List Bool × ℕ => Bpoly.eval (encProd encBits encUnary p).length) :=
    ((unary_eval Bpoly).comp (encoding_length (encProd encBits encUnary))).polyBounded
  have hiter := iterateWith hpar hcount hinit hstep hB fun p i hi => by
    obtain ⟨hsp, hlen, hkey⟩ := hsb_uncond p.1.length i
    set L := (encProd encBits encUnary p).length
    have hn_le : p.1.length ≤ L := by simp only [L, length_encProd, encBits_apply]; omega
    have hi_le : i ≤ L := hi.trans (by
      simp only [L, length_encProd, encUnary_apply, List.length_replicate]
      omega)
    have hcfg_le : (encFiniteConfig ((advStep machine p.1.length)^[i]
        (FiniteConfig.init machine.initial (encUnary p.1.length), [])).1).length ≤
        cf * (3 * L + 2) :=
      (hcf _ _ _ _ hsp).trans (Nat.mul_le_mul_left cf (by omega))
    have hM_le : (encList (encProd encBits encBool) ((advStep machine p.1.length)^[i]
        (FiniteConfig.init machine.initial (encUnary p.1.length), [])).2).length ≤
        L * (4 * L + 5) := by
      have h1 : (encList (encProd encBits encBool) ((advStep machine p.1.length)^[i]
          (FiniteConfig.init machine.initial (encUnary p.1.length), [])).2).length ≤
          i * (2 * (2 * p.1.length + 2) + 1) := by
        refine (length_encList_le (encProd encBits encBool) _ (b := 2 * p.1.length + 2)
          fun q hq => ?_).trans (Nat.mul_le_mul_right _ hlen)
        simp only [length_encProd, encBits_apply, encBool_apply, List.length_singleton]
        have := hkey q hq
        omega
      exact h1.trans (Nat.mul_le_mul hi_le (by omega))
    change (encProd encFiniteConfig (encList (encProd encBits encBool)) _).length ≤ Bpoly.eval L
    dsimp only [Function.comp_apply]
    simp only [length_encProd, Bpoly, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
    nlinarith
  have hout_cfg : ComputableInPolyTime
      (fun st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool) =>
        st.1.tapes.output) eSt encBits :=
    (show ComputableInPolyTime
      (fun cfg : FiniteConfig k Bool State ExactQueryOp => cfg.tapes.output)
      eCfg encBits by fun_prop).comp (fst eCfg eM)
  have hfin := computableInPolyTime_advFinalize.comp
    ((hpar.prod (hout_cfg.comp hiter)).prod ((snd eCfg eM).comp hiter))
  have hlook := computableInPolyTime_tableLookup.comp (hfin.prod (fst encBits encUnary))
  exact (optionElimWithInput (body := fun _ b => b) hlook (const false) (snd _ _)).of_enc_eq
    fun p => by
      unfold advEval
      dsimp only [Function.comp_apply]
      cases tableLookup (advFinalize p.1.length _ _) p.1 <;> rfl

/-- `Nat.nthRoot r n` is computable in unary from `n` in unary for every fixed `r ≥ 1`. -/
private theorem computableInPolyTime_nthRoot {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (fun x : List Bool => Nat.nthRoot r x.length) encBits encUnary := by
  have hpow : ComputableInPolyTime (fun u : List Bool × ℕ => decide (u.2 ^ r ≤ u.1.length))
      (encProd encBits encUnary) encBool := by
    have hp : ComputableInPolyTime (fun u : List Bool × ℕ => u.2 ^ r)
        (encProd encBits encUnary) encNat :=
      binary_pow' (unary_to_binary.comp (snd encBits encUnary)) (const r)
    exact binary_le' hp (unary_to_binary.comp (length_bits.comp (fst encBits encUnary)))
  have hrev : ComputableInPolyTime (fun x : List Bool => (List.range (x.length + 1)).reverse)
      encBits (encList encUnary) :=
    (listReverse encUnary).comp (ComputableInPolyTime.range.comp (by fun_prop))
  have hfind := findWithInput (test := fun (x : List Bool) (m : ℕ) => decide (m ^ r ≤ x.length))
    hrev hpow
  exact (optionElimWithInput (body := fun _ m => m) hfind (const 0) (snd _ _)).of_enc_eq fun x => by
    congr 1
    set n := x.length
    have hnr_le : Nat.nthRoot r n ≤ n := by
      have hp : (Nat.nthRoot r n) ^ r ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))
      exact (Nat.le_self_pow (by omega) _).trans hp
    have hlt_succ : n < (Nat.nthRoot r n + 1) ^ r := by
      by_contra hle; push Not at hle
      have := (Nat.le_nthRoot_iff (by omega)).mpr hle
      omega
    have hfind_eq : (List.range (n + 1)).reverse.find? (fun m => decide (m ^ r ≤ n)) =
        some (Nat.nthRoot r n) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨decide_eq_true_iff.mpr (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))),
        n - Nat.nthRoot r n, by simp, ?_, fun j hj => ?_⟩
      · rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      · rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range, Nat.add_sub_cancel, Bool.not_eq_true',
          decide_eq_false_iff_not]
        have hge : Nat.nthRoot r n + 1 ≤ n - j := by omega
        have := Nat.pow_le_pow_left hge r
        omega
    rw [hfind_eq]
    rfl

end AdvPolyTime

/-! ### Subexponential `Nat.nthRoot` growth comparison -/

private theorem eventually_poly_two_pow_nthRoot_le {r : ℕ} (hr : 2 ≤ r) (C D : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      C * (n + 2 ^ Nat.nthRoot r n + 1) ^ D ≤ 2 ^ Nat.nthRoot (r - 1) n := by
  set K := max 2 (2 * D + Nat.log 2 (C + 1) + 4)
  have hlog_u : ∀ᶠ u : ℕ in atTop, r * (Nat.log 2 (u + 1) + 1) ≤ u := by
    have hpoly : PolynomiallyBounded (fun m => r * (m + 2) + 2) := by fun_prop
    obtain ⟨M, hM⟩ := eventually_atTop.mp (PolynomiallyBounded.eventually_lt_two_pow hpoly)
    filter_upwards [eventually_ge_atTop (2 ^ M)] with u hu
    have hlog : M ≤ Nat.log 2 (u + 1) :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
    have hlt := hM (Nat.log 2 (u + 1)) hlog
    have hpow : 2 ^ Nat.log 2 (u + 1) ≤ u + 1 := Nat.pow_log_le_self 2 (by omega)
    have hmono : r * (Nat.log 2 (u + 1) + 1) ≤ r * (Nat.log 2 (u + 1) + 2) :=
      Nat.mul_le_mul_left r (by omega)
    omega
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp hlog_u
  set U := max U₀ ((2 * K) ^ (r - 1) + 1)
  filter_upwards [eventually_ge_atTop (U ^ r)] with n hn
  set u := Nat.nthRoot r n
  set v := Nat.nthRoot (r - 1) n
  have hr0 : r ≠ 0 := by omega
  have hr1 : r - 1 ≠ 0 := by omega
  have hu_ge_U : U ≤ u := (Nat.le_nthRoot_iff hr0).mpr hn
  have hu_ge_K : (2 * K) ^ (r - 1) + 1 ≤ u := (le_max_right _ _).trans hu_ge_U
  have hu_log : r * (Nat.log 2 (u + 1) + 1) ≤ u := hU₀ u ((le_max_left _ _).trans hu_ge_U)
  have hu_pos : 1 ≤ u := by
    have : 1 ≤ (2 * K) ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hu_pow : u ^ r ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl hr0)
  have hv_lt : n < (v + 1) ^ (r - 1) := by
    by_contra hle; push Not at hle
    have := (Nat.le_nthRoot_iff hr1).mpr hle; omega
  have hKu_le_v : K * u + K ≤ v := by
    by_contra hlt
    push Not at hlt
    have hv1 : v + 1 ≤ 2 * K * u := by nlinarith
    have h1 : (v + 1) ^ (r - 1) ≤ (2 * K) ^ (r - 1) * u ^ (r - 1) := by
      calc (v + 1) ^ (r - 1) ≤ (2 * K * u) ^ (r - 1) := Nat.pow_le_pow_left hv1 _
        _ = (2 * K) ^ (r - 1) * u ^ (r - 1) := Nat.mul_pow _ _ _
    have h2 : u ^ r = u * u ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have h3 : (2 * K) ^ (r - 1) * u ^ (r - 1) < u * u ^ (r - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    omega
  have hn_lt_ur : n < (u + 1) ^ r := by
    by_contra hle; push Not at hle
    have := (Nat.le_nthRoot_iff hr0).mpr hle; omega
  have hbase : n + 2 ^ u + 1 ≤ 2 ^ (u + 1) := by
    have hu1 : u + 1 < 2 ^ (Nat.log 2 (u + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (u + 1)
    have h1 : (u + 1) ^ r ≤ 2 ^ u := by
      calc (u + 1) ^ r ≤ (2 ^ (Nat.log 2 (u + 1) + 1)) ^ r := Nat.pow_le_pow_left hu1.le r
        _ = 2 ^ (r * (Nat.log 2 (u + 1) + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu_log
    rw [pow_succ']
    omega
  have hC : C ≤ 2 ^ (Nat.log 2 (C + 1) + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (C + 1)
    omega
  have hexp_le : Nat.log 2 (C + 1) + 1 + D * (u + 1) ≤ v := by
    have hKge : 2 * D + Nat.log 2 (C + 1) + 4 ≤ K := le_max_right _ _
    have : (2 * D + Nat.log 2 (C + 1) + 4) * u + (2 * D + Nat.log 2 (C + 1) + 4) ≤ K * u + K :=
      Nat.add_le_add (Nat.mul_le_mul_right u hKge) hKge
    nlinarith
  calc C * (n + 2 ^ u + 1) ^ D
      ≤ 2 ^ (Nat.log 2 (C + 1) + 1) * (2 ^ (u + 1)) ^ D :=
        Nat.mul_le_mul hC (Nat.pow_le_pow_left hbase D)
    _ = 2 ^ (Nat.log 2 (C + 1) + 1 + D * (u + 1)) := by rw [← pow_mul, mul_comm _ D, ← pow_add]
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by norm_num) hexp_le

/-- **Klivans–Kothari–Oliveira (2013) exact learning yields almost-everywhere subexponential
deterministic lower bounds** [KlivansKothariOliveira2013] (CCC 2013, pp. 86–97; full version ECCC
TR13-129, Section 3.2, Theorem 8; sharpening Fortnow–Klivans's `EXP^NP` lower bound
[FortnowKlivans2009], JCSS 2009, Vol. 75(1), pp. 27–36, Section 3, Theorem 1, to direct `DTIME`
diagonalization): specializing the `DTIME(T^2)` diagonalization to the subexponential clock
schedule `T n = 2 ^ Nat.nthRoot r n` (`r ≥ 2`), if a slice concept class `C_slice` admits a
deterministic `MQ + EQ` exact learner in time `2 ^ Nat.nthRoot r n`, then there exists a language
`L ∈ DTIME (2 ^ Nat.nthRoot (r - 1) n) ∩ E` such that `L.slice n ∉ C_slice n` for all sufficiently
large `n`. -/
theorem exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable
    {C_slice : ∀ n, Set (BooleanFunction n)} {r : ℕ} (hr : 2 ≤ r)
    (hlearn : ExactLearnableInDTIME C_slice (fun n => 2 ^ Nat.nthRoot r n)) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ DTIME encBits (fun n => 2 ^ Nat.nthRoot (r - 1) n) ∧
      (L : Set (List Bool)) ∈ E encBits ∧
      ∀ᶠ n : ℕ in atTop, L.slice n ∉ C_slice n := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := hlearn
  let L : Language Bool := {x : List Bool | advEval machine (x, 2 ^ Nat.nthRoot r x.length) = true}
  obtain ⟨C, D, hO⟩ := computableInO_pad_of_polyTime
    (computableInPolyTime_advEval machine) (computableInPolyTime_nthRoot (by omega : 1 ≤ r))
  have hL_dtime : (L : Set (List Bool)) ∈ DTIME encBits (fun n => 2 ^ Nat.nthRoot (r - 1) n) := by
    refine DTIME_mono_of_eventually_le (eventually_poly_two_pow_nthRoot_le hr C D)
      (setOf_mem_DTIME_of_computableInO
        (t := fun n => C * (n + 2 ^ Nat.nthRoot r n + 1) ^ D) hO fun x => ?_)
    simp only [encBits_apply, le_refl]
  have hL_E : (L : Set (List Bool)) ∈ E encBits := by
    refine mem_E_iff.mpr ⟨1, DTIME_mono (fun n => ?_) hL_dtime⟩
    simp only [one_mul]
    have hnr : Nat.nthRoot (r - 1) n ≤ n := by
      have hp : (Nat.nthRoot (r - 1) n) ^ (r - 1) ≤ n :=
        Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))
      exact (Nat.le_self_pow (by omega) _).trans hp
    exact Nat.pow_le_pow_right (by norm_num) hnr
  have hT_lt : ∀ᶠ n : ℕ in atTop, 2 ^ Nat.nthRoot r n + 1 ≤ 2 ^ n := by
    filter_upwards [eventually_ge_atTop (2 ^ r)] with n hn
    have h2 : 2 ≤ Nat.nthRoot r n := (Nat.le_nthRoot_iff (by omega)).mpr hn
    have hlt : Nat.nthRoot r n + 1 ≤ n := by
      have hp : (Nat.nthRoot r n) ^ r ≤ n := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by omega))
      have hsq : (Nat.nthRoot r n) ^ 2 ≤ (Nat.nthRoot r n) ^ r :=
        Nat.pow_le_pow_right (by omega) hr
      nlinarith
    have hpow : 2 ^ Nat.nthRoot r n * 2 ≤ 2 ^ n := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) hlt
    have : 1 ≤ 2 ^ Nat.nthRoot r n := Nat.one_le_two_pow
    omega
  refine ⟨L, hL_dtime, hL_E, ?_⟩
  filter_upwards [hmachine, hT_lt] with n hlearn_n hTn hmem
  set T := 2 ^ Nat.nthRoot r n
  set finalSt := (advStep machine n)^[T] (FiniteConfig.init machine.initial (encUnary n), [])
  set M_done := advFinalize n finalSt.1.tapes.output finalSt.2
  have hinvT := advInv_iterate machine n T (by omega)
  obtain ⟨-, hkey_done, hnodup_done, hdefeat⟩ :=
    advFinalize_spec (out := finalSt.1.tapes.output)
      (lt_of_le_of_lt hinvT.len_le (by omega)) hinvT.key_len hinvT.nodup
  have hslice_eq : L.slice n = fun x : BitString n =>
      (tableLookup M_done (List.ofFn x)).getD false := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
    change advEval machine (List.ofFn x, 2 ^ Nat.nthRoot r (List.ofFn x).length) = true ↔ _
    simp only [advEval, List.length_ofFn, T, finalSt, M_done]
  have horacle : ValidExactOracle n (L.slice n) (statelessAdvOracle n M_done) := by
    rw [hslice_eq]
    exact validExactOracle_statelessAdvOracle hkey_done hnodup_done
  obtain ⟨H, hout, hcomp⟩ := hlearn_n (L.slice n) hmem (statelessAdvOracle n M_done) horacle
  rw [machine.interpret_run_pure_false,
    ← advStep_iterate_fst_eq_answerStep machine hTn T le_rfl] at hout
  obtain ⟨z, hz⟩ := hdefeat H hout
  have heq := Circuit.computes_single_iff.mp hcomp z
  rw [hslice_eq] at heq
  exact hz heq

end Cslib.Complexity
