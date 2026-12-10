/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle circuit simulation of polynomial-time oracle machines (`P^A ⊆ P^A/poly`)

Every language in `PWithOracle A encBits` belongs to `PPolyOracle A`
(`Cslib.Complexity.PWithOracle_subset_PPolyOracle`): a deterministic clocked oracle machine running
for `T n = c * (n + 1) ^ d` instructions on `n`-bit inputs maintains configurations whose framed
encodings fit in a fixed polynomial width `M n`. Each step computes the `T n` bits of the pending
request once, wires every prefix length `q ≤ T n` into an `OracleOp.query q` gate, and updates the
padded framed configuration via a polynomial-size De Morgan circuit. Iterating that step circuit
`T n` times with `Circuit.iterate` produces a polynomial-size, polynomially-bounded-fan-in
`oracleSignature` circuit computing `L.slice n`.

## Main results

* `Cslib.Complexity.PWithOracle_subset_PPolyOracle`: `P^A ⊆ P^A/poly` on raw bitstring languages.

## References

* [C. B. Wilson, *Relativized circuit complexity*][Wilson1985]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM

/-- Any Boolean function `g : γ × ℕ → Bool` computable in polynomial time on
`encProd encG encUnary` admits a single polynomially bounded size function `bound` and, for every
encoded input length `K` and index `idx`, a De Morgan circuit of size `≤ bound (K + idx)` evaluating
`g (a, idx)` on the `K` bits of `encG a`. -/
private theorem exists_circuit_of_polyTime_indexed {γ : Type} {encG : γ ↪ List Bool}
    {g : γ × ℕ → Bool} (hg : ComputableInPolyTime g (encProd encG encUnary) encBool) :
    ∃ bound : ℕ → ℕ, PolynomiallyBounded bound ∧
      ∀ K idx : ℕ, ∃ c : Circuit signature K 1,
        c.size ≤ bound (K + idx) ∧
        ∀ (a : γ) (z : Fin K → Bool), List.ofFn z = encG a →
          c.eval interpretation z 0 = g (a, idx) := by
  obtain ⟨tg, _, htg, _, htm⟩ := hg
  obtain ⟨Lg, Cg, hLg, hCg⟩ := exists_complexity_slice_le_of_computableInTime htm
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp htg
  let bound (m : ℕ) : ℕ := 2 + Cg * ((2 * m + 1) + ct * (2 * m + 2) ^ dt + 1) ^ 2
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  refine ⟨bound, hbound, fun K idx => ?_⟩
  set N := 2 * K + 1 + idx
  obtain ⟨D, hD_comp, hD_size⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (Lg.slice N))
  let tagWiring (j : Fin N) : Fin K ⊕ Bool :=
    (frameWiring K idx j).elim (appendInputs fun _ : Fin idx => true) Sum.inr
  refine ⟨D.comp (substituteCircuit tagWiring), ?_, fun a z hz => ?_⟩
  · have htg_le : tg N ≤ ct * (2 * (K + idx) + 2) ^ dt :=
      (hct N).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
    have hD_le : D.size ≤ Cg * ((2 * (K + idx) + 1) + ct * (2 * (K + idx) + 2) ^ dt + 1) ^ 2 :=
      (hD_size.trans_le (hCg N)).trans
        (Nat.mul_le_mul_left Cg (Nat.pow_le_pow_left (by omega) 2))
    rw [Circuit.size_comp, size_substituteCircuit]
    dsimp only [bound]
    omega
  · rw [Circuit.eval_comp, eval_substituteCircuit, hD_comp, single_apply, Bool.eq_iff_iff,
      Language.slice_eq_true_iff, show List.ofFn (substitute tagWiring z) =
        delimit (List.ofFn z) ++ List.replicate idx true by
          rw [substitute_bind, substitute_appendInputs, ofFn_substitute_frameWiring,
            List.ofFn_const],
      hz, hLg (a, idx)]
    rfl

private theorem fanInAtMost_iterate {σ : Signature} {m r : ℕ} {c : Circuit σ m m}
    (hc : c.FanInAtMost r) (t : ℕ) : (c.iterate t).FanInAtMost r := by
  induction t with
  | zero => exact Circuit.fanInAtMost_wiring _ _
  | succ t ih => exact hc.comp ih

/-- Fixed-width padded bit vector storing `delimit (encFiniteConfig cfg)` inside `M` bits. -/
private noncomputable def padConfigBits {km st : ℕ} (M : ℕ)
    (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit) : Fin M → Bool :=
  fun i =>
    (delimit (encFiniteConfig (k := km) (State := Fin st) (Oracle := Unit) cfg)).getD i.val false

private theorem ofFn_padConfigBits {km st : ℕ} {W : ℕ}
    (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit)
    (hlen : (encFiniteConfig (k := km) (State := Fin st) (Oracle := Unit) cfg).length ≤ W) :
    let u := encFiniteConfig (k := km) (State := Fin st) (Oracle := Unit) cfg
    List.ofFn (padConfigBits (2 * W + 1) cfg) =
      encProd encFiniteConfig encBits
        (cfg, List.replicate (2 * W + 1 - (delimit u).length) false) := by
  intro u
  have hu_le : u.length ≤ W := hlen
  have hfr_le : (delimit u).length ≤ 2 * W + 1 := by enc_len
  change List.ofFn (padConfigBits (2 * W + 1) cfg) =
    delimit u ++ List.replicate (2 * W + 1 - (delimit u).length) false
  refine List.ext_getElem (by
      simp only [List.length_ofFn, List.length_append, List.length_replicate]
      omega) fun i _ _ => ?_
  rw [List.getElem_ofFn]
  dsimp only [padConfigBits]
  by_cases hlt : i < (delimit u).length
  · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have hge : (delimit u).length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge, List.getElem_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, Option.getD_none]

/-- Shared polynomial size bound for the initialization, pending-request, transition, and output
bit circuits of a deterministic finite-control oracle machine. -/
private theorem exists_oracleMachine_component_circuits {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) :
    let encC := encFiniteConfig (k := km) (State := Fin st) (Oracle := Unit)
    ∃ bc bd : ℕ,
      (∀ K idx, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + idx + 1) ^ bd ∧
        ∀ (w : List Bool) (z : Fin K → Bool), List.ofFn z = w →
          c.eval interpretation z 0 =
            (delimit (encC (MultiTapeMachine.FiniteConfig.init machine.initial w))).getD idx
              false) ∧
      (∀ K idx, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + idx + 1) ^ bd ∧
        ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
          (z : Fin K → Bool), List.ofFn z = encProd encC encBits cp →
          c.eval interpretation z 0 = (machine.pendingRequest cp.1).getD idx false) ∧
      (∀ K idx, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + idx + 1) ^ bd ∧
        ∀ (x : List Bool × MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
          (z : Fin K → Bool), List.ofFn z = encProd encBits (encProd encC encBits) x →
          c.eval interpretation z 0 = (delimit (encC (if (machine.pendingQuery x.2.1).isSome then
            machine.receiveBit (x.2.1, x.1.getD (machine.pendingRequest x.2.1).length false)
            else machine.localStep x.2.1))).getD idx false) ∧
      (∀ K, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + 1) ^ bd ∧
        ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
          (z : Fin K → Bool), List.ofFn z = encProd encC encBits cp →
          c.eval interpretation z 0 = cp.1.tapes.output.getD 0 false) := by
  intro encC
  obtain ⟨bInit, hbInit, hcInit⟩ := exists_circuit_of_polyTime_indexed
    (ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.bitsFrame encC).comp
        (ComputableInPolyTime.finiteConfig_init (.fst _ _) machine.initial)) (.snd _ _) false)
  obtain ⟨bReq, hbReq, hcReq⟩ := exists_circuit_of_polyTime_indexed
    (ComputableInPolyTime.bitsGetDWithInput
      (machine.pendingRequest_pt.comp ((ComputableInPolyTime.fst encC encBits).comp (.fst _ _)))
      (.snd _ _) false)
  obtain ⟨bStep, hbStep, hcStep⟩ := exists_circuit_of_polyTime_indexed (by
    let encIn := encProd (encProd encBits (encProd encC encBits)) encUnary
    have hcfg : ComputableInPolyTime
        (fun x : (List Bool × MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool) ×
          ℕ => x.1.2.1) encIn encC :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    have hreq : ComputableInPolyTime (fun x => machine.pendingRequest x.1.2.1) encIn encBits :=
      machine.pendingRequest_pt.comp hcfg
    have hb : ComputableInPolyTime
        (fun x => x.1.1.getD (machine.pendingRequest x.1.2.1).length false) encIn encBool := by
      polytime
    have hcond : ComputableInPolyTime (fun x => (machine.pendingQuery x.1.2.1).isSome)
        encIn encBool :=
      (ComputableInPolyTime.of_finite Option.isSome).comp (machine.pendingQuery_pt.comp hcfg)
    exact ComputableInPolyTime.bitsGetDWithInput ((ComputableInPolyTime.bitsFrame encC).comp
      (hcond.ite' (machine.receiveBit_pt.comp (hcfg.prod hb)) (machine.localStep_pt.comp hcfg)))
      (.snd _ _) false)
  obtain ⟨bOut, hbOut, hcOut⟩ := exists_circuit_of_polyTime_indexed
    (ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.finiteCfg_output.comp (ComputableInPolyTime.finiteConfig_tapes.comp
        ((ComputableInPolyTime.fst encC encBits).comp (.fst _ _)))) (.snd _ _) false)
  let b (m : ℕ) := max (max (bInit m) (bReq m)) (max (bStep m) (bOut m))
  have hb_poly : PolynomiallyBounded b := by
    dsimp only [b]
    fun_prop
  obtain ⟨bc, bd, hb⟩ := polynomiallyBounded_iff_le.mp hb_poly
  exact ⟨bc, bd,
    fun K idx => let ⟨c, h1, h2⟩ := hcInit K idx; ⟨c, h1.trans <| (le_max_left _ _).trans <|
      (le_max_left _ _).trans (hb _), h2⟩,
    fun K idx => let ⟨c, h1, h2⟩ := hcReq K idx; ⟨c, h1.trans <| (le_max_right _ _).trans <|
      (le_max_left _ _).trans (hb _), h2⟩,
    fun K idx => let ⟨c, h1, h2⟩ := hcStep K idx; ⟨c, h1.trans <| (le_max_left _ _).trans <|
      (le_max_right _ _).trans (hb _), h2⟩,
    fun K => let ⟨c, h1, h2⟩ := hcOut K 0; ⟨c, h1.trans <| (le_max_right _ _).trans <|
      (le_max_right _ _).trans (by simpa only [add_zero] using hb K), h2⟩⟩

/-- One-step oracle circuit simulating `machine.answerStep (languageOracle A)` on `M`-bit padded
framed configurations: computes the `T` pending-request bits once, feeds every prefix `q ≤ T` into
an `OracleOp.query q` gate, and updates the padded framed configuration via a De Morgan circuit. -/
private theorem exists_oracle_step_circuit {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) (A : Language Bool) {W T bc bd : ℕ}
    (hcReq : ∀ K idx, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + idx + 1) ^ bd ∧
      ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
        (z : Fin K → Bool), List.ofFn z = encProd encFiniteConfig encBits cp →
        c.eval interpretation z 0 = (machine.pendingRequest cp.1).getD idx false)
    (hcStep : ∀ K idx, ∃ c : Circuit signature K 1, c.size ≤ bc * (K + idx + 1) ^ bd ∧
      ∀ (x : List Bool × MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
        (z : Fin K → Bool), List.ofFn z = encProd encBits (encProd encFiniteConfig encBits) x →
        c.eval interpretation z 0 = (delimit (encFiniteConfig
          (if (machine.pendingQuery x.2.1).isSome then
            machine.receiveBit (x.2.1, x.1.getD (machine.pendingRequest x.2.1).length false)
          else machine.localStep x.2.1))).getD idx false) :
    let M := 2 * W + 1
    ∃ stepCirc : Circuit oracleSignature M M,
      stepCirc.size ≤ (T * (bc * (M + T + 1) ^ bd) + (T + 1)) +
        (2 + M * (bc * (2 * (T + 1) + 1 + 2 * M + 1) ^ bd)) ∧
      stepCirc.FanInAtMost (max T 2) ∧
      ∀ (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
        (encFiniteConfig cfg).length ≤ W → (machine.pendingRequest cfg).length ≤ T →
        stepCirc.eval (oracleInterpretation A) (padConfigBits M cfg) =
          padConfigBits M (machine.answerStep (languageOracle (A : Set (List Bool))) cfg) := by
  classical
  intro M
  let reqCirc : Circuit oracleSignature M T :=
    (Circuit.pi fun a : Fin T => (hcReq M a.val).choose).mapOp toOracle
  let ansCirc : Circuit oracleSignature M (T + 1) :=
    (Circuit.pi fun q : Fin (T + 1) => Circuit.oneGate (σ := oracleSignature) (OracleOp.query q.val)
      (Fin.castLE (Nat.le_of_lt_succ q.isLt))).comp reqCirc
  let stepDM : Circuit signature ((T + 1) + M) M :=
    (Circuit.pi fun i : Fin M => (hcStep (2 * (T + 1) + 1 + M) i.val).choose).comp
      (substituteCircuit (frameWiring (T + 1) M))
  refine ⟨(stepDM.mapOp toOracle).comp (ansCirc.append (Circuit.id oracleSignature M)),
    ?_, ?_, fun cfg hlen hreq_le => ?_⟩
  · have hs_req : reqCirc.size ≤ T * (bc * (M + T + 1) ^ bd) := by
      rw [Circuit.size_mapOp, Circuit.size_pi]
      exact (Finset.sum_le_sum fun a _ => (hcReq M a.val).choose_spec.1.trans
        (Nat.mul_le_mul_left bc (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.add_le_add_left a.isLt.le M) 1) bd))).trans_eq (by simp)
    have hs_dm : stepDM.size ≤ 2 + M * (bc * (2 * (T + 1) + 1 + 2 * M + 1) ^ bd) := by
      rw [Circuit.size_comp, size_substituteCircuit, Circuit.size_pi]
      exact Nat.add_le_add_left ((Finset.sum_le_sum
        (g := fun _ : Fin M => bc * (2 * (T + 1) + 1 + 2 * M + 1) ^ bd) fun i _ =>
          (hcStep (2 * (T + 1) + 1 + M) i.val).choose_spec.1.trans
            (Nat.mul_le_mul_left bc (Nat.pow_le_pow_left
              (by
                have hi := i.isLt
                omega) bd))).trans_eq (by simp)) 2
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, add_zero, Circuit.size_mapOp,
      Circuit.size_comp, Circuit.size_pi]
    simp only [Circuit.size_oneGate, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    exact Nat.add_le_add (Nat.add_le_add_right hs_req _) hs_dm
  · exact Circuit.FanInAtMost.comp (fanInAtMost_mapOp_toOracle stepDM.program (le_max_right _ _))
      (Circuit.FanInAtMost.append
        (Circuit.FanInAtMost.comp
          (Circuit.fanInAtMost_pi fun q => (Circuit.fanInAtMost_oneGate _ _ _).2
            ((Nat.le_of_lt_succ q.isLt).trans (le_max_left _ _)))
          (fanInAtMost_mapOp_toOracle _ (le_max_right _ _)))
        (Circuit.fanInAtMost_wiring _ _))
  · set pad := List.replicate (M - (delimit (encFiniteConfig cfg)).length) false
    have hof_z : List.ofFn (padConfigBits M cfg) = encProd encFiniteConfig encBits (cfg, pad) :=
      ofFn_padConfigBits (W := W) cfg hlen
    set ansVec : Fin (T + 1) → Bool :=
      fun q => A.slice q.val fun a => (machine.pendingRequest cfg).getD a.val false
    have hans_eval : ansCirc.eval (oracleInterpretation A) (padConfigBits M cfg) = ansVec :=
      funext fun q => by
        dsimp only [ansCirc, reqCirc]
        rw [Circuit.eval_comp, Circuit.eval_pi]
        dsimp only
        rw [Circuit.eval_oneGate, oracleInterpretation_query,
          Circuit.eval_mapOp (I := interpretation), Circuit.eval_pi]
        exact congrArg (A.slice q.val)
          (funext fun a => (hcReq M a.val).choose_spec.2 (cfg, pad) _ hof_z)
    have hans_lookup : (List.ofFn ansVec).getD (machine.pendingRequest cfg).length false =
        decide (machine.pendingRequest cfg ∈ (A : Set (List Bool))) := by
      have hlt : (machine.pendingRequest cfg).length < (List.ofFn ansVec).length :=
        (Nat.lt_succ_of_le hreq_le).trans_eq (List.length_ofFn (f := ansVec)).symm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_ofFn, Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_eq,
        show List.ofFn (fun a : Fin (machine.pendingRequest cfg).length =>
          (machine.pendingRequest cfg).getD a.val false) = machine.pendingRequest cfg from
          List.ext_getElem (by simp) fun i _ _ => by simp]
    dsimp only [stepDM]
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_wiring, hans_eval,
      Circuit.eval_mapOp (I := interpretation), Circuit.eval_comp, eval_substituteCircuit,
      Circuit.eval_pi]
    simp only [Function.comp_id]
    funext i
    rw [(hcStep (2 * (T + 1) + 1 + M) i.val).choose_spec.2 (List.ofFn ansVec, (cfg, pad)) _
        ((ofFn_substitute_frameWiring ansVec (padConfigBits M cfg)).trans (congrArg _ hof_z)),
      hans_lookup, ← machine.answerStep_bit (fun w => decide (w ∈ (A : Set (List Bool)))) cfg]
    rfl

/-- **`P^A ⊆ P^A/poly`**: every Boolean language decidable in polynomial time relative to `A` has
polynomial-size, polynomially-bounded-fan-in oracle circuits relative to `A`. -/
theorem PWithOracle_subset_PPolyOracle (A : Language Bool) (L : Language Bool)
    (hL : (L : Set (List Bool)) ∈ PWithOracle A encBits) : L ∈ PPolyOracle A := by
  classical
  set AO : Set (List Bool) := A
  obtain ⟨f, ⟨program, hcert, hprog⟩, hfL⟩ := hL
  obtain ⟨km, st, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  simp only [encBits_apply] at hrun
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := km) (State := Fin st) (Oracle := Unit)
  obtain ⟨bc, bd, hcInit, hcReq, hcStep, hcOut⟩ := exists_oracleMachine_component_circuits machine
  let T (n : ℕ) := c * (n + 1) ^ d
  let W (n : ℕ) := cf * (n + T n + 2)
  let M (n : ℕ) := 2 * W n + 1
  let s (n : ℕ) := max (M n * (bc * (n + M n + 1) ^ bd) +
    T n * ((T n * (bc * (M n + T n + 1) ^ bd) + (T n + 1)) +
      (2 + M n * (bc * (2 * (T n + 1) + 1 + 2 * M n + 1) ^ bd))) +
    bc * (M n + 1) ^ bd) (max (T n) 2)
  have build (n : ℕ) : ∃ C : Circuit oracleSignature n 1, C.size ≤ s n ∧ C.FanInAtMost (s n) ∧
      C.Computes (oracleInterpretation A) (single (L.slice n)) := by
    let initCirc : Circuit oracleSignature n (M n) :=
      (Circuit.pi fun i : Fin (M n) => (hcInit n i.val).choose).mapOp toOracle
    obtain ⟨stepCirc, hs_step, hf_step, heval_step⟩ :=
      exists_oracle_step_circuit machine A (W := W n) (T := T n) hcReq hcStep
    let cOut := (hcOut (M n)).choose
    refine ⟨(cOut.mapOp toOracle).comp ((stepCirc.iterate (T n)).comp initCirc),
      ?_, ?_, fun x => ?_⟩
    · have hs_init : initCirc.size ≤ M n * (bc * (n + M n + 1) ^ bd) := by
        rw [Circuit.size_mapOp, Circuit.size_pi]
        exact (Finset.sum_le_sum fun i _ => (hcInit n i.val).choose_spec.1.trans
          (Nat.mul_le_mul_left bc (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_left i.isLt.le n) 1) bd))).trans_eq (by simp)
      change initCirc.size + (stepCirc.iterate (T n)).size + (cOut.mapOp toOracle).size ≤ s n
      rw [Circuit.size_iterate, Circuit.size_mapOp]
      exact (Nat.add_le_add (Nat.add_le_add hs_init (Nat.mul_le_mul_left (T n) hs_step))
        (hcOut (M n)).choose_spec.1).trans (le_max_left _ _)
    · exact Circuit.FanInAtMost.mono
        (Circuit.FanInAtMost.comp (fanInAtMost_mapOp_toOracle cOut.program (le_max_right _ _))
          (Circuit.FanInAtMost.comp (fanInAtMost_iterate hf_step (T n))
            (fanInAtMost_mapOp_toOracle _ (le_max_right _ _))))
        (le_max_right _ _)
    · set initCfg := MultiTapeMachine.FiniteConfig.init (k := km) (Oracle := Unit)
        machine.initial (List.ofFn x)
      have hiter : ∀ t ≤ T n,
          (stepCirc.iterate t).eval (oracleInterpretation A) (padConfigBits (M n) initCfg) =
          padConfigBits (M n) ((machine.answerStep (languageOracle AO))^[t] initCfg) ∧
          MultiTapeMachine.FiniteConfig.SpaceBound n t 1
            ((machine.answerStep (languageOracle AO))^[t] initCfg) := fun t ht => by
        induction t with
        | zero => exact ⟨rfl, by simpa only [List.length_ofFn, Function.iterate_zero_apply] using
            MultiTapeMachine.FiniteConfig.spaceBound_init machine.initial (List.ofFn x) 1⟩
        | succ t ih =>
          obtain ⟨heq_t, hsp_t⟩ := ih (Nat.le_of_succ_le ht)
          rw [Circuit.iterate, Circuit.eval_comp, heq_t,
            heval_step _ ((hcf n t 1 _ hsp_t).trans (Nat.mul_le_mul_left cf (by omega)))
              ((machine.length_pendingRequest_le hsp_t).trans (Nat.le_of_succ_le ht)),
            Function.iterate_succ_apply']
          exact ⟨rfl, machine.spaceBound_answerStep (fun w => decide (w ∈ AO)) hsp_t⟩
      obtain ⟨hT_eq, hT_sp⟩ := hiter (T n) le_rfl
      set finalCfg := (machine.answerStep (languageOracle AO))^[T n] initCfg
      funext o
      obtain rfl : o = 0 := Subsingleton.elim o 0
      rw [Circuit.eval_comp, Circuit.eval_comp,
        show initCirc.eval (oracleInterpretation A) x = padConfigBits (M n) initCfg by
          rw [Circuit.eval_mapOp (I := interpretation), Circuit.eval_pi]
          exact funext fun i => (hcInit n i.val).choose_spec.2 _ x rfl,
        hT_eq, Circuit.eval_mapOp (I := interpretation),
        (hcOut (M n)).choose_spec.2 _ _ (ofFn_padConfigBits (W := W n) finalCfg
          ((hcf n (T n) 1 finalCfg hT_sp).trans (Nat.mul_le_mul_left cf (by omega)))),
        show finalCfg.tapes.output.getD 0 false = f (List.ofFn x) by
          have : finalCfg.tapes.output.getD 0 false = finalCfg.tapes.output.headD false := by
            cases finalCfg.tapes.output <;> rfl
          rw [this, ← machine.interpret_run_pure_false,
            show T n = c * ((List.ofFn x).length + 1) ^ d by simp [T],
            hrun (List.ofFn x) (languageOracle AO), hprog (List.ofFn x)]
          simp]
      dsimp only [single]
      rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
      exact (hfL (List.ofFn x)).symm
  have hs_poly : PolynomiallyBounded s := by
    dsimp only [s, M, W, T]
    fun_prop
  exact ⟨fun n => (build n).choose, s, hs_poly, fun n => (build n).choose_spec⟩

end Cslib.Complexity
