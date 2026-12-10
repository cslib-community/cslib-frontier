/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationCollapse
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.Iteration
import CslibFrontier.Computability.Circuit.Simulation
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle circuit simulation of polynomial-time oracle machines and `NP` collapse

Every language in `PWithOracle A encBits` belongs to `PPolyOracle A`
(`PWithOracle_subset_PPolyOracle`): a deterministic clocked oracle machine running for
`T n = c * (n + 1) ^ d` instructions on `n`-bit inputs maintains configurations whose framed
encodings fit in a fixed polynomial width `M n`. Each step evaluates `T n + 1` candidate oracle
gates (one for each possible pending-request length `q ≤ T n`) and updates the padded framed
configuration via a polynomial-size De Morgan circuit. Iterating that step circuit `T n` times with
`Circuit.iterate` produces a polynomial-size, polynomially-bounded-fan-in `oracleSignature` circuit
computing `L.slice n`.

Replacing oracle gates of `C` with `PPolyOracle B` circuits for `A` via `Circuit.simulate` also
proves oracle transitivity (`PPolyOracle_subset_PPolyOracle_of_mem`), which lifts to the language
of any `ExtensionOracle A d` (`ExtensionOracle.PPolyOracle_subset_language`). Combining
`PWithOracle_subset_PPolyOracle` with the multilinear `TQBF` collapse
([AaronsonWigderson2009], Theorem 5.1, Section 5.1, p. 23) immediately shows that `NP ⊄ P/poly`
fails to algebrize (`exists_NPWithOracle_extension_subset_PPolyOracle`).

## Main results

* `Cslib.Complexity.PWithOracle_subset_PPolyOracle`: `P^A ⊆ P^A/poly` on raw bitstring languages.
* `Cslib.Complexity.PPolyOracle_subset_PPolyOracle_of_mem`: oracle transitivity
  `A ∈ PPolyOracle B → PPolyOracle A ⊆ PPolyOracle B`.
* `Cslib.Complexity.ExtensionOracle.PPolyOracle_subset_language`: for any extension oracle `E` of
  `A` and naming `ν` of the finite fields, `PPolyOracle A ⊆ PPolyOracle (E.language ν)`.
* `Cslib.Complexity.exists_NPWithOracle_extension_subset_PPolyOracle`: collapse of `NP^{Ã}` into
  `PPolyOracle A` (and `PPolyOracle Ã`) relative to the multilinear extension of `TQBF`.

## References

* [S. Aaronson, A. Wigderson, *Algebrization: A New Barrier in Complexity
  Theory*][AaronsonWigderson2009]
* [C. B. Wilson, *Relativized circuit complexity*][Wilson1985]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Compiling polynomial-time indexed bit functions into De Morgan circuits -/

section MachineToOracleCircuit

/-- Substitution wiring that frames `K` input bits and appends `idx` unary `true` symbols, producing
`delimit (List.ofFn z) ++ List.replicate idx true` from `z : Fin K → Bool`. -/
private def unaryTagWiring (K idx : ℕ) (j : Fin (2 * K + 1 + idx)) : Fin K ⊕ Bool :=
  match frameWiring K idx j with
  | .inl i => if h : i.val < K then .inl ⟨i.val, h⟩ else .inr true
  | .inr b => .inr b

private theorem substitute_unaryTagWiring {K idx : ℕ} (z : Fin K → Bool) :
    substitute (unaryTagWiring K idx) z =
      substitute (frameWiring K idx) (Fin.append z (fun _ : Fin idx => true)) := by
  funext j
  simp only [substitute, unaryTagWiring]
  cases hfw : frameWiring K idx j with
  | inr b => rfl
  | inl i =>
    dsimp only
    by_cases hi : i.val < K
    · rw [dite_eq_left hi]
      change z ⟨i.val, hi⟩ = Fin.append z (fun _ : Fin idx => true) i
      have hi_eq : i = Fin.castAdd idx ⟨i.val, hi⟩ := Fin.ext rfl
      conv_rhs => rw [hi_eq, Fin.append_left]
    · rw [dite_eq_right hi]
      change true = Fin.append z (fun _ : Fin idx => true) i
      have hi_eq : i = Fin.natAdd K ⟨i.val - K, by have := i.isLt; omega⟩ := by
        ext
        dsimp only [Fin.natAdd]
        omega
      rw [hi_eq, Fin.append_right]

private theorem ofFn_substitute_unaryTagWiring {K idx : ℕ} (z : Fin K → Bool) :
    List.ofFn (substitute (unaryTagWiring K idx) z) =
      delimit (List.ofFn z) ++ List.replicate idx true := by
  rw [substitute_unaryTagWiring, ofFn_substitute_frameWiring, List.ofFn_const]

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
  obtain ⟨tg, sg, htg, _, htm⟩ := hg
  obtain ⟨Lg, Cg, hLg, hCg⟩ := exists_complexity_slice_le_of_computableInTime htm
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp htg
  let bound (m : ℕ) : ℕ := 2 + Cg * ((2 * m + 1) + ct * (2 * m + 2) ^ dt + 1) ^ 2
  have hbound_poly : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  refine ⟨bound, hbound_poly, fun K idx => ?_⟩
  set N := 2 * K + 1 + idx
  obtain ⟨D, hD_comp, hD_size⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single (Lg.slice N))
  let c : Circuit signature K 1 := D.comp (substituteCircuit (unaryTagWiring K idx))
  refine ⟨c, ?_, fun a z hz => ?_⟩
  · have hN_le : N ≤ 2 * (K + idx) + 1 := by omega
    have htg_le : tg N ≤ ct * (2 * (K + idx) + 2) ^ dt :=
      (hct N).trans (Nat.mul_le_mul_left ct (Nat.pow_le_pow_left (by omega) dt))
    have hD_le : D.size ≤ Cg * ((2 * (K + idx) + 1) + ct * (2 * (K + idx) + 2) ^ dt + 1) ^ 2 :=
      (hD_size.trans_le (hCg N)).trans
        (Nat.mul_le_mul_left Cg (Nat.pow_le_pow_left (by omega) 2))
    rw [Circuit.size_comp, size_substituteCircuit]
    dsimp only [bound]
    omega
  · change (D.comp (substituteCircuit (unaryTagWiring K idx))).eval interpretation z 0 = g (a, idx)
    rw [Circuit.eval_comp, eval_substituteCircuit, hD_comp]
    simp only [single_apply]
    apply Bool.eq_iff_iff.mpr
    rw [Language.slice_eq_true_iff, ofFn_substitute_unaryTagWiring, hz, hLg (a, idx)]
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
  apply List.ext_getElem
    (by
      simp only [List.length_ofFn, List.length_append, List.length_replicate]
      omega)
  intro i hi₁ hi₂
  rw [List.getElem_ofFn]
  dsimp only [padConfigBits]
  by_cases hlt : i < (delimit u).length
  · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some]
  · have hge : (delimit u).length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right hge, List.getElem_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none hge, Option.getD_none]

/-- Polynomial-size De Morgan circuits for the initialization, pending-request, transition, and
output bit functions of a deterministic finite-control oracle machine. -/
private theorem exists_oracleMachine_component_circuits {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) :
    let encC := encFiniteConfig (k := km) (State := Fin st) (Oracle := Unit)
    (∃ bInit, PolynomiallyBounded bInit ∧ ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ bInit (K + idx) ∧ ∀ (w : List Bool) (z : Fin K → Bool), List.ofFn z = w →
        c.eval interpretation z 0 =
          (delimit (encC (MultiTapeMachine.FiniteConfig.init machine.initial w))).getD idx false) ∧
    (∃ bReq, PolynomiallyBounded bReq ∧ ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ bReq (K + idx) ∧ ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit ×
        List Bool) (z : Fin K → Bool), List.ofFn z = encProd encC encBits cp →
        c.eval interpretation z 0 = (machine.pendingRequest cp.1).getD idx false) ∧
    (∃ bStep, PolynomiallyBounded bStep ∧ ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ bStep (K + idx) ∧ ∀ (x : List Bool × (MultiTapeMachine.FiniteConfig km Bool
        (Fin st) Unit × List Bool)) (z : Fin K → Bool),
        List.ofFn z = encProd encBits (encProd encC encBits) x →
        c.eval interpretation z 0 = (delimit (encC (if (machine.pendingQuery x.2.1).isSome then
          machine.receiveBit (x.2.1, x.1.getD (machine.pendingRequest x.2.1).length false)
          else machine.localStep x.2.1))).getD idx false) ∧
    (∃ bOut, PolynomiallyBounded bOut ∧ ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ bOut (K + idx) ∧ ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit ×
        List Bool) (z : Fin K → Bool), List.ofFn z = encProd encC encBits cp →
        c.eval interpretation z 0 = cp.1.tapes.output.getD idx false) := by
  intro encC
  have hgInit : ComputableInPolyTime (fun wi : List Bool × ℕ =>
      (delimit (encC (MultiTapeMachine.FiniteConfig.init machine.initial wi.1))).getD wi.2 false)
      (encProd encBits encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.bitsFrame encC).comp
        (ComputableInPolyTime.finiteConfig_init (.fst _ _) machine.initial))
      (.snd _ _) false
  have hgReq : ComputableInPolyTime
      (fun cpi : (MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool) × ℕ =>
        (machine.pendingRequest cpi.1.1).getD cpi.2 false)
      (encProd (encProd encC encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (machine.pendingRequest_pt.comp ((ComputableInPolyTime.fst encC encBits).comp (.fst _ _)))
      (.snd _ _) false
  have hgStep : ComputableInPolyTime
      (fun x : (List Bool × (MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)) ×
          ℕ =>
        (delimit (encC (if (machine.pendingQuery x.1.2.1).isSome then
          machine.receiveBit (x.1.2.1, x.1.1.getD (machine.pendingRequest x.1.2.1).length false)
          else machine.localStep x.1.2.1))).getD x.2 false)
      (encProd (encProd encBits (encProd encC encBits)) encUnary) encBool := by
    let encIn := encProd (encProd encBits (encProd encC encBits)) encUnary
    have hcfg : ComputableInPolyTime
        (fun x : (List Bool × (MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)) ×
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
    have hnext := hcond.ite' (machine.receiveBit_pt.comp (hcfg.prod hb))
      (machine.localStep_pt.comp hcfg)
    exact ComputableInPolyTime.bitsGetDWithInput
      ((ComputableInPolyTime.bitsFrame encC).comp hnext) (.snd _ _) false
  have hgOut : ComputableInPolyTime
      (fun cpi : (MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool) × ℕ =>
        cpi.1.1.tapes.output.getD cpi.2 false)
      (encProd (encProd encC encBits) encUnary) encBool :=
    ComputableInPolyTime.bitsGetDWithInput
      (ComputableInPolyTime.finiteCfg_output.comp
        (ComputableInPolyTime.finiteConfig_tapes.comp
          ((ComputableInPolyTime.fst encC encBits).comp (.fst _ _))))
      (.snd _ _) false
  exact ⟨exists_circuit_of_polyTime_indexed hgInit, exists_circuit_of_polyTime_indexed hgReq,
    exists_circuit_of_polyTime_indexed hgStep, exists_circuit_of_polyTime_indexed hgOut⟩

/-- One-step oracle circuit simulating `machine.answerStep (languageOracle A)` on `M`-bit padded
framed configurations, with size polynomial in `M` and `T` and fan-in at most `max T 2`. -/
private theorem exists_oracle_step_circuit {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) (A : Language Bool) {W T : ℕ}
    {brC brD bsC bsD : ℕ}
    (hcReq_ex : ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ brC * (K + idx + 1) ^ brD ∧ ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st)
        Unit × List Bool) (z : Fin K → Bool),
        List.ofFn z = encProd encFiniteConfig encBits cp →
        c.eval interpretation z 0 = (machine.pendingRequest cp.1).getD idx false)
    (hcStep_ex : ∀ K idx, ∃ c : Circuit signature K 1,
      c.size ≤ bsC * (K + idx + 1) ^ bsD ∧ ∀ (x : List Bool × (MultiTapeMachine.FiniteConfig km
        Bool (Fin st) Unit × List Bool)) (z : Fin K → Bool),
        List.ofFn z = encProd encBits (encProd encFiniteConfig encBits) x →
        c.eval interpretation z 0 = (delimit (encFiniteConfig
          (if (machine.pendingQuery x.2.1).isSome then
            machine.receiveBit (x.2.1, x.1.getD (machine.pendingRequest x.2.1).length false)
          else machine.localStep x.2.1))).getD idx false) :
    let M := 2 * W + 1
    ∃ stepCirc : Circuit oracleSignature M M,
      stepCirc.size ≤ (T + 1) * ((T + 1) * (brC * (M + T + 1) ^ brD) + 1) +
        (2 + M * (bsC * (2 * (T + 1) + 1 + 2 * M + 1) ^ bsD)) ∧
      stepCirc.FanInAtMost (max T 2) ∧
      ∀ (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
        (encFiniteConfig cfg).length ≤ W → (machine.pendingRequest cfg).length ≤ T →
        stepCirc.eval (oracleInterpretation A) (padConfigBits M cfg) =
          padConfigBits M (machine.answerStep (languageOracle (A : Set (List Bool))) cfg) := by
  classical
  intro M
  let cReq (q : Fin (T + 1)) (a : Fin q.val) := (hcReq_ex M a.val).choose
  let cAns (q : Fin (T + 1)) : Circuit oracleSignature M 1 :=
    (Circuit.oneGate (n := q.val) (OracleOp.query q.val) id).comp
      ((Circuit.pi (cReq q)).mapOp toOracle)
  let cStep0 (i : Fin M) := (hcStep_ex (2 * (T + 1) + 1 + M) i.val).choose
  let stepDM : Circuit signature ((T + 1) + M) M :=
    (Circuit.pi cStep0).comp (substituteCircuit (frameWiring (T + 1) M))
  let stepCirc : Circuit oracleSignature M M :=
    (stepDM.mapOp toOracle).comp ((Circuit.pi cAns).append (Circuit.id oracleSignature M))
  refine ⟨stepCirc, ?_, ?_, fun cfg hlen hreq_le => ?_⟩
  · have hs_ans (q : Fin (T + 1)) : (cAns q).size ≤ (T + 1) * (brC * (M + T + 1) ^ brD) + 1 := by
      rw [Circuit.size_comp, Circuit.size_mapOp, Circuit.size_pi, Circuit.size_oneGate]
      have hsum : ∑ a : Fin q.val, (cReq q a).size ≤ q.val * (brC * (M + T + 1) ^ brD) := by
        calc ∑ a : Fin q.val, (cReq q a).size
            ≤ ∑ _a : Fin q.val, brC * (M + T + 1) ^ brD :=
              Finset.sum_le_sum fun a _ => (hcReq_ex M a.val).choose_spec.1.trans
                (Nat.mul_le_mul_left brC (Nat.pow_le_pow_left (by omega) brD))
          _ = q.val * (brC * (M + T + 1) ^ brD) := by simp
      exact Nat.add_le_add_right (hsum.trans (Nat.mul_le_mul_right _ q.isLt.le)) 1
    have hs_dm : stepDM.size ≤ 2 + M * (bsC * (2 * (T + 1) + 1 + 2 * M + 1) ^ bsD) := by
      rw [Circuit.size_comp, size_substituteCircuit, Circuit.size_pi]
      refine Nat.add_le_add_left ?_ 2
      calc ∑ i : Fin M, (cStep0 i).size
          ≤ ∑ _i : Fin M, bsC * (2 * (T + 1) + 1 + 2 * M + 1) ^ bsD :=
            Finset.sum_le_sum fun i _ => (hcStep_ex _ i.val).choose_spec.1.trans
              (Nat.mul_le_mul_left bsC (Nat.pow_le_pow_left (by omega) bsD))
        _ = M * (bsC * (2 * (T + 1) + 1 + 2 * M + 1) ^ bsD) := by simp
    rw [Circuit.size_comp, Circuit.size_append, Circuit.size_wiring, add_zero,
      Circuit.size_pi, Circuit.size_mapOp]
    refine Nat.add_le_add ?_ hs_dm
    calc ∑ q : Fin (T + 1), (cAns q).size
        ≤ ∑ _q : Fin (T + 1), ((T + 1) * (brC * (M + T + 1) ^ brD) + 1) :=
          Finset.sum_le_sum fun q _ => hs_ans q
      _ = (T + 1) * ((T + 1) * (brC * (M + T + 1) ^ brD) + 1) := by simp
  · have hf2 : 2 ≤ max T 2 := le_max_right _ _
    refine ((Circuit.fanInAtMost_mapOp _ _).mpr ((Circuit.fanInAtMost_two _).mono hf2)).comp
      ((Circuit.fanInAtMost_pi fun q =>
        ((Circuit.fanInAtMost_oneGate _ _ _).mpr
          ((Nat.le_of_lt_succ q.isLt).trans (le_max_left _ _))).comp
        ((Circuit.fanInAtMost_mapOp _ _).mpr ((Circuit.fanInAtMost_two _).mono hf2))).append
        (Circuit.fanInAtMost_wiring _ _))
  · set pad := List.replicate (M - (delimit (encFiniteConfig cfg)).length) false
    have hof_z : List.ofFn (padConfigBits M cfg) = encProd encFiniteConfig encBits (cfg, pad) :=
      ofFn_padConfigBits (W := W) cfg hlen
    set ansVec : Fin (T + 1) → Bool :=
      fun q => A.slice q.val fun a => (machine.pendingRequest cfg).getD a.val false
    have hans_eval : (fun q => (cAns q).eval (oracleInterpretation A) (padConfigBits M cfg) 0) =
        ansVec := funext fun q => by
      dsimp only [cAns]
      rw [Circuit.eval_comp, Circuit.eval_mapOp (I := interpretation), Circuit.eval_pi,
        Circuit.eval_oneGate, oracleInterpretation_query]
      exact congrArg (A.slice q.val) (funext fun a =>
        (hcReq_ex M a.val).choose_spec.2 (cfg, pad) _ hof_z)
    have hans_lookup : (List.ofFn ansVec).getD (machine.pendingRequest cfg).length false =
        decide (machine.pendingRequest cfg ∈ (A : Set (List Bool))) := by
      have hlt : (machine.pendingRequest cfg).length < (List.ofFn ansVec).length := by
        rw [List.length_ofFn]
        exact Nat.lt_succ_of_le hreq_le
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_ofFn, Bool.eq_iff_iff, Language.slice_eq_true_iff, decide_eq_true_eq]
      have hof : List.ofFn (fun a : Fin (machine.pendingRequest cfg).length =>
          (machine.pendingRequest cfg).getD a.val false) = machine.pendingRequest cfg :=
        List.ext_getElem (by simp) fun i _ hi => by
          rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
            Option.getD_some]
      rw [hof]
    dsimp only [stepCirc, stepDM]
    rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi, Circuit.eval_wiring,
      Circuit.eval_mapOp (I := interpretation), Circuit.eval_comp, eval_substituteCircuit,
      Circuit.eval_pi]
    simp only [Function.comp_id]
    rw [hans_eval]
    have hof_comb : List.ofFn (substitute (frameWiring (T + 1) M)
        (Fin.append ansVec (padConfigBits M cfg))) =
        encProd encBits (encProd encFiniteConfig encBits) (List.ofFn ansVec, (cfg, pad)) := by
      rw [ofFn_substitute_frameWiring, hof_z]
      rfl
    funext i
    rw [(hcStep_ex _ i.val).choose_spec.2 _ _ hof_comb, hans_lookup,
      ← machine.answerStep_bit (fun w => decide (w ∈ (A : Set (List Bool)))) cfg]
    rfl

/-- For fixed input length `n` and step budget `T`, compile `T` steps of an oracle machine `machine`
into a single oracle circuit of bounded size and fan-in. -/
private theorem exists_oracle_sim_circuit {km st : ℕ}
    (machine : MultiTapePTM km Bool (Fin st) Unit) (A : Language Bool)
    {cf : ℕ}
    (hcf : ∀ (n t q : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit),
      MultiTapeMachine.FiniteConfig.SpaceBound n t q cfg →
      (encFiniteConfig cfg).length ≤ cf * (n + t + q + 1))
    {biC biD brC brD bsC bsD boC boD : ℕ}
    (hcInit : ∀ n i, ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ biC * (n + i + 1) ^ biD ∧
      ∀ (w : List Bool) (x : BitString n), List.ofFn x = w →
        C.eval interpretation x 0 =
          (delimit (encFiniteConfig (MultiTapeMachine.FiniteConfig.init (k := km) (Oracle := Unit)
            machine.initial w))).getD i false)
    (hcReq : ∀ K idx, ∃ C : Circuit Boolean.signature K 1,
      C.size ≤ brC * (K + idx + 1) ^ brD ∧
      ∀ (cp : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
        (x : BitString K), List.ofFn x = encProd encFiniteConfig encBits cp →
        C.eval interpretation x 0 = (machine.pendingRequest cp.1).getD idx false)
    (hcStep : ∀ K idx, ∃ C : Circuit Boolean.signature K 1,
      C.size ≤ bsC * (K + idx + 1) ^ bsD ∧
      ∀ (p : List Bool × MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
        (x : BitString K), List.ofFn x = encProd encBits (encProd encFiniteConfig encBits) p →
        C.eval interpretation x 0 =
          (delimit (encFiniteConfig (if (machine.pendingQuery p.2.1).isSome then
            machine.receiveBit (p.2.1, p.1.getD (machine.pendingRequest p.2.1).length false)
          else machine.localStep p.2.1))).getD idx false)
    (hcOut : ∀ K, ∃ C : Circuit Boolean.signature K 1,
      C.size ≤ boC * (K + 1) ^ boD ∧
      ∀ (p : MultiTapeMachine.FiniteConfig km Bool (Fin st) Unit × List Bool)
        (x : BitString K), List.ofFn x = encProd encFiniteConfig encBits p →
        C.eval interpretation x 0 = p.1.tapes.output.getD 0 false)
    (n T : ℕ) :
    let W := cf * (n + T + 2)
    let M := 2 * W + 1
    let S := max (M * (biC * (n + M + 1) ^ biD) +
      T * ((T + 1) * ((T + 1) * (brC * (M + T + 1) ^ brD) + 1) +
        (2 + M * (bsC * (2 * (T + 1) + 1 + 2 * M + 1) ^ bsD))) +
      boC * (M + 1) ^ boD) (max T 2)
    ∃ C : Circuit oracleSignature n 1, C.size ≤ S ∧ C.FanInAtMost S ∧
      ∀ x : BitString n, C.eval (oracleInterpretation A) x 0 =
        ((machine.answerStep (languageOracle (A : Set (List Bool))))^[T]
          (MultiTapeMachine.FiniteConfig.init machine.initial (List.ofFn x))).tapes.output.headD
            false := by
  classical
  intro W M S
  set AO : Set (List Bool) := A
  let cInit (i : Fin M) := (hcInit n i.val).choose
  let initCirc : Circuit oracleSignature n M := (Circuit.pi cInit).mapOp toOracle
  obtain ⟨stepCirc, hs_step, hf_step, heval_step⟩ :=
    exists_oracle_step_circuit machine A (W := W) (T := T) hcReq hcStep
  let cOut := (hcOut M).choose
  refine ⟨(cOut.mapOp toOracle).comp ((stepCirc.iterate T).comp initCirc), ?_, ?_, fun x => ?_⟩
  · have hs_init : initCirc.size ≤ M * (biC * (n + M + 1) ^ biD) := by
      rw [Circuit.size_mapOp, Circuit.size_pi]
      calc ∑ i : Fin M, (cInit i).size
          ≤ ∑ _i : Fin M, biC * (n + M + 1) ^ biD :=
            Finset.sum_le_sum fun i _ => (hcInit n i.val).choose_spec.1.trans
              (Nat.mul_le_mul_left biC (Nat.pow_le_pow_left (by omega) biD))
        _ = M * (biC * (n + M + 1) ^ biD) := by simp
    have hs_out : (cOut.mapOp toOracle).size ≤ boC * (M + 1) ^ boD := by
      rw [Circuit.size_mapOp]
      exact (hcOut M).choose_spec.1
    change initCirc.size + (stepCirc.iterate T).size + (cOut.mapOp toOracle).size ≤ S
    rw [Circuit.size_iterate]
    exact (Nat.add_le_add (Nat.add_le_add hs_init (Nat.mul_le_mul_left T hs_step))
      hs_out).trans (le_max_left _ _)
  · have hf2 : 2 ≤ max T 2 := le_max_right _ _
    exact (((Circuit.fanInAtMost_mapOp _ _).mpr ((Circuit.fanInAtMost_two _).mono hf2)).comp
      ((fanInAtMost_iterate hf_step T).comp
        ((Circuit.fanInAtMost_mapOp _ _).mpr ((Circuit.fanInAtMost_two _).mono hf2)))).mono
      (le_max_right _ _)
  · set initCfg := MultiTapeMachine.FiniteConfig.init (k := km) (Oracle := Unit)
      machine.initial (List.ofFn x)
    have hinit_eval : initCirc.eval (oracleInterpretation A) x = padConfigBits M initCfg := by
      rw [Circuit.eval_mapOp (I := interpretation), Circuit.eval_pi]
      exact funext fun i => (hcInit n i.val).choose_spec.2 (List.ofFn x) x rfl
    have hiter : ∀ t ≤ T,
        (stepCirc.iterate t).eval (oracleInterpretation A) (padConfigBits M initCfg) =
        padConfigBits M ((machine.answerStep (languageOracle AO))^[t] initCfg) ∧
        MultiTapeMachine.FiniteConfig.SpaceBound n t 1
          ((machine.answerStep (languageOracle AO))^[t] initCfg) := by
      intro t ht
      induction t with
      | zero =>
        simp only [Circuit.iterate, Circuit.eval_wiring, id_eq, Function.iterate_zero]
        exact ⟨rfl, by simpa only [List.length_ofFn] using
          MultiTapeMachine.FiniteConfig.spaceBound_init machine.initial (List.ofFn x) 1⟩
      | succ t ih =>
        obtain ⟨heq_t, hsp_t⟩ := ih (Nat.le_of_succ_le ht)
        rw [Circuit.iterate, Circuit.eval_comp, heq_t,
          heval_step _ ((hcf n t 1 _ hsp_t).trans (Nat.mul_le_mul_left cf (by omega)))
            ((machine.length_pendingRequest_le hsp_t).trans (Nat.le_of_succ_le ht)),
          Function.iterate_succ_apply']
        exact ⟨rfl, machine.spaceBound_answerStep (fun w => decide (w ∈ AO)) hsp_t⟩
    obtain ⟨hT_eq, hT_sp⟩ := hiter T le_rfl
    set finalCfg := (machine.answerStep (languageOracle AO))^[T] initCfg
    set padF := List.replicate (M - (delimit (encFiniteConfig finalCfg)).length) false
    have hof_f : List.ofFn (padConfigBits M finalCfg) =
        encProd encFiniteConfig encBits (finalCfg, padF) :=
      ofFn_padConfigBits (W := W) finalCfg
        ((hcf n T 1 finalCfg hT_sp).trans (Nat.mul_le_mul_left cf (by omega)))
    rw [Circuit.eval_comp, Circuit.eval_comp, hinit_eval, hT_eq,
      Circuit.eval_mapOp (I := interpretation), (hcOut M).choose_spec.2 _ _ hof_f]
    cases finalCfg.tapes.output <;> rfl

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
  obtain ⟨⟨bInit, hbInit_p, hcInit_ex⟩, ⟨bReq, hbReq_p, hcReq_ex⟩,
    ⟨bStep, hbStep_p, hcStep_ex⟩, ⟨bOut, hbOut_p, hcOut_ex⟩⟩ :=
    exists_oracleMachine_component_circuits machine
  obtain ⟨biC, biD, hbi⟩ := polynomiallyBounded_iff_le.mp hbInit_p
  obtain ⟨brC, brD, hbr⟩ := polynomiallyBounded_iff_le.mp hbReq_p
  obtain ⟨bsC, bsD, hbs⟩ := polynomiallyBounded_iff_le.mp hbStep_p
  obtain ⟨boC, boD, hbo⟩ := polynomiallyBounded_iff_le.mp hbOut_p
  let T (n : ℕ) := c * (n + 1) ^ d
  let W (n : ℕ) := cf * (n + T n + 2)
  let M (n : ℕ) := 2 * W n + 1
  let s (n : ℕ) := max (M n * (biC * (n + M n + 1) ^ biD) +
    T n * ((T n + 1) * ((T n + 1) * (brC * (M n + T n + 1) ^ brD) + 1) +
      (2 + M n * (bsC * (2 * (T n + 1) + 1 + 2 * M n + 1) ^ bsD))) +
    boC * (M n + 1) ^ boD) (max (T n) 2)
  have build (n : ℕ) : ∃ C : Circuit oracleSignature n 1,
      C.size ≤ s n ∧ C.FanInAtMost (s n) ∧
      C.Computes (oracleInterpretation A) (single (L.slice n)) := by
    obtain ⟨C, hsz, hfi, hev⟩ := exists_oracle_sim_circuit machine A hcf
      (fun n i => let ⟨C, h1, h2⟩ := hcInit_ex n i; ⟨C, h1.trans (hbi _), h2⟩)
      (fun K idx => let ⟨C, h1, h2⟩ := hcReq_ex K idx; ⟨C, h1.trans (hbr _), h2⟩)
      (fun K idx => let ⟨C, h1, h2⟩ := hcStep_ex K idx; ⟨C, h1.trans (hbs _), h2⟩)
      (fun K => let ⟨C, h1, h2⟩ := hcOut_ex K 0;
        ⟨C, h1.trans (by simpa only [add_zero] using hbo K), h2⟩) n (T n)
    refine ⟨C, hsz, hfi, fun x => funext fun o => ?_⟩
    obtain rfl : o = 0 := Subsingleton.elim o 0
    have hout : ((machine.answerStep (languageOracle AO))^[T n]
        (MultiTapeMachine.FiniteConfig.init machine.initial (List.ofFn x))).tapes.output.headD
          false = f (List.ofFn x) := by
      rw [← machine.interpret_run_pure_false, show T n = c * ((List.ofFn x).length + 1) ^ d by
        simp [T], hrun (List.ofFn x) (languageOracle AO), hprog (List.ofFn x)]
      simp
    have hmem : List.ofFn x ∈ L ↔ f (List.ofFn x) = true := hfL (List.ofFn x)
    dsimp only [single]
    rw [hev x, hout, Bool.eq_iff_iff, Language.slice_eq_true_iff, hmem]
  have hs_poly : PolynomiallyBounded s := by
    have hT : PolynomiallyBounded T := by
      dsimp only [T]
      fun_prop
    have hW : PolynomiallyBounded W := by
      dsimp only [W]
      fun_prop
    have hM : PolynomiallyBounded M := by
      dsimp only [M]
      fun_prop
    dsimp only [s]
    fun_prop
  exact ⟨fun n => (build n).choose, s, hs_poly, fun n => (build n).choose_spec⟩

end MachineToOracleCircuit

/-! ### Oracle transitivity for `PPolyOracle` and `TQBF` `NP` collapse -/

private def oracleToOracleImpl (D : ∀ q, Circuit oracleSignature q 1) :
    ∀ op : oracleSignature.Op, Circuit oracleSignature (oracleSignature.Arity op) 1
  | .base op => Circuit.oneGate (.base op) id
  | .query q => D q

private theorem fanInAtMost_simulateProgram {σ τ : Signature} {n g r₁ r₂ : ℕ}
    (p : Program σ n g) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (hp : p.FanInAtMost r₁) (himpl : ∀ op, σ.Arity op ≤ r₁ → (impl op).FanInAtMost r₂) :
    (p.simulateProgram impl).FanInAtMost r₂ := by
  induction p with
  | empty => trivial
  | gate q line ih => exact (ih hp.1).append (himpl line.op hp.2)

/-- **Oracle transitivity for `P/poly`**: if `A ∈ PPolyOracle B`, then
`PPolyOracle A ⊆ PPolyOracle B`, generalizing `PPolyOracle_subset_PPoly`. -/
theorem PPolyOracle_subset_PPolyOracle_of_mem {A B : Language Bool} (hA : A ∈ PPolyOracle B) :
    PPolyOracle A ⊆ PPolyOracle B := by
  obtain ⟨D, sA, hsA, hD⟩ := hA
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hsA
  rintro L ⟨C, s, hs, hC⟩
  let impl := oracleToOracleImpl D
  let C' (n : ℕ) : Circuit oracleSignature n 1 := (C n).simulate impl
  let bound (n : ℕ) : ℕ := max 2 ((s n + 1) * (1 + c * (s n + 1) ^ d))
  have hbound : PolynomiallyBounded bound := by
    dsimp only [bound]
    fun_prop
  refine ⟨C', bound, hbound, fun n => ⟨?_, ?_, ?_⟩⟩
  · have hq_sz : ∀ q ≤ s n, (D q).size ≤ c * (s n + 1) ^ d := fun q hq =>
      (hD q).1.trans ((hcd q).trans (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (Nat.add_le_add_right hq 1) d)))
    have hfan := Program.fanInAtMost_iff.mp (hC n).2.1
    rw [show (C' n).size = (C n).program.cost (fun op => (impl op).size) from
      (C n).size_simulate impl, Program.cost_eq_sum]
    calc ∑ k, (impl ((C n).program.lines k).op).size
        ≤ ∑ _k : Fin (C n).size, (1 + c * (s n + 1) ^ d) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hk := hfan k
          revert hk
          cases ((C n).program.lines k).op with
          | base op => exact fun _ => Nat.le_add_right 1 _
          | query q => exact fun hq => (hq_sz q hq).trans (Nat.le_add_left _ 1)
      _ = (C n).size * (1 + c * (s n + 1) ^ d) := by simp
      _ ≤ (s n + 1) * (1 + c * (s n + 1) ^ d) :=
          Nat.mul_le_mul_right _ ((hC n).1.trans (Nat.le_succ _))
      _ ≤ bound n := le_max_right _ _
  · refine fanInAtMost_simulateProgram (C n).program impl (hC n).2.1 fun op hop => ?_
    cases op with
    | base op =>
      dsimp only [impl, oracleToOracleImpl]
      rw [Circuit.fanInAtMost_oneGate]
      have h2 : signature.Arity op ≤ 2 := by cases op <;> simp
      exact h2.trans (le_max_left 2 _)
    | query q =>
      change (D q).FanInAtMost (bound n)
      have h1 : sA q ≤ c * (s n + 1) ^ d :=
        (hcd q).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hop 1) d))
      have h2 : c * (s n + 1) ^ d ≤ (s n + 1) * (1 + c * (s n + 1) ^ d) := by
        calc c * (s n + 1) ^ d ≤ 1 * (1 + c * (s n + 1) ^ d) := by omega
          _ ≤ (s n + 1) * (1 + c * (s n + 1) ^ d) := Nat.mul_le_mul_right _ (by omega)
      exact (hD q).2.1.mono ((h1.trans h2).trans (le_max_right 2 _))
  · intro x
    have hev : (C' n).eval (oracleInterpretation B) = (C n).eval (oracleInterpretation A) :=
      (C n).eval_simulate (I := oracleInterpretation A) impl fun op => by
        cases op with
        | base op => exact fun y => funext fun _ => rfl
        | query q => exact (hD q).2.2
    rw [hev]
    exact (hC n).2.2 x

/-- Every language in `P/poly` relative to `A` is in `P/poly` relative to the language of any
extension oracle `E` of `A`, under every naming of the finite fields. -/
theorem ExtensionOracle.PPolyOracle_subset_language {A : Language Bool} {d : ℕ}
    (E : ExtensionOracle A d) (ν : FieldNaming) :
    PPolyOracle A ⊆ PPolyOracle (E.language ν) :=
  PPolyOracle_subset_PPolyOracle_of_mem
    (PWithOracle_subset_PPolyOracle (E.language ν) A
      ((E.polyTimeReducible_language ν).mem_PWithOracle (mem_PWithOracle_self _)))

/-- **Non-uniform `NP` collapse via `TQBF` (`NP ⊄ P/poly` fails to algebrize)**
(immediate `P/poly` corollary of [Aaronson and Wigderson][AaronsonWigderson2009], Theorem 5.1
(Section 5.1, p. 23), via `PWithOracle_subset_PPolyOracle`): there are an oracle language `A` and
an extension oracle `E` of `A`, of degree at most one in each variable, such that under every
naming of the finite fields every language in `NPWithOracle (E.language ν) encBits` lies in
`PPolyOracle A` (and hence in `PPolyOracle (E.language ν)`). -/
theorem exists_NPWithOracle_extension_subset_PPolyOracle :
    ∃ (A : Language Bool) (E : ExtensionOracle A 1), ∀ ν : FieldNaming,
      ∀ L : Language Bool,
        (L : Set (List Bool)) ∈ NPWithOracle (E.language ν) encBits →
          L ∈ PPolyOracle A ∧ L ∈ PPolyOracle (E.language ν) := by
  obtain ⟨A, E, h⟩ := exists_NPWithOracle_extension_subset_PWithOracle
  refine ⟨A, E, fun ν L hL => ?_⟩
  have hPPolyA : L ∈ PPolyOracle A := PWithOracle_subset_PPolyOracle A L (h ν hL)
  exact ⟨hPPolyA, E.PPolyOracle_subset_language ν hPPolyA⟩

end Cslib.Complexity
