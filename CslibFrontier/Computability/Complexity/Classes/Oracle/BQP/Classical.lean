/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Classical bounded-error oracle computation in `BQPWithOracle`

Every problem in `BPPWithOracle A enc` lies in `BQPWithOracle A enc`
(`Cslib.Complexity.BPPWithOracle_subset_BQPWithOracle`), and hence every problem in
`PWithOracle A enc` lies in `BQPWithOracle A enc`
(`Cslib.Complexity.PWithOracle_subset_BQPWithOracle`)
[Bernstein and Vazirani][BernsteinVazirani1997].

By `Cslib.Complexity.ComputableInPolyTimeWithOracle.exists_replayOutput`, a relativized `BPP`
verifier `V` reading `R(ℓ) = p(ℓ)` random bits is realized by a finite oracle Turing machine under
a polynomial clock `T(ℓ)`. On inputs of length `ℓ`, the uniform quantum oracle circuit family moves
`x` to a dedicated register, prepares `R(ℓ)` fair coin qubits with `Cslib.Quantum.hadamardCodes`
([Watrous][Watrous2008], Section IV.3), runs `T(ℓ)` reversible prefix-query + `.query` +
uncomputation replay stages ([Arora and Barak][AroraBarak09], Chapter 10), and compiles the final
replayed output bit into qubit `0`. Distinct coin strings stay orthogonal and never interfere.

## Main definitions

* `Cslib.Complexity.BPPWithOracle`: bounded-error probabilistic polynomial time relative to an
  oracle language `A`.

## Main results

* `Cslib.Complexity.PWithOracle_subset_BPPWithOracle`: `P^A ⊆ BPP^A`.
* `Cslib.Complexity.BPPWithOracle_subset_BQPWithOracle`: `BPP^A ⊆ BQP^A`.
* `Cslib.Complexity.PWithOracle_subset_BQPWithOracle`: `P^A ⊆ BQP^A`.

## References

* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 10
* [J. Watrous, *Quantum computational complexity*][Watrous2008], Section IV.3
-/

public section

namespace Cslib.Complexity

open Finset Quantum Quantum.GateCode _root_.Turing _root_.Turing.MultiTapeTM Circuits
  Circuits.Boolean

private theorem length_le_length_flatten_of_mem {α : Type*} {l : List α} {L : List (List α)}
    (hl : l ∈ L) : l.length ≤ L.flatten.length := by
  induction L with
  | nil => simp at hl
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp hl with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

/-- **Bounded-error probabilistic polynomial time relative to a language oracle**
[Arora and Barak, Section 7.1][AroraBarak09]: `Cslib.Complexity.BPP` with `ComputableInPolyTime`
replaced by `ComputableInPolyTimeWithOracle A`, as `PWithOracle` relativizes `P`. -/
@[expose] def BPPWithOracle {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (Set α) :=
  {L | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
      DecidesWithBoundedError enc p V L}

theorem mem_BPPWithOracle {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {L : Set α} :
    L ∈ BPPWithOracle A enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
        DecidesWithBoundedError enc p V L :=
  Iff.rfl

/-- **`P^A ⊆ BPP^A`**: a deterministic oracle decider is a bounded-error oracle verifier ignoring
its random string, of length `0`. -/
theorem PWithOracle_subset_BPPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : PWithOracle A enc ⊆ BPPWithOracle A enc := by
  rintro L ⟨f, hf, hL⟩
  refine ⟨0, fun x => f x.1, hf.preprocess (.fst enc encBits),
    fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · simp [BoundedErrorAt, (hL a).mp ha]
  · have : f a = false := by simpa [hL a] using ha
    simp [BoundedErrorAt, this]

/-- **`BPP^A ⊆ BQP^A`** [Bernstein and Vazirani][BernsteinVazirani1997]: a classical bounded-error
polynomial-time oracle machine is simulated exactly on every random coin string by a uniform family
of quantum oracle circuits. -/
theorem BPPWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : BPPWithOracle A enc ⊆ BQPWithOracle A enc := by
  classical
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨k, m, machine, q, hreplay⟩ := hV.exists_replayOutput
  obtain ⟨R, hR_eq, hR_pt⟩ : ∃ R : ℕ → ℕ, (∀ ℓ, R ℓ = p.eval ℓ) ∧
      ComputableInPolyTime R encUnary encUnary := ⟨fun ℓ => p.eval ℓ, fun _ => rfl, by fun_prop⟩
  obtain ⟨T, hT_eq, hT_pt⟩ : ∃ T : ℕ → ℕ, (∀ ℓ, T ℓ = q.eval (2 * ℓ + 1 + R ℓ)) ∧
      ComputableInPolyTime T encUnary encUnary := ⟨_, fun _ => rfl, by fun_prop⟩
  let inW : ℕ → ℕ := fun ℓ => ℓ + R ℓ + T ℓ
  have hinW_pt : ComputableInPolyTime inW encUnary encUnary := by dsimp [inW]; fun_prop
  -- Uniform Boolean circuit family for step `(ℓ, s)` query generation
  let stepFn : (ℕ × ℕ) × List Bool → List Bool := fun ⟨⟨ℓ, s⟩, w⟩ =>
    let xPart := w.take ℓ
    let rPart := (w.drop ℓ).take (R ℓ)
    let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
    let inp := delimit xPart ++ rPart
    let cfg := machine.replayPrefix inp ansPart s
    if (machine.pendingQuery cfg).isSome then
      encodeQueryWord (T ℓ + 1) (machine.pendingRequest cfg)
    else
      List.replicate (T ℓ + 1) false
  have hstepFn_pt :
      ComputableInPolyTime stepFn (encProd (encProd encUnary encUnary) encBits) encBits := by
    let encIn := encProd (encProd encUnary encUnary) encBits
    have hℓ : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.1.1) encIn encUnary :=
      (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
    have hs : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.1.2) encIn encUnary :=
      (ComputableInPolyTime.snd encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
    have hw : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.2) encIn encBits :=
      ComputableInPolyTime.snd _ _
    have hxP := ComputableInPolyTime.bitsTakeWithInput hw hℓ
    have hd1 := ComputableInPolyTime.bitsDropWithInput hw hℓ
    have hrP := ComputableInPolyTime.bitsTakeWithInput hd1 (hR_pt.comp hℓ)
    have hd2 := ComputableInPolyTime.bitsDropWithInput hd1 (hR_pt.comp hℓ)
    have haP := ComputableInPolyTime.bitsTakeWithInput hd2 (hT_pt.comp hℓ)
    have hinp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hxP) hrP
    have hargs := (hinp.prod haP).prod hs
    have hisQ := machine.replayPrefix_isQuery_pt.comp hargs
    have hreq := machine.replayPrefix_pendingRequest_pt.comp hargs
    have hQ : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => T u.1.1 + 1) encIn encUnary :=
      ComputableInPolyTime.unary_add.comp ((hT_pt.comp hℓ).prod (.const 1))
    exact hisQ.ite (computableInPolyTime_encodeQueryWord hQ hreq)
      ((ComputableInPolyTime.bitsReplicate false).comp hQ)
  obtain ⟨stepCircuits, hstepCode, hstepEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := fun ls : ℕ × ℕ => inW ls.1)
      (m := fun ls : ℕ × ℕ => T ls.1 + 1)
      (hinW_pt.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.unary_add.comp
        ((hT_pt.comp (ComputableInPolyTime.fst encUnary encUnary)).prod (.const 1)))
      hstepFn_pt
  -- Uniform Boolean circuit family for final output bit
  let outFn : ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
    let xPart := w.take ℓ
    let rPart := (w.drop ℓ).take (R ℓ)
    let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
    [(machine.replayOutput (delimit xPart ++ rPart) ansPart).headD false]
  have houtFn_pt : ComputableInPolyTime outFn (encProd encUnary encBits) encBits := by
    let encIn := encProd encUnary encBits
    have hℓ := ComputableInPolyTime.fst encUnary encBits
    have hw := ComputableInPolyTime.snd encUnary encBits
    have hxP := ComputableInPolyTime.bitsTakeWithInput hw hℓ
    have hd1 := ComputableInPolyTime.bitsDropWithInput hw hℓ
    have hrP := ComputableInPolyTime.bitsTakeWithInput hd1 (hR_pt.comp hℓ)
    have hd2 := ComputableInPolyTime.bitsDropWithInput hd1 (hR_pt.comp hℓ)
    have haP := ComputableInPolyTime.bitsTakeWithInput hd2 (hT_pt.comp hℓ)
    have hinp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hxP) hrP
    have hout := machine.computableInPolyTime_replayOutput.comp (hinp.prod haP)
    have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hout
    exact ComputableInPolyTime.bitsCons hbit (.const [])
  obtain ⟨outCircuits, houtCode, houtEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := inW) (m := fun _ => 1) hinW_pt (.const 1) houtFn_pt
  -- Total gate budget and register layout
  obtain ⟨gatesSum, hgatesSum_pt, hstepLen, houtLen⟩ : ∃ gatesSum : ℕ → ℕ,
      ComputableInPolyTime gatesSum encUnary encUnary ∧
      (∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ) ∧
      (∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ) := by
    refine ⟨fun ℓ =>
      (((List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1).flatten).length +
        (outCircuits ℓ).code.1.length, ?_, fun ℓ s hs => ?_, fun _ => Nat.le_add_left _ _⟩
    · have hmap : ComputableInPolyTime
          (fun ℓ : ℕ => (List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1)
          encUnary (encList (encList encGate)) :=
        ComputableInPolyTime.mapWithInput
          (ComputableInPolyTime.range.comp hT_pt) hstepCode.fst'
      have hflat := (ComputableInPolyTime.flatten encGate).comp hmap
      have hlen1 : ComputableInPolyTime
          (fun ℓ : ℕ => (((List.range (T ℓ)).map fun s =>
            (stepCircuits (ℓ, s)).code.1).flatten).length)
          encUnary encUnary := by fun_prop
      have hlen2 : ComputableInPolyTime (fun ℓ : ℕ => (outCircuits ℓ).code.1.length)
          encUnary encUnary := by have := houtCode.fst'; fun_prop
      exact ComputableInPolyTime.unary_add.comp (hlen1.prod hlen2)
    · have hmem : (stepCircuits (ℓ, s)).code.1 ∈
          (List.range (T ℓ)).map fun i => (stepCircuits (ℓ, i)).code.1 :=
        List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
      exact (length_le_length_flatten_of_mem hmem).trans (Nat.le_add_right _ _)
  let xBase : ℕ → ℕ → ℕ := fun n ℓ => 2 * n + 1 + ℓ + (T ℓ + 2)
  let totalW : ℕ → ℕ → ℕ := fun n ℓ => xBase n ℓ + inW ℓ + gatesSum ℓ + 1
  let stepInsts : ℕ → ℕ → ℕ → OracleCircuit := fun n ℓ s =>
    let code := (stepCircuits (ℓ, s)).code
    let z := inW ℓ + code.1.length
    let evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))
    let copyG := copyQueryCodes (xBase n ℓ) z (T ℓ + 1) code.2
    let storeG : List GateCode :=
      [(false, xBase n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
       (false, T ℓ + 1, [xBase n ℓ + ℓ + R ℓ + s])]
    ((evalG ++ copyG).map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
      ((copyG ++ evalG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g))
  let outInsts : ℕ → ℕ → OracleCircuit := fun n ℓ =>
    let code := (outCircuits ℓ).code
    let z := inW ℓ + code.1.length
    let evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))
    let copyOut : List GateCode :=
      [(false, 0, [xBase n ℓ + Reversible.outQubit z (code.2.getD 0 0)])]
    (evalG ++ copyOut).map fun g => OracleGateCode.gate (false, g)
  let allPostHadamard : ℕ → ℕ → OracleCircuit := fun n ℓ =>
    ((List.range (T ℓ)).flatMap (stepInsts n ℓ)) ++ outInsts n ℓ
  have hF_pt : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        ({ width := totalW sz.securityParameter sz.classicalInputLength
           queryWidth := T sz.classicalInputLength + 1
           responseWidth := 1, quantumInputWidth := 0, outputWidth := 1
           instructions :=
             ((moveInputCodes (xBase sz.securityParameter sz.classicalInputLength)
                 sz.classicalInputLength ++
               hadamardCodes
                 (xBase sz.securityParameter sz.classicalInputLength + sz.classicalInputLength)
                 (R sz.classicalInputLength)).map fun g => OracleGateCode.gate (false, g)) ++
             allPostHadamard sz.securityParameter sz.classicalInputLength } :
          OracleCircuitDescription))
      encOracleInputSize encOracleCircuitDescription := by
    open scoped OracleInputSize OracleCircuitDescription in
    have hℓ_sz : ComputableInPolyTime OracleInputSize.classicalInputLength
        encOracleInputSize encUnary := by fun_prop
    have hn_sz : ComputableInPolyTime OracleInputSize.securityParameter
        encOracleInputSize encUnary := by fun_prop
    have hR_sz := hR_pt.comp hℓ_sz
    have hT_sz := hT_pt.comp hℓ_sz
    have hinW_sz := hinW_pt.comp hℓ_sz
    have hgs_sz := hgatesSum_pt.comp hℓ_sz
    have hxB : ComputableInPolyTime
        (fun sz : OracleInputSize => xBase sz.securityParameter sz.classicalInputLength)
        encOracleInputSize encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (.const 2) hn_sz) (.const 1)) hℓ_sz)
        (ComputableInPolyTime.unary_add' hT_sz (.const 2))
    have htotW : ComputableInPolyTime
        (fun sz : OracleInputSize => totalW sz.securityParameter sz.classicalInputLength)
        encOracleInputSize encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hxB hinW_sz) hgs_sz)
        (.const 1)
    have hmove := computableInPolyTime_moveInputCodes hxB hℓ_sz
    have hhad := computableInPolyTime_hadamardCodes (ComputableInPolyTime.unary_add' hxB hℓ_sz)
      hR_sz
    have hstepPair : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ =>
          stepInsts p.1.securityParameter p.1.classicalInputLength p.2)
        (encProd encOracleInputSize encUnary) (encList encOracleGateCode) := by
      have hp1 := ComputableInPolyTime.fst encOracleInputSize encUnary
      have hp2 := ComputableInPolyTime.snd encOracleInputSize encUnary
      have hℓ_p := hℓ_sz.comp hp1
      have hT_p := hT_sz.comp hp1
      have hinW_p := hinW_sz.comp hp1
      have hxB_p := hxB.comp hp1
      have hR_p := hR_sz.comp hp1
      have hsc : ComputableInPolyTime
          (fun p : OracleInputSize × ℕ => (stepCircuits (p.1.classicalInputLength, p.2)).code)
          (encProd encOracleInputSize encUnary) encCode := hstepCode.comp (hℓ_p.prod hp2)
      have hz_p := ComputableInPolyTime.unary_add' hinW_p
        ((ComputableInPolyTime.length_list encGate).comp hsc.fst')
      have hcodes := Reversible.computableInPolyTime_codes
        (n := fun p : OracleInputSize × ℕ => inW p.1.classicalInputLength)
        (z := fun p : OracleInputSize × ℕ =>
          inW p.1.classicalInputLength +
            (stepCircuits (p.1.classicalInputLength, p.2)).code.1.length)
        (gates := fun p : OracleInputSize × ℕ =>
          (stepCircuits (p.1.classicalInputLength, p.2)).code.1)
        hinW_p hz_p hsc.fst'
      have hQ_p := ComputableInPolyTime.unary_add' hT_p (.const 1)
      have hcopy := computableInPolyTime_copyQueryCodes hxB_p hz_p hQ_p hsc.snd'
      have heval := computableInPolyTime_map_shift hxB_p hcodes
      have hrev := ComputableInPolyTime.listReverseWithInput heval
      have hans_p := ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hxB_p hℓ_p) hR_p) hp2
      have hstore := computableInPolyTime_swapStoreCodes hans_p hQ_p
      have hpre := computableInPolyTime_toOracleGates
        (ComputableInPolyTime.listAppend' heval hcopy)
      have hpost := computableInPolyTime_toOracleGates
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcopy hrev) hstore)
      exact ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.listAppend' hpre (.const [OracleGateCode.query])) hpost
    have hout : ComputableInPolyTime
        (fun sz : OracleInputSize => outInsts sz.securityParameter sz.classicalInputLength)
        encOracleInputSize (encList encOracleGateCode) := by
      have hoc : ComputableInPolyTime
          (fun sz : OracleInputSize => (outCircuits sz.classicalInputLength).code)
          encOracleInputSize encCode := houtCode.comp hℓ_sz
      have hz := ComputableInPolyTime.unary_add' hinW_sz
        ((ComputableInPolyTime.length_list encGate).comp hoc.fst')
      have hcodes := Reversible.computableInPolyTime_codes
        (n := fun sz : OracleInputSize => inW sz.classicalInputLength)
        (z := fun sz : OracleInputSize =>
          inW sz.classicalInputLength + (outCircuits sz.classicalInputLength).code.1.length)
        (gates := fun sz : OracleInputSize => (outCircuits sz.classicalInputLength).code.1)
        hinW_sz hz hoc.fst'
      have heval := computableInPolyTime_map_shift hxB hcodes
      have hcopyOut := computableInPolyTime_copyOutCode hxB hz hoc.snd'
      exact computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' heval hcopyOut)
    have hallPost : ComputableInPolyTime
        (fun sz : OracleInputSize => allPostHadamard sz.securityParameter sz.classicalInputLength)
        encOracleInputSize (encList encOracleGateCode) :=
      ComputableInPolyTime.listAppend'
        (ComputableInPolyTime.flatMapWith hstepPair
          (ComputableInPolyTime.id' (encIn := encOracleInputSize))
          (ComputableInPolyTime.range.comp hT_sz))
        hout
    have hinit := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' hmove hhad)
    have hinsts := ComputableInPolyTime.listAppend' hinit hallPost
    have hqW := ComputableInPolyTime.unary_add' hT_sz (.const 1)
    exact computableInPolyTime_oracleCircuitDescription htotW hqW (.const 1) (.const 0)
      (.const 1) hinsts
  have hstep_cls (n ℓ s : ℕ) (hs : s < T ℓ) :
      let code := (stepCircuits (ℓ, s)).code
      let z := inW ℓ + code.1.length
      let evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))
      let copyG := copyQueryCodes (xBase n ℓ) z (T ℓ + 1) code.2
      let storeG : List GateCode :=
        [(false, xBase n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
         (false, T ℓ + 1, [xBase n ℓ + ℓ + R ℓ + s])]
      IsClassical (totalW n ℓ) (evalG ++ copyG) ∧
        IsClassical (totalW n ℓ) (copyG ++ evalG.reverse ++ storeG) := by
    have hlen := hstepLen ℓ s hs
    dsimp only
    set code := (stepCircuits (ℓ, s)).code
    set z := inW ℓ + code.1.length
    have hzW : xBase n ℓ + (z + 1) ≤ totalW n ℓ := by dsimp only [totalW, z]; omega
    have heval : IsClassical (totalW n ℓ)
        ((Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))) :=
      isClassical_map_shift hzW (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z))
    have hcopy : IsClassical (totalW n ℓ) (copyQueryCodes (xBase n ℓ) z (T ℓ + 1) code.2) :=
      isClassical_copyQueryCodes code.2 (by dsimp [xBase]; omega) (by omega)
    have hstore : IsClassical (totalW n ℓ)
        [(false, xBase n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
         (false, T ℓ + 1, [xBase n ℓ + ℓ + R ℓ + s])] := by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;>
        exact ⟨rfl, by simp [GateCode.WellFormed]; dsimp [totalW, xBase, inW]; omega⟩
    exact ⟨IsClassical.append.mpr ⟨heval, hcopy⟩,
      IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcopy, isClassical_reverse heval⟩, hstore⟩⟩
  have hout_cls (n ℓ : ℕ) :
      let code := (outCircuits ℓ).code
      let z := inW ℓ + code.1.length
      let evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))
      let copyOut : List GateCode :=
        [(false, 0, [xBase n ℓ + Reversible.outQubit z (code.2.getD 0 0)])]
      IsClassical (totalW n ℓ) (evalG ++ copyOut) := by
    have hlen := houtLen ℓ
    dsimp only
    set code := (outCircuits ℓ).code
    set z := inW ℓ + code.1.length
    have hzW : xBase n ℓ + (z + 1) ≤ totalW n ℓ := by dsimp [totalW, z]; omega
    have heval : IsClassical (totalW n ℓ)
        ((Reversible.codes (inW ℓ) z code.1).map (GateCode.shift (xBase n ℓ))) :=
      isClassical_map_shift hzW (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z))
    have hcopy : IsClassical (totalW n ℓ)
        [(false, 0, [xBase n ℓ + Reversible.outQubit z (code.2.getD 0 0)])] := by
      intro g hg
      rw [List.mem_singleton.mp hg]
      have hxB_pos : 0 < xBase n ℓ := by dsimp [xBase]; omega
      exact ⟨rfl, by simp [GateCode.WellFormed, Reversible.outQubit]; omega⟩
    exact IsClassical.append.mpr ⟨heval, hcopy⟩
  let F : UniformOracleCircuitFamily :=
    { description n ℓ :=
        { width := totalW n ℓ, queryWidth := T ℓ + 1, responseWidth := 1
          quantumInputWidth := 0, outputWidth := 1
          instructions := ((moveInputCodes (xBase n ℓ) ℓ ++ hadamardCodes (xBase n ℓ + ℓ) (R ℓ)).map
            fun g => OracleGateCode.gate (false, g)) ++ allPostHadamard n ℓ }
      computableInPolyTime_description := hF_pt
      wellFormed n ℓ := by
        refine ⟨by dsimp [totalW, xBase]; omega, by dsimp [totalW, xBase]; omega,
          by dsimp [totalW, xBase]; omega, fun inst hinst => ?_⟩
        dsimp only at hinst ⊢
        rcases List.mem_append.mp hinst with hpre | hpost
        · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpre
          rcases List.mem_append.mp hg with hm | hh
          · exact (isClassical_moveInputCodes
              (by dsimp [xBase]; omega) (by dsimp [totalW, inW]; omega) g hm).2
          · exact wellFormed_hadamardCodes (by dsimp [totalW, inW]; omega) g hh
        · rcases List.mem_append.mp hpost with hsteps | hout
          · obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.mp hsteps
            have hs' := List.mem_range.mp hs
            obtain ⟨hc1, hc2⟩ := hstep_cls n ℓ s hs'
            dsimp only [stepInsts] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · rcases List.mem_append.mp hmem with hmem | hmem
              · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
                exact (hc1 g hg).2
              · rw [List.mem_singleton.mp hmem]
                dsimp [OracleGateCode.WellFormed, totalW, xBase]; omega
            · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
              exact (hc2 g hg).2
          · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hout
            exact (hout_cls n ℓ g hg).2 }
  rw [mem_BQPWithOracle]
  refine ⟨F, fun a => ?_⟩
  set x := enc a
  set ℓ := x.length
  set W := (F.description 0 x.length).width
  set Q := T ℓ + 1
  set xB := xBase 0 ℓ
  set H := languageOracleTable A Q 1
  have hxB_eq : xB = 1 + ℓ + (T ℓ + 2) := by simp [xB, xBase]
  have hQ_eq : Q = T ℓ + 1 := rfl
  have hinW_eq : inW ℓ = ℓ + R ℓ + T ℓ := rfl
  have hW_tot : W = xB + inW ℓ + gatesSum ℓ + 1 := rfl
  let gA : List Bool → Bool := fun w => decide (w ∈ A)
  have h1xB : ℓ + 1 ≤ xB := by omega
  let transcript (r : Fin (R ℓ) → Bool) : List Bool :=
    machine.oracleReplies gA (T ℓ) (delimit x ++ List.ofFn r)
  let stageWord (r : Fin (R ℓ) → Bool) (s : ℕ) : List Bool :=
    x ++ List.ofFn r ++ ((transcript r).take s ++ List.replicate (T ℓ - s) false)
  let stageKet (r : Fin (R ℓ) → Bool) (s : ℕ) : Fin W → Bool := fun k =>
    if xB ≤ k.val ∧ k.val < xB + inW ℓ then (stageWord r s).getD (k.val - xB) false else false
  have htr_len (r : Fin (R ℓ) → Bool) : (transcript r).length = T ℓ :=
    machine.length_oracleReplies gA (T ℓ) _
  have hsw_len (r : Fin (R ℓ) → Bool) {s : ℕ} (hs : s ≤ T ℓ) :
      (stageWord r s).length = inW ℓ := by
    simp only [stageWord, List.length_append, List.length_ofFn, List.length_take, htr_len,
      List.length_replicate, inW]
    have : ℓ = x.length := rfl
    omega
  have hread_stageKet (r : Fin (R ℓ) → Bool) {s : ℕ} (_hs : s ≤ T ℓ) (p : ℕ) :
      readBit (stageKet r s) p =
        if xB ≤ p ∧ p < xB + inW ℓ then (stageWord r s).getD (p - xB) false else false := by
    by_cases hp : p < W
    · rw [readBit_of_lt _ hp]
    · rw [readBit_of_le _ (not_lt.mp hp), ite_eq_right (by omega)]
  have hsw_getD (r : Fin (R ℓ) → Bool) {m : ℕ} (hm : m ≤ T ℓ) (j : ℕ) :
      (stageWord r m).getD j false =
        if j < ℓ then x.getD j false
        else if j < ℓ + R ℓ then (List.ofFn r).getD (j - ℓ) false
        else if j < ℓ + R ℓ + m then (transcript r).getD (j - (ℓ + R ℓ)) false
        else false := by
    have hx_len : x.length = ℓ := rfl
    have hr_len : (List.ofFn r).length = R ℓ := List.length_ofFn
    have htm_len : ((transcript r).take m).length = m := by simp [htr_len, hm]
    simp only [stageWord, List.append_assoc, List.getD_eq_getElem?_getD]
    by_cases hj1 : j < ℓ
    · rw [List.getElem?_append_left (by omega), ite_eq_left hj1]
    · rw [List.getElem?_append_right (by omega), ite_eq_right hj1, hx_len]
      by_cases hj2 : j < ℓ + R ℓ
      · rw [List.getElem?_append_left (by omega), ite_eq_left hj2]
      · rw [List.getElem?_append_right (by omega), ite_eq_right hj2, hr_len, Nat.sub_sub]
        by_cases hj3 : j < ℓ + R ℓ + m
        · rw [List.getElem?_append_left (by omega), ite_eq_left hj3,
            List.getElem?_take_of_lt (by omega)]
        · rw [List.getElem?_append_right (by omega), ite_eq_right hj3, htm_len,
            List.getElem?_replicate]
          split_ifs <;> rfl
  -- Step transition: `stepInsts 0 ℓ s` maps `ket (stageKet r s)` to `ket (stageKet r (s + 1))`
  have hstep_ket (r : Fin (R ℓ) → Bool) (s : ℕ) (hs : s < T ℓ) :
      Circuit.eval (OracleCircuit.toCircuit W H (stepInsts 0 ℓ s)) (ket (stageKet r s)) =
        ket (stageKet r (s + 1)) := by
    obtain ⟨hc1, hc2⟩ := hstep_cls 0 ℓ s hs
    set code := (stepCircuits (ℓ, s)).code
    set z := inW ℓ + code.1.length
    set evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift xB)
    set copyG := copyQueryCodes xB z Q code.2
    set ansW := xB + ℓ + R ℓ + s
    have hansW_eq : ansW = xB + ℓ + R ℓ + s := rfl
    set storeG : List GateCode := [(false, ansW, [Q]), (false, Q, [ansW])]
    have hc1' : IsClassical W (evalG ++ copyG) := hc1
    have hc2' : IsClassical W (copyG ++ evalG.reverse ++ storeG) := hc2
    have hz_le : xB + (z + 1) ≤ W := by
      have := hstepLen ℓ s hs; dsimp only [z, code] at *; omega
    have heval_cls_sub : IsClassical (z + 1) (Reversible.codes (inW ℓ) z code.1) :=
      Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z)
    have hsi_eq : stepInsts 0 ℓ s =
        ((evalG ++ copyG).map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
          ((copyG ++ evalG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g)) := rfl
    rw [hsi_eq, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
      Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
      OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
      Quantum.Circuit.eval_ofCodes_ket hc1']
    set Y₀ := stageKet r s
    have hY₀_low (p : ℕ) (hp : p < xB) : readBit Y₀ p = false := by
      rw [hread_stageKet r hs.le p, ite_eq_right (by omega)]
    have hY₀_blk (p : ℕ) (hp1 : xB ≤ p) (hp2 : p < xB + (z + 1)) :
        readBit Y₀ p = (stageWord r s).getD (p - xB) false := by
      rw [hread_stageKet r hs.le p]
      by_cases hp' : p < xB + inW ℓ
      · rw [ite_eq_left ⟨hp1, hp'⟩]
      · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hsw_len r hs.le]; omega), Option.getD_none]
    obtain ⟨hY₁_low, hY₁_out⟩ :=
      readBit_shiftedCodes_outQubit (stepCircuits (ℓ, s)) hz_le (hsw_len r hs.le) hY₀_low hY₀_blk
    set Y₁ := classicalRun evalG Y₀
    set Y₂ := classicalRun copyG Y₁
    have hwFin : (List.ofFn fun i : Fin (inW ℓ) =>
        (stageWord r s)[i.val]'(by rw [hsw_len r hs.le]; exact i.isLt)) = stageWord r s := by
      apply List.ext_getElem (by simp [hsw_len r hs.le])
      intro i _ _; simp
    have houtBit (j : ℕ) (hj : j < Q) :
        readBit Y₁ (xB + Reversible.outQubit z (code.2.getD j 0)) =
          (stepFn ((ℓ, s), stageWord r s)).getD j false := by
      have hsem := hstepEval (ℓ, s)
        (fun i => (stageWord r s)[i.val]'(by rw [hsw_len r hs.le]; exact i.isLt)) ⟨j, hj⟩
      rw [hwFin] at hsem
      exact (hY₁_out ⟨j, hj⟩).trans hsem
    have hY₂_eq : Y₂ = classicalRun (evalG ++ copyG) Y₀ :=
      (classicalRun_append evalG copyG Y₀).symm
    rw [← hY₂_eq]
    have hY₂_Q : readBit Y₂ Q = false := by
      rw [readBit_classicalRun_copyQueryCodes code.2 (by omega) (by omega) Y₁ Q,
        ite_eq_right (lt_irrefl Q), hY₁_low Q (by omega)]
    have hY₂_query (i : Fin Q) :
        readBit Y₂ i.val = (stepFn ((ℓ, s), stageWord r s)).getD i.val false := by
      rw [readBit_classicalRun_copyQueryCodes code.2 (by omega) (by omega) Y₁ i.val,
        ite_eq_left i.isLt, hY₁_low i.val (by have := i.isLt; omega),
        Bool.false_xor, houtBit i.val i.isLt]
    rw [eval_query_ket_of_response_false A (by omega) hY₂_Q,
      Quantum.Circuit.eval_ofCodes_ket hc2']
    congr 1
    have hstep_val :
        stepFn ((ℓ, s), stageWord r s) =
          let cfg := machine.replayPrefix (delimit x ++ List.ofFn r) (transcript r) s
          if (machine.pendingQuery cfg).isSome then
            encodeQueryWord Q (machine.pendingRequest cfg)
          else List.replicate Q false := by
      dsimp only [stepFn]
      have hx_len : x.length = ℓ := rfl
      have hr_len : (List.ofFn r).length = R ℓ := List.length_ofFn
      have hpad_len : ((transcript r).take s ++ List.replicate (T ℓ - s) false).length = T ℓ := by
        simp [htr_len]; omega
      have htake_x : (stageWord r s).take ℓ = x := by
        simp [stageWord, List.append_assoc, hx_len]
      have hdrop_x : (stageWord r s).drop ℓ =
          List.ofFn r ++ ((transcript r).take s ++ List.replicate (T ℓ - s) false) := by
        simp [stageWord, List.append_assoc, hx_len]
      have htake_r : ((stageWord r s).drop ℓ).take (R ℓ) = List.ofFn r := by
        rw [hdrop_x]; simp [hr_len]
      have htake_a : (((stageWord r s).drop ℓ).drop (R ℓ)).take (T ℓ) =
          (transcript r).take s ++ List.replicate (T ℓ - s) false := by
        rw [hdrop_x, List.drop_left' hr_len, List.take_of_length_le hpad_len.le]
      have hcfg_eq :
          machine.replayPrefix (delimit x ++ List.ofFn r)
            ((transcript r).take s ++ List.replicate (T ℓ - s) false) s =
          machine.replayPrefix (delimit x ++ List.ofFn r) (transcript r) s := by
        simp only [MultiTapePTM.replayPrefix]
        have hs_len : ((transcript r).take s).length = s := by simp [htr_len, hs.le]
        rw [List.take_left' hs_len]
      rw [htake_x, htake_r, htake_a, hcfg_eq]
    have hfn_len : (stepFn ((ℓ, s), stageWord r s)).length = Q := by
      rw [hstep_val]
      dsimp only
      split_ifs <;> simp
    have hofFn_q : (List.ofFn fun i : Fin Q => readBit Y₂ i.val) =
        stepFn ((ℓ, s), stageWord r s) := by
      apply List.ext_getElem (List.length_ofFn.trans hfn_len.symm)
      intro i hi₁ hi₂
      rw [List.getElem_ofFn, hY₂_query ⟨i, by rw [List.length_ofFn] at hi₁; exact hi₁⟩,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
    have hreply : (languageOracleBit A fun i : Fin Q => readBit Y₂ i.val) =
        (transcript r).getD s false := by
      rw [languageOracleBit, hofFn_q, hstep_val,
        machine.getD_oracleReplies gA (T ℓ) (delimit x ++ List.ofFn r) s hs]
      set cfg := machine.replayPrefix (delimit x ++ List.ofFn r) (transcript r) s
      by_cases hq : (machine.pendingQuery cfg).isSome
      · have hreq_lt : (machine.pendingRequest cfg).length < Q := by
          have hle : (machine.pendingRequest cfg).length ≤ min s (transcript r).length :=
            machine.length_pendingRequest_replayPrefix_le _ _ _
          rw [htr_len] at hle
          omega
        simp [hq, decodeQueryWord_encodeQueryWord hreq_lt, gA]
      · simp [hq]
    rw [hreply]
    set bit_s := (transcript r).getD s false
    have hQW : Q < W := by omega
    rw [hY₂_eq, classicalRun_append (copyG ++ evalG.reverse) storeG,
      classicalRun_uncompute_copy_and_eval code.2 heval_cls_sub hz_le (by omega) hQW Y₀ bit_s]
    have hansW_lt : ansW < W := by omega
    have hQ_ne_ans : Q ≠ ansW := by omega
    set Y₄ := Function.update Y₀ ⟨Q, hQW⟩ bit_s
    have hY₀_ans : readBit Y₀ ansW = false := by
      rw [hread_stageKet r hs.le ansW, ite_eq_left ⟨by omega, by omega⟩,
        show ansW - xB = ℓ + R ℓ + s by omega, hsw_getD r hs.le (ℓ + R ℓ + s),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hY₀_Q : readBit Y₀ Q = false := by
      rw [hread_stageKet r hs.le Q, ite_eq_right (by omega)]
    have hY₄ (u : ℕ) : readBit Y₄ u = if u = Q then bit_s else readBit Y₀ u := by
      by_cases hu : u = Q
      · subst u; rw [ite_eq_left rfl, readBit_of_lt Y₄ hQW]; dsimp only [Y₄]
        rw [Function.update_self]
      · rw [ite_eq_right hu]
        by_cases huW : u < W
        · rw [readBit_of_lt Y₄ huW, readBit_of_lt Y₀ huW]; dsimp only [Y₄]
          exact Function.update_of_ne (show (⟨u, huW⟩ : Fin W) ≠ ⟨Q, hQW⟩ from Fin.ne_of_val_ne hu)
            bit_s Y₀
        · rw [readBit_of_le Y₄ (not_lt.mp huW), readBit_of_le Y₀ (not_lt.mp huW)]
    set Y₅ := classicalStep (false, ansW, [Q]) Y₄
    have hY₅ (u : ℕ) : readBit Y₅ u = if u = ansW then bit_s else readBit Y₄ u := by
      rw [readBit_classicalStep]
      dsimp only [target_mk, controls_mk, List.all_cons, List.all_nil]
      rw [Bool.and_true, hY₄ Q, ite_eq_left rfl]
      by_cases hu : u = ansW
      · subst hu
        rw [ite_eq_left rfl, decide_eq_true ⟨rfl, hansW_lt⟩, Bool.true_and,
          hY₄ ansW, ite_eq_right hQ_ne_ans.symm, hY₀_ans, Bool.false_xor]
      · rw [ite_eq_right hu, decide_eq_false fun h => hu h.1, Bool.false_and, Bool.xor_false]
    have hrun_store : classicalRun storeG Y₄ = classicalStep (false, Q, [ansW]) Y₅ := rfl
    refine funext_readBit fun p => ?_
    rw [hrun_store, readBit_classicalStep]
    dsimp only [target_mk, controls_mk, List.all_cons, List.all_nil]
    rw [Bool.and_true, hY₅ ansW, ite_eq_left rfl]
    by_cases hp_ans : p = ansW
    · subst hp_ans
      rw [hY₅ ansW, ite_eq_left rfl, decide_eq_false fun h => hQ_ne_ans h.1.symm,
        Bool.false_and, Bool.xor_false,
        hread_stageKet r (Nat.succ_le_of_lt hs) ansW, ite_eq_left ⟨by omega, by omega⟩,
        show ansW - xB = ℓ + R ℓ + s by omega, hsw_getD r (Nat.succ_le_of_lt hs) (ℓ + R ℓ + s),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    · by_cases hp_Q : p = Q
      · subst hp_Q
        rw [hY₅ Q, ite_eq_right hQ_ne_ans, hY₄ Q, ite_eq_left rfl,
          decide_eq_true ⟨rfl, hQW⟩, Bool.true_and, Bool.xor_self,
          hread_stageKet r (Nat.succ_le_of_lt hs) Q, ite_eq_right (by omega)]
      · rw [hY₅ p, ite_eq_right hp_ans, hY₄ p, ite_eq_right hp_Q,
          decide_eq_false fun h => hp_Q h.1, Bool.false_and, Bool.xor_false,
          hread_stageKet r hs.le p, hread_stageKet r (Nat.succ_le_of_lt hs) p]
        by_cases hp_in : xB ≤ p ∧ p < xB + inW ℓ
        · rw [ite_eq_left hp_in, ite_eq_left hp_in, hsw_getD r hs.le (p - xB),
            hsw_getD r (Nat.succ_le_of_lt hs) (p - xB)]
          by_cases h1 : p - xB < ℓ
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : p - xB < ℓ + R ℓ
            · rw [ite_eq_left h2, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
              have hiff : (p - xB < ℓ + R ℓ + s) ↔ (p - xB < ℓ + R ℓ + (s + 1)) := by omega
              by_cases h3 : p - xB < ℓ + R ℓ + s
              · rw [ite_eq_left h3, ite_eq_left (hiff.mp h3)]
              · rw [ite_eq_right h3, ite_eq_right (mt hiff.mpr h3)]
        · rw [ite_eq_right hp_in, ite_eq_right hp_in]
  -- Multi-step replay over `0 .. T ℓ - 1`
  have hall_steps (r : Fin (R ℓ) → Bool) (m : ℕ) (hm : m ≤ T ℓ) :
      Circuit.eval (OracleCircuit.toCircuit W H ((List.range m).flatMap (stepInsts 0 ℓ)))
        (ket (stageKet r 0)) = ket (stageKet r m) := by
    induction m with
    | zero => simp [OracleCircuit.toCircuit]
    | succ s ih =>
      rw [List.range_succ, List.flatMap_append, OracleCircuit.toCircuit_append,
        Quantum.Circuit.eval_append, ih (by omega), List.flatMap_singleton,
        hstep_ket r s (by omega)]
  -- Final output evaluation on `stageKet r (T ℓ)`
  let postCircuit := OracleCircuit.toCircuit W H (allPostHadamard 0 ℓ)
  let U : Qubits W →ₗᵢ[ℂ] Qubits W := (Quantum.Circuit.eval postCircuit).toLinearIsometry
  have hU_apply (ψ : Qubits W) :
      U ψ = Quantum.Circuit.eval (OracleCircuit.toCircuit W H (allPostHadamard 0 ℓ)) ψ := rfl
  have hall_eq : allPostHadamard 0 ℓ =
      ((List.range (T ℓ)).flatMap (stepInsts 0 ℓ)) ++ outInsts 0 ℓ := rfl
  have hU_ket (r : Fin (R ℓ) → Bool) :
      measureProb (U (ket (stageKet r 0))) (accepting W) =
        if V (a, List.ofFn r) = true then 1 else 0 := by
    rw [hU_apply, hall_eq, OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
      hall_steps r (T ℓ) le_rfl]
    set code := (outCircuits ℓ).code
    set z := inW ℓ + code.1.length
    set evalG := (Reversible.codes (inW ℓ) z code.1).map (GateCode.shift xB)
    set copyOut : List GateCode := [(false, 0, [xB + Reversible.outQubit z (code.2.getD 0 0)])]
    have hz_le : xB + (z + 1) ≤ W := by
      have := houtLen ℓ; dsimp only [z, code] at *; omega
    have hoi_eq : outInsts 0 ℓ =
        (evalG ++ copyOut).map fun g => OracleGateCode.gate (false, g) := rfl
    have hout_cls' : IsClassical W (evalG ++ copyOut) := hout_cls 0 ℓ
    rw [hoi_eq, OracleCircuit.toCircuit_map_gateCode,
      Quantum.Circuit.eval_ofCodes_ket hout_cls', measureProb_ket]
    have h0W : 0 < W := by omega
    refine if_congr ?_ rfl rfl
    rw [mem_accepting h0W,
      ← readBit_of_lt (classicalRun (evalG ++ copyOut) (stageKet r (T ℓ))) h0W,
      classicalRun_append]
    set Z₀ := stageKet r (T ℓ)
    have hZ₀_low (p : ℕ) (hp : p < xB) : readBit Z₀ p = false := by
      rw [hread_stageKet r le_rfl p, ite_eq_right (by omega)]
    have hZ₀_blk (p : ℕ) (hp1 : xB ≤ p) (hp2 : p < xB + (z + 1)) :
        readBit Z₀ p = (stageWord r (T ℓ)).getD (p - xB) false := by
      rw [hread_stageKet r le_rfl p]
      by_cases hp' : p < xB + inW ℓ
      · rw [ite_eq_left ⟨hp1, hp'⟩]
      · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hsw_len r le_rfl]; omega), Option.getD_none]
    obtain ⟨hZ₁_low, hZ₁_eval⟩ :=
      readBit_shiftedCodes_outQubit (outCircuits ℓ) hz_le (hsw_len r le_rfl) hZ₀_low hZ₀_blk
    set Z₁ := classicalRun evalG Z₀
    have hZ₁_0 : readBit Z₁ 0 = false := hZ₁_low 0 (by dsimp [xB, xBase]; omega)
    have hwFin : (List.ofFn fun i : Fin (inW ℓ) =>
        (stageWord r (T ℓ))[i.val]'(by rw [hsw_len r le_rfl]; exact i.isLt)) =
        stageWord r (T ℓ) := by
      apply List.ext_getElem (by simp [hsw_len r le_rfl]); intro i _ _; simp
    have hZ₁_out : readBit Z₁ (xB + Reversible.outQubit z (code.2.getD 0 0)) =
        (outFn (ℓ, stageWord r (T ℓ))).getD 0 false := by
      have hsem := houtEval ℓ
        (fun i => (stageWord r (T ℓ))[i.val]'(by rw [hsw_len r le_rfl]; exact i.isLt)) 0
      rw [hwFin] at hsem
      exact (hZ₁_eval 0).trans hsem
    simp only [copyOut, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
      target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, h0W, and_self,
      decide_true, Bool.true_and, hZ₁_0, Bool.false_xor, hZ₁_out]
    have hx_len : x.length = ℓ := rfl
    have hr_len : (List.ofFn r).length = R ℓ := List.length_ofFn
    have hsw_T : stageWord r (T ℓ) = x ++ List.ofFn r ++ transcript r := by
      dsimp only [stageWord]
      rw [Nat.sub_self, List.replicate_zero, List.append_nil,
        List.take_of_length_le (htr_len r).le]
    have houtFn_val : (outFn (ℓ, stageWord r (T ℓ))).getD 0 false = V (a, List.ofFn r) := by
      rw [hsw_T]
      dsimp only [outFn]
      have htake_x : (x ++ List.ofFn r ++ transcript r).take ℓ = x := by
        simp [List.append_assoc, hx_len]
      have hdrop_x : (x ++ List.ofFn r ++ transcript r).drop ℓ = List.ofFn r ++ transcript r := by
        simp [List.append_assoc, hx_len]
      have htake_r : ((x ++ List.ofFn r ++ transcript r).drop ℓ).take (R ℓ) = List.ofFn r := by
        rw [hdrop_x]; simp [hr_len]
      have htake_a : (((x ++ List.ofFn r ++ transcript r).drop ℓ).drop (R ℓ)).take (T ℓ) =
          transcript r := by
        rw [hdrop_x, List.drop_left' hr_len, List.take_of_length_le (htr_len r).le]
      rw [htake_x, htake_r, htake_a]
      have hlen_ar : (encProd enc encBits (a, List.ofFn r)).length = 2 * ℓ + 1 + R ℓ := by
        rw [length_encProd]; dsimp only [encBits_apply]; rw [List.length_ofFn]
      have hrep := hreplay (a, List.ofFn r)
      rw [hlen_ar, ← hT_eq ℓ] at hrep
      have hpair_eq : delimit x ++ List.ofFn r = encProd enc encBits (a, List.ofFn r) := rfl
      have htr_eq : transcript r =
          machine.oracleReplies gA (T ℓ) (encProd enc encBits (a, List.ofFn r)) := by
        dsimp only [transcript]; rw [hpair_eq]
      rw [htr_eq, hpair_eq, hrep]; rfl
    rw [houtFn_val]
  -- Prepare uniform coin superposition and apply `measureProb_map_sum_orthonormal`
  have hrW : (xB + ℓ) + R ℓ ≤ W := by omega
  set X_moved := classicalRun (moveInputCodes xB ℓ) (inputState W (false :: x))
  have hX_moved_zero (i : Fin (R ℓ)) : X_moved (blockEmb (xB + ℓ) hrW i) = false := by
    rw [← readBit_fin X_moved, blockEmb_apply_val,
      classicalRun_moveInputCodes h1xB (by omega) rfl, ite_eq_right (by omega)]
  have hglue_eq (r : Fin (R ℓ) → Bool) :
      glue (blockEmb (xB + ℓ) hrW) r X_moved = stageKet r 0 := by
    refine funext_readBit fun p => ?_
    have hXm := classicalRun_moveInputCodes (W := W) h1xB (by omega) (x := x) rfl p
    rw [hread_stageKet r (Nat.zero_le _) p]
    by_cases hpW : p < W
    · rw [readBit_of_lt (glue _ _ _) hpW, glue_blockEmb_apply hrW]
      by_cases hpr : xB + ℓ ≤ p ∧ p < (xB + ℓ) + R ℓ
      · rw [dite_eq_left hpr, ite_eq_left (by omega),
          hsw_getD r (Nat.zero_le _) (p - xB), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        rw [dite_eq_left (by omega), Option.getD_some]
        exact congrArg r (Fin.ext (by simp; omega))
      · rw [dite_eq_right hpr, ← readBit_of_lt X_moved hpW, hXm]
        by_cases hpx : xB ≤ p ∧ p < xB + ℓ
        · rw [ite_eq_left hpx, ite_eq_left (by omega),
            hsw_getD r (Nat.zero_le _) (p - xB), ite_eq_left (by omega)]
        · rw [ite_eq_right hpx]
          by_cases hpin : xB ≤ p ∧ p < xB + inW ℓ
          · rw [ite_eq_left hpin, hsw_getD r (Nat.zero_le _) (p - xB),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right hpin]
    · rw [readBit_of_le _ (not_lt.mp hpW), ite_eq_right (by omega)]
  have hstage0_inj : Function.Injective fun r : Fin (R ℓ) → Bool => stageKet r 0 := by
    intro r₁ r₂ h
    have h' : glue (blockEmb (xB + ℓ) hrW) r₁ X_moved =
        glue (blockEmb (xB + ℓ) hrW) r₂ X_moved := by rw [hglue_eq r₁, hglue_eq r₂]; exact h
    simpa only [glue_comp] using congrArg (· ∘ blockEmb (xB + ℓ) hrW) h'
  have hv : Orthonormal ℂ fun r : Fin (R ℓ) → Bool => ket (stageKet r 0) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ hstage0_inj
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_norm : ‖s ^ R ℓ‖ ^ 2 = 1 / 2 ^ R ℓ := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  have hprob_eq : F.languageAcceptProb A x =
      ((univ.filter fun r : Fin (R ℓ) → Bool => V (a, List.ofFn r) = true).card : ℝ) /
        2 ^ R ℓ := by
    have hW_F : (F.description 0 x.length).width = W := rfl
    have hinsts_F : (F.description 0 x.length).instructions =
        ((moveInputCodes xB ℓ ++ hadamardCodes (xB + ℓ) (R ℓ)).map
          fun g => OracleGateCode.gate (false, g)) ++ allPostHadamard 0 ℓ := rfl
    have hH_F : languageOracleTable A (F.description 0 x.length).queryWidth
        (F.description 0 x.length).responseWidth = H := rfl
    rw [F.languageAcceptProb_eq, F.languageRun_eq, hW_F, hinsts_F, hH_F,
      OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
      OracleCircuit.toCircuit_map_gateCode, Quantum.Circuit.ofCodes_append,
      Quantum.Circuit.eval_append,
      Quantum.Circuit.eval_ofCodes_ket (isClassical_moveInputCodes h1xB (by omega)),
      eval_hadamardCodes_ket hrW X_moved hX_moved_zero]
    simp_rw [hglue_eq]
    rw [← hU_apply, measureProb_map_sum_orthonormal U hv (fun _ => s ^ R ℓ) (accepting W)
      (fun r => V (a, List.ofFn r) = true)
      (fun r hr => by rw [hU_ket, ite_eq_left hr])
      (fun r hr => by rw [hU_ket, ite_eq_right hr]), sum_const, nsmul_eq_mul, hs_norm]
    ring
  rw [hprob_eq, hR_eq ℓ]
  have hpos : (0 : ℝ) < 2 ^ p.eval ℓ := by positivity
  refine ⟨fun ha => ?_, fun hna => ?_⟩
  · have hge : (2 : ℝ) * 2 ^ p.eval ℓ ≤
        3 * ((univ.filter fun r : Fin (p.eval ℓ) → Bool => V (a, List.ofFn r) = true).card : ℝ) :=
      by exact_mod_cast (hL a).1 ha
    rw [le_div_iff₀ hpos]; linarith
  · have hle : 3 * ((univ.filter fun r : Fin (p.eval ℓ) → Bool =>
        V (a, List.ofFn r) = true).card : ℝ) ≤ 2 ^ p.eval ℓ := by
      exact_mod_cast boundedErrorAt_false_iff.mp ((hL a).2 hna)
    rw [div_le_iff₀ hpos]; linarith

/-- **`P^A ⊆ BQP^A`**: deterministic polynomial-time oracle computation embeds into bounded-error
quantum polynomial-time oracle computation via `P^A ⊆ BPP^A ⊆ BQP^A`. -/
theorem PWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : PWithOracle A enc ⊆ BQPWithOracle A enc :=
  (PWithOracle_subset_BPPWithOracle A enc).trans (BPPWithOracle_subset_BQPWithOracle A enc)

end Cslib.Complexity
