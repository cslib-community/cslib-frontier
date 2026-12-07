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
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.ReplayGates
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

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

/-! ### Uniform reversible replay circuit for `BPP^A ⊆ BQP^A` -/

private def bppInW (R T : ℕ → ℕ) (ℓ : ℕ) : ℕ := ℓ + R ℓ + T ℓ

private def bppStepFn {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) (R T : ℕ → ℕ) :
    (ℕ × ℕ) × List Bool → List Bool := fun ⟨⟨ℓ, s⟩, w⟩ =>
  let xPart := w.take ℓ
  let rPart := (w.drop ℓ).take (R ℓ)
  let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
  let inp := delimit xPart ++ rPart
  let cfg := machine.replayPrefix inp ansPart s
  if (machine.pendingQuery cfg).isSome then
    encodeQueryWord (T ℓ + 1) (machine.pendingRequest cfg)
  else
    List.replicate (T ℓ + 1) false

private theorem computableInPolyTime_bppStepFn {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {R T : ℕ → ℕ}
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    ComputableInPolyTime (bppStepFn machine R T)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  let encIn := encProd (encProd encUnary encUnary) encBits
  have hℓ : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.1.1) encIn encUnary := by
    polytime
  have hs : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.1.2) encIn encUnary := by
    polytime
  have hxP : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.2.take u.1.1) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) hℓ
  have hd1 : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => u.2.drop u.1.1) encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput (by polytime) hℓ
  have hrP : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × List Bool => (u.2.drop u.1.1).take (R u.1.1)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hd1 (hR.comp hℓ)
  have haP : ComputableInPolyTime
      (fun u : (ℕ × ℕ) × List Bool => ((u.2.drop u.1.1).drop (R u.1.1)).take (T u.1.1))
      encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hd1 (hR.comp hℓ)) (hT.comp hℓ)
  have hinp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hxP) hrP
  have hargs := (hinp.prod haP).prod hs
  have hisQ := machine.replayPrefix_isQuery_pt.comp hargs
  have hreq := machine.replayPrefix_pendingRequest_pt.comp hargs
  have hQ : ComputableInPolyTime (fun u : (ℕ × ℕ) × List Bool => T u.1.1 + 1) encIn encUnary := by
    polytime
  exact hisQ.ite (computableInPolyTime_encodeQueryWord hQ hreq)
    ((ComputableInPolyTime.bitsReplicate false).comp hQ)

private def bppOutFn {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit) (R T : ℕ → ℕ) :
    ℕ × List Bool → List Bool := fun ⟨ℓ, w⟩ =>
  let xPart := w.take ℓ
  let rPart := (w.drop ℓ).take (R ℓ)
  let ansPart := ((w.drop ℓ).drop (R ℓ)).take (T ℓ)
  [(machine.replayOutput (delimit xPart ++ rPart) ansPart).headD false]

private theorem computableInPolyTime_bppOutFn {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) {R T : ℕ → ℕ}
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) :
    ComputableInPolyTime (bppOutFn machine R T) (encProd encUnary encBits) encBits := by
  let encIn := encProd encUnary encBits
  have hℓ : ComputableInPolyTime (fun u : ℕ × List Bool => u.1) encIn encUnary := by polytime
  have hxP : ComputableInPolyTime (fun u : ℕ × List Bool => u.2.take u.1) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput (by polytime) hℓ
  have hd1 : ComputableInPolyTime (fun u : ℕ × List Bool => u.2.drop u.1) encIn encBits :=
    ComputableInPolyTime.bitsDropWithInput (by polytime) hℓ
  have hrP : ComputableInPolyTime
      (fun u : ℕ × List Bool => (u.2.drop u.1).take (R u.1)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput hd1 (hR.comp hℓ)
  have haP : ComputableInPolyTime
      (fun u : ℕ × List Bool => ((u.2.drop u.1).drop (R u.1)).take (T u.1)) encIn encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hd1 (hR.comp hℓ)) (hT.comp hℓ)
  have hinp := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.delimit.comp hxP) hrP
  have hout := machine.computableInPolyTime_replayOutput.comp (hinp.prod haP)
  have hbit := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp hout
  exact ComputableInPolyTime.bitsCons hbit (.const [])

private def bppXBase (T : ℕ → ℕ) (n ℓ : ℕ) : ℕ := 2 * n + 1 + ℓ + (T ℓ + 2)

private def bppTotalW (R T gatesSum : ℕ → ℕ) (n ℓ : ℕ) : ℕ :=
  bppXBase T n ℓ + bppInW R T ℓ + gatesSum ℓ + 1

private def bppStepInsts (R T : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (n ℓ s : ℕ) : OracleCircuit :=
  let code := (stepCircuits (ℓ, s)).code
  let z := bppInW R T ℓ + code.1.length
  let evalG := (Reversible.codes (bppInW R T ℓ) z code.1).map (GateCode.shift (bppXBase T n ℓ))
  let copyG := copyQueryCodes (bppXBase T n ℓ) z (T ℓ + 1) code.2
  let storeG : List GateCode :=
    [(false, bppXBase T n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
     (false, T ℓ + 1, [bppXBase T n ℓ + ℓ + R ℓ + s])]
  ((evalG ++ copyG).map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
    ((copyG ++ evalG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g))

private def bppAllPost (R T : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1) (n ℓ : ℕ) : OracleCircuit :=
  ((List.range (T ℓ)).flatMap (bppStepInsts R T stepCircuits n ℓ)) ++
    ((compileBoolBitCodes (bppInW R T ℓ) (bppXBase T n ℓ) (outCircuits ℓ).code).map
      fun g => OracleGateCode.gate (false, g))

private def bppReplayDesc (R T gatesSum : ℕ → ℕ)
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1) (n ℓ : ℕ) :
    OracleCircuitDescription :=
  { width := bppTotalW R T gatesSum n ℓ
    queryWidth := T ℓ + 1
    responseWidth := 1
    quantumInputWidth := 0
    outputWidth := 1
    instructions :=
      ((moveInputCodes (bppXBase T n ℓ) ℓ ++
        hadamardCodes (bppXBase T n ℓ + ℓ) (R ℓ)).map fun g => OracleGateCode.gate (false, g)) ++
      bppAllPost R T stepCircuits outCircuits n ℓ }

private theorem computableInPolyTime_bppReplayDesc {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (hgatesSum : ComputableInPolyTime gatesSum encUnary encUnary)
    (hstepCode : ComputableInPolyTime (fun ls => (stepCircuits ls).code)
      (encProd encUnary encUnary) encCode)
    (houtCode : ComputableInPolyTime (fun ℓ => (outCircuits ℓ).code) encUnary encCode) :
    ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppReplayDesc R T gatesSum stepCircuits outCircuits sz.securityParameter
          sz.classicalInputLength)
      encOracleInputSize encOracleCircuitDescription := by
  open scoped OracleInputSize OracleCircuitDescription in
  have hℓ : ComputableInPolyTime OracleInputSize.classicalInputLength encOracleInputSize encUnary :=
    by polytime
  have hxB : ComputableInPolyTime
      (fun sz : OracleInputSize => bppXBase T sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold bppXBase
    polytime
  have hinW : ComputableInPolyTime
      (fun sz : OracleInputSize => bppInW R T sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold bppInW
    polytime
  have htotW : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppTotalW R T gatesSum sz.securityParameter sz.classicalInputLength)
      encOracleInputSize encUnary := by
    unfold bppTotalW bppXBase bppInW
    polytime
  have hmove := computableInPolyTime_moveInputCodes hxB hℓ
  have hhad : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        hadamardCodes (bppXBase T sz.securityParameter sz.classicalInputLength +
          sz.classicalInputLength) (R sz.classicalInputLength))
      encOracleInputSize (encList encGateCode) :=
    computableInPolyTime_hadamardCodes (by
      unfold bppXBase
      polytime) (by polytime)
  have hstepPair : ComputableInPolyTime
      (fun p : OracleInputSize × ℕ =>
        bppStepInsts R T stepCircuits p.1.securityParameter p.1.classicalInputLength p.2)
      (encProd encOracleInputSize encUnary) (encList encOracleGateCode) := by
    have hsc : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ => (stepCircuits (p.1.classicalInputLength, p.2)).code)
        (encProd encOracleInputSize encUnary) encCode :=
      hstepCode.comp ((by polytime : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ => p.1.classicalInputLength)
        (encProd encOracleInputSize encUnary) encUnary).prod (by polytime))
    have hinW_p : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ => bppInW R T p.1.classicalInputLength)
        (encProd encOracleInputSize encUnary) encUnary := by
      unfold bppInW
      polytime
    have hz_p : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ =>
          bppInW R T p.1.classicalInputLength +
            (stepCircuits (p.1.classicalInputLength, p.2)).code.1.length)
        (encProd encOracleInputSize encUnary) encUnary := by
      have := hsc.fst'
      unfold bppInW
      polytime
    have hxB_p : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ => bppXBase T p.1.securityParameter p.1.classicalInputLength)
        (encProd encOracleInputSize encUnary) encUnary := by
      unfold bppXBase
      polytime
    have hQ_p : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ => T p.1.classicalInputLength + 1)
        (encProd encOracleInputSize encUnary) encUnary := by polytime
    have hcodes := Reversible.computableInPolyTime_codes hinW_p hz_p hsc.fst'
    have heval := computableInPolyTime_map_shift hxB_p hcodes
    have hcopy := computableInPolyTime_copyQueryCodes hxB_p hz_p hQ_p hsc.snd'
    have hrev := ComputableInPolyTime.listReverseWithInput heval
    have hans_p : ComputableInPolyTime
        (fun p : OracleInputSize × ℕ =>
          bppXBase T p.1.securityParameter p.1.classicalInputLength +
            p.1.classicalInputLength + R p.1.classicalInputLength + p.2)
        (encProd encOracleInputSize encUnary) encUnary := by
      unfold bppXBase
      polytime
    have hstore := computableInPolyTime_swapStoreCodes hans_p hQ_p
    have hpre := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' heval hcopy)
    have hpost := computableInPolyTime_toOracleGates
      (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hcopy hrev) hstore)
    exact ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.listAppend' hpre (.const [OracleGateCode.query])) hpost
  have hout := computableInPolyTime_toOracleGates
    (computableInPolyTime_compileBoolBitCodes hinW hxB (houtCode.comp hℓ))
  have hallPost : ComputableInPolyTime
      (fun sz : OracleInputSize =>
        bppAllPost R T stepCircuits outCircuits sz.securityParameter sz.classicalInputLength)
      encOracleInputSize (encList encOracleGateCode) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.flatMapWith hstepPair
        (ComputableInPolyTime.id' (encIn := encOracleInputSize)) (by polytime))
      hout
  have hinit := computableInPolyTime_toOracleGates (ComputableInPolyTime.listAppend' hmove hhad)
  exact computableInPolyTime_oracleCircuitDescription htotW (by polytime) (.const 1) (.const 0)
    (.const 1) (ComputableInPolyTime.listAppend' hinit hallPost)

private theorem isClassical_bppStepInsts {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    {n ℓ s : ℕ} (hs : s < T ℓ)
    (hlen : (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ) :
    let code := (stepCircuits (ℓ, s)).code
    let z := bppInW R T ℓ + code.1.length
    let evalG := (Reversible.codes (bppInW R T ℓ) z code.1).map (GateCode.shift (bppXBase T n ℓ))
    let copyG := copyQueryCodes (bppXBase T n ℓ) z (T ℓ + 1) code.2
    let storeG : List GateCode :=
      [(false, bppXBase T n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
       (false, T ℓ + 1, [bppXBase T n ℓ + ℓ + R ℓ + s])]
    IsClassical (bppTotalW R T gatesSum n ℓ) (evalG ++ copyG) ∧
      IsClassical (bppTotalW R T gatesSum n ℓ) (copyG ++ evalG.reverse ++ storeG) := by
  dsimp only
  set code := (stepCircuits (ℓ, s)).code
  set z := bppInW R T ℓ + code.1.length
  have hzW : bppXBase T n ℓ + (z + 1) ≤ bppTotalW R T gatesSum n ℓ := by
    dsimp only [bppTotalW, z]
    omega
  have heval : IsClassical (bppTotalW R T gatesSum n ℓ)
      ((Reversible.codes (bppInW R T ℓ) z code.1).map (GateCode.shift (bppXBase T n ℓ))) :=
    isClassical_map_shift hzW (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z))
  have hcopy : IsClassical (bppTotalW R T gatesSum n ℓ)
      (copyQueryCodes (bppXBase T n ℓ) z (T ℓ + 1) code.2) :=
    isClassical_copyQueryCodes code.2 (by dsimp [bppXBase]; omega) (by omega)
  have hstore : IsClassical (bppTotalW R T gatesSum n ℓ)
      [(false, bppXBase T n ℓ + ℓ + R ℓ + s, [T ℓ + 1]),
       (false, T ℓ + 1, [bppXBase T n ℓ + ℓ + R ℓ + s])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      exact ⟨rfl, by simp [GateCode.WellFormed]; dsimp [bppTotalW, bppXBase, bppInW]; omega⟩
  exact ⟨IsClassical.append.mpr ⟨heval, hcopy⟩,
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcopy, heval.reverse⟩, hstore⟩⟩

private theorem wellFormed_bppReplayDesc {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ) (n ℓ : ℕ) :
    (bppReplayDesc R T gatesSum stepCircuits outCircuits n ℓ).WellFormed ⟨n, ℓ⟩ := by
  refine ⟨by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega,
    by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega,
    by dsimp [bppReplayDesc, bppTotalW, bppXBase]; omega, fun inst hinst => ?_⟩
  dsimp only [bppReplayDesc, bppAllPost] at hinst ⊢
  rcases List.mem_append.mp hinst with hpre | hpost
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpre
    rcases List.mem_append.mp hg with hm | hh
    · exact (isClassical_moveInputCodes (by dsimp [bppXBase]; omega)
        (by dsimp [bppTotalW, bppInW]; omega) g hm).2
    · exact wellFormed_hadamardCodes (by dsimp [bppTotalW, bppInW]; omega) g hh
  · rcases List.mem_append.mp hpost with hsteps | hout
    · obtain ⟨s, hs, hmem⟩ := List.mem_flatMap.mp hsteps
      have hs' := List.mem_range.mp hs
      obtain ⟨hc1, hc2⟩ := isClassical_bppStepInsts stepCircuits hs' (hstepLen ℓ s hs')
      exact wellFormed_classical_query_classical hc1 hc2 (by
        dsimp [bppTotalW, bppXBase]
        omega) inst hmem
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hout
      have hcls := isClassical_compileBoolBitCodes (W := bppTotalW R T gatesSum n ℓ)
        (inW := bppInW R T ℓ) (xB := bppXBase T n ℓ) (outCircuits ℓ).code
        (by dsimp [bppXBase]; omega) (by have := houtLen ℓ; dsimp [bppTotalW]; omega)
      exact (hcls g hg).2

/-! ### Stage-by-stage state invariant and acceptance probability -/

private noncomputable def bppTranscript {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) : List Bool :=
  open Classical in
  machine.oracleReplies (fun w => decide (w ∈ A)) (T x.length) (delimit x ++ List.ofFn r)

private noncomputable def bppStageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) (s : ℕ) : List Bool :=
  x ++ List.ofFn r ++
    ((bppTranscript machine A R T x r).take s ++ List.replicate (T x.length - s) false)

private noncomputable def bppStageKet {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    {W : ℕ} (xB : ℕ) (x : List Bool) (r : Fin (R x.length) → Bool) (s : ℕ) : Fin W → Bool :=
  fun q =>
    if xB ≤ q.val ∧ q.val < xB + bppInW R T x.length then
      (bppStageWord machine A R T x r s).getD (q.val - xB) false
    else false

private theorem length_bppStageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s ≤ T x.length) :
    (bppStageWord machine A R T x r s).length = bppInW R T x.length := by
  have htr : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  simp only [bppStageWord, List.length_append, List.length_ofFn, List.length_take, htr,
    List.length_replicate, bppInW]
  omega

private theorem bppStageWord_getD {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s ≤ T x.length) (j : ℕ) :
    (bppStageWord machine A R T x r s).getD j false =
      if j < x.length then x.getD j false
      else if j < x.length + R x.length then (List.ofFn r).getD (j - x.length) false
      else if j < x.length + R x.length + s then
        (bppTranscript machine A R T x r).getD (j - (x.length + R x.length)) false
      else false := by
  have htr : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  have hr_len : (List.ofFn r).length = R x.length := List.length_ofFn
  have hts_len : ((bppTranscript machine A R T x r).take s).length = s := by simp [htr, hs]
  simp only [bppStageWord, List.append_assoc, List.getD_eq_getElem?_getD]
  by_cases hj1 : j < x.length
  · rw [List.getElem?_append_left hj1, ite_eq_left hj1]
  · rw [List.getElem?_append_right (not_lt.mp hj1), ite_eq_right hj1]
    by_cases hj2 : j < x.length + R x.length
    · rw [List.getElem?_append_left (by omega), ite_eq_left hj2]
    · rw [List.getElem?_append_right (by omega), ite_eq_right hj2, hr_len, Nat.sub_sub]
      by_cases hj3 : j < x.length + R x.length + s
      · rw [List.getElem?_append_left (by omega), ite_eq_left hj3,
          List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_append_right (by omega), ite_eq_right hj3, hts_len,
          List.getElem?_replicate]
        split_ifs <;> rfl

private theorem bppStepFn_stageWord {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length) :
    bppStepFn machine R T ((x.length, s), bppStageWord machine A R T x r s) =
      let cfg := machine.replayPrefix (delimit x ++ List.ofFn r)
        (bppTranscript machine A R T x r) s
      if (machine.pendingQuery cfg).isSome then
        encodeQueryWord (T x.length + 1) (machine.pendingRequest cfg)
      else List.replicate (T x.length + 1) false := by
  have htr : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  have hr_len : (List.ofFn r).length = R x.length := List.length_ofFn
  have hpad_len :
      ((bppTranscript machine A R T x r).take s ++ List.replicate (T x.length - s) false).length =
        T x.length := by
    simp [htr]
    omega
  have htake_x : (bppStageWord machine A R T x r s).take x.length = x := by
    simp [bppStageWord, List.append_assoc]
  have hdrop_x : (bppStageWord machine A R T x r s).drop x.length =
      List.ofFn r ++ ((bppTranscript machine A R T x r).take s ++
        List.replicate (T x.length - s) false) := by
    simp [bppStageWord, List.append_assoc]
  have htake_r : ((bppStageWord machine A R T x r s).drop x.length).take (R x.length) =
      List.ofFn r := by
    rw [hdrop_x]
    simp [hr_len]
  have htake_a : (((bppStageWord machine A R T x r s).drop x.length).drop (R x.length)).take
      (T x.length) =
      (bppTranscript machine A R T x r).take s ++ List.replicate (T x.length - s) false := by
    rw [hdrop_x, List.drop_left' hr_len, List.take_of_length_le hpad_len.le]
  have hcfg_eq :
      machine.replayPrefix (delimit x ++ List.ofFn r)
        ((bppTranscript machine A R T x r).take s ++ List.replicate (T x.length - s) false) s =
      machine.replayPrefix (delimit x ++ List.ofFn r) (bppTranscript machine A R T x r) s := by
    simp only [MultiTapePTM.replayPrefix]
    have hs_len : ((bppTranscript machine A R T x r).take s).length = s := by simp [htr, hs.le]
    rw [List.take_left' hs_len]
  dsimp only [bppStepFn]
  rw [htake_x, htake_r, htake_a, hcfg_eq]

private theorem readBit_bppStageKet {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) (R T : ℕ → ℕ) {W : ℕ}
    (xB : ℕ) (x : List Bool) (r : Fin (R x.length) → Bool) (hW : xB + bppInW R T x.length ≤ W)
    (t p : ℕ) :
    readBit (bppStageKet machine A R T (W := W) xB x r t) p =
      if xB ≤ p ∧ p < xB + bppInW R T x.length then
        (bppStageWord machine A R T x r t).getD (p - xB) false
      else false := by
  by_cases hp : p < W
  · rw [readBit_of_lt _ hp]; rfl
  · rw [readBit_of_le _ (not_lt.mp hp), ite_eq_right (by omega)]

private theorem bppStepInsts_query_reply {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length)
    (hlen : (stepCircuits (x.length, s)).code.1.length ≤ gatesSum x.length) :
    let W := bppTotalW R T gatesSum 0 x.length
    let Q := T x.length + 1
    let xB := bppXBase T 0 x.length
    let code := (stepCircuits (x.length, s)).code
    let z := bppInW R T x.length + code.1.length
    let evalG := (Reversible.codes (bppInW R T x.length) z code.1).map (GateCode.shift xB)
    let copyG := copyQueryCodes xB z Q code.2
    let Y₂ := classicalRun (evalG ++ copyG) (bppStageKet machine A R T (W := W) xB x r s)
    readBit Y₂ Q = false ∧
      (languageOracleBit A fun i : Fin Q => readBit Y₂ i.val) =
        (bppTranscript machine A R T x r).getD s false := by
  classical
  dsimp only
  let W := bppTotalW R T gatesSum 0 x.length
  let Q := T x.length + 1
  let xB := bppXBase T 0 x.length
  have hxB_eq : xB = 1 + x.length + (T x.length + 2) := rfl
  have hW_tot : W = xB + bppInW R T x.length + gatesSum x.length + 1 := rfl
  let code := (stepCircuits (x.length, s)).code
  let z := bppInW R T x.length + code.1.length
  let evalG := (Reversible.codes (bppInW R T x.length) z code.1).map (GateCode.shift xB)
  let copyG := copyQueryCodes xB z Q code.2
  have hz_le : xB + (z + 1) ≤ W := by
    dsimp only [z, code]
    omega
  have hread := readBit_bppStageKet machine A R T xB x r (W := W) (by omega) s
  let Y₀ := bppStageKet machine A R T (W := W) xB x r s
  have hY₀_low (p : ℕ) (hp : p < xB) : readBit Y₀ p = false := by
    rw [hread p, ite_eq_right (by omega)]
  have hsw_len := length_bppStageWord machine A R T x r hs.le
  have hY₀_blk (p : ℕ) (hp1 : xB ≤ p) (hp2 : p < xB + (z + 1)) :
      readBit Y₀ p = (bppStageWord machine A R T x r s).getD (p - xB) false := by
    rw [hread p]
    by_cases hp' : p < xB + bppInW R T x.length
    · rw [ite_eq_left ⟨hp1, hp'⟩]
    · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by
          rw [hsw_len]
          omega),
        Option.getD_none]
  obtain ⟨hY₁_low, hY₁_out⟩ :=
    readBit_shiftedCodes_outQubit (stepCircuits (x.length, s)) hz_le hsw_len hY₀_low hY₀_blk
  let Y₁ := classicalRun evalG Y₀
  have hY₂_rw : classicalRun (evalG ++ copyG) Y₀ = classicalRun copyG Y₁ :=
    classicalRun_append evalG copyG Y₀
  rw [hY₂_rw]
  refine ⟨by
    rw [readBit_classicalRun_copyQueryCodes code.2 (by omega) (by omega) Y₁ Q,
      ite_eq_right (lt_irrefl Q), hY₁_low Q (by omega)], ?_⟩
  have hstep_val := bppStepFn_stageWord machine A R T x r hs
  have hfn_len :
      (bppStepFn machine R T ((x.length, s), bppStageWord machine A R T x r s)).length = Q := by
    rw [hstep_val]
    dsimp only
    split_ifs <;> simp [Q]
  have hofFn_q : (List.ofFn fun i : Fin Q => readBit (classicalRun copyG Y₁) i.val) =
      bppStepFn machine R T ((x.length, s), bppStageWord machine A R T x r s) := by
    apply List.ext_getElem (List.length_ofFn.trans hfn_len.symm)
    intro i hi₁ hi₂
    have hiQ : i < Q := by
      rw [List.length_ofFn] at hi₁
      exact hi₁
    have hwFin : (List.ofFn fun j : Fin (bppInW R T x.length) =>
        (bppStageWord machine A R T x r s)[j.val]'(by
          rw [hsw_len]
          exact j.isLt)) =
        bppStageWord machine A R T x r s := by
      apply List.ext_getElem (by simp [hsw_len])
      intro _ _ _
      simp
    have hsem := hstepEval (x.length, s)
      (fun j => (bppStageWord machine A R T x r s)[j.val]'(by
        rw [hsw_len]
        exact j.isLt))
      ⟨i, hiQ⟩
    rw [hwFin] at hsem
    rw [List.getElem_ofFn, readBit_classicalRun_copyQueryCodes code.2 (by omega) (by omega) Y₁ i,
      ite_eq_left hiQ, hY₁_low i (by omega), Bool.false_xor, hY₁_out ⟨i, hiQ⟩, hsem,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
  have htr_len : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  rw [languageOracleBit, hofFn_q, hstep_val]
  have hget := machine.getD_oracleReplies (fun w => decide (w ∈ A)) (T x.length)
    (delimit x ++ List.ofFn r) s hs
  rw [bppTranscript] at htr_len ⊢
  rw [hget]
  dsimp only
  set cfg := machine.replayPrefix (delimit x ++ List.ofFn r)
    (machine.oracleReplies (fun w => decide (w ∈ A)) (T x.length) (delimit x ++ List.ofFn r)) s
  by_cases hq : (machine.pendingQuery cfg).isSome
  · have hreq_lt : (machine.pendingRequest cfg).length < T x.length + 1 := by
      have hle := machine.length_pendingRequest_replayPrefix_le
        (delimit x ++ List.ofFn r)
        (machine.oracleReplies (fun w => decide (w ∈ A)) (T x.length) (delimit x ++ List.ofFn r)) s
      change (machine.pendingRequest cfg).length ≤ _ at hle
      rw [htr_len] at hle
      omega
    simp [hq, decodeQueryWord_encodeQueryWord hreq_lt]
  · simp [hq]

private theorem eval_bppStepInsts_ket {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (A : Set (List Bool)) {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (x : List Bool) (r : Fin (R x.length) → Bool) {s : ℕ} (hs : s < T x.length)
    (hlen : (stepCircuits (x.length, s)).code.1.length ≤ gatesSum x.length) :
    let W := bppTotalW R T gatesSum 0 x.length
    let xB := bppXBase T 0 x.length
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable A (T x.length + 1) 1)
        (bppStepInsts R T stepCircuits 0 x.length s))
      (ket (bppStageKet machine A R T (W := W) xB x r s)) =
      ket (bppStageKet machine A R T (W := W) xB x r (s + 1)) := by
  classical
  dsimp only
  let W := bppTotalW R T gatesSum 0 x.length
  let Q := T x.length + 1
  let xB := bppXBase T 0 x.length
  have hxB_eq : xB = 1 + x.length + (T x.length + 2) := rfl
  have hW_tot : W = xB + bppInW R T x.length + gatesSum x.length + 1 := rfl
  have hinW_eq : bppInW R T x.length = x.length + R x.length + T x.length := rfl
  obtain ⟨hc1, hc2⟩ := isClassical_bppStepInsts stepCircuits hs hlen
  let code := (stepCircuits (x.length, s)).code
  let z := bppInW R T x.length + code.1.length
  let evalG := (Reversible.codes (bppInW R T x.length) z code.1).map (GateCode.shift xB)
  let copyG := copyQueryCodes xB z Q code.2
  let ansW := xB + x.length + R x.length + s
  let storeG : List GateCode := [(false, ansW, [Q]), (false, Q, [ansW])]
  have hz_le : xB + (z + 1) ≤ W := by dsimp only [z, code]; omega
  have heval_cls_sub : IsClassical (z + 1) (Reversible.codes (bppInW R T x.length) z code.1) :=
    Reversible.isClassical_codes le_rfl (Nat.lt_succ_self z)
  have hread := readBit_bppStageKet machine A R T xB x r (W := W) (by omega)
  let Y₀ := bppStageKet machine A R T (W := W) xB x r s
  obtain ⟨hY₂_Q, hreply⟩ := bppStepInsts_query_reply machine A stepCircuits hstepEval x r hs hlen
  have hsi_eq : bppStepInsts R T stepCircuits 0 x.length s =
      ((evalG ++ copyG).map fun g => OracleGateCode.gate (false, g)) ++ [.query] ++
        ((copyG ++ evalG.reverse ++ storeG).map fun g => OracleGateCode.gate (false, g)) := rfl
  rw [hsi_eq, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    Quantum.Circuit.eval_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, OracleCircuit.toCircuit_map_gateCode,
    Quantum.Circuit.eval_ofCodes_ket hc1,
    eval_query_ket_of_response_false A (by omega) hY₂_Q,
    Quantum.Circuit.eval_ofCodes_ket hc2, hreply]
  congr 1
  have hY₀_ans : readBit Y₀ ansW = false := by
    rw [hread s ansW, ite_eq_left ⟨by omega, by omega⟩,
      show ansW - xB = x.length + R x.length + s by omega,
      bppStageWord_getD machine A R T x r hs.le,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hY₀_Q : readBit Y₀ Q = false := by rw [hread s Q, ite_eq_right (by omega)]
  rw [classicalRun_append (copyG ++ evalG.reverse) storeG,
    classicalRun_uncompute_copy_and_eval code.2 heval_cls_sub hz_le (by omega) (by omega) Y₀ _,
    classicalRun_moveBit (by omega) (by omega) (by omega) hY₀_ans hY₀_Q]
  funext q
  by_cases hq : q.val = ansW
  · rw [show q = ⟨ansW, by omega⟩ from Fin.ext hq, Function.update_self,
      ← readBit_of_lt (bppStageKet machine A R T (W := W) xB x r (s + 1)) (by omega : ansW < W),
      hread (s + 1) ansW, ite_eq_left ⟨by omega, by omega⟩,
      show ansW - xB = x.length + R x.length + s by omega,
      bppStageWord_getD machine A R T x r (Nat.succ_le_of_lt hs),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left]
  · rw [Function.update_of_ne (Fin.ne_of_val_ne hq), ← readBit_fin Y₀ q,
      ← readBit_fin (bppStageKet machine A R T (W := W) xB x r (s + 1)) q,
      hread s q.val, hread (s + 1) q.val]
    by_cases hqin : xB ≤ q.val ∧ q.val < xB + bppInW R T x.length
    · rw [ite_eq_left hqin, ite_eq_left hqin, bppStageWord_getD machine A R T x r hs.le,
        bppStageWord_getD machine A R T x r (Nat.succ_le_of_lt hs)]
      by_cases h1 : q.val - xB < x.length
      · rw [ite_eq_left h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : q.val - xB < x.length + R x.length
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2]
          have hiff : (q.val - xB < x.length + R x.length + s) ↔
              (q.val - xB < x.length + R x.length + (s + 1)) := by omega
          by_cases h3 : q.val - xB < x.length + R x.length + s
          · rw [ite_eq_left h3, ite_eq_left (hiff.mp h3)]
          · rw [ite_eq_right h3, ite_eq_right (mt hiff.mpr h3)]
    · rw [ite_eq_right hqin, ite_eq_right hqin]

private theorem bppAllPost_measureProb_ket {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {V : α × List Bool → Bool} {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (houtEval : ∀ (ℓ : ℕ) (w : Fin (bppInW R T ℓ) → Bool) (j : Fin 1),
      (outCircuits ℓ).eval interpretation w j =
        (bppOutFn machine R T (ℓ, List.ofFn w)).getD j.val false)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ)
    (hreplay_out : ∀ (a : α) (r : Fin (R (enc a).length) → Bool),
      (machine.replayOutput (delimit (enc a) ++ List.ofFn r)
        (bppTranscript machine A R T (enc a) r)).headD false = V (a, List.ofFn r))
    (a : α) (r : Fin (R (enc a).length) → Bool) :
    let x := enc a
    let W := bppTotalW R T gatesSum 0 x.length
    let xB := bppXBase T 0 x.length
    let H := languageOracleTable A (T x.length + 1) 1
    measureProb
      (Circuit.eval
        (OracleCircuit.toCircuit W H (bppAllPost R T stepCircuits outCircuits 0 x.length))
        (ket (bppStageKet machine A R T (W := W) xB x r 0))) (accepting W) =
      if V (a, List.ofFn r) = true then 1 else 0 := by
  classical
  dsimp only
  let x := enc a
  let W := bppTotalW R T gatesSum 0 x.length
  let xB := bppXBase T 0 x.length
  let H := languageOracleTable A (T x.length + 1) 1
  have hxB_eq : xB = 1 + x.length + (T x.length + 2) := rfl
  have hW_tot : W = xB + bppInW R T x.length + gatesSum x.length + 1 := rfl
  have hall_steps (t : ℕ) (ht : t ≤ T x.length) :
      Circuit.eval (OracleCircuit.toCircuit W H
          ((List.range t).flatMap (bppStepInsts R T stepCircuits 0 x.length)))
        (ket (bppStageKet machine A R T (W := W) xB x r 0)) =
      ket (bppStageKet machine A R T (W := W) xB x r t) := by
    induction t with
    | zero => simp [OracleCircuit.toCircuit]
    | succ s ih =>
      rw [List.range_succ, List.flatMap_append, OracleCircuit.toCircuit_append,
        Quantum.Circuit.eval_append, ih (by omega), List.flatMap_singleton,
        eval_bppStepInsts_ket machine A stepCircuits hstepEval x r (by omega)
          (hstepLen x.length s (by omega))]
  dsimp only [bppAllPost]
  rw [OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append, hall_steps (T x.length) le_rfl,
    OracleCircuit.toCircuit_map_gateCode]
  have hout_cls := isClassical_compileBoolBitCodes (W := W) (inW := bppInW R T x.length) (xB := xB)
    (outCircuits x.length).code (by omega) (by have := houtLen x.length; omega)
  rw [Quantum.Circuit.eval_ofCodes_ket hout_cls, measureProb_ket]
  refine if_congr ?_ rfl rfl
  have hsw_len := length_bppStageWord machine A R T x r le_rfl
  have hlow (p : ℕ) (hp : p < xB) :
      readBit (bppStageKet machine A R T (W := W) xB x r (T x.length)) p = false := by
    rw [readBit_bppStageKet machine A R T xB x r (by omega), ite_eq_right (by omega)]
  have hblk (p : ℕ) (hp1 : xB ≤ p)
      (hp2 : p < xB + (bppInW R T x.length + (outCircuits x.length).code.1.length + 1)) :
      readBit (bppStageKet machine A R T (W := W) xB x r (T x.length)) p =
        (bppStageWord machine A R T x r (T x.length)).getD (p - xB) false := by
    rw [readBit_bppStageKet machine A R T xB x r (by omega)]
    by_cases hp' : p < xB + bppInW R T x.length
    · rw [ite_eq_left ⟨hp1, hp'⟩]
    · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hsw_len]; omega), Option.getD_none]
  rw [mem_accepting_classicalRun_compileBoolBitCodes (outCircuits x.length) (by omega)
    (by have := houtLen x.length; omega) hsw_len hlow hblk, houtEval]
  have hwFin : (List.ofFn fun i : Fin (bppInW R T x.length) =>
      (bppStageWord machine A R T x r (T x.length))[i.val]'(by rw [hsw_len]; exact i.isLt)) =
      bppStageWord machine A R T x r (T x.length) := by
    apply List.ext_getElem (by simp [hsw_len]); intro _ _ _; simp
  have htr_len : (bppTranscript machine A R T x r).length = T x.length :=
    machine.length_oracleReplies _ (T x.length) _
  have hsw_T : bppStageWord machine A R T x r (T x.length) =
      x ++ List.ofFn r ++ bppTranscript machine A R T x r := by
    dsimp only [bppStageWord]
    rw [Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le htr_len.le]
  rw [hwFin, hsw_T]
  dsimp only [bppOutFn]
  have htake_x : (x ++ List.ofFn r ++ bppTranscript machine A R T x r).take x.length = x := by
    simp [List.append_assoc]
  have hdrop_x : (x ++ List.ofFn r ++ bppTranscript machine A R T x r).drop x.length =
      List.ofFn r ++ bppTranscript machine A R T x r := by
    simp [List.append_assoc]
  have hr_len : (List.ofFn r).length = R x.length := List.length_ofFn
  rw [htake_x, hdrop_x, List.take_left' hr_len, List.drop_left' hr_len,
    List.take_of_length_le htr_len.le]
  exact iff_of_eq (congrArg (· = true) (hreplay_out a r))

private theorem eval_bppReplay_acceptProb_eq {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {k m : ℕ} (machine : MultiTapePTM k Bool (Fin m) Unit)
    {V : α × List Bool → Bool} {R T gatesSum : ℕ → ℕ}
    (stepCircuits : ∀ ls : ℕ × ℕ, Circuit signature (bppInW R T ls.1) (T ls.1 + 1))
    (outCircuits : ∀ ℓ, Circuit signature (bppInW R T ℓ) 1)
    (F : UniformOracleCircuitFamily)
    (hF_desc : ∀ n ℓ, F.description n ℓ = bppReplayDesc R T gatesSum stepCircuits outCircuits n ℓ)
    (hstepEval : ∀ (ls : ℕ × ℕ) (w : Fin (bppInW R T ls.1) → Bool) (j : Fin (T ls.1 + 1)),
      (stepCircuits ls).eval interpretation w j =
        (bppStepFn machine R T (ls, List.ofFn w)).getD j.val false)
    (houtEval : ∀ (ℓ : ℕ) (w : Fin (bppInW R T ℓ) → Bool) (j : Fin 1),
      (outCircuits ℓ).eval interpretation w j =
        (bppOutFn machine R T (ℓ, List.ofFn w)).getD j.val false)
    (hstepLen : ∀ ℓ s, s < T ℓ → (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ)
    (houtLen : ∀ ℓ, (outCircuits ℓ).code.1.length ≤ gatesSum ℓ)
    (hreplay_out : ∀ (a : α) (r : Fin (R (enc a).length) → Bool),
      (machine.replayOutput (delimit (enc a) ++ List.ofFn r)
        (bppTranscript machine A R T (enc a) r)).headD false = V (a, List.ofFn r))
    (a : α) :
    F.languageAcceptProb A (enc a) =
      ((univ.filter fun r : Fin (R (enc a).length) → Bool =>
        V (a, List.ofFn r) = true).card : ℝ) / 2 ^ R (enc a).length := by
  classical
  let x := enc a
  let W := bppTotalW R T gatesSum 0 x.length
  let xB := bppXBase T 0 x.length
  let H := languageOracleTable A (T x.length + 1) 1
  have hxB_eq : xB = 1 + x.length + (T x.length + 2) := rfl
  have hW_tot : W = xB + bppInW R T x.length + gatesSum x.length + 1 := rfl
  have hinW_eq : bppInW R T x.length = x.length + R x.length + T x.length := rfl
  have h1xB : x.length + 1 ≤ xB := by omega
  have hrW : (xB + x.length) + R x.length ≤ W := by omega
  let postCircuit :=
    OracleCircuit.toCircuit W H (bppAllPost R T stepCircuits outCircuits 0 x.length)
  let U : Qubits W →ₗᵢ[ℂ] Qubits W := (Quantum.Circuit.eval postCircuit).toLinearIsometry
  have hU_ket (r : Fin (R x.length) → Bool) :
      measureProb (U (ket (bppStageKet machine A R T (W := W) xB x r 0))) (accepting W) =
        if V (a, List.ofFn r) = true then 1 else 0 :=
    bppAllPost_measureProb_ket machine stepCircuits outCircuits hstepEval houtEval hstepLen
      houtLen hreplay_out a r
  set X_moved := classicalRun (moveInputCodes xB x.length) (inputState W (false :: x))
  have hX_moved_zero (i : Fin (R x.length)) : X_moved (blockEmb (xB + x.length) hrW i) = false := by
    rw [← readBit_fin X_moved, blockEmb_apply_val,
      classicalRun_moveInputCodes h1xB (by omega) rfl, ite_eq_right (by omega)]
  have hglue_eq (r : Fin (R x.length) → Bool) :
      glue (blockEmb (xB + x.length) hrW) r X_moved =
        bppStageKet machine A R T (W := W) xB x r 0 := by
    refine funext_readBit fun p => ?_
    have hXm := classicalRun_moveInputCodes (W := W) h1xB (by omega) (x := x) rfl p
    by_cases hpW : p < W
    · rw [readBit_of_lt (glue _ _ _) hpW, readBit_of_lt _ hpW, glue_blockEmb_apply hrW]
      dsimp only [bppStageKet]
      by_cases hpr : xB + x.length ≤ p ∧ p < (xB + x.length) + R x.length
      · rw [dite_eq_left hpr, ite_eq_left (by omega),
          bppStageWord_getD machine A R T x r (Nat.zero_le _), ite_eq_right (by omega),
          ite_eq_left (by omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        rw [dite_eq_left (by omega), Option.getD_some]
        exact congrArg r (Fin.ext (by simp; omega))
      · rw [dite_eq_right hpr, ← readBit_of_lt X_moved hpW, hXm]
        by_cases hpx : xB ≤ p ∧ p < xB + x.length
        · rw [ite_eq_left hpx, ite_eq_left (by omega),
            bppStageWord_getD machine A R T x r (Nat.zero_le _), ite_eq_left (by omega)]
        · rw [ite_eq_right hpx]
          by_cases hpin : xB ≤ p ∧ p < xB + bppInW R T x.length
          · rw [ite_eq_left hpin, bppStageWord_getD machine A R T x r (Nat.zero_le _),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          · rw [ite_eq_right hpin]
    · rw [readBit_of_le _ (not_lt.mp hpW), readBit_of_le _ (not_lt.mp hpW)]
  have hstage0_inj :
      Function.Injective fun r : Fin (R x.length) → Bool =>
        bppStageKet machine A R T (W := W) xB x r 0 := by
    intro r₁ r₂ h
    have h' : glue (blockEmb (xB + x.length) hrW) r₁ X_moved =
        glue (blockEmb (xB + x.length) hrW) r₂ X_moved := by
      rw [hglue_eq r₁, hglue_eq r₂]
      exact h
    simpa only [glue_comp] using congrArg (· ∘ blockEmb (xB + x.length) hrW) h'
  have hv : Orthonormal ℂ fun r : Fin (R x.length) → Bool =>
      ket (bppStageKet machine A R T (W := W) xB x r 0) :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ hstage0_inj
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs_norm : ‖s ^ R x.length‖ ^ 2 = 1 / 2 ^ R x.length := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  have hacc_rew :
      ∀ (D : OracleCircuitDescription)
        (hD : D = bppReplayDesc R T gatesSum stepCircuits outCircuits 0 x.length),
        measureProb (Circuit.eval (OracleCircuit.toCircuit D.width
            (languageOracleTable A D.queryWidth D.responseWidth) D.instructions)
          (ket (inputState D.width (false :: x)))) (accepting D.width) =
        measureProb (Circuit.eval (OracleCircuit.toCircuit W H
            (bppReplayDesc R T gatesSum stepCircuits outCircuits 0 x.length).instructions)
          (ket (inputState W (false :: x)))) (accepting W) := by
    intro D hD
    subst hD
    rfl
  rw [F.languageAcceptProb_eq, F.languageRun_eq, hacc_rew _ (hF_desc 0 x.length)]
  dsimp only [bppReplayDesc]
  rw [OracleCircuit.toCircuit_append, Quantum.Circuit.eval_append,
    OracleCircuit.toCircuit_map_gateCode, Quantum.Circuit.ofCodes_append,
    Quantum.Circuit.eval_append,
    Quantum.Circuit.eval_ofCodes_ket (isClassical_moveInputCodes h1xB (by omega)),
    eval_hadamardCodes_ket hrW X_moved hX_moved_zero]
  simp_rw [hglue_eq]
  change measureProb (U _) _ = _
  rw [measureProb_map_sum_orthonormal U hv (fun _ => s ^ R x.length) (accepting W)
    (fun r => V (a, List.ofFn r) = true)
    (fun r hr => by rw [hU_ket, ite_eq_left hr])
    (fun r hr => by rw [hU_ket, ite_eq_right hr]), sum_const, nsmul_eq_mul, hs_norm]
  ring

/-- **`BPP^A ⊆ BQP^A`** [Bernstein and Vazirani][BernsteinVazirani1997]: a classical bounded-error
polynomial-time oracle machine is simulated exactly on every random coin string by a uniform family
of quantum oracle circuits. -/
theorem BPPWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : BPPWithOracle A enc ⊆ BQPWithOracle A enc := by
  classical
  rintro L ⟨p, V, hV, hL⟩
  obtain ⟨k, m, machine, q, hreplay⟩ := hV.exists_replayOutput
  let R : ℕ → ℕ := fun ℓ => p.eval ℓ
  let T : ℕ → ℕ := fun ℓ => q.eval (2 * ℓ + 1 + R ℓ)
  have hR_pt : ComputableInPolyTime R encUnary encUnary := by dsimp [R]; polytime
  have hT_pt : ComputableInPolyTime T encUnary encUnary := by dsimp [T]; polytime
  have hinW_pt : ComputableInPolyTime (bppInW R T) encUnary encUnary := by
    unfold bppInW; polytime
  obtain ⟨stepCircuits, hstepCode, hstepEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := fun ls : ℕ × ℕ => bppInW R T ls.1) (m := fun ls : ℕ × ℕ => T ls.1 + 1)
      (by unfold bppInW; polytime) (by polytime)
      (computableInPolyTime_bppStepFn machine hR_pt hT_pt)
  obtain ⟨outCircuits, houtCode, houtEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily
      (n := bppInW R T) (m := fun _ => 1) hinW_pt (.const 1)
      (computableInPolyTime_bppOutFn machine hR_pt hT_pt)
  let gatesSum : ℕ → ℕ := fun ℓ =>
    (((List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1).flatten).length +
      (outCircuits ℓ).code.1.length
  have hgatesSum_pt : ComputableInPolyTime gatesSum encUnary encUnary := by
    have hmap : ComputableInPolyTime
        (fun ℓ : ℕ => (List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1)
        encUnary (encList (encList encGate)) :=
      ComputableInPolyTime.mapWithInput (by polytime) hstepCode.fst'
    have hflat := (ComputableInPolyTime.flatten encGate).comp hmap
    have := houtCode.fst'
    dsimp [gatesSum]
    polytime
  have hstepLen (ℓ s : ℕ) (hs : s < T ℓ) : (stepCircuits (ℓ, s)).code.1.length ≤ gatesSum ℓ := by
    have hmem : (stepCircuits (ℓ, s)).code.1 ∈
        (List.range (T ℓ)).map fun s => (stepCircuits (ℓ, s)).code.1 :=
      List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩
    exact (length_le_length_flatten_of_mem hmem).trans (Nat.le_add_right _ _)
  have houtLen (ℓ : ℕ) : (outCircuits ℓ).code.1.length ≤ gatesSum ℓ := Nat.le_add_left _ _
  let F : UniformOracleCircuitFamily :=
    { description n ℓ := bppReplayDesc R T gatesSum stepCircuits outCircuits n ℓ
      computableInPolyTime_description :=
        computableInPolyTime_bppReplayDesc stepCircuits outCircuits hR_pt hT_pt hgatesSum_pt
          hstepCode houtCode
      wellFormed n ℓ := wellFormed_bppReplayDesc stepCircuits outCircuits hstepLen houtLen n ℓ }
  rw [mem_BQPWithOracle]
  refine ⟨F, fun a => ?_⟩
  have hprob_eq := eval_bppReplay_acceptProb_eq machine stepCircuits outCircuits F (fun _ _ => rfl)
    hstepEval houtEval hstepLen houtLen (fun a' r => by
      have hlen_ar : (encProd enc encBits (a', List.ofFn r)).length =
          2 * (enc a').length + 1 + R (enc a').length := by
        rw [length_encProd]
        dsimp only [encBits_apply]
        rw [List.length_ofFn]
      have hrep := hreplay (a', List.ofFn r)
      rw [hlen_ar] at hrep
      change (machine.replayOutput (encProd enc encBits (a', List.ofFn r))
        (machine.oracleReplies _ (T (enc a').length)
          (encProd enc encBits (a', List.ofFn r)))).headD false = V (a', List.ofFn r)
      rw [hrep]
      rfl) a
  rw [hprob_eq]
  have hpos : (0 : ℝ) < 2 ^ p.eval (enc a).length := by positivity
  refine ⟨fun ha => ?_, fun hna => ?_⟩
  · have hge := (hL a).1 ha
    rw [le_div_iff₀ hpos]
    cast_linarith
  · have hle := boundedErrorAt_false_iff.mp ((hL a).2 hna)
    dsimp only [acceptCount] at hle
    rw [div_le_iff₀ hpos]
    cast_linarith

/-- **`P^A ⊆ BQP^A`**: deterministic polynomial-time oracle computation embeds into bounded-error
quantum polynomial-time oracle computation via `P^A ⊆ BPP^A ⊆ BQP^A`. -/
theorem PWithOracle_subset_BQPWithOracle {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) : PWithOracle A enc ⊆ BQPWithOracle A enc :=
  (PWithOracle_subset_BPPWithOracle A enc).trans (BPPWithOracle_subset_BQPWithOracle A enc)

end Cslib.Complexity
