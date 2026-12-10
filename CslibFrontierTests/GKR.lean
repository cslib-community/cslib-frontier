/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Interactive.GKR.Verifier
meta import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
meta import CslibFrontier.Computability.Interactive.GKR.Uniform
meta import CslibFrontier.Computability.Interactive.GKR.WiringEvaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Equality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import Mathlib.Data.List.OfFn
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.NormNum.Prime

/-!
# GKR verifier, wiring delegation, and unbounded-depth circuit tests

Consolidated `module`-client executable and boundary witnesses for `Cslib.Interactive.GKR`:
* Executable table MLE evaluation (`evalTableMLEMod`) and wiring enumeration
  (`evalWiringByEnumeration`) including zero/composite moduli, short/long padding, and false
  `2 ^ 64` layer wraparound rejection.
* Exponential-width (`2 ^ 60` gates/layer, depth `65`), non-zero arithmetic, mixed add/mul
  subcube-clause, and small/zero-modulus boundary instances on `UniformGKRFamily`.
* Unbounded-depth Boolean-word GKR family (`GKRDepthTime`).
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.GKR

open Cslib Cslib.Interactive Cslib.Interactive.GKR Cslib.BitString Cslib.Complexity
  Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Wiring delegation away from the Boolean cube -/

section WiringDelegation

private def gates (_ : Unit) : LayeredCircuit where
  depth := 1
  width _ := 1
  gate _ a := if a 0 then .mul else .add
  left _ a := a
  right _ a := a

private def wiring (q : WiringQuery Unit) : Bool :=
  decide (q.outGate = [decide (q.gate = Gate.mul)] ∧
    q.leftGate = q.outGate ∧ q.rightGate = q.outGate)

private def query (g : Gate) (p : ℕ) : WiringMLEQuery Unit :=
  ⟨(), g, 0, p, [2], [3], [4]⟩

#guard evalWiringByEnumeration gates wiring (query .add 7) == 1
#guard evalWiringByEnumeration gates wiring (query .mul 7) == 3
#guard evalWiringByEnumeration gates wiring (query .mul 8) == 0
#guard evalWiringByEnumeration gates wiring (query .add 0) == 0
#guard evalWiringByEnumeration gates wiring { query .add 7 with w := [] } == 2

-- Zero modulus, out-of-range layer, and false `2^64` layer rejections.
example : ¬ (query .mul 0, 0) ∈ wiringValueLanguage gates ∧
    ¬ ({ query .add 7 with layer := 1 }, 1) ∈ wiringValueLanguage gates ∧
    ¬ (⟨(), 2 ^ 64, 7, [2], [3], [4], 0, 0, 0⟩ : LineEquation Unit).Correct gates := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [wiringValueLanguage, LineEquation.Correct, query, gates]

example (v : ℕ) :
    (⟨(), 0, 7, [2], [3], [4], v, 0, 0⟩ : LineEquation Unit).Correct gates ↔
      (v : ZMod 7) = 0 := by
  simp [LineEquation.Correct, LayeredCircuit.combine, gates]

private def deep (n : ℕ) : LayeredCircuit where
  depth := n
  width _ := 0
  gate i _ := if i = 0 then .add else .mul
  left _ a := a
  right _ a := a

private def deepWiring (q : WiringQuery ℕ) : Bool :=
  decide ((if q.layer = 0 then Gate.add else .mul) = q.gate)

open ComputableInLogSpace in
example : {q : LineEquation ℕ | q.Correct deep} ∈ PSPACE (encLineEquation ℕ encNat) ∧
    (⟨2 ^ 64 + 1, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep ∧
    ¬ (⟨2 ^ 64, 2 ^ 64, 7, [], [], [], 0, 0, 0⟩ : LineEquation ℕ).Correct deep := by
  have hfields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have hgate := fst' (snd' hfields)
  have hlayer := fst' (snd' (snd' hfields))
  have hlookup : ComputableInLogSpace deepWiring (encWiringQuery ℕ encUnary encNat) encBool := by
    unfold deepWiring
    simpa only [decide_eq_true_eq] using
      equal (ComputableInLogSpace.ite (equal hlayer (const 0)) (const Gate.add) (const Gate.mul))
        hgate
  refine ⟨lineEquation_mem_PSPACE_of_unaryWiring ComputableInPolyTime.id'
    (ComputableInPolyTime.const 0) hlookup ?_, ?_, ?_⟩
  · intro n g i _ a b c
    have hab : a = b := funext fun j => Fin.elim0 j
    have hac : a = c := funext fun j => Fin.elim0 j
    apply Bool.eq_iff_iff.mpr
    simp only [deepWiring, LayeredCircuit.isWiring, decide_eq_true_eq]
    exact ⟨fun hg => ⟨hg, hab, hac⟩, And.left⟩
  · simp [LineEquation.Correct, deep, LayeredCircuit.combine]
  · simp [LineEquation.Correct, deep]

end WiringDelegation

/-! ### 2. Polynomial-time GKR word verifier witnesses -/

section UniformVerifier

-- Short tables and coordinates are zero-padded. Extra entries are ignored.
run_cmd do
  let short := evalTableMLEMod 7 2 [5, 9, 13] [3]
  let long := evalTableMLEMod 7 2 [5, 9, 13, 81, 32] [10, 7, 95]
  unless short == 1 && long == 1 do
    throwError "expected both table representations to evaluate to 1"

example : evalTableMLEMod 0 0 [123] [] = 0 := by decide

private def expPS : PowerSumParams := ⟨1, 60, 4⟩

example : (powerSumCircuit expPS).width 1 = 60 ∧ minModulus (powerSumCircuit expPS) = 31068 := by
  decide

private theorem powerSumCircuit_value_zero_eq (P : PowerSumParams) {R : Type*} [CommRing R] :
    ∀ i : ℕ, (powerSumCircuit P).value (fun _ => (0 : R)) i = fun _ => 0
  | 0 => rfl
  | i + 1 => by
    funext a
    simp only [LayeredCircuit.value, LayeredCircuit.step, powerSumCircuit_value_zero_eq P i]
    cases (powerSumCircuit P).gate i a <;> simp

private def expZeroInst : Instance PowerSumParams where
  index := expPS
  modulus := 1000003
  input := []
  claimedOutput := [0]

private def expBadInst : Instance PowerSumParams where
  index := expPS
  modulus := 1000003
  input := []
  claimedOutput := [1]

private theorem expZeroInst_correct : expZeroInst.CorrectOutputFor powerSumGKRFamily.circuit := by
  rw [Instance.CorrectOutputFor]
  funext a
  have ha : a = fun j => j.elim0 := funext fun j => j.elim0
  subst ha
  have hzero : tableFn 1000003 ((powerSumCircuit expPS).width 0) [] = fun _ => 0 := by
    funext b
    simp [tableFn]
  change tableFn 1000003 0 [0] (fun j => j.elim0) =
    (powerSumCircuit expPS).output (tableFn 1000003 ((powerSumCircuit expPS).width 0) [])
      (fun j => j.elim0)
  rw [hzero, LayeredCircuit.output, powerSumCircuit_value_zero_eq]
  simp [tableFn, binaryValue]

private theorem expBadInst_incorrect : ¬ expBadInst.CorrectOutputFor powerSumGKRFamily.circuit := by
  intro h
  have hEval := congrFun h (fun j => j.elim0)
  have hzero : tableFn 1000003 ((powerSumCircuit expPS).width 0) [] = fun _ => 0 := by
    funext b
    simp [tableFn]
  change tableFn 1000003 0 [1] (fun j => j.elim0) =
    (powerSumCircuit expPS).output (tableFn 1000003 ((powerSumCircuit expPS).width 0) [])
      (fun j => j.elim0) at hEval
  rw [hzero, LayeredCircuit.output, powerSumCircuit_value_zero_eq] at hEval
  have h10 : (1 : ZMod 1000003) = 0 := by
    simpa [tableFn, binaryValue] using hEval
  revert h10
  decide

example :
    (∃ P : Cslib.Complexity.Prover Unit,
      Complexity.acceptProb (powerSumGKRFamily.verifier expZeroInst) P = 1) ∧
    (∀ P : Cslib.Complexity.Prover Unit,
      Complexity.acceptProb (powerSumGKRFamily.verifier expBadInst) P ≤ 10356 / 1000003) ∧
    (∃ V : PrimeInstance PowerSumParams → WordOracleComp Unit Bool,
      (∃ P, 1 ≤ acceptProb (V ⟨expZeroInst, by unfold expZeroInst; norm_num⟩) P) ∧
      ∀ P, acceptProb (V ⟨expBadInst, by unfold expBadInst; norm_num⟩) P ≤ 1 / 3) := by
  refine ⟨powerSumGKRFamily.acceptProb_verifier_complete expZeroInst
      (by unfold expZeroInst; norm_num) (by decide) expZeroInst_correct,
    fun P => ?_, ?_⟩
  · have h := powerSumGKRFamily.acceptProb_verifier_sound expBadInst
      (by unfold expBadInst; norm_num) expBadInst_incorrect P
    have hCost : layerCost (powerSumCircuit expPS) = 10356 := by decide
    simpa [expBadInst, powerSumGKRFamily, hCost] using h
  · obtain ⟨V, _, hV⟩ := exists_isInteractiveProof_uniform_primeInstance powerSumGKRFamily.uniform
    have h4 : 4 * layerCost (powerSumCircuit expPS) ≤ 1000003 := by decide
    exact ⟨V, hV.complete ⟨expZeroInst, by unfold expZeroInst; norm_num⟩ ⟨h4, expZeroInst_correct⟩,
      fun P => hV.sound ⟨expBadInst, by unfold expBadInst; norm_num⟩
        (fun h => expBadInst_incorrect h.2) P⟩

private def smallPS : PowerSumParams := ⟨1, 2, 1⟩

private def smallInst : Instance PowerSumParams where
  index := smallPS
  modulus := 1009
  input := [3, 5]
  claimedOutput := [272]

private def smallBadInst : Instance PowerSumParams where
  index := smallPS
  modulus := 1009
  input := [3, 5]
  claimedOutput := [273]

private theorem smallInst_correct : smallInst.CorrectOutputFor powerSumGKRFamily.circuit := by
  rw [Instance.CorrectOutputFor]
  funext a
  have ha : a = fun j => j.elim0 := funext fun j => j.elim0
  subst ha
  decide

private theorem smallBadInst_incorrect :
    ¬ smallBadInst.CorrectOutputFor powerSumGKRFamily.circuit := by
  intro h
  have hEval := congrFun h (fun j => j.elim0)
  revert hEval
  decide

example :
    (∃ P : Cslib.Complexity.Prover Unit,
      Complexity.acceptProb (powerSumGKRFamily.verifier smallInst) P = 1) ∧
    (∀ P : Cslib.Complexity.Prover Unit,
      Complexity.acceptProb (powerSumGKRFamily.verifier smallBadInst) P ≤ 31 / 1009) ∧
    powerSumGKRFamily.verifier { smallInst with modulus := 2 } = pure false ∧
    powerSumGKRFamily.verifier { smallInst with modulus := 0 } = pure false := by
  refine ⟨powerSumGKRFamily.acceptProb_verifier_complete smallInst (by unfold smallInst; norm_num)
      (by decide) smallInst_correct,
    fun P => ?_,
    powerSumGKRFamily.verifier_of_lt_minModulus (by decide),
    powerSumGKRFamily.verifier_of_lt_minModulus (by decide)⟩
  have h := powerSumGKRFamily.acceptProb_verifier_sound smallBadInst
    (by unfold smallBadInst; norm_num) smallBadInst_incorrect P
  have hCost : layerCost (powerSumCircuit smallPS) = 31 := by decide
  simpa [smallBadInst, powerSumGKRFamily, hCost] using h

private def encUnitIdx : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private def mixedWidth (i : ℕ) : ℕ := if i = 0 then 2 else 1

private def mixedClauses : List WiringClause :=
  [ ⟨.add, [some false], [.var 0 false, .const false], [.var 0 false, .const true]⟩,
    ⟨.mul, [some true], [.var 0 false, .const false], [.var 0 false, .const true]⟩ ]

private def mixedCircuit : LayeredCircuit :=
  LayeredCircuit.ofClauses 1 mixedWidth (fun _ => mixedClauses)

private theorem fin_mixed_cases (a : Fin (mixedCircuit.width (0 + 1)) → Bool) :
    a = (fun _ => false) ∨ a = (fun _ => true) := by
  have hw : mixedCircuit.width (0 + 1) = 1 := rfl
  cases h : a ⟨0, by omega⟩
  · exact Or.inl (funext fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, h])
  · exact Or.inr (funext fun j => by
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj, h])

private theorem mixedClauses_partition (i : ℕ) :
    ClausesPartition (mixedWidth (i + 1)) mixedClauses := by
  have hw : mixedWidth (i + 1) = 1 := ite_eq_right (Nat.succ_ne_zero i)
  rw [hw]
  intro a
  rcases fin_mixed_cases a with rfl | rfl <;> decide

private theorem isLogSpaceUniform_mixedCircuit :
    LayeredCircuit.IsLogSpaceUniform encUnitIdx (fun _ => mixedCircuit) := by
  have hDepth : ComputableInLogSpace (fun _ : Unit => mixedCircuit.depth) encUnitIdx encUnary :=
    ComputableInLogSpace.const 1
  have hWidth : ComputableInLogSpace (fun q : Unit × ℕ => mixedCircuit.width q.2)
      (encProd encUnitIdx encUnary) encUnary :=
    (ComputableInLogSpace.ite_decide
      (ComputableInLogSpace.unaryLeConst 0 (ComputableInLogSpace.snd encUnitIdx encUnary))
      (ComputableInLogSpace.const 2) (ComputableInLogSpace.const 1)).congr_fun fun q => by
        simp [mixedCircuit, LayeredCircuit.ofClauses, mixedWidth]
  have hGqFields : ComputableInLogSpace
      (fun q : GateQuery Unit => (q.index, q.layer, q.outGate))
      (encGateQuery Unit encUnitIdx) (encGateQueryFields Unit encUnitIdx) :=
    ComputableInLogSpace.of_eq (encGateQuery_apply Unit encUnitIdx)
  have hqA : ComputableInLogSpace GateQuery.outGate (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.snd' (ComputableInLogSpace.snd' hGqFields)
  let gateAt : GateQuery Unit → Gate := fun q => if q.outGate.headD false then .mul else .add
  let leftAt : GateQuery Unit → List Bool := fun q => q.outGate.take 1 ++ [false]
  let rightAt : GateQuery Unit → List Bool := fun q => q.outGate.take 1 ++ [true]
  have hHead : ComputableInLogSpace (fun q : GateQuery Unit => q.outGate.headD false)
      (encGateQuery Unit encUnitIdx) encBool :=
    (ComputableInLogSpace.bitsHeadD false).comp' hqA
  have hGateAt : ComputableInLogSpace gateAt (encGateQuery Unit encUnitIdx) encGate :=
    ComputableInLogSpace.ite hHead (ComputableInLogSpace.const Gate.mul)
      (ComputableInLogSpace.const Gate.add)
  have hTake : ComputableInLogSpace (fun q : GateQuery Unit => q.outGate.take 1)
      (encGateQuery Unit encUnitIdx) encBits :=
    (ComputableInLogSpace.of_take_one fun _ => rfl).comp hqA
  have hLeftAt : ComputableInLogSpace leftAt (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.bitsAppend hTake (ComputableInLogSpace.const [false])
  have hRightAt : ComputableInLogSpace rightAt (encGateQuery Unit encUnitIdx) encBits :=
    ComputableInLogSpace.bitsAppend hTake (ComputableInLogSpace.const [true])
  refine LayeredCircuit.IsLogSpaceUniform.of_neighbours hDepth hWidth hGateAt hLeftAt hRightAt
    (fun u i hi a => ?_) (fun u i hi a => ?_) (fun u i hi a => ?_)
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide
  · cases u
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    rcases fin_mixed_cases a with rfl | rfl <;> decide

private def mixedGKRFamily : UniformGKRFamily Unit encUnitIdx where
  circuit := fun _ => mixedCircuit
  evalWiring := fun q => evalClausesMod q.modulus (mixedWidth (q.layer + 1)) (mixedWidth q.layer)
    q.gate mixedClauses q.z q.y q.w
  uniform := isLogSpaceUniform_mixedCircuit
  wiringMLE :=
    hasPolyTimeWiringMLE_ofClauses
      isLogSpaceUniform_mixedCircuit.width_polyTime
      (ComputableInLogSpace.const mixedClauses).computableInPolyTime
      (fun _ i _ => mixedClauses_partition i)

private def mixedGoodInst : Instance Unit := ⟨(), 101, [3, 5, 7, 11], [8, 77]⟩
private def mixedBadInst : Instance Unit := ⟨(), 101, [3, 5, 7, 11], [8, 78]⟩

example :
    mixedGoodInst.CorrectOutputFor mixedGKRFamily.circuit ∧
    ¬ mixedBadInst.CorrectOutputFor mixedGKRFamily.circuit := by
  refine ⟨?_, ?_⟩
  · rw [Instance.CorrectOutputFor]
    funext a
    change tableFn 101 (mixedCircuit.width (0 + 1)) [8, 77] a =
      mixedCircuit.output (tableFn 101 (mixedCircuit.width 0) [3, 5, 7, 11]) a
    rcases fin_mixed_cases a with rfl | rfl <;> decide
  · intro h
    have hEval := congrFun h (fun _ => true)
    revert hEval
    decide

end UniformVerifier

/-! ### 3. Unbounded-depth Boolean-word GKR family -/

section DepthTime

private def depthCircuit (n : ℕ) : LayeredCircuit where
  depth := n + 1
  width i := if i = 0 then n.size else 0
  gate _ _ := .mul
  left _ _ _ := false
  right _ _ _ := false

private def depthWiring (q : WiringQuery ℕ) : Bool :=
  decide (Gate.mul = q.gate) && (q.leftGate.all (!·) && q.rightGate.all (!·))

open ComputableInLogSpace in
private theorem depthWiring_space :
    ComputableInLogSpace depthWiring (encWiringQuery ℕ encUnary encNat) encBool := by
  have fields : ComputableInLogSpace
      (fun q : WiringQuery ℕ => (q.index, q.gate, q.layer, q.outGate, q.leftGate, q.rightGate))
      (encWiringQuery ℕ encUnary encNat) (encWiringQueryFields ℕ encUnary encNat) :=
    of_eq (encWiringQuery_apply ℕ encUnary encNat)
  have labels := snd' (snd' (snd' (snd' fields)))
  exact bool_and (equal (const Gate.mul) (fst' (snd' fields)))
    (bool_and ((bitsAll (!·)).comp (fst' labels)) ((bitsAll (!·)).comp (snd' labels)))

private theorem depthWiring_correct (n : ℕ) (g : Gate) (i : ℕ) (_ : i < (depthCircuit n).depth)
    (a : Fin ((depthCircuit n).width (i + 1)) → Bool)
    (b c : Fin ((depthCircuit n).width i) → Bool) :
    depthWiring ⟨n, g, i, List.ofFn a, List.ofFn b, List.ofFn c⟩ =
      (depthCircuit n).isWiring g i a b c := by
  have bits {k : ℕ} (f : Fin k → Bool) :
      (List.ofFn f).all (!·) = decide ((fun _ => false) = f) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      funext i
      have ha := h (f i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      cases hb : f i <;> simp_all
    · rintro rfl v hv
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hv
      rfl
  apply Bool.eq_iff_iff.mpr
  simp only [depthWiring, LayeredCircuit.isWiring, Bool.and_eq_true, decide_eq_true_eq]
  rw [bits b, bits c]
  simp only [decide_eq_true_eq]
  rfl

private def depthSize (n : ℕ) : ℕ := n + 1 + 2 ^ n.size

private noncomputable def depthPrime (n : ℕ) : ℕ :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose

private theorem depthPrime_range (n : ℕ) : (depthPrime n).Prime ∧ 100 * (n + 1) < depthPrime n ∧
    depthPrime n ≤ 2 * (100 * (n + 1)) :=
  (Nat.exists_prime_lt_and_le_two_mul (100 * (n + 1)) (by omega)).choose_spec

private theorem true_first_correct (p : ℕ) (suffix : List Bool) :
    (Instance.ofBooleanWord p (true :: suffix)).CorrectOutputFor depthCircuit := by
  let n := (true :: suffix).length
  let x := tableFn p ((depthCircuit n).width 0) ((true :: suffix).map Bool.toNat)
  have hinput : x (fun _ => false) = 1 := by
    simp [x, tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]
  have hvalue (k : ℕ) : (depthCircuit n).value x k (fun _ => false) = 1 := by
    induction k with
    | zero => exact hinput
    | succ k ih =>
      change (depthCircuit n).value x k (fun _ => false) *
        (depthCircuit n).value x k (fun _ => false) = 1
      rw [ih, one_mul]
  change tableFn p ((depthCircuit n).width (depthCircuit n).depth) [1] = (depthCircuit n).output x
  funext label
  have hlabel : label = fun _ => false := funext fun i => Fin.elim0 i
  rw [hlabel, LayeredCircuit.output, hvalue]
  simp [tableFn, List.ofFn_const, BitString.binaryValue_replicate_false]

example :
    ∃ (check : LineEquation ℕ → WordOracleComp Unit Bool) (t : Instance ℕ → ℕ)
      (Q : ℕ → ℕ),
    ComputesOracleInTimeOn (encInstance ℕ encNat) encBool t
      (verifierWithLineCheck depthCircuit check) ∧
    PolynomiallyBounded Q ∧
    ∀ w : List Bool, let n := w.length
      t (Instance.ofBooleanWord (depthPrime n) w) ≤ (2 * n + 2) * Q (depthSize n).log2 ∧
        (depthPrime n).Prime ∧ minModulus (depthCircuit n) ≤ depthPrime n ∧
        (∀ suffix, w = true :: suffix → ∃ P,
          acceptProb (verifierWithLineCheck depthCircuit check
            (Instance.ofBooleanWord (depthPrime n) w)) P = 1) := by
  open ComputableInPolyTime in
  have hd : ComputableInPolyTime (fun n => (depthCircuit n).depth) encNat encNat :=
    binary_add' id' (const 1)
  have hw : ComputableInPolyTime (fun q : ℕ × ℕ => (depthCircuit q.1).width q.2)
      (encProd encNat encNat) encUnary :=
    ite_decide (decide_eq' (snd _ _) (const 0)) (binary_size.comp (fst _ _)) (const 0)
  have hfield : PolyBounded depthSize depthPrime := PolyBounded.of_forall_le 200 1 fun n => by
    have h := (depthPrime_range n).2.2
    simp only [depthSize, pow_one]
    have := Nat.zero_le (2 ^ n.size)
    omega
  obtain ⟨check, t, Q, machine, hQ, htime, hcomplete, _⟩ :=
    exists_time_uniformVerifier_of_paddedWiring
    depthCircuit hd hw (by intros; simp [depthCircuit]) depthWiring_space depthWiring_correct
    depthSize depthPrime
    (by intro n; exact (Nat.le_succ n).trans (Nat.le_add_right _ _))
    (by intro n; simp [depthCircuit, depthSize]) hfield
  have hmin (n : ℕ) : minModulus (depthCircuit n) ≤ depthPrime n := by
    have hbudget : minModulus (depthCircuit n) = 3 * (1 + 5 * n.size) := by
      simp [minModulus, layerCost, depthCircuit, List.range_succ_eq_map, Function.comp_def]
    change minModulus (depthCircuit n) ≤ depthPrime n
    rw [hbudget]
    have h := (depthPrime_range n).2.1
    have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  refine ⟨check, t, Q, machine, hQ, fun w => ⟨?_, (depthPrime_range _).1, hmin _, ?_⟩⟩
  · simpa only [depthCircuit, Nat.mul_two, Nat.two_mul, Nat.add_assoc] using htime w
  · rintro suffix rfl
    exact hcomplete _ (depthPrime_range _).1 (hmin _) (true_first_correct _ suffix)

end DepthTime

end CslibFrontierTests.GKR
