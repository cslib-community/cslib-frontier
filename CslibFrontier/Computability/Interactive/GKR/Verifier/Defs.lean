/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Interactive.GKR.DelegatedLine
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Interactive.GKR.WordRounds
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Core definitions and support invariants for word GKR verifiers

Defines the GKR verifier input instance (`Instance`, `encInstance`), soundness budgets
(`layerCost`, `minModulus`), the delegated word verifier (`verifierWithLineCheck`), and shared
internal layer-descent state and support/encoding lemmas under `Cslib.Interactive.GKR.Verifier`.
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.ProbComp Cslib.Probability Cslib.Complexity
  Turing.MultiTapeTM Spec
open Sumcheck (WordState)
open Polynomial (evalCoeffListMod)

/-! ### Public instances and soundness budgets -/

/-- Input instance for verifying `C index` over `ZMod modulus`: the circuit index, binary
field modulus `p`, input values `input`, and claimed output values `claimedOutput`. -/
structure Instance (I : Type) where
  /-- Circuit family index. -/
  index : I
  /-- Field modulus `p` (encoded in binary `encNat`). -/
  modulus : ℕ
  /-- Input gate values ordered by big-endian bit label (`vals[binaryValue a]`), padded with `0`. -/
  input : List ℕ
  /-- Claimed output gate values ordered by big-endian bit label, padded with `0`. -/
  claimedOutput : List ℕ

/-- Tuple encoding of `Instance I` keeping `modulus`, `input`, and `claimedOutput` in binary. -/
enc_structure encInstance (I : Type) (encI : I ↪ List Bool) : Instance I where
  index : encI, modulus : encNat, input : encNatList, claimedOutput : encNatList

/-- Bit length of an instance with the input table removed. It includes the framed family
index, binary field modulus and claimed output supplied to the interactive loop. -/
@[expose]
def Instance.controlLength {I : Type} (encI : I ↪ List Bool) (a : Instance I) : ℕ :=
  2 * ((encI a.index).length + (encNat a.modulus).length) + (encNatList a.claimedOutput).length + 3

/-- The represented output table equals the circuit evaluation on the represented input table. -/
@[expose]
def Instance.CorrectOutputFor {I : Type} (circuit : I → LayeredCircuit)
    (inst : Instance I) : Prop :=
  let C := circuit inst.index
  tableFn inst.modulus (C.width C.depth) inst.claimedOutput =
    C.output (tableFn inst.modulus (C.width 0) inst.input)

/-- The Boolean input and the one-hot target output of the padded arithmetic circuit. -/
@[expose]
def Instance.ofBooleanWord (p : ℕ) (word : List Bool) : Instance ℕ :=
  ⟨word.length, p, word.map Bool.toNat, [1]⟩

/-- Total soundness numerator `1 + width depth + ∑ i < depth, 5 * width i` (including `1` for
fair-coin modular sampling approximation error `≤ 1 / p`). -/
@[expose]
def layerCost (C : LayeredCircuit) : ℕ :=
  1 + C.width C.depth + ((List.range C.depth).map fun i => 5 * C.width i).sum

/-- The modulus threshold `3 * layerCost C` bounds the term `layerCost / modulus` by `1 / 3`.
Delegated line checks contribute up to a further `1 / 100` in
`acceptProb_verifierWithLineCheck_sound`. -/
@[expose]
def minModulus (C : LayeredCircuit) : ℕ :=
  3 * layerCost C

/-! ### Internal layer state, verifier helpers, and `simp`/`grind` API -/

namespace Verifier

/-- Stripping `input` leaves `controlLength` bits. -/
@[scoped grind =]
theorem length_encInstance_strip_eq {I : Type} (encI : I ↪ List Bool) (a : Instance I) :
    (encInstance I encI { a with input := [] }).length = a.controlLength encI := by
  enc_len [encInstance_apply, encInstanceFields, Instance.controlLength]

/-- Full encoded length of `Instance I` decomposes into `controlLength + 2 * |encNatList input|`. -/
@[scoped grind =]
theorem length_encInstance_eq_controlLength {I : Type} (encI : I ↪ List Bool) (a : Instance I) :
    (encInstance I encI a).length = a.controlLength encI + 2 * (encNatList a.input).length := by
  enc_len [encInstance_apply, encInstanceFields, Instance.controlLength]

/-- Unfolding equation for `minModulus` available to `grind`. -/
@[scoped grind =]
theorem minModulus_def (C : LayeredCircuit) : minModulus C = 3 * layerCost C := rfl

/-- `layerCost C` is at least `1`. -/
theorem one_le_layerCost (C : LayeredCircuit) : 1 ≤ layerCost C := by
  unfold layerCost
  omega

scoped grind_pattern one_le_layerCost => layerCost C

/-- Total scalar challenges drawn across the GKR protocol on `C`. -/
@[expose]
def challengeCount (C : LayeredCircuit) : ℕ :=
  C.width C.depth + ((List.range C.depth).map fun i => 2 * C.width i + 1).sum

/-- Modular table evaluation agrees with `v % p` iff the MLE agrees in `ZMod p`. -/
theorem evalTableMLEMod_eq_mod_iff (p k : ℕ) [NeZero p] (xs r : List ℕ) (v : ℕ) :
    evalTableMLEMod p k xs r = v % p ↔
      eval (vecOfList p k r) (multilinearExtension (tableFn p k xs)) = (v : ZMod p) := by
  rw [← natCast_evalTableMLEMod]
  refine ⟨fun h => by rw [h, ZMod.natCast_mod], fun h => ?_⟩
  have hlt := evalTableMLEMod_lt (Nat.pos_of_ne_zero (NeZero.ne p)) k xs r
  exact (Nat.mod_eq_of_lt hlt).symm.trans ((ZMod.natCast_eq_natCast_iff' _ _ _).mp h)

/-- Binary length of `evalTableMLEMod` is at most `(encNat p).length + 1`. -/
theorem evalTableMLEMod_size_le {p k : ℕ} {vals r : List ℕ} :
    (encNat (evalTableMLEMod p k vals r)).length ≤ (encNat p).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [evalTableMLEMod]
  · exact (Nat.size_le_size (evalTableMLEMod_lt hp k vals r).le).trans (Nat.le_succ _)

scoped grind_pattern evalTableMLEMod_size_le => (encNat (evalTableMLEMod p k vals r)).length

/-- Base-2 logarithm of `n` is bounded by `(encNat n).length`. -/
theorem log2_le_length_encNat (n : ℕ) : n.log2 ≤ (encNat n).length := by
  simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.log2_le_size n

scoped grind_pattern log2_le_length_encNat => n.log2

/-- Encoding a Boolean word as a `List ℕ` uses at most `3 * w.length` bits. -/
theorem length_encNatList_map_boolToNat (w : List Bool) :
    (encNatList (w.map Bool.toNat)).length ≤ 3 * w.length := by
  simpa [Nat.mul_comm] using length_encList_le encNat (w.map Bool.toNat) (b := 1) fun v hv => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    cases b <;> decide

scoped grind_pattern length_encNatList_map_boolToNat => (encNatList (w.map Bool.toNat)).length

/-- State tracked across the layer-by-layer GKR descent (`depth` down to `0`). -/
structure LayerState where
  /-- Number of layers still to descend. -/
  remaining : ℕ
  /-- Claimed evaluation point at layer `remaining`. -/
  point : List ℕ
  /-- Claimed value `W̃_{remaining}(point) mod p`. -/
  value : ℕ
  /-- Accumulated check bit across completed rounds. -/
  ok : Bool

/-- Encode `LayerState` with `digits` for `remaining` and binary for `point`/`value`. -/
enc_structure encLayerState (digits : ℕ ↪ List Bool) : LayerState where
  remaining : digits, point : encNatList, value : encNat, ok : encBool

/-- Read the line polynomial, draw the line challenge, and invoke the delegated checker `check`. -/
@[expose]
noncomputable def lineStepExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) (sc : WordState) : FunctionOracleComp Unit LayerState := do
  let i := st.remaining - 1
  let kIn := (C inst.index).width i
  let y := sc.challenges.take kIn
  let w := (sc.challenges.drop kIn).take kIn
  let raw ← List.take (polyLimit inst.modulus kIn) <$> ProbOracleComp.query ((), [])
  let t ← ProbOracleComp.sample (sampleModNat coinWidth inst.modulus)
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat t)
  let rs := decodeResidues inst.modulus kIn raw
  (fun lineOk => ⟨i, lineMod inst.modulus kIn y w t,
      evalCoeffListMod inst.modulus t rs, sc.ok && lineOk⟩) <$>
    check ⟨inst.index, i, inst.modulus, st.point, y, w, sc.claim,
      evalCoeffListMod inst.modulus 0 rs, evalCoeffListMod inst.modulus 1 rs⟩

/-- Run sumcheck and its line step to descend one layer. -/
@[expose]
noncomputable def layerExecWith {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (coinWidth : ℕ)
    (st : LayerState) : FunctionOracleComp Unit LayerState := do
  let sc ← OracleComp.iterate (2 * (C inst.index).width (st.remaining - 1))
    (sumcheckStep inst.modulus coinWidth) ⟨[], st.value, st.ok⟩
  lineStepExecWith C check inst coinWidth st sc

/-- Sample the output challenge vector and evaluate the claimed output table's MLE. -/
@[expose]
noncomputable def outputPrefix (C : LayeredCircuit) (p cw : ℕ)
    (claimedOutput : List ℕ) : FunctionOracleComp Unit LayerState := do
  let r ← ProbOracleComp.sample (OracleComp.replicate (C.width C.depth) (sampleModNat cw p))
  let _ ← List.take 0 <$> ProbOracleComp.query ((), encNatList r)
  pure ⟨C.depth, r, evalTableMLEMod p (C.width C.depth) claimedOutput r, true⟩

/-- Guard the modulus, sample the output challenge, iterate all layers, and apply `finish`. -/
@[expose]
noncomputable def runLayers {I α : Type} (circuit : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (rejected : α) (finish : LayerState → α) : FunctionOracleComp Unit α :=
  let C := circuit inst.index
  let cw := coinBits inst.modulus (challengeCount C)
  if decide (minModulus C ≤ inst.modulus) then do
    let init ← outputPrefix C inst.modulus cw inst.claimedOutput
    finish <$> OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init
  else
    pure rejected

/-- Terminal input-layer evaluation claim produced before scanning the input table. -/
structure InputTableClaim where
  /-- Input-layer evaluation point, modulus, and address width. -/
  evaluation : TablePoint
  /-- Accumulated acceptance bit from the interactive rounds. -/
  ok : Bool
  /-- Claimed reduced value modulo `evaluation.modulus`. -/
  value : ℕ

/-- Tuple encoding of `InputTableClaim`. -/
enc_structure encInputTableClaim : InputTableClaim where
  evaluation : encTablePoint, ok : encBool, value : encNat

/-- Check an `InputTableClaim` against an input table `xs`. -/
@[expose]
def InputTableClaim.accepts (q : InputTableClaim) (xs : List ℕ) : Bool :=
  q.ok && decide (evalTableMLEMod q.evaluation.modulus q.evaluation.width xs q.evaluation.point =
    q.value)

/-- An `InputTableClaim` with `ok = false` always rejects. -/
@[simp, scoped grind =]
theorem InputTableClaim.accepts_false (e : TablePoint) (v : ℕ) (xs : List ℕ) :
    (⟨e, false, v⟩ : InputTableClaim).accepts xs = false := rfl

/-- Run the interactive GKR layers and emit the terminal `InputTableClaim`. -/
@[expose]
noncomputable def finalInputClaim {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit InputTableClaim :=
  runLayers circuit check inst ⟨⟨0, 0, []⟩, false, 0⟩ fun final =>
    ⟨⟨inst.modulus, (circuit inst.index).width 0, final.point⟩, final.ok,
      final.value % inst.modulus⟩

/-- Replacing `inst.input` leaves `finalInputClaim` unchanged. -/
@[simp, scoped grind =]
theorem finalInputClaim_with_input {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) (xs : List ℕ) :
    finalInputClaim C check { inst with input := xs } = finalInputClaim C check inst := by
  have hstep : layerExecWith C check { inst with input := xs } = layerExecWith C check inst := by
    funext cw st
    simp only [layerExecWith, lineStepExecWith]
  simp only [finalInputClaim, runLayers, hstep]

end Verifier

open Cslib.Interactive.GKR.Verifier

/-- The GKR sumcheck and line reductions use `check` for each wiring-dependent endpoint
equation. For log-space-uniform wiring and an oracle-PPT `check`,
`exists_time_verifierWithLineCheck` gives a machine implementing this specification. -/
noncomputable def verifierWithLineCheck {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) : FunctionOracleComp Unit Bool :=
  runLayers circuit check inst false fun final =>
    final.ok && decide (evalTableMLEMod inst.modulus ((circuit inst.index).width 0) inst.input
      final.point = final.value % inst.modulus)

/-- `verifierWithLineCheck` rejects immediately whenever `inst.modulus` is below
`minModulus (circuit inst.index)`. -/
theorem verifierWithLineCheck_of_lt_minModulus {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    {inst : Instance I} (hlt : inst.modulus < minModulus (circuit inst.index)) :
    verifierWithLineCheck circuit check inst = pure false := by
  simp [verifierWithLineCheck, runLayers, not_le.mpr hlt]

namespace Verifier

/-- Unfolding `verifierWithLineCheck` when `inst.modulus` meets `minModulus`. -/
theorem verifierWithLineCheck_of_le_minModulus {I : Type}
    (circuit : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    {inst : Instance I} (hmin : minModulus (circuit inst.index) ≤ inst.modulus) :
    let C := circuit inst.index
    let cw := coinBits inst.modulus (challengeCount C)
    verifierWithLineCheck circuit check inst = (do
      let init ← outputPrefix C inst.modulus cw inst.claimedOutput
      (fun final => final.ok && decide (evalTableMLEMod inst.modulus (C.width 0) inst.input
        final.point = final.value % inst.modulus)) <$>
        OracleComp.iterate C.depth (layerExecWith circuit check inst cw) init) := by
  simp only [verifierWithLineCheck, runLayers, decide_eq_true hmin, ↓reduceIte]

/-- `verifierWithLineCheck` factors through `finalInputClaim` on the stripped instance. -/
theorem verifierWithLineCheck_eq_finalInputClaim {I : Type}
    (C : I → LayeredCircuit) (check : LineEquation I → FunctionOracleComp Unit Bool)
    (inst : Instance I) :
    verifierWithLineCheck C check inst =
      (fun q => InputTableClaim.accepts q inst.input) <$>
        finalInputClaim C check { inst with input := [] } := by
  simp only [verifierWithLineCheck, runLayers, finalInputClaim]
  split
  · simp only [map_eq_pure_bind, bind_assoc, pure_bind, InputTableClaim.accepts]
    rfl
  · rfl

/-- Prefixed-input specialization factoring `verifierWithLineCheck` through `finalInputClaim`. -/
theorem verifierWithLineCheck_prefixed_eq_map_finalInputClaim (C : ℕ → LayeredCircuit)
    (check : LineEquation ℕ → FunctionOracleComp Unit Bool) (prefixInput : ℕ → List ℕ)
    (inst : Instance ℕ) (w : List Bool) :
    verifierWithLineCheck C check
        { inst with input := prefixInput inst.modulus ++ w.map Bool.toNat } =
      (fun q => q.accepts (prefixInput q.evaluation.modulus ++ w.map Bool.toNat)) <$>
        finalInputClaim C check inst := by
  rw [verifierWithLineCheck_eq_finalInputClaim]
  simp only [finalInputClaim_with_input]
  simp only [finalInputClaim, runLayers]
  split
  · simp only [map_bind, Functor.map_map]
  · simp

/-- Support invariants for a single `layerExecWith` step: decremented `remaining`, point length,
and bit-length bounds on point entries and value. -/
theorem layerExecWith_support_bounds {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (a : Instance I) (cw : ℕ)
    (st next : LayerState) (h : next ∈ OracleComp.support (layerExecWith C check a cw st)) :
    next.remaining = st.remaining - 1 ∧
      next.point.length = (C a.index).width next.remaining ∧
      (∀ v ∈ next.point, (encNat v).length ≤ (encNat a.modulus).length) ∧
      (encNat next.value).length ≤ (encNat a.modulus).length + 1 := by
  dsimp only [layerExecWith, lineStepExecWith] at h
  supp_cases h with ⟨sc, -, raw, -, t, -, _, -, _, -, rfl⟩
  refine ⟨rfl, length_lineMod .., fun v hv => ?_, evalCoeffListMod_size_le⟩
  rcases Nat.eq_zero_or_pos a.modulus with hzero | hpos
  · simp only [lineMod, hzero, ↓reduceIte, List.mem_replicate] at hv
    exact hv.2 ▸ Nat.zero_le _
  · exact length_encNat_mono (mem_lineMod_lt hpos _ _ _ v hv).le

/-- Every state in the support of `outputPrefix` starts at `remaining = C.depth`. -/
theorem remaining_of_mem_outputPrefix (C : LayeredCircuit) (p cw : ℕ) (vals : List ℕ)
    (init : LayerState) (hinit : init ∈ OracleComp.support (outputPrefix C p cw vals)) :
    init.remaining = C.depth := by
  dsimp only [outputPrefix] at hinit
  supp_cases hinit with ⟨_, -, _, -, rfl⟩
  rfl

/-- Width and modulus bounds on any `InputTableClaim` emitted by `finalInputClaim`. -/
theorem finalInputClaim_parameters {I : Type} (C : I → LayeredCircuit)
    (check : LineEquation I → FunctionOracleComp Unit Bool) (inst : Instance I)
    (q : InputTableClaim) (hq : q ∈ OracleComp.support (finalInputClaim C check inst)) :
    q.evaluation.width ≤ (C inst.index).width 0 ∧ q.evaluation.modulus ≤ inst.modulus := by
  dsimp only [finalInputClaim, runLayers] at hq
  split at hq
  · supp_cases hq with ⟨_, -, _, -, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hq
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Every sample drawn from `sampleModNat cw p` is strictly less than `p` when `0 < p`. -/
theorem support_sampleModNat_lt {p cw t : ℕ} (hp : 0 < p)
    (ht : t ∈ (ProbComp.eval (sampleModNat cw p)).support) : t < p := by
  rw [sampleModNat, ProbComp.eval_map, PMF.mem_support_map_iff] at ht
  obtain ⟨x, _, rfl⟩ := ht
  exact Nat.mod_lt _ hp

/-- Every vector drawn from `replicate k (sampleModNat cw p)` has length `k` and entries `< p`. -/
theorem support_replicate_sampleModNat {p cw : ℕ} (hp : 0 < p) :
    ∀ k r, r ∈ (ProbComp.eval (OracleComp.replicate k (sampleModNat cw p))).support →
      r.length = k ∧ ∀ v ∈ r, v < p
  | 0, r, hr => by
    simp only [OracleComp.replicate_zero, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    simp
  | k + 1, r, hr => by
    rw [OracleComp.replicate_succ] at hr
    supp_cases hr with ⟨v, hv, rs, hrs, rfl⟩
    obtain ⟨hlen, hmem⟩ := support_replicate_sampleModNat hp k rs hrs
    exact ⟨by simp [hlen], List.forall_mem_cons.mpr ⟨support_sampleModNat_lt hp hv, hmem⟩⟩

end Verifier

end Cslib.Interactive.GKR
