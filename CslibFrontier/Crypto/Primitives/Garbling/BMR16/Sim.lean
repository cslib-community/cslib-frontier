/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.BMR16.CCR
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Strict-PPT simulator and dyadic sampling bounds for BMR16

This module defines the uniform strict PPT word-level BMR16 simulator (`simWord`,
`isPPTOn_simWord`), proves strict PPT certificates for the dyadic residue samplers
(`isPPTOn_sampleModNat_unary`, `isPPTOn_sampleLabelWord`, `isPPTOn_sampleInputLabels`,
`isPPTOn_sampleSimTables`), and establishes `CloseTo` statistical-distance bounds connecting the
dyadic word samplers (`garbleWord`, `simWord`, `sampleInputLabels`) to the exact uniform typed
experiments (`BMR16.garble`, `BMR16.simulate`).

## Main definitions

* `Cslib.Crypto.Garbling.BMR16.BMRSimInput`, `Cslib.Crypto.Garbling.BMR16.encBMRSimInput`:
  word-level simulator input `(shape, output)`.
* `Cslib.Crypto.Garbling.BMR16.sampleSimTables`, `Cslib.Crypto.Garbling.BMR16.simWord`: uniform
  strict PPT word-level BMR16 simulator.
* `Cslib.Crypto.Garbling.BMR16.sampleTypedLabel`,
  `Cslib.Crypto.Garbling.BMR16.sampleTypedInputLabels`: typed wrappers for dyadic label sampling.
* `Cslib.Crypto.Garbling.BMR16.inputLabelSampleCount`,
  `Cslib.Crypto.Garbling.BMR16.offsetSampleCount`,
  `Cslib.Crypto.Garbling.BMR16.simTablesSampleCount`: exact modular-sample counts.

## Main results

* `Cslib.Crypto.Garbling.BMR16.isPPTOn_sampleModNat_unary`,
  `Cslib.Crypto.Garbling.BMR16.isPPTOn_sampleLabelWord`,
  `Cslib.Crypto.Garbling.BMR16.isPPTOn_sampleInputLabels`,
  `Cslib.Crypto.Garbling.BMR16.isPPTOn_sampleSimTables`,
  `Cslib.Crypto.Garbling.BMR16.isPPTOn_simWord`: uniform strict PPT certificates.
* `Cslib.Crypto.Garbling.BMR16.closeTo_sampleTypedInputLabels`,
  `Cslib.Crypto.Garbling.BMR16.closeTo_sampleTypedOffsets`,
  `Cslib.Crypto.Garbling.BMR16.closeTo_garbleWord_garble`,
  `Cslib.Crypto.Garbling.BMR16.closeTo_simWord_simulate`: statistical-distance bounds.
-/

public section

namespace Cslib.Crypto.Garbling.BMR16

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Garbling.MixedModulus
open _root_.Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Word-level PPT simulator (`simWord`) and sampling certificates -/

/-- Simulator input `(shape, output)` for word-level BMR16 simulation-based privacy. -/
structure BMRSimInput where
  /-- Circuit shape with projection truth tables erased. -/
  shape : WordBMRShape
  /-- Output residues of the circuit on the challenge input. -/
  output : List ℕ
  deriving DecidableEq

/-- Canonical framed encoding of `BMRSimInput`. -/
enc_structure encBMRSimInput : BMRSimInput where
  shape : encWordBMRShape,
  output : (encList encUnary)

private structure SimTablesState where
  remGates : List WordBMRShapeGate
  sorts : List ℕ
  tablesRev : List (List (List ℕ))

private enc_structure encSimTablesState : SimTablesState where
  remGates : (encList encWordBMRShapeGate),
  sorts : (encList encUnary),
  tablesRev : (encList (encList (encList encUnary)))

private noncomputable def simTablesStep (k : ℕ) (ms ks : List ℕ) (st : SimTablesState) :
    ProbComp SimTablesState :=
  match st.remGates with
  | [] => pure st
  | g :: gs =>
      if 2 ≤ g.kind then do
        let mᵢ := sortModAt ms (st.sorts.getD g.arg 0)
        let mⱼ := sortModAt ms g.targetSort
        let lenⱼ := sortKeyLenAt ks g.targetSort
        let tbl ← OracleComp.replicate (mᵢ - 1) (sampleLabelWord k mⱼ lenⱼ)
        return ⟨gs, stepShapeSorts st.sorts g, tbl :: st.tablesRev⟩
      else
        pure ⟨gs, stepShapeSorts st.sorts g, st.tablesRev⟩

private noncomputable def sampleSimTables (k : ℕ) (ms ks : List ℕ) (shape : WordBMRShape) :
    ProbComp (List (List (List ℕ))) := do
  let st ← OracleComp.iterate shape.gates.length (simTablesStep k ms ks)
    ⟨shape.gates, shape.inputSorts, []⟩
  return st.tablesRev.reverse

/-- Uniform strict PPT word-level simulator for BMR16 garbling privacy: samples active input
labels and projection tables independently of the projection truth tables and input, evaluates
the shape, and sets decoding residues so the simulated view decodes to `inp.output`. -/
noncomputable def simWord (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (inp : BMRSimInput) : ProbComp BMRView := do
  let A ← sampleInputLabels k (ms k) (ks k) inp.shape.inputSorts
  let tables ← sampleSimTables k (ms k) (ks k) inp.shape
  let out := evalShapeState hash k (ms k) (ks k) inp.shape tables A
  return ⟨tables, A, decodeWord (ms k) (ks k) out.1 out.2 inp.output⟩

private theorem mem_support_replicate_spec {α : Type} {p : ProbComp α} :
    ∀ {n : ℕ} {xs : List α},
      xs ∈ (ProbComp.eval (OracleComp.replicate n p)).support →
        xs.length = n ∧ ∀ x ∈ xs, x ∈ (ProbComp.eval p).support
  | 0, xs, h => by
      simp only [OracleComp.replicate, List.replicate_zero, List.mapM_nil, ProbComp.eval_pure,
        PMF.mem_support_pure_iff] at h
      subst h; simp
  | n + 1, xs, h => by
      simp only [OracleComp.replicate, List.replicate_succ, List.mapM_cons] at h
      supp_cases h
      rename_i y hy ys hys
      obtain ⟨hlen, hmem⟩ := mem_support_replicate_spec hys
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact hmem x hx

private theorem closeTo_bind_both {α β : Type} {μ ν : PMF α} {f g : α → PMF β} {ε₁ ε₂ : ℝ≥0∞}
    (h1 : CloseTo μ ν ε₁) (h2 : ∀ a, CloseTo (f a) (g a) ε₂) :
    CloseTo (μ.bind f) (ν.bind g) (ε₁ + ε₂) :=
  (h1.bind_left f).trans (CloseTo.bind_right ν fun a _ => h2 a)

private theorem isPPTOn_sampleModNat_unary {α : Type} {input : α ↪ List Bool}
    {width modulus : α → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (hmodulus : ComputableInPolyTime modulus input encUnary)
    (hpos : ∀ a, 0 < modulus a) :
    IsPPTOn input encUnary (fun a => ProbComp.sampleModNat (width a) (modulus a)) := by
  have hbin : IsPPTOn input encNat (fun a => ProbComp.sampleModNat (width a) (modulus a)) :=
    isPPTOn_sampleModNat hwidth (ComputableInPolyTime.unary_to_binary.comp hmodulus)
  have hmin : ComputableInPolyTime (fun p : α × ℕ => min (modulus p.1) p.2)
      (encProd input encNat) encUnary :=
    ComputableInPolyTime.binary_min_unary' (hmodulus.comp (by fun_prop)) (by fun_prop)
  refine (hbin.map_with (f := fun a b => min (modulus a) b) hmin).congr fun a => ?_
  rw [ProbComp.eval_map]
  conv_rhs => rw [← PMF.map_id (ProbComp.eval _)]
  refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, rfl⟩ := hr
  exact Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt x.val (hpos a)))

private theorem isPPTOn_sampleLabelWord {α : Type} {input : α ↪ List Bool} {k m len : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hlen : ComputableInPolyTime len input encUnary) (hm_pos : ∀ a, 0 < m a) :
    IsPPTOn input (encList encUnary) (fun a => sampleLabelWord (k a) (m a) (len a)) := by
  have hmod : IsPPTOn input encUnary (fun a => ProbComp.sampleModNat (k a + m a) (m a)) :=
    isPPTOn_sampleModNat_unary (by polytime) hm hm_pos
  have hrep : IsPPTOn input (encList encUnary)
      (fun a => OracleComp.replicate (len a) (ProbComp.sampleModNat (k a + m a) (m a))) :=
    hmod.replicate hlen
  have hcons : ComputableInPolyTime (fun p : (α × List ℕ) × ℕ => p.1.2 ++ [p.2])
      (encProd (encProd input (encList encUnary)) encUnary) (encList encUnary) := by polytime
  have hsec : IsPPTOn (encProd input (encList encUnary)) (encList encUnary)
      (fun p => (fun col => p.2 ++ [col]) <$> ProbComp.sampleModNat (k p.1 + m p.1) (m p.1)) :=
    (hmod.preprocess (ComputableInPolyTime.fst input (encList encUnary))).map_with
      (f := fun p col => p.2 ++ [col]) hcons
  exact (hrep.bind_with
    (second := fun a key => (fun col => key ++ [col]) <$> ProbComp.sampleModNat (k a + m a) (m a))
    hsec).congr fun a => by
    simp only [sampleLabelWord, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map, Function.comp_def]

/-- `sampleInputLabels` is uniform strict PPT. -/
theorem isPPTOn_sampleInputLabels {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {ms ks sorts : α → List ℕ}
    (hk : ComputableInPolyTime k input encUnary)
    (hms : ComputableInPolyTime ms input (encList encUnary))
    (hks : ComputableInPolyTime ks input (encList encUnary))
    (hsorts : ComputableInPolyTime sorts input (encList encUnary)) :
    IsPPTOn input (encList (encList encUnary))
      (fun a => sampleInputLabels (k a) (ms a) (ks a) (sorts a)) := by
  have hlbl : IsPPTOn (encProd input encUnary) (encList encUnary)
      (fun p => sampleLabelWord (k p.1) (sortModAt (ms p.1) p.2) (sortKeyLenAt (ks p.1) p.2)) :=
    isPPTOn_sampleLabelWord (hk.comp (by fun_prop))
      (by polytime [sortModAt]) (by polytime [sortKeyLenAt]) fun _ => sortModAt_pos' _ _
  exact hlbl.mapMWith hsorts

private theorem isPPTOn_sampleSimTables {α : Type} {input : α ↪ List Bool}
    {k : α → ℕ} {ms ks : α → List ℕ} {shape : α → WordBMRShape}
    (hk : ComputableInPolyTime k input encUnary)
    (hms : ComputableInPolyTime ms input (encList encUnary))
    (hks : ComputableInPolyTime ks input (encList encUnary))
    (hshape : ComputableInPolyTime shape input encWordBMRShape) :
    IsPPTOn input (encList (encList (encList encUnary)))
      (fun a => sampleSimTables (k a) (ms a) (ks a) (shape a)) := by
  have hstep : IsPPTOn (encProd input encSimTablesState) encSimTablesState
      (fun p => simTablesStep (k p.1) (ms p.1) (ks p.1) p.2) := by
    have hlbl : IsPPTOn (encProd input encSimTablesState) (encList encUnary)
        (fun p => sampleLabelWord (k p.1)
          (sortModAt (ms p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort)
          (sortKeyLenAt (ks p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort)) :=
      isPPTOn_sampleLabelWord (hk.comp (by fun_prop))
        (by polytime [sortModAt]) (by polytime [sortKeyLenAt])
        fun _ => sortModAt_pos' _ _
    have htbl : IsPPTOn (encProd input encSimTablesState) (encList (encList encUnary))
        (fun p => OracleComp.replicate
          (sortModAt (ms p.1) (p.2.sorts.getD (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).arg 0) - 1)
          (sampleLabelWord (k p.1)
            (sortModAt (ms p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort)
            (sortKeyLenAt (ks p.1) (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).targetSort))) :=
      hlbl.replicate (by polytime [sortModAt])
    have hproj : IsPPTOn (encProd input encSimTablesState) encSimTablesState
        (fun p => do
          let g := p.2.remGates.headD ⟨0, 0, [], 0, 0⟩
          let tbl ← OracleComp.replicate
            (sortModAt (ms p.1) (p.2.sorts.getD g.arg 0) - 1)
            (sampleLabelWord (k p.1) (sortModAt (ms p.1) g.targetSort)
              (sortKeyLenAt (ks p.1) g.targetSort))
          return ⟨p.2.remGates.tail, stepShapeSorts p.2.sorts g, tbl :: p.2.tablesRev⟩) := by
      have hupd : ComputableInPolyTime
          (fun q : (α × SimTablesState) × List (List ℕ) =>
            (⟨q.1.2.remGates.tail,
              stepShapeSorts q.1.2.sorts (q.1.2.remGates.headD ⟨0, 0, [], 0, 0⟩),
              q.2 :: q.1.2.tablesRev⟩ : SimTablesState))
          (encProd (encProd input encSimTablesState) (encList (encList encUnary)))
          encSimTablesState := by polytime [stepShapeSorts, shapeGateOutSort]
      exact (htbl.map_with (f := fun p tbl =>
          (⟨p.2.remGates.tail,
            stepShapeSorts p.2.sorts (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩),
            tbl :: p.2.tablesRev⟩ : SimTablesState)) hupd).congr fun p => by
        simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
          Function.comp_def]
    have hother : IsPPTOn (encProd input encSimTablesState) encSimTablesState
        (fun p => pure ⟨p.2.remGates.tail,
          stepShapeSorts p.2.sorts (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩), p.2.tablesRev⟩) :=
      (show ComputableInPolyTime (fun p : α × SimTablesState =>
          (⟨p.2.remGates.tail,
            stepShapeSorts p.2.sorts (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩),
            p.2.tablesRev⟩ : SimTablesState))
          (encProd input encSimTablesState) encSimTablesState by
        polytime [stepShapeSorts, shapeGateOutSort]).isPPTOn
    have hEq : (fun p : α × SimTablesState => simTablesStep (k p.1) (ms p.1) (ks p.1) p.2) =
        fun p =>
          if p.2.remGates.isEmpty then pure p.2
          else if 2 ≤ (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).kind then do
            let g := p.2.remGates.headD ⟨0, 0, [], 0, 0⟩
            let tbl ← OracleComp.replicate
              (sortModAt (ms p.1) (p.2.sorts.getD g.arg 0) - 1)
              (sampleLabelWord (k p.1) (sortModAt (ms p.1) g.targetSort)
                (sortKeyLenAt (ks p.1) g.targetSort))
            return ⟨p.2.remGates.tail, stepShapeSorts p.2.sorts g, tbl :: p.2.tablesRev⟩
          else
            pure ⟨p.2.remGates.tail,
              stepShapeSorts p.2.sorts (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩), p.2.tablesRev⟩ := by
      funext ⟨a, ⟨rem, sorts, tr⟩⟩
      cases rem <;> rfl
    rw [hEq]
    have hc1 : ComputableInPolyTime (fun p : α × SimTablesState => p.2.remGates.isEmpty)
        (encProd input encSimTablesState) encBool := by polytime
    have hc2 : ComputableInPolyTime
        (fun p : α × SimTablesState => decide (2 ≤ (p.2.remGates.headD ⟨0, 0, [], 0, 0⟩).kind))
        (encProd input encSimTablesState) encBool := by polytime
    have hid : IsPPTOn (encProd input encSimTablesState) encSimTablesState (fun p => pure p.2) :=
      (ComputableInPolyTime.snd input encSimTablesState).isPPTOn
    exact IsPPTOn.cond hc1 hid (IsPPTOn.ite hc2 hproj hother)
  let sortMax (a : α) : ℕ := (encWordBMRShape (shape a)).length
  let modMax (a : α) : ℕ := 2 + (encList encUnary (ms a)).length
  let lblMax (a : α) : ℕ := ((encList encUnary (ks a)).length + 1) * (2 * modMax a + 1)
  let tblMax (a : α) : ℕ := modMax a * (2 * lblMax a + 1)
  let sBound (a : α) : ℕ :=
    2 * (encList encWordBMRShapeGate (shape a).gates).length +
      2 * (((shape a).inputSorts.length + (shape a).gates.length) * (2 * sortMax a + 1)) +
      2 * ((shape a).gates.length * (2 * tblMax a + 1)) + 16
  have hiter : IsPPTOn input encSimTablesState
      (fun a => OracleComp.iterate (shape a).gates.length (simTablesStep (k a) (ms a) (ks a))
        ⟨(shape a).gates, (shape a).inputSorts, []⟩) := by
    refine (IsPPTOn.iterateWith_spec
      (count := fun a => (shape a).gates.length)
      (initial := fun a => ⟨(shape a).gates, (shape a).inputSorts, []⟩)
      (by polytime) (by polytime) hstep
      (fun a i (st : SimTablesState) =>
        (encList encWordBMRShapeGate st.remGates).length ≤
          (encList encWordBMRShapeGate (shape a).gates).length ∧
        (∀ g ∈ st.remGates, g.targetSort ≤ sortMax a) ∧
        st.sorts.length ≤ (shape a).inputSorts.length + i ∧
        (∀ s ∈ st.sorts, s ≤ sortMax a) ∧
        st.tablesRev.length ≤ i ∧
        ∀ tbl ∈ st.tablesRev, (encList (encList encUnary) tbl).length ≤ tblMax a)
      (fun a => ⟨le_rfl, (fun g hg => by
          have h1 := SizedListEncoding.length_elem_le (encA := encWordBMRShapeGate)
            (encL := encList encWordBMRShapeGate) (shape a).gates g hg
          enc_len [sortMax, encWordBMRShape_apply, encWordBMRShapeGate_apply] at h1 ⊢),
        (by simp), (fun s hs => by
          have h1 := SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) (shape a).inputSorts s hs
          enc_len [sortMax, encWordBMRShape_apply] at h1 ⊢),
        le_rfl, (fun _ h => by simp at h)⟩) ?_ (size := sBound)
      (by
        simpa only [encUnary_apply, List.length_replicate] using
          (show ComputableInPolyTime sBound input encUnary by
            polytime [sBound, tblMax, lblMax, modMax, sortMax]).polyBounded_length)
      fun a i st hi ⟨hrem, _, hsLen, hsMem, htLen, htMem⟩ => by
        have hsBound : st.sorts.length ≤ (shape a).inputSorts.length + (shape a).gates.length :=
          hsLen.trans (Nat.add_le_add_left hi (shape a).inputSorts.length)
        have hsEnc := length_encList_unary_le hsBound hsMem
        have htEnc := length_encList_le_mul (encList (encList encUnary)) (htLen.trans hi) htMem
        enc_len [sBound, encSimTablesState_apply]).1
    intro a i st _ ⟨hrem, hgMem, hsLen, hsMem, htLen, htMem⟩ next hnext
    cases hr : st.remGates with
    | nil =>
        simp only [simTablesStep, hr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
        subst hnext
        exact ⟨hrem, hgMem, hsLen.trans (Nat.le_succ _), hsMem, htLen.trans (Nat.le_succ _), htMem⟩
    | cons g gs =>
        have htail : (encList encWordBMRShapeGate gs).length ≤
            (encList encWordBMRShapeGate (shape a).gates).length :=
          (length_encList_sublist encWordBMRShapeGate
            (hr ▸ List.sublist_cons_self g gs)).trans hrem
        have hgsMem : ∀ g' ∈ gs, g'.targetSort ≤ sortMax a := fun g' hg' =>
          hgMem g' (hr ▸ List.mem_cons_of_mem g hg')
        have houtSort : shapeGateOutSort st.sorts g ≤ sortMax a := by
          unfold shapeGateOutSort
          split_ifs
          · exact List.getD_le_of_forall_le hsMem g.arg
          · exact hgMem g (hr ▸ List.mem_cons_self ..)
        have hsMem' : ∀ s ∈ stepShapeSorts st.sorts g, s ≤ sortMax a := fun s hs => by
          rcases List.mem_cons.mp hs with rfl | hs
          · exact houtSort
          · exact hsMem s hs
        have hmsLe : ∀ idx, sortModAt (ms a) idx ≤ modMax a := fun idx => by
          dsimp only [sortModAt, modMax]
          by_cases hlt : idx < (ms a).length
          · have hle := SizedListEncoding.length_elem_le (encA := encUnary)
              (encL := encList encUnary) (ms a) ((ms a).getD idx 2) (List.getD_mem 2 hlt)
            enc_len at hle
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt),
              Option.getD_none]
            omega
        have hksLe : ∀ idx, sortKeyLenAt (ks a) idx ≤ (encList encUnary (ks a)).length :=
          fun idx => by
          refine List.getD_le_of_forall_le (fun v hv => ?_) idx
          have hle := SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) (ks a) v hv
          simpa only [encUnary_apply, List.length_replicate] using hle
        simp only [simTablesStep, hr] at hnext
        split_ifs at hnext with hk2
        · supp_cases hnext
          rename_i tbl htbl
          obtain ⟨htblLenEq, htblSupp⟩ := mem_support_replicate_spec htbl
          have htblLen : tbl.length ≤ modMax a := by
            rw [htblLenEq]; exact (Nat.sub_le _ _).trans (hmsLe _)
          have htblMem : ∀ lbl ∈ tbl, (encList encUnary lbl).length ≤ lblMax a := fun lbl hlbl => by
            have hlbl' := htblSupp lbl hlbl
            dsimp only [sampleLabelWord] at hlbl'
            supp_cases hlbl'
            rename_i key hkey col hcol
            obtain ⟨hkeyLen, hkeySupp⟩ := mem_support_replicate_spec hkey
            refine length_encList_unary_le
              (by rw [List.length_append, hkeyLen, List.length_singleton]
                  exact Nat.add_le_add_right (hksLe _) 1) fun x hx => ?_
            simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · have hx' := hkeySupp x hx
              rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx'
              obtain ⟨b, -, rfl⟩ := hx'
              exact (Nat.le_of_lt (Nat.mod_lt _ (sortModAt_pos' _ _))).trans (hmsLe _)
            · rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hcol
              obtain ⟨b, -, rfl⟩ := hcol
              exact (Nat.le_of_lt (Nat.mod_lt _ (sortModAt_pos' _ _))).trans (hmsLe _)
          have htblEnc : (encList (encList encUnary) tbl).length ≤ tblMax a :=
            length_encList_le_mul (encList encUnary) htblLen htblMem
          exact ⟨htail, hgsMem, by simp [stepShapeSorts]; omega, hsMem', by simp; omega,
            fun t ht => by
              rcases List.mem_cons.mp ht with rfl | ht
              · exact htblEnc
              · exact htMem t ht⟩
        · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hnext
          subst hnext
          exact ⟨htail, hgsMem, by simp [stepShapeSorts]; omega, hsMem',
            htLen.trans (Nat.le_succ _), htMem⟩
  exact (hiter.map (f := fun st : SimTablesState => st.tablesRev.reverse) (by polytime)).congr
    fun a => by
      simp only [sampleSimTables, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def]

/-- **`simWord` is uniform strict PPT** for every polynomial-time schedule `(ms, ks)` and word
hash `hash`. -/
theorem isPPTOn_simWord {ms ks : ℕ → List ℕ} {hash : List Bool → List Bool → List Bool}
    (hms : ComputableInPolyTime ms encUnary (encList encUnary))
    (hks : ComputableInPolyTime ks encUnary (encList encUnary))
    (hhash : ComputableInPolyTime (fun p : List Bool × List Bool => hash p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encUnary encBMRSimInput) encBMRView
      (fun p => simWord ms ks hash p.1 p.2) := by
  have hA : IsPPTOn (encProd encUnary encBMRSimInput) (encList (encList encUnary))
      (fun p => sampleInputLabels p.1 (ms p.1) (ks p.1) p.2.shape.inputSorts) :=
    isPPTOn_sampleInputLabels (by polytime) (hms.comp (by polytime)) (hks.comp (by polytime))
      (by polytime)
  have hT : IsPPTOn (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
      (encList (encList (encList encUnary)))
      (fun p => sampleSimTables p.1.1 (ms p.1.1) (ks p.1.1) p.1.2.shape) :=
    isPPTOn_sampleSimTables (by polytime) (hms.comp (by polytime)) (hks.comp (by polytime))
      (by polytime)
  let post (p : (ℕ × BMRSimInput) × List (List ℕ)) (tables : List (List (List ℕ))) : BMRView :=
    ⟨tables, p.2,
      evalGarbledWord hash p.1.1 (ms p.1.1) (ks p.1.1) p.1.2.shape ⟨tables, p.2, p.1.2.output⟩⟩
  have hpost : ComputableInPolyTime (fun p => post p.1 p.2)
      (encProd (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
        (encList (encList (encList encUnary))))
      encBMRView := by
    have _ : ComputableInPolyTime
        (fun p : ((ℕ × BMRSimInput) × List (List ℕ)) × List (List (List ℕ)) =>
          evalGarbledWord hash p.1.1.1 (ms p.1.1.1) (ks p.1.1.1) p.1.1.2.shape
            ⟨p.2, p.1.2, p.1.1.2.output⟩)
        (encProd (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
          (encList (encList (encList encUnary))))
        (encList encUnary) :=
      computableInPolyTime_evalGarbledWord hhash (by polytime)
        (hms.comp (by polytime)) (hks.comp (by polytime)) (by polytime) (by polytime)
    dsimp only [post]
    polytime
  have hTpost : IsPPTOn (encProd (encProd encUnary encBMRSimInput) (encList (encList encUnary)))
      encBMRView
      (fun p => post p <$> sampleSimTables p.1.1 (ms p.1.1) (ks p.1.1) p.1.2.shape) :=
    hT.map_with (f := post) hpost
  have hbind : IsPPTOn (encProd encUnary encBMRSimInput) encBMRView
      (fun p => do
        let A ← sampleInputLabels p.1 (ms p.1) (ks p.1) p.2.shape.inputSorts
        post (p, A) <$> sampleSimTables p.1 (ms p.1) (ks p.1) p.2.shape) :=
    hA.bind_with
      (second := fun p A => post (p, A) <$> sampleSimTables p.1 (ms p.1) (ks p.1) p.2.shape)
      hTpost
  exact hbind.congr fun p => by
    simp only [simWord, post, evalGarbledWord, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, PMF.map, Function.comp_def]

/-! ### Statistical-distance (`CloseTo`) bounds for dyadic residue samplers -/

private theorem closeTo_uniform_sampleModNat_add (k m : ℕ) [NeZero m] :
    CloseTo (PMF.uniformOfFintype (ZMod m))
      ((ProbComp.eval (ProbComp.sampleModNat (k + m) m)).map (Nat.cast : ℕ → ZMod m))
      ((1 : ℝ≥0∞) / 2 ^ k) :=
  (closeTo_uniform_sampleModNat (k + m) m).mono <|
    calc (m : ℝ≥0∞) / 2 ^ (k + m)
        = (m : ℝ≥0∞) / (2 ^ k * 2 ^ m) := by rw [pow_add]
      _ ≤ (2 ^ m : ℝ≥0∞) / (2 ^ k * 2 ^ m) :=
          ENNReal.div_le_div_right (by exact_mod_cast (Nat.lt_two_pow_self (n := m)).le) _
      _ = 1 / 2 ^ k := by
          rw [show (2 : ℝ≥0∞) ^ m / (2 ^ k * 2 ^ m) = (1 * 2 ^ m) / (2 ^ k * 2 ^ m) by rw [one_mul],
            ENNReal.mul_div_mul_right 1 (2 ^ k) (by positivity) (by finiteness)]

private theorem closeTo_replicate_sampleModNat_fin (k m n : ℕ) [NeZero m] :
    CloseTo (PMF.uniformOfFintype (Fin n → ZMod m))
      ((ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModNat (k + m) m))).map
        fun l (r : Fin n) => (l.getD r.val 0 : ZMod m))
      ((n : ℝ≥0∞) / 2 ^ k) := by
  induction n with
  | zero =>
      have heq : (ProbComp.eval (OracleComp.replicate 0 (ProbComp.sampleModNat (k + m) m))).map
          (fun l (r : Fin 0) => (l.getD r.val 0 : ZMod m)) =
          PMF.uniformOfFintype (Fin 0 → ZMod m) := by
        simp only [OracleComp.replicate, List.replicate_zero, List.mapM_nil, ProbComp.eval_pure,
          PMF.pure_map]
        ext f
        have hf : f = fun r : Fin 0 => (([].getD r.val 0 : ℕ) : ZMod m) := Subsingleton.elim _ _
        subst hf
        simp
      rw [heq, Nat.cast_zero, ENNReal.zero_div]
      exact CloseTo.refl _
  | succ n ih =>
      let e : ZMod m × (Fin n → ZMod m) ≃ (Fin (n + 1) → ZMod m) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun r => f r.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> rfl
          right_inv := fun f => by ext r; refine Fin.cases rfl (fun _ => rfl) r }
      have hunif : PMF.uniformOfFintype (Fin (n + 1) → ZMod m) =
          (PMF.uniformOfFintype (ZMod m)).bind fun x =>
            (PMF.uniformOfFintype (Fin n → ZMod m)).map fun rest => e (x, rest) := by
        rw [← PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
      have hrep : (ProbComp.eval
            (OracleComp.replicate (n + 1) (ProbComp.sampleModNat (k + m) m))).map
            (fun l (r : Fin (n + 1)) => (l.getD r.val 0 : ZMod m)) =
          ((ProbComp.eval (ProbComp.sampleModNat (k + m) m)).map (Nat.cast : ℕ → ZMod m)).bind
            fun x =>
              ((ProbComp.eval (OracleComp.replicate n (ProbComp.sampleModNat (k + m) m))).map
                fun l (r : Fin n) => (l.getD r.val 0 : ZMod m)).map fun rest => e (x, rest) := by
        simp only [OracleComp.replicate, List.replicate_succ, List.mapM_cons, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine congrArg (PMF.bind _) (funext fun x =>
          congrArg (PMF.bind _) (funext fun xs => congrArg PMF.pure ?_))
        ext r
        refine Fin.cases rfl (fun _ => rfl) r
      rw [hunif, hrep]
      have hstep := closeTo_bind_both
        (closeTo_uniform_sampleModNat_add k m)
        (fun x => ih.map (fun rest => e (x, rest)))
      refine hstep.mono ?_
      rw [Nat.cast_succ, add_comm, ENNReal.add_div]

private noncomputable def sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    ProbComp (Label (sortMod ms) (sortKeyLen ks) i) :=
  wordToLabel ms ks i <$> sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)

private theorem eval_map_labelToWord_sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    (ProbComp.eval (sampleTypedLabel k ms ks i)).map (labelToWord ms ks) =
      ProbComp.eval (sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)) := by
  simp only [sampleTypedLabel, ProbComp.eval_map, PMF.map_comp, Function.comp_def]
  conv_rhs => rw [← PMF.map_id (ProbComp.eval (sampleLabelWord _ _ _))]
  refine PMF.map_congr_on_support _ _ _ fun w hw => ?_
  dsimp only [sampleLabelWord] at hw
  supp_cases hw
  rename_i key hkey col hcol
  obtain ⟨hkeyLen, hkeySupp⟩ := mem_support_replicate_spec hkey
  refine labelToWord_wordToLabel ms ks i (by simp [hkeyLen]) fun x hx => ?_
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · have hx' := hkeySupp x hx
    rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx'
    obtain ⟨b, -, rfl⟩ := hx'
    exact Nat.mod_lt _ (sortModAt_pos' _ _)
  · rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hcol
    obtain ⟨b, -, rfl⟩ := hcol
    exact Nat.mod_lt _ (sortModAt_pos' _ _)

private theorem closeTo_sampleTypedLabel (k : ℕ) (ms ks : List ℕ) (i : Fin ms.length) :
    CloseTo (PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i))
      (ProbComp.eval (sampleTypedLabel k ms ks i))
      (((sortKeyLenAt ks i.val + 1 : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  have hunif : PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i) =
      (PMF.uniformOfFintype (Fin (sortKeyLenAt ks i.val) → ZMod (sortMod ms i))).bind fun key =>
        (PMF.uniformOfFintype (ZMod (sortMod ms i))).map fun col => (key, col) :=
    (PMF.uniformOfFintype_prod (α := Fin (sortKeyLenAt ks i.val) → ZMod (sortMod ms i))
      (β := ZMod (sortMod ms i))).symm
  have hsmp : ProbComp.eval (sampleTypedLabel k ms ks i) =
      ((ProbComp.eval (OracleComp.replicate (sortKeyLenAt ks i.val)
          (ProbComp.sampleModNat (k + sortModAt ms i.val) (sortModAt ms i.val)))).map
          fun l (r : Fin (sortKeyLenAt ks i.val)) => (l.getD r.val 0 : ZMod (sortMod ms i))).bind
        fun key =>
          ((ProbComp.eval (ProbComp.sampleModNat (k + sortModAt ms i.val) (sortModAt ms i.val))).map
            (Nat.cast : ℕ → ZMod (sortMod ms i))).map fun col => (key, col) := by
    simp only [sampleTypedLabel, sampleLabelWord, ProbComp.eval_map, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun key hkey =>
      PMF.bind_congr_on_support _ _ _ fun col _ => congrArg PMF.pure ?_
    have hlen : key.length = sortKeyLenAt ks i.val := (mem_support_replicate_spec hkey).1
    ext r
    · simp only [wordToLabel, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [hlen]; exact r.isLt)]
    · simp only [wordToLabel, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some]
  rw [hunif, hsmp]
  refine (closeTo_bind_both (closeTo_replicate_sampleModNat_fin k (sortModAt ms i.val)
      (sortKeyLenAt ks i.val))
    (fun key => (closeTo_uniform_sampleModNat_add k (sortModAt ms i.val)).map
      fun col => (key, col))).mono ?_
  rw [Nat.cast_succ, ENNReal.add_div]

/-- Typed version of `sampleInputLabels` over a typed sort context `Γ : List (Fin ms.length)`. -/
@[expose] noncomputable def sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    (Γ : List (Fin ms.length)) → ProbComp (Env (Label (sortMod ms) (sortKeyLen ks)) Γ)
  | [] => pure PUnit.unit
  | i :: Γ => do
      let L ← wordToLabel ms ks i <$> sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)
      let E ← sampleTypedInputLabels k ms ks Γ
      return (L, E)

/-- `sampleTypedInputLabels` encoded by `envLabelsToWord` has the exact law of
`sampleInputLabels`. -/
theorem eval_map_envLabelsToWord_sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    ∀ (Γ : List (Fin ms.length)),
      (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map (envLabelsToWord ms ks) =
        ProbComp.eval (sampleInputLabels k ms ks (sortsOf Γ))
  | [] => by
      have h0 : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
          PMF.pure (PUnit.unit : Env (Label (sortMod ms) (sortKeyLen ks)) []) :=
        ProbComp.eval_pure _
      rw [h0]
      simp only [sampleInputLabels, sortsOf, List.map_nil, List.mapM_nil, ProbComp.eval_pure,
        PMF.map, Function.comp_def, envLabelsToWord]
      exact PMF.pure_bind _ _
  | i :: Γ => by
      have h1 : ProbComp.eval (sampleTypedInputLabels k ms ks (i :: Γ)) =
          (ProbComp.eval (sampleTypedLabel k ms ks i)).bind fun L =>
            (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map fun E =>
              Env.cons L E := by
        change ProbComp.eval (do
            let L ← sampleTypedLabel k ms ks i
            let E ← sampleTypedInputLabels k ms ks Γ
            return Env.cons L E) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
      rw [h1, PMF.map_bind]
      simp only [sampleInputLabels, sortsOf, List.map_cons, List.mapM_cons, ProbComp.eval_bind,
        ProbComp.eval_pure]
      have hl : (ProbComp.eval (sampleTypedLabel k ms ks i)).map (labelToWord ms ks) =
          ProbComp.eval (sampleLabelWord k (sortModAt ms i.val) (sortKeyLenAt ks i.val)) :=
        eval_map_labelToWord_sampleTypedLabel k ms ks i
      rw [← hl, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun L => ?_)
      rw [PMF.map_comp]
      change (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map
          (fun E => labelToWord ms ks L :: envLabelsToWord ms ks E) =
        (ProbComp.eval (sampleInputLabels k ms ks (sortsOf Γ))).bind
          fun ws => PMF.pure (labelToWord ms ks L :: ws)
      rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k ms ks Γ, PMF.bind_map]
      simp only [PMF.map, Function.comp_def]

/-- Total number of modular residue samples drawn by `sampleTypedInputLabels`. -/
@[expose] def inputLabelSampleCount (ks : List ℕ) {n : ℕ} (Γ : List (Fin n)) : ℕ :=
  (Γ.map fun i => sortKeyLenAt ks i.val + 1).sum

/-- `sampleTypedInputLabels` is `(inputLabelSampleCount ks Γ / 2 ^ k)`-close to exact uniform. -/
theorem closeTo_sampleTypedInputLabels (k : ℕ) (ms ks : List ℕ) :
    ∀ (Γ : List (Fin ms.length)),
      CloseTo (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) Γ))
        (ProbComp.eval (sampleTypedInputLabels k ms ks Γ))
        ((inputLabelSampleCount ks Γ : ℝ≥0∞) / 2 ^ k)
  | [] => by
      have heq : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
          PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) []) := by
        have h0 : ProbComp.eval (sampleTypedInputLabels k ms ks []) =
            PMF.pure (PUnit.unit : Env (Label (sortMod ms) (sortKeyLen ks)) []) :=
          ProbComp.eval_pure _
        rw [h0]
        ext x
        change (PMF.pure PUnit.unit) x = (PMF.uniformOfFintype PUnit) x
        cases x
        simp [PMF.uniformOfFintype_apply]
      rw [heq, inputLabelSampleCount]
      simp [CloseTo.refl]
  | i :: Γ => by
      have hunif : PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) (i :: Γ)) =
          (PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) i)).bind fun L =>
            (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) Γ)).map
              fun E => (L, E) :=
        (PMF.uniformOfFintype_prod (α := Label (sortMod ms) (sortKeyLen ks) i)
          (β := Env (Label (sortMod ms) (sortKeyLen ks)) Γ)).symm
      have hsmp : ProbComp.eval (sampleTypedInputLabels k ms ks (i :: Γ)) =
          (ProbComp.eval (sampleTypedLabel k ms ks i)).bind fun L =>
            (ProbComp.eval (sampleTypedInputLabels k ms ks Γ)).map fun E => (L, E) := by
        change ProbComp.eval (do
            let L ← sampleTypedLabel k ms ks i
            let E ← sampleTypedInputLabels k ms ks Γ
            return (L, E)) = _
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
      rw [hunif, hsmp]
      refine (closeTo_bind_both (closeTo_sampleTypedLabel k ms ks i)
        (fun L => (closeTo_sampleTypedInputLabels k ms ks Γ).map fun E => (L, E))).mono ?_
      simp only [inputLabelSampleCount, List.map_cons, List.sum_cons, Nat.cast_add,
        ENNReal.add_div, le_rfl]

/-- Total number of modular residue samples drawn by `sampleOffsets`. -/
@[expose] def offsetSampleCount (ms ks : List ℕ) : ℕ :=
  ((List.range ms.length).map fun i => sortKeyLenAt ks i).sum

private theorem closeTo_sampleOffsets_prefix (k : ℕ) (ms ks : List ℕ) :
    ∀ (n : ℕ), n ≤ ms.length →
      CloseTo (PMF.uniformOfFintype (∀ i : Fin n, Fin (sortKeyLenAt ks i.val) →
          ZMod (sortModAt ms i.val)))
        ((ProbComp.eval ((List.range n).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
          fun δs (i : Fin n) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val)))
        ((((List.range n).map fun i => sortKeyLenAt ks i).sum : ℕ) / 2 ^ k)
  | 0, _ => by
      have heq : ((ProbComp.eval ((List.range 0).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
          fun δs (i : Fin 0) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))) =
          PMF.uniformOfFintype (∀ i : Fin 0, Fin (sortKeyLenAt ks i.val) →
            ZMod (sortModAt ms i.val)) := by
        simp only [List.range_zero, List.mapM_nil, ProbComp.eval_pure, PMF.pure_map]
        ext f
        have hf : f = fun (i : Fin 0) (r : Fin (sortKeyLenAt ks i.val)) =>
            ((([].getD i.val []).getD r.val 0 : ℕ) : ZMod (sortModAt ms i.val)) :=
          Subsingleton.elim _ _
        subst hf
        simp
      rw [heq]
      simp [CloseTo.refl]
  | n + 1, hn => by
      let T (i : ℕ) := Fin (sortKeyLenAt ks i) → ZMod (sortModAt ms i)
      let e : (∀ i : Fin n, T i.val) × T n ≃ (∀ i : Fin (n + 1), T i.val) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (fun i => f i.castSucc, f (Fin.last n))
          left_inv := fun ⟨g, x⟩ => by
            ext i r
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun f => by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc] }
      have hunif : PMF.uniformOfFintype (∀ i : Fin (n + 1), T i.val) =
          (PMF.uniformOfFintype (∀ i : Fin n, T i.val)).bind fun g =>
            (PMF.uniformOfFintype (T n)).map fun x => e (g, x) := by
        rw [← PMF.uniformOfFintype_map_equiv e, ← PMF.uniformOfFintype_prod, PMF.map_bind]
        simp only [PMF.map_comp, Function.comp_def]
      have hmapM : ((List.range (n + 1)).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i))) = do
          let pref ← (List.range n).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i))
          let last ← OracleComp.replicate (sortKeyLenAt ks n)
            (ProbComp.sampleModNat (k + sortModAt ms n) (sortModAt ms n))
          return pref ++ [last] := by
        rw [List.range_succ, List.mapM_append, List.mapM_cons, List.mapM_nil]
        simp
      have hsmp : (ProbComp.eval ((List.range (n + 1)).mapM fun i =>
            OracleComp.replicate (sortKeyLenAt ks i)
              (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
            (fun δs (i : Fin (n + 1)) (r : Fin (sortKeyLenAt ks i.val)) =>
              ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))) =
          ((ProbComp.eval ((List.range n).mapM fun i =>
              OracleComp.replicate (sortKeyLenAt ks i)
                (ProbComp.sampleModNat (k + sortModAt ms i) (sortModAt ms i)))).map
            fun δs (i : Fin n) (r : Fin (sortKeyLenAt ks i.val)) =>
              ((δs.getD i.val []).getD r.val 0 : ZMod (sortModAt ms i.val))).bind fun g =>
            ((ProbComp.eval (OracleComp.replicate (sortKeyLenAt ks n)
                (ProbComp.sampleModNat (k + sortModAt ms n) (sortModAt ms n)))).map
              fun l (r : Fin (sortKeyLenAt ks n)) => (l.getD r.val 0 : ZMod (sortModAt ms n))).map
              fun x => e (g, x) := by
        rw [hmapM]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
          Function.comp_def]
        refine PMF.bind_congr_on_support _ _ _ fun pref hpref =>
          PMF.bind_congr_on_support _ _ _ fun last _ => congrArg PMF.pure ?_
        have hlen : pref.length = n := by
          have : ∀ (f : ℕ → ProbComp (List ℕ)) (l : List ℕ) (xs : List (List ℕ)),
              xs ∈ (ProbComp.eval (l.mapM f)).support → xs.length = l.length := by
            intro f l
            induction l with
            | nil => intro xs hx; simp only [List.mapM_nil, ProbComp.eval_pure,
                PMF.mem_support_pure_iff] at hx; subst hx; rfl
            | cons a as ih =>
                intro xs hx
                simp only [List.mapM_cons] at hx
                supp_cases hx
                rename_i y _ ys hys
                simp [ih ys hys]
          simpa using this _ (List.range n) pref hpref
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · funext r
          have hge : pref.length ≤ n := hlen.le
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_last, Fin.val_last, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, hlen, Nat.sub_self, List.getElem?_cons_zero,
            Option.getD_some]
        · funext r
          have hlt : j.val < pref.length := hlen ▸ j.isLt
          simp only [e, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.val_castSucc,
            List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      rw [hunif, hsmp]
      have hih := closeTo_sampleOffsets_prefix k ms ks n (Nat.le_of_succ_le hn)
      have hlast := closeTo_replicate_sampleModNat_fin k (sortModAt ms n) (sortKeyLenAt ks n)
      refine (closeTo_bind_both hih (fun g => hlast.map fun x => e (g, x))).mono ?_
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Nat.cast_add, ENNReal.add_div]

private theorem closeTo_sampleTypedOffsets (k : ℕ) (ms ks : List ℕ) :
    CloseTo
      (PMF.uniformOfFintype (∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i)))
      ((ProbComp.eval (sampleOffsets k ms ks)).map (wordToOffsets ms ks))
      ((offsetSampleCount ms ks : ℝ≥0∞) / 2 ^ k) :=
  closeTo_sampleOffsets_prefix k ms ks ms.length le_rfl

/-- `garbleWord` is `((offsetSampleCount ms ks + inputLabelSampleCount ks Γ) / 2 ^ k)`-close
to the word-encoded real view `viewToWord` of `BMR16.garble`. -/
theorem closeTo_garbleWord_garble (hash : List Bool → List Bool → List Bool) (k : ℕ)
    (ms ks : List ℕ) (ch : BMRChallenge) (hadm : admissibleBMR k ms ch = true) :
    let T := toTypedChallenge k ms ch hadm
    CloseTo
      ((ProbComp.eval (BMR16.garble (hashAt hash k ms ks) (tweakAt k) T.circuit)).map
        fun G => viewToWord ms ks (G.view T.input))
      (ProbComp.eval (garbleWord hash k ms ks ch))
      (((offsetSampleCount ms ks + inputLabelSampleCount ks T.inSorts : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro T
  have hreal :
      (ProbComp.eval (BMR16.garble (hashAt hash k ms ks) (tweakAt k) T.circuit)).map
        (fun G => viewToWord ms ks (G.view T.input)) =
      (PMF.uniformOfFintype (∀ i : Fin ms.length, Fin (sortKeyLen ks i) → ZMod (sortMod ms i))).bind
        fun δ =>
          (PMF.uniformOfFintype (Env (Label (sortMod ms) (sortKeyLen ks)) T.inSorts)).map
            fun E => garbleViewFromCoins hash k ms ks ch
              (offsetsToWord ms ks δ) (envLabelsToWord ms ks E) := by
    simp only [BMR16.garble, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun δ =>
      congrArg (PMF.bind _) (funext fun E => congrArg PMF.pure ?_))
    exact (garbleViewFromCoins_eq_viewToWord hash k ms ks ch hadm δ E).symm
  have hword :
      ProbComp.eval (garbleWord hash k ms ks ch) =
      ((ProbComp.eval (sampleOffsets k ms ks)).map (wordToOffsets ms ks)).bind fun δ =>
        (ProbComp.eval (sampleTypedInputLabels k ms ks T.inSorts)).map fun E =>
          garbleViewFromCoins hash k ms ks ch
            (offsetsToWord ms ks δ) (envLabelsToWord ms ks E) := by
    dsimp only [garbleWord]
    have hsort : ch.circuit.inputSorts = sortsOf T.inSorts :=
      (sortsOf_toTypedChallenge_inSorts k ms ch hadm).symm
    rw [hsort]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun δs hδs => ?_
    rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k ms ks T.inSorts]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun E _ => congrArg PMF.pure ?_
    have hδEq : offsetsToWord ms ks (wordToOffsets ms ks δs) = δs := by
      have hlen : δs.length = ms.length := by
        have : ∀ (l : List ℕ) (f : ℕ → ProbComp (List ℕ)) (xs : List (List ℕ)),
            xs ∈ (ProbComp.eval (l.mapM f)).support → xs.length = l.length := by
          intro l f
          induction l with
          | nil => intro xs hx; simp only [List.mapM_nil, ProbComp.eval_pure,
              PMF.mem_support_pure_iff] at hx; subst hx; rfl
          | cons a as ih =>
              intro xs hx
              simp only [List.mapM_cons] at hx
              supp_cases hx
              rename_i y _ ys hys
              simp [ih ys hys]
        simpa using this (List.range ms.length) _ δs hδs
      have hrow : ∀ i (hi : i < ms.length),
          (δs.getD i []).length = sortKeyLenAt ks i ∧
            ∀ x ∈ δs.getD i [], x < sortModAt ms i := by
        have : ∀ (l : List ℕ) (xs : List (List ℕ)),
            xs ∈ (ProbComp.eval (l.mapM fun j =>
              OracleComp.replicate (sortKeyLenAt ks j)
                (ProbComp.sampleModNat (k + sortModAt ms j) (sortModAt ms j)))).support →
            ∀ r (hr : r < l.length),
              (xs.getD r []).length = sortKeyLenAt ks l[r] ∧
                ∀ x ∈ xs.getD r [], x < sortModAt ms l[r] := by
          intro l
          induction l with
          | nil => intro _ _ r hr; simp at hr
          | cons a as ih =>
              intro xs hx r hr
              simp only [List.mapM_cons] at hx
              supp_cases hx
              rename_i y hy ys hys
              cases r with
              | zero =>
                  obtain ⟨hyLen, hySupp⟩ := mem_support_replicate_spec hy
                  refine ⟨hyLen, fun x hxy => ?_⟩
                  have hx' := hySupp x hxy
                  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hx'
                  obtain ⟨b, -, rfl⟩ := hx'
                  exact Nat.mod_lt _ (sortModAt_pos' _ _)
              | succ r' => exact ih ys hys r' (Nat.lt_of_succ_lt_succ hr)
        intro i hi
        have h := this (List.range ms.length) δs hδs i (by simpa using hi)
        simpa only [List.getElem_range] using h
      refine List.ext_getElem (by simp [offsetsToWord, hlen]) fun i hi1 hi2 => ?_
      have hi : i < ms.length := by simpa [offsetsToWord] using hi1
      simp only [offsetsToWord, wordToOffsets, List.getElem_map, List.getElem_finRange]
      refine List.ext_getElem (by
          rw [List.length_ofFn, ← List.getD_eq_getElem _ [] hi2]
          exact (hrow i hi).1.symm) fun r hr1 hr2 => ?_
      simp only [List.length_ofFn] at hr1
      simp only [List.getElem_ofFn, Fin.val_cast]
      rw [List.getD_eq_getElem δs [] hi2, List.getD_eq_getElem _ 0 hr2]
      exact ZMod.val_natCast_of_lt (by
        simpa only [sortMod, List.getElem_finRange, Fin.val_cast] using (hrow i hi).2 _ (by
          rw [List.getD_eq_getElem _ [] hi2]; exact List.getElem_mem hr2))
    rw [hδEq]
  rw [hreal, hword]
  refine (closeTo_bind_both (closeTo_sampleTypedOffsets k ms ks)
    (fun δ => (closeTo_sampleTypedInputLabels k ms ks T.inSorts).map
      fun E => garbleViewFromCoins hash k ms ks ch
        (offsetsToWord ms ks δ) (envLabelsToWord ms ks E))).mono ?_
  rw [Nat.cast_add, ENNReal.add_div]

/-- Total number of modular residue samples drawn by `sampleSimTables` on a typed circuit `C`. -/
@[expose] def simTablesSampleCount (ms ks : List ℕ) {P : Fin ms.length → Fin ms.length → Type} :
    {Γ Θ : List (Fin ms.length)} → MixedModulusCircuit (sortMod ms) P Γ Θ → ℕ
  | _, _, .output _ => 0
  | _, _, .add _ next => simTablesSampleCount ms ks next
  | _, _, .mul _ _ next => simTablesSampleCount ms ks next
  | _, _, @MixedModulusCircuit.proj _ _ _ _ _ i j _ _ next =>
      (sortModAt ms i.val - 1) * (sortKeyLenAt ks j.val + 1) + simTablesSampleCount ms ks next

private theorem closeTo_sampleProjTable (k : ℕ) (ms ks : List ℕ) (i j : Fin ms.length) :
    CloseTo
      ((PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
          Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks))
      (ProbComp.eval (OracleComp.replicate (sortModAt ms i.val - 1)
        (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))))
      ((((sortModAt ms i.val - 1) * (sortKeyLenAt ks j.val + 1) : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  let m := sortModAt ms i.val
  have hmEq : sortMod ms i = m := rfl
  let e : Fin (m - 1) ≃ {c : ZMod (sortMod ms i) // c ≠ 0} :=
    { toFun := fun r =>
        ⟨((r.val + 1 : ℕ) : ZMod (sortMod ms i)), fun h0 => by
          have hv := congrArg ZMod.val h0
          have hlt : r.val + 1 < sortMod ms i := by have := r.isLt; omega
          rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
          omega⟩
      invFun := fun c => ⟨c.val.val - 1, by
        have hpos : c.val.val ≠ 0 := fun h =>
          c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        have hlt : c.val.val < m := hmEq ▸ c.val.val_lt
        omega⟩
      left_inv := fun r => Fin.ext (by
        have hlt : r.val + 1 < sortMod ms i := by have := r.isLt; omega
        change (((r.val + 1 : ℕ) : ZMod (sortMod ms i)).val - 1) = r.val
        rw [ZMod.val_natCast_of_lt hlt]
        omega)
      right_inv := fun c => Subtype.ext (by
        have hpos : 0 < c.val.val := Nat.pos_of_ne_zero fun h =>
          c.property (ZMod.val_injective _ (by simpa [ZMod.val_zero] using h))
        simp [Nat.sub_add_cancel hpos]) }
  have hprojEq : (projTableToWord ms ks :
        ({c : ZMod (sortMod ms i) // c ≠ 0} → Label (sortMod ms) (sortKeyLen ks) j) → _) =
      (fun f : Fin (m - 1) → Label (sortMod ms) (sortKeyLen ks) j =>
        List.ofFn fun r => labelToWord ms ks (f r)) ∘
      (fun R r => R (e r)) := by
    funext R
    refine List.ext_getElem (by simp [projTableToWord, m]) fun r hr1 hr2 => ?_
    simp only [projTableToWord, List.length_map, List.length_range] at hr1
    simp only [projTableToWord, Function.comp_apply, List.getElem_map, List.getElem_range,
      List.getElem_ofFn, hr1, ↓reduceDIte, e, Equiv.coe_fn_mk]
  have hunif :
      (PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
          Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks) =
      (PMF.uniformOfFintype (Fin (m - 1) → Label (sortMod ms) (sortKeyLen ks) j)).map
        fun f => List.ofFn fun r => labelToWord ms ks (f r) := by
    rw [hprojEq, ← PMF.map_comp]
    have heq : (fun R r => R (e r)) =
        ⇑(Equiv.arrowCongr e.symm (Equiv.refl (Label (sortMod ms) (sortKeyLen ks) j))) := rfl
    rw [heq, PMF.uniformOfFintype_map_equiv]
  rw [hunif]
  suffices ∀ (n : ℕ),
      CloseTo
        ((PMF.uniformOfFintype (Fin n → Label (sortMod ms) (sortKeyLen ks) j)).map
          fun f => List.ofFn fun r => labelToWord ms ks (f r))
        (ProbComp.eval (OracleComp.replicate n
          (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))))
        (((n * (sortKeyLenAt ks j.val + 1) : ℕ) : ℝ≥0∞) / 2 ^ k) from this (m - 1)
  intro n
  induction n with
  | zero =>
      have heq : (PMF.uniformOfFintype (Fin 0 → Label (sortMod ms) (sortKeyLen ks) j)).map
            (fun f => List.ofFn fun r => labelToWord ms ks (f r)) =
          ProbComp.eval (OracleComp.replicate 0
            (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))) := by
        simp only [OracleComp.replicate, List.replicate_zero, List.mapM_nil, ProbComp.eval_pure,
          List.ofFn_zero, PMF.map, Function.comp_def, PMF.bind_const]
      rw [heq]; simp [CloseTo.refl]
  | succ n ih =>
      let eCons : Label (sortMod ms) (sortKeyLen ks) j ×
          (Fin n → Label (sortMod ms) (sortKeyLen ks) j) ≃
          (Fin (n + 1) → Label (sortMod ms) (sortKeyLen ks) j) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun f => (f 0, fun r => f r.succ)
          left_inv := fun ⟨_, _⟩ => by ext <;> rfl
          right_inv := fun f => by funext r; refine Fin.cases rfl (fun _ => rfl) r }
      have hu : (PMF.uniformOfFintype (Fin (n + 1) → Label (sortMod ms) (sortKeyLen ks) j)).map
            (fun f => List.ofFn fun r => labelToWord ms ks (f r)) =
          ((PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) j)).map
            (labelToWord ms ks)).bind fun w =>
          ((PMF.uniformOfFintype (Fin n → Label (sortMod ms) (sortKeyLen ks) j)).map
            fun f => List.ofFn fun r => labelToWord ms ks (f r)).map fun ws => w :: ws := by
        rw [← PMF.uniformOfFintype_map_equiv eCons, ← PMF.uniformOfFintype_prod, PMF.map_comp,
          PMF.map_bind, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun x => ?_)
        simp only [PMF.map_comp, Function.comp_def, eCons, Equiv.coe_fn_mk, List.ofFn_succ,
          Fin.cons_zero, Fin.cons_succ]
      have hr : ProbComp.eval (OracleComp.replicate (n + 1)
            (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))) =
          (ProbComp.eval (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val))).bind
            fun w =>
          (ProbComp.eval (OracleComp.replicate n
            (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val)))).map
            fun ws => w :: ws := by
        simp only [OracleComp.replicate, List.replicate_succ, List.mapM_cons, ProbComp.eval_bind,
          ProbComp.eval_pure, PMF.map, Function.comp_def]
      rw [hu, hr]
      have hhead : CloseTo
          ((PMF.uniformOfFintype (Label (sortMod ms) (sortKeyLen ks) j)).map (labelToWord ms ks))
          (ProbComp.eval (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val)))
          (((sortKeyLenAt ks j.val + 1 : ℕ) : ℝ≥0∞) / 2 ^ k) := by
        rw [← eval_map_labelToWord_sampleTypedLabel k ms ks j]
        exact (closeTo_sampleTypedLabel k ms ks j).map (labelToWord ms ks)
      refine (closeTo_bind_both hhead (fun w => ih.map fun ws => w :: ws)).mono (le_of_eq ?_)
      rw [← ENNReal.add_div, ← Nat.cast_add, Nat.succ_mul, Nat.add_comm]

private theorem closeTo_sampleSimTables_buildGates (k : ℕ) (ms ks : List ℕ) :
    ∀ (gs : List WordBMRGate) (Γ : List (Fin ms.length)) (outs : List ℕ)
      (hadm : (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).1 = true)
      (houts : outs.all (fun r =>
        decide (r < (gs.foldl (admissibleGateStep ms) (true, sortsOf Γ)).2.length)) = true)
      (acc : List (List (List ℕ))),
      CloseTo
        ((PMF.uniformOfFintype (Tables (sortKeyLen ks)
            (buildGates ms gs Γ outs hadm houts).2)).map
          fun R => acc.reverse ++ tablesToWord ms ks _ R)
        ((ProbComp.eval (OracleComp.iterate gs.length (simTablesStep k ms ks)
            ⟨gs.map WordBMRGate.toShape, sortsOf Γ, acc⟩)).map fun st => st.tablesRev.reverse)
        ((simTablesSampleCount ms ks (buildGates ms gs Γ outs hadm houts).2 : ℝ≥0∞) / 2 ^ k)
  | [], Γ, outs, _, _, acc => by
      simp only [buildGates, tablesToWord, simTablesSampleCount, List.append_nil, List.length_nil,
        OracleComp.iterate_zero, ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.bind_const,
        PMF.pure_bind, Nat.cast_zero, ENNReal.zero_div]
      exact CloseTo.refl _
  | g :: gs, Γ, outs, hadm, houts, acc => by
      rw [buildGates]
      have hg : admissibleGate ms (sortsOf Γ) g = true := by
        by_contra h
        simp [admissibleGateStep, h, foldl_admissibleGateStep_false'] at hadm
      by_cases h0 : g.kind = 0
      · rw [dite_eq_left h0]
        have ht : g.targetSort < ms.length := by
          simp only [admissibleGate, h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hg
          exact hg.1
        have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape =
            sortsOf (⟨g.targetSort, ht⟩ :: Γ) := by
          simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h0, sortsOf]
        have hnot2 : ¬ (2 ≤ g.toShape.kind) := by simp [WordBMRGate.toShape, h0]
        simp only [tablesToWord, simTablesSampleCount, List.length_cons, List.map_cons,
          OracleComp.iterate_succ_bind, simTablesStep, hnot2, ↓reduceIte, pure_bind, hstepSorts]
        exact closeTo_sampleSimTables_buildGates k ms ks gs _ outs _ _ acc
      · rw [dite_eq_right h0]
        by_cases h1 : g.kind = 1
        · rw [dite_eq_left h1]
          have harg : g.arg < Γ.length := by
            simp only [admissibleGate, h1, one_ne_zero, ↓reduceIte, Bool.and_eq_true,
              decide_eq_true_eq, sortsOf, List.length_map] at hg
            exact hg.1
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (Γ[g.arg] :: Γ) := by
            simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, sortsOf,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem harg]
          have hnot2 : ¬ (2 ≤ g.toShape.kind) := by simp [WordBMRGate.toShape, h1]
          simp only [tablesToWord, simTablesSampleCount, List.length_cons, List.map_cons,
            OracleComp.iterate_succ_bind, simTablesStep, hnot2, ↓reduceIte, pure_bind, hstepSorts]
          exact closeTo_sampleSimTables_buildGates k ms ks gs _ outs _ _ acc
        · rw [dite_eq_right h1]
          have h2 : g.kind = 2 ∧ g.arg < Γ.length ∧ g.targetSort < ms.length := by
            simp only [admissibleGate, h0, h1, ↓reduceIte] at hg
            split_ifs at hg with hk
            simp only [Bool.and_eq_true, decide_eq_true_eq, sortsOf, List.length_map] at hg
            exact ⟨hk, hg.1.1.1, hg.1.1.2⟩
          let i : Fin ms.length := Γ[g.arg]
          let j : Fin ms.length := ⟨g.targetSort, h2.2.2⟩
          have hs : (sortsOf Γ).getD g.arg 0 = i.val := by
            simp [sortsOf, i, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2.2.1]
          have hstepSorts : stepShapeSorts (sortsOf Γ) g.toShape = sortsOf (j :: Γ) := by
            simp [stepShapeSorts, shapeGateOutSort, WordBMRGate.toShape, h1, sortsOf, j]
          have hstepGate :
              admissibleGateStep ms (true, sortsOf Γ) g = (true, sortsOf (j :: Γ)) := by
            rw [admissibleGateStep, hg]
            simp only [Bool.true_and, ↓reduceIte, stepGateSorts, gateOutSort, h1, sortsOf,
              List.map_cons, j]
          have hadm' : (gs.foldl (admissibleGateStep ms) (true, sortsOf (j :: Γ))).1 = true := by
            simpa only [List.foldl_cons, hstepGate] using hadm
          have houts' : outs.all (fun r =>
              decide (r < (gs.foldl (admissibleGateStep ms)
                (true, sortsOf (j :: Γ))).2.length)) = true := by
            simpa only [List.foldl_cons, hstepGate] using houts
          have hUnif :
              (PMF.uniformOfFintype (Tables (sortKeyLen ks)
                  (MixedModulusCircuit.proj (refOfNat Γ g.arg h2.2.1)
                    (fun x => (g.projTable.getD x.val 0 : ZMod (sortMod ms j)))
                    (buildGates ms gs (j :: Γ) outs hadm' houts').2))).map
                (fun R => acc.reverse ++ tablesToWord ms ks _ R) =
              ((PMF.uniformOfFintype ({c : ZMod (sortMod ms i) // c ≠ 0} →
                  Label (sortMod ms) (sortKeyLen ks) j)).map (projTableToWord ms ks)).bind
                fun tbl =>
                (PMF.uniformOfFintype (Tables (sortKeyLen ks)
                    (buildGates ms gs (j :: Γ) outs hadm' houts').2)).map
                  fun R₂ => (tbl :: acc).reverse ++ tablesToWord ms ks _ R₂ := by
            change (PMF.uniformOfFintype (({c : ZMod (sortMod ms i) // c ≠ 0} →
                Label (sortMod ms) (sortKeyLen ks) j) ×
                Tables (sortKeyLen ks) (buildGates ms gs (j :: Γ) outs hadm' houts').2)).map
              (fun R => acc.reverse ++ (projTableToWord ms ks R.1 :: tablesToWord ms ks _ R.2)) = _
            rw [← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_map]
            simp only [PMF.map_comp, Function.comp_def, List.reverse_cons, List.append_assoc,
              List.singleton_append]
          have hSmp :
              (ProbComp.eval (OracleComp.iterate (g :: gs).length (simTablesStep k ms ks)
                ⟨(g :: gs).map WordBMRGate.toShape, sortsOf Γ, acc⟩)).map
                (fun st => st.tablesRev.reverse) =
              (ProbComp.eval (OracleComp.replicate (sortModAt ms i.val - 1)
                  (sampleLabelWord k (sortModAt ms j.val) (sortKeyLenAt ks j.val)))).bind fun tbl =>
                (ProbComp.eval (OracleComp.iterate gs.length (simTablesStep k ms ks)
                  ⟨gs.map WordBMRGate.toShape, sortsOf (j :: Γ), tbl :: acc⟩)).map
                  fun st => st.tablesRev.reverse := by
            simp only [List.length_cons, List.map_cons, OracleComp.iterate_succ_bind, simTablesStep,
              hstepSorts, ProbComp.eval_bind, PMF.map_bind]
            simp only [WordBMRGate.toShape, h2.1, le_refl, ↓reduceIte, hs, j, ProbComp.eval_bind,
              ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          rw [hUnif, hSmp]
          refine (closeTo_bind_both (closeTo_sampleProjTable k ms ks i j)
            (fun tbl => closeTo_sampleSimTables_buildGates k ms ks gs (j :: Γ) outs hadm' houts'
              (tbl :: acc))).mono ?_
          simp only [simTablesSampleCount, Nat.cast_add, ENNReal.add_div]
          exact le_rfl

/-- `simWord` on `(ch.circuit.shape, evalOutputsWord ms ch)` is
`((inputLabelSampleCount ks T.inSorts + simTablesSampleCount ms ks T.circuit) / 2 ^ k)`-close to
the word-encoded typed simulator `BMR16.simulate`. -/
theorem closeTo_simWord_simulate (ms ks : ℕ → List ℕ)
    (hash : List Bool → List Bool → List Bool) (k : ℕ) (ch : BMRChallenge)
    (hadm : admissibleBMR k (ms k) ch = true) :
    let T := toTypedChallenge k (ms k) ch hadm
    CloseTo
      ((ProbComp.eval (BMR16.simulate (hashAt hash k (ms k) (ks k)) (tweakAt k)
          T.circuit (T.circuit.eval T.input))).map (viewToWord (ms k) (ks k)))
      (ProbComp.eval (simWord ms ks hash k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩))
      (((inputLabelSampleCount (ks k) T.inSorts +
          simTablesSampleCount (ms k) (ks k) T.circuit : ℕ) : ℝ≥0∞) / 2 ^ k) := by
  intro T
  let f (A : List (List ℕ)) (tables : List (List (List ℕ))) : BMRView :=
    let out := evalShapeState hash k (ms k) (ks k) ch.circuit.shape tables A
    ⟨tables, A, decodeWord (ms k) (ks k) out.1 out.2 (evalOutputsWord (ms k) ch)⟩
  have htyped :
      (ProbComp.eval (BMR16.simulate (hashAt hash k (ms k) (ks k)) (tweakAt k)
          T.circuit (T.circuit.eval T.input))).map (viewToWord (ms k) (ks k)) =
      ((PMF.uniformOfFintype (Env (Label (sortMod (ms k)) (sortKeyLen (ks k))) T.inSorts)).map
          (envLabelsToWord (ms k) (ks k))).bind fun A =>
        ((PMF.uniformOfFintype (Tables (sortKeyLen (ks k)) T.circuit)).map
            (tablesToWord (ms k) (ks k) T.circuit)).map fun tables => f A tables := by
    simp only [BMR16.simulate, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun A =>
      congrArg (PMF.bind _) (funext fun R => congrArg PMF.pure ?_))
    rw [viewToWord_simulateWith, ← evalOutputsWord_eq_envResiduesToWord k (ms k) ch hadm]
  have hword :
      ProbComp.eval (simWord ms ks hash k ⟨ch.circuit.shape, evalOutputsWord (ms k) ch⟩) =
      (ProbComp.eval (sampleInputLabels k (ms k) (ks k) (sortsOf T.inSorts))).bind fun A =>
        (ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape)).map
          fun tables => f A tables := by
    dsimp only [simWord]
    rw [sortsOf_toTypedChallenge_inSorts]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def, f,
      WordBMRCircuit.shape]
  rw [htyped, hword]
  have hA : CloseTo
      ((PMF.uniformOfFintype (Env (Label (sortMod (ms k)) (sortKeyLen (ks k))) T.inSorts)).map
        (envLabelsToWord (ms k) (ks k)))
      (ProbComp.eval (sampleInputLabels k (ms k) (ks k) (sortsOf T.inSorts)))
      ((inputLabelSampleCount (ks k) T.inSorts : ℝ≥0∞) / 2 ^ k) := by
    rw [← eval_map_envLabelsToWord_sampleTypedInputLabels k (ms k) (ks k) T.inSorts]
    exact (closeTo_sampleTypedInputLabels k (ms k) (ks k) T.inSorts).map _
  have hT : CloseTo
      ((PMF.uniformOfFintype (Tables (sortKeyLen (ks k)) T.circuit)).map
        (tablesToWord (ms k) (ks k) T.circuit))
      (ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape))
      ((simTablesSampleCount (ms k) (ks k) T.circuit : ℝ≥0∞) / 2 ^ k) := by
    have hparts : (admissibleGates (ms k) ch.circuit.inputSorts ch.circuit.gates).1 = true ∧
        ch.circuit.outputs.all (fun r =>
          decide (r < (admissibleGates (ms k) ch.circuit.inputSorts ch.circuit.gates).2.length)) =
          true := by
      simp only [admissibleBMR, admissibleCircuit, Bool.and_eq_true] at hadm
      exact ⟨hadm.1.1.1, hadm.1.2⟩
    have hfold : admissibleGates (ms k) ch.circuit.inputSorts ch.circuit.gates =
        ch.circuit.gates.foldl (admissibleGateStep (ms k)) (true, sortsOf T.inSorts) := by
      have hinSorts : ch.circuit.inputSorts.all (fun s => decide (s < (ms k).length)) = true := by
        by_contra h
        have hf : (ch.circuit.inputSorts.all fun s => decide (s < (ms k).length)) = false := by
          cases hs : ch.circuit.inputSorts.all (fun s => decide (s < (ms k).length)) <;> simp_all
        have := hparts.1
        rw [admissibleGates, hf, foldl_admissibleGateStep_false'] at this
        exact absurd this Bool.false_ne_true
      rw [admissibleGates, hinSorts, sortsOf_toTypedChallenge_inSorts]
    have h0 := closeTo_sampleSimTables_buildGates k (ms k) (ks k) ch.circuit.gates
      T.inSorts ch.circuit.outputs (hfold ▸ hparts.1) (hfold ▸ hparts.2) []
    simp only [List.reverse_nil, List.nil_append] at h0
    have hiterEq :
        (ProbComp.eval (OracleComp.iterate ch.circuit.gates.length (simTablesStep k (ms k) (ks k))
          ⟨ch.circuit.gates.map WordBMRGate.toShape, sortsOf T.inSorts, []⟩)).map
          (fun st => st.tablesRev.reverse) =
        ProbComp.eval (sampleSimTables k (ms k) (ks k) ch.circuit.shape) := by
      rw [sortsOf_toTypedChallenge_inSorts]
      simp only [sampleSimTables, WordBMRCircuit.shape, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.map, Function.comp_def, List.length_map]
    rw [hiterEq] at h0
    exact h0
  refine (closeTo_bind_both hA (fun A => hT.map fun tables => f A tables)).mono ?_
  rw [Nat.cast_add, ENNReal.add_div]

end Cslib.Crypto.Garbling.BMR16
