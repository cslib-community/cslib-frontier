/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Guard

/-!
# Moving quantum programs between wire layouts

The quantum counterpart of `CslibFrontier/Crypto/Protocols/UC/PPT/Link.lean`.

## Main definitions

* `remapWord`, `remapQueryTake`: rewrite the wire positions of a device word request.

## Main results

* `IsOraclePPTOn.simulate_remapQuery`, `simulate_remapQuery_qLowerWith`,
  `IsOraclePPTOn.qLowerWith_changePos`: changing the positions of a lowered program by a map
  computed in polynomial time keeps strict oracle PPT.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum Cslib.Probability Turing.MultiTapeTM

/-! ### Gate codes under a change of positions -/

section GateCode

/-- `remapCode` written out on the components of a code. -/
theorem remapCode_eq (φ : ℕ → ℕ) (c : PhaseGateCode) :
    remapCode φ c = ⟨c.isPhase, c.gate.isHadamard, φ c.gate.target, c.gate.controls.map φ⟩ := by
  obtain ⟨b, h, t, cs⟩ := c
  rfl

theorem remapCode_remapCode (φ ψ : ℕ → ℕ) (c : PhaseGateCode) :
    remapCode φ (remapCode ψ c) = remapCode (fun n => φ (ψ n)) c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp only [remapCode, List.map_map]
  rfl

/-- `remapCode` depends only on the map at the positions of the code. -/
theorem remapCode_congr {φ ψ : ℕ → ℕ} {c : PhaseGateCode} (ht : φ c.gate.target = ψ c.gate.target)
    (hcs : ∀ x ∈ c.gate.controls, φ x = ψ x) : remapCode φ c = remapCode ψ c := by
  obtain ⟨b, h, t, cs⟩ := c
  simp only [remapCode]
  rw [ht, List.map_congr_left hcs]

/-- The positions of a code that decodes on `m` wires are below `m`. -/
theorem positions_lt_of_toPlacedGate? {m : ℕ} {c : PhaseGateCode} {g : PlacedGate m}
    (hg : PhaseGateCode.toPlacedGate? m c = some g) :
    c.gate.target < m ∧ ∀ x ∈ c.gate.controls, x < m := by
  have hw : c.WellFormed m := PhaseGateCode.isSome_toPlacedGate?_iff.mp (by rw [hg]; rfl)
  obtain ⟨b, h, t, cs⟩ := c
  cases b with
  | false =>
    cases h with
    | false =>
      simp only [PhaseGateCode.WellFormed, GateCode.WellFormed] at hw
      exact ⟨hw.2.2 t (by simp), fun x hx => hw.2.2 x (by simp [hx])⟩
    | true =>
      simp only [PhaseGateCode.WellFormed, GateCode.WellFormed] at hw
      obtain ⟨ht, rfl⟩ := hw
      exact ⟨ht, by simp⟩
  | true =>
    simp only [PhaseGateCode.WellFormed] at hw
    exact ⟨hw.2.2 t (by simp), fun x hx => hw.2.2 x (by simp [hx])⟩

/-- The positions of the reference code of an elementary `k`-wire gate are below `k`. -/
theorem refGateCode_positions_lt {k : ℕ} {U : Gate k} (hU : Elementary U) :
    (refGateCode U).gate.target < k ∧ ∀ x ∈ (refGateCode U).gate.controls, x < k := by
  obtain ⟨g, hg, -⟩ := (codeDenotes_refGateCode hU).exists_toPlacedGate? (m := k) fun i => i.isLt
  exact positions_lt_of_toPlacedGate? hg

/-- Moving the code of an elementary gate at `p` along `φ` is its code at `φ ∘ p`. -/
theorem remapCode_gateCodeAt {k : ℕ} {U : Gate k} (hU : Elementary U) (φ : ℕ → ℕ)
    (p : Fin k → ℕ) : remapCode φ (gateCodeAt U p) = gateCodeAt U (fun i => φ (p i)) := by
  obtain ⟨ht, hcs⟩ := refGateCode_positions_lt hU
  unfold gateCodeAt
  rw [remapCode_remapCode]
  exact remapCode_congr (by simp only [ht, dite_true]) fun x hx => by
    simp only [hcs x hx, dite_true]

end GateCode

/-! ### Change of positions -/

section ChangePos

/-- Decoder of a port call word: the request word and the lent positions in unary. -/
noncomputable abbrev callDecoder : Decoder (encProd encBits (encList encUnary)) :=
  Decoder.pair Decoder.bits Decoder.unary.list

/-- Decoder of a gate code word (`encPhaseGateCode`). -/
noncomputable abbrev gateCodeDecoder : Decoder encPhaseGateCode :=
  let gate : Decoder encGateCode :=
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.unary Decoder.unary.list)).map
      (fun (hadamard, target, controls) => ⟨hadamard, target, controls⟩)
      (fun g => (g.isHadamard, g.target, g.controls))
      (fun _ => rfl) (fun _ => rfl)
  (Decoder.pair Decoder.bool gate).map (fun p => ⟨p.1, p.2⟩)
    (fun g => (g.isPhase, g.gate)) (fun _ => rfl) (fun _ => rfl)

/-- Rewrite every wire position of one word request along `φ`: the wires of a gate code
(`remapCode`), the wire of a measure request, and the lent positions of a port call. The device's
oracle query carries no position. -/
@[expose]
noncomputable def remapWord {Ch : Type} (φ : ℕ → ℕ) :
    (DeviceOperation ⊕ Ch) × List Bool → List Bool
  | (.inl .gate, w) => encPhaseGateCode (remapCode φ (gateCodeDecoder.decode w))
  | (.inl .query, w) => w
  | (.inl .measure, w) => encUnary (φ (Decoder.unary.decode w))
  | (.inr _, w) =>
      encProd encBits (encList encUnary) ((callDecoder.decode w).1, (callDecoder.decode w).2.map φ)

/-- Forward a word request with every wire position renamed. -/
@[expose]
noncomputable def remapQuery {Ch : Type} (φ : ℕ → ℕ) (r : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  ProbOracleComp.query (r.1, remapWord φ r)

/-- The stateless word handler that sends each request on, its positions rewritten along `φ`, and
reads at most `cap` bits of the reply. -/
@[expose]
noncomputable def remapQueryTake {Ch : Type} (φ : ℕ → ℕ) (cap : ℕ)
    (r : (DeviceOperation ⊕ Ch) × List Bool) :
    FunctionOracleComp (DeviceOperation ⊕ Ch) (List Bool) :=
  List.take cap <$> ProbOracleComp.query (spec := fun _ : (DeviceOperation ⊕ Ch) × List Bool =>
    List Bool) (r.1, remapWord φ r)

/-- Rewriting the positions of a word request is computed in polynomial time, for a map computed
in polynomial time from the input. -/
theorem computable_remapWord {α Ch : Type} [Finite Ch]
    {input : α ↪ List Bool} {φ : α → ℕ → ℕ}
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    ComputableInPolyTime
      (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => remapWord (φ pair.1) pair.2)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) encBits := by
  have ha : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.1)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) input := by fun_prop
  have hw : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.2)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits)) encBits := by fun_prop
  have hop : ComputableInPolyTime (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.1)
      (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits))
      (encFinite (DeviceOperation ⊕ Ch)) := by fun_prop
  refine ComputableInPolyTime.finite_cases
    (tag := fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => pair.2.1)
    (branch := fun (choice : DeviceOperation ⊕ Ch)
      (pair : α × ((DeviceOperation ⊕ Ch) × List Bool)) =>
        remapWord (φ pair.1) (choice, pair.2.2)) hop ?_
  rintro ((_ | _ | _) | c)
  · -- gate
    have hc : ComputableInPolyTime
        (fun pair : α × ((DeviceOperation ⊕ Ch) × List Bool) => gateCodeDecoder.decode pair.2.2)
        (encProd input (encProd (encFinite (DeviceOperation ⊕ Ch)) encBits))
        encPhaseGateCode := gateCodeDecoder.computableInPolyTime.comp hw
    have gate := encPhaseGateCode_gate_polyTime hc
    simp only [remapWord, remapCode_eq]
    have remapped := encPhaseGateCode_mk_polyTime (encPhaseGateCode_isPhase_polyTime hc)
      (encGateCode_mk_polyTime (encGateCode_isHadamard_polyTime gate)
        (hφ.comp (ha.prod (encGateCode_target_polyTime gate)))
        (ComputableInPolyTime.mapWith hφ ha (encGateCode_controls_polyTime gate)))
    exact ComputableInPolyTime.of_enc_eq remapped fun _ => rfl
  · -- query
    exact hw
  · -- measure
    exact ComputableInPolyTime.of_enc_eq
      (hφ.comp (ha.prod (Decoder.unary.computableInPolyTime.comp hw))) fun _ => rfl
  · -- port call
    have hd := callDecoder.computableInPolyTime.comp hw
    exact ComputableInPolyTime.of_enc_eq
      (hd.fst'.prod (ComputableInPolyTime.mapWith hφ ha hd.snd')) fun _ => rfl

/-- Reading `n ≤ cap` bits of a reply read up to `cap` bits is reading `n` bits. -/
theorem take_map_take_map_query {Q : Type} {n cap : ℕ} (h : n ≤ cap)
    (r : Q) (f : List Bool → List Bool) (hf : ∀ l, f l = l) :
    List.take n <$> (List.take cap <$> ProbOracleComp.query (spec := fun _ : Q => List Bool) r) =
      List.take n <$> (f <$> ProbOracleComp.query (spec := fun _ : Q => List Bool) r) := by
  rw [Functor.map_map, Functor.map_map]
  congr 1
  funext l
  simp only [List.take_take, Nat.min_eq_left h, hf]

section Device

variable {Ch Ch' : Type}
  (g : (DeviceOperation ⊕ Ch) × List Bool → FunctionOracleComp (DeviceOperation ⊕ Ch') (List Bool))
  (φ : ℕ → ℕ) (read : List Bool → List Bool)
  (hg : ∀ d w, g (.inl d, w) = read <$> remapQuery (Ch := Ch') φ (.inl d, w))
include hg

/-- A gate request, its positions rewritten, is the gate request of the moved code. -/
theorem simulate_gate_of_remap (c : PhaseGateCode) :
    ProbOracleComp.simulate g (DeviceProgram.gate (Operation := Ch) c) =
      DeviceProgram.gate (Operation := Ch') (remapCode φ c) := by
  simp only [DeviceProgram.gate, DeviceProgram.command, ProbOracleComp.simulate_map,
    ProbOracleComp.simulate_query, hg, remapQuery, remapWord, gateCodeDecoder.decode_enc]
  rw [Functor.map_map, Functor.map_map]
  rfl

/-- Measure requests, their positions rewritten, are the measure requests at the moved
positions. -/
theorem simulate_measureBits_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) :
    ∀ (k : ℕ) (p : Fin k → ℕ),
      ProbOracleComp.simulate g (measureBits (Ch := Ch) k p) =
        measureBits (Ch := Ch') k (fun i => φ (p i))
  | 0, _ => rfl
  | k + 1, p => by
    have ih := simulate_measureBits_of_remap hread k (fun i => p i.succ)
    simp only [measureBits, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure, ih,
      DeviceProgram.requestBit, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      hg, remapQuery, remapWord, Decoder.unary.decode_enc]
    have heq : (fun a => List.take 1 (read a)) = List.take 1 := funext hread
    rw [Functor.map_map read (List.take 1), heq]

/-- **Change of positions, one device operation.** -/
theorem simulate_lowerOp_of_remap (hread : ∀ w, (read w).take 1 = w.take 1) {V : Type}
    (pos pos' : WirePos V)
    (hpos : ∀ v, pos' v = φ (pos v)) (op : QOp V) :
    ProbOracleComp.simulate g (lowerOp (Ch := Ch) pos op) = lowerOp (Ch := Ch') pos' op := by
  obtain ⟨k, w, U | _⟩ := op
  · by_cases hU : Elementary U
    · rw [lowerOp_unitary pos w hU, lowerOp_unitary pos' w hU, simulate_gate_of_remap g φ read hg,
        remapCode_gateCodeAt hU]
      simp only [hpos]
    · have h1 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      have h2 : ¬ ∃ c : PhaseGateCode, CodeDenotes c (fun i => pos' (w i)) U :=
        fun ⟨_, hc⟩ => hU hc.elementary
      simp only [lowerOp, h1, h2, ite_false]
      rfl
  · simp only [lowerOp]
    rw [simulate_measureBits_of_remap g φ read hg hread]
    simp only [hpos]

end Device

/-- **Change of positions, one lowered call.** -/
theorem simulate_remapQueryTake_qLowerQuery {ιI V : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit cap : ℕ)
    (hcap : 1 ≤ cap) (hlimit : limit ≤ cap) (q : QOp V ⊕ (Σ i : ιI, LI i ↪ V)) :
    ProbOracleComp.simulate (remapQueryTake φ cap) (qLowerQuery iI lend pos limit q) =
      qLowerQuery iI lend pos' limit q := by
  rcases q with op | ⟨i, e⟩
  · exact simulate_lowerOp_of_remap (remapQueryTake φ cap) φ (List.take cap) (fun _ _ => rfl)
      (fun w => by rw [List.take_take, Nat.min_eq_left hcap]) pos pos' hpos op
  · simp only [qLowerQuery, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query,
      remapQueryTake, remapWord, callDecoder.decode_enc]
    rw [take_map_take_map_query hlimit _ id fun _ => rfl, id_map]
    simp only [lentPositions, List.map_ofFn, hpos]
    rfl

/-- **Change of positions, lowered programs**: rewriting the positions of every request of a
lowered program along `φ` is lowering it at the rewritten positions. -/
theorem simulate_remapQueryTake_qLowerWith {ιI V α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit cap : ℕ)
    (hcap : 1 ≤ cap) (hlimit : limit ≤ cap) (program : ProbOracleComp (QPorts V LI I) α) :
    ProbOracleComp.simulate (remapQueryTake φ cap) (qLowerWith iI lend pos limit program) =
      qLowerWith iI lend pos' limit program := by
  rw [qLowerWith, ProbOracleComp.simulate_simulate, qLowerWith]
  congr 1
  funext q
  exact simulate_remapQueryTake_qLowerQuery iI lend pos pos' φ hpos limit cap hcap hlimit q

/-- Rewriting requests of a strict oracle-PPT word program preserves its strict clock.
The caller's clock bounds the reply prefix that it can inspect. -/
theorem IsOraclePPTOn.simulate_remapQuery {α β Ch : Type} [DecidableEq Ch]
    {input : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp (DeviceOperation ⊕ Ch) β} {φ : α → ℕ → ℕ}
    (hprogram : IsOraclePPTOn input output program)
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary) :
    IsOraclePPTOn input output
      (fun a => ProbOracleComp.simulate (remapQuery (φ a)) (program a)) := by
  let _ := hprogram.finite_operations
  let _ : Finite Ch := Finite.of_injective (Sum.inr : Ch → DeviceOperation ⊕ Ch) Sum.inr_injective
  exact hprogram.simulate_guardedQueries (valid := fun _ => true)
    (encode := fun x => (x.2.1, remapWord (φ x.1) x.2))
    (operationEncoding := encFinite _) (ComputableInPolyTime.const true)
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).prod
      (computable_remapWord hφ))

/-- Lowering after a change of wire positions is the same program as forwarding the
renamed word requests. -/
theorem simulate_remapQuery_qLowerWith {ιI V α : Type} {LI I : ιI → Type}
    (iI : WordInterface I) {lendCard : ιI → ℕ} (lend : ∀ i, LI i ≃ Fin (lendCard i))
    (pos pos' : WirePos V) (φ : ℕ → ℕ) (hpos : ∀ v, pos' v = φ (pos v)) (limit : ℕ)
    (program : ProbOracleComp (QPorts V LI I) α) :
    ProbOracleComp.simulate (remapQuery φ) (qLowerWith iI lend pos limit program) =
      qLowerWith iI lend pos' limit program := by
  have heq (g : ℕ → ℕ) (p : WirePos V) (hp : ∀ v, p v = g (pos v)) :=
    simulate_remapQueryTake_qLowerWith iI lend pos p g hp limit (limit + 1)
      (Nat.le_add_left 1 _) (Nat.le_succ _) program
  conv_lhs => rw [← heq id pos (fun _ => rfl), ProbOracleComp.simulate_simulate]
  rw [← heq φ pos' hpos]
  congr 1
  funext ⟨d, w⟩
  simp only [remapQueryTake, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query, remapQuery]
  rcases d with (_ | _ | _) | c <;>
    simp only [remapWord, gateCodeDecoder.decode_enc, callDecoder.decode_enc,
      Decoder.unary.decode_enc, remapCode_remapCode, List.map_id, id_eq]

/-- **Change of positions keeps strict oracle QPT**: a family of lowered programs that is strict
oracle PPT at the positions `pos` is strict oracle PPT at any positions `pos'` obtained from `pos`
by a map computed in polynomial time (in unary, from the input and the position). For the link
(frame to interleaved positions) and for `pair` (`own` to `2 * own`). -/
theorem IsOraclePPTOn.qLowerWith_changePos {ιI α β : Type} {V : α → Type} {LI : α → ιI → Type}
    {I : ιI → Type} {iI : WordInterface I} {card : α → ιI → ℕ}
    {lend : ∀ a i, LI a i ≃ Fin (card a i)} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {pos pos' : ∀ a, WirePos (V a)} {limit : α → ℕ}
    {program : ∀ a, ProbOracleComp (QPorts (V a) (LI a) I) β} (φ : α → ℕ → ℕ)
    (h : IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos a) (limit a) (program a)))
    (hφ : ComputableInPolyTime (fun x : α × ℕ => φ x.1 x.2) (encProd input encUnary) encUnary)
    (hpos : ∀ a v, pos' a v = φ a (pos a v)) :
    IsOraclePPTOn input output
      (fun a => qLowerWith iI (lend a) (pos' a) (limit a) (program a)) := by
  refine _root_.Cslib.Probability.IsOraclePPTOn.of_eq
    (IsOraclePPTOn.simulate_remapQuery h hφ) fun a => ?_
  exact simulate_remapQuery_qLowerWith iI (lend a) (pos a) (pos' a) (φ a) (hpos a) (limit a)
    (program a)

end ChangePos

end Cslib.Crypto.Protocols.UC.Quantum
