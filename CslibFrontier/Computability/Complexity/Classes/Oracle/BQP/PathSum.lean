/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.PathSum
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
import CslibFrontier.Computability.Complexity.Classes.Oracle.QuantumPathSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Real simulation and Feynman path sums for quantum oracle circuits

1. **Real simulation of oracle circuits (`Cslib.Quantum.OracleCircuit.toRealOracleCodes`).**
   Replacing each phase gate by Aharonov's four-gate real block on an extra encoding qubit `m`
   (`Cslib.Quantum.PhaseGateCode.realCodes`, [Aharonov][Aharonov2003], Definition 1 and Theorem 2)
   while keeping every `.query` instruction unchanged simulates the oracle circuit through
   `Cslib.Quantum.realEncode`, instantiating `Cslib.Quantum.realSimulates_filterMap_flatMap`.
2. **Oracle path sum (`Cslib.Quantum.oracleAcceptGap`).** Along a branching path `π` of one bit per
   Hadamard gate, Hadamard and classical gates step via `Cslib.Quantum.pathStep` while each `.query`
   flips response qubit `a` by the membership answer of `A` on the `10*`-decoded query prefix.
   Instantiating `Cslib.Quantum.measureProb_onesAt_inst_eq_pairGap` at `Inst = Option GateCode`
   and `asGate = id` expresses the acceptance probability as `oracleAcceptGap / 2^h` (the
   uniform-circuit counterpart of [Fortnow and Rogers][FortnowRogers1999], Lemma 3.2).

## Main definitions

* `Cslib.Quantum.OracleCircuit.toRealOracleCodes`: realified oracle-circuit instructions represented
  as `Option GateCode` (`some g` for an elementary real gate, `none` for `.query`).
* `Cslib.Quantum.oraclePathStep`, `Cslib.Quantum.oraclePathRun`, `Cslib.Quantum.oracleAcceptGap`:
  signed path-sum simulation of a realified oracle circuit against a language oracle.

## Main results

* `Cslib.Quantum.OracleCircuit.realSimulates_toRealOracleCodes`: realification simulates any
  well-formed oracle circuit on `m + 1` qubits.
* `Cslib.Quantum.acceptProb_toRealOracleCodes_eq_gap`: acceptance probability equals
  `oracleAcceptGap / 2^h`.

## References

* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003],
  arXiv:quant-ph/0301040v1, Definition 1, Theorems 1 and 2
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [L. Fortnow, J. Rogers, *Complexity limitations on quantum computation*][FortnowRogers1999],
  Theorem 3.1, Lemma 3.2
-/

public section

namespace Cslib.Quantum

open Finset Matrix Turing.MultiTapeTM

/-! ### Real simulation of oracle circuits -/

/-- Interpret `Option GateCode` as an `OracleGateCode`: `some g` is the real elementary gate
`(false, g)` and `none` is `.query`. -/
@[expose] def realInstToOracleGate : Option GateCode → OracleGateCode
  | some g => .gate (false, g)
  | none => .query

/-- Realify an `OracleCircuit` on `m` qubits using encoding qubit `r = m`: each phase gate becomes
up to four real `GateCode`s (`PhaseGateCode.realCodes`) and each `.query` stays `none`. -/
@[expose] def OracleCircuit.toRealOracleCodes (r : ℕ) (codes : OracleCircuit) :
    List (Option GateCode) :=
  codes.flatMap fun
    | .gate c => (PhaseGateCode.realCodes r c).map some
    | .query => [none]

/-- Well-formedness of a realified instruction list on `m` qubits with `(a, b)`-query width. -/
@[expose] def RealOracleWellFormed (a b m : ℕ) : Option GateCode → Prop
  | some g => g.WellFormed m
  | none => a + b ≤ m

theorem OracleCircuit.wellFormed_toRealOracleCodes {a b m : ℕ} {codes : OracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed a b m) :
    ∀ inst ∈ OracleCircuit.toRealOracleCodes m codes, RealOracleWellFormed a b (m + 1) inst := by
  intro inst hinst
  obtain ⟨c, hc, hmem⟩ := List.mem_flatMap.mp hinst
  have hwf := hcodes c hc
  cases c with
  | gate pc =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hmem
    have hreal := PhaseGateCode.wellFormed_toRealCodes (m := m) (gs := [pc])
      (fun c' hc' => (List.mem_singleton.mp hc') ▸ hwf)
    exact hreal g (by simpa [PhaseGateCode.toRealCodes] using hg)
  | query =>
    rw [List.mem_singleton.mp hmem]
    exact Nat.le_succ_of_le hwf

private theorem realSimulates_xorQuery {a b m : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (hq : a + b ≤ m) :
    Circuit.RealSimulates [xorQuery H (Fin.castLEEmb (Nat.le_succ_of_le hq))]
      [xorQuery H (Fin.castLEEmb hq)] := by
  set e := Fin.castLEEmb hq
  set e' := Fin.castLEEmb (Nat.le_succ_of_le hq)
  have hnot_last : ¬∃ i : Fin (a + b), e' i = Fin.last m :=
    fun ⟨i, hi⟩ => Nat.ne_of_lt (Nat.lt_of_lt_of_le i.isLt hq) (congrArg Fin.val hi)
  refine Circuit.realSimulates_of_matrix fun z z' => ?_
  obtain ⟨⟨q, y, w'⟩, rfl⟩ := (queryRegisters e').symm.surjective z
  let w : {j : Fin m // ¬∃ i, e i = j} → Bool :=
    fun j => w' ⟨j.val.castSucc, fun ⟨i, hi⟩ => j.property ⟨i, Fin.castSucc_injective _ hi⟩⟩
  have hinit (y' : Fin b → Bool) :
      Fin.init ((queryRegisters e').symm (q, y', w')) = (queryRegisters e).symm (q, y', w) := by
    apply (queryRegisters e).injective
    simp only [Equiv.apply_symm_apply, queryRegisters_apply]
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
    · exact queryRegisters_symm_query e' q y' w' i
    · exact queryRegisters_symm_response e' q y' w' i
    · exact queryRegisters_symm_workspace e' q y' w' j.val.castSucc
        (fun ⟨i, hi⟩ => j.property ⟨i, Fin.castSucc_injective _ hi⟩)
  have hlast (y' : Fin b → Bool) :
      (queryRegisters e').symm (q, y', w') (Fin.last m) = w' ⟨Fin.last m, hnot_last⟩ :=
    queryRegisters_symm_workspace e' q y' w' (Fin.last m) hnot_last
  rw [← Circuit.eval_ket_apply, ← Circuit.eval_ket_apply, hinit y, hlast y,
    Circuit.eval_cons, Circuit.eval_nil, Circuit.eval_cons, Circuit.eval_nil,
    xorQuery_eval_apply, xorQuery_eval_apply, ket_apply, ket_apply,
    realEntry_of_im_eq_zero (by split_ifs <;> simp)]
  have heq : (queryRegisters e').symm (q, y + H q, w') = z' ↔
      (queryRegisters e).symm (q, y + H q, w) = Fin.init z' ∧
        w' ⟨Fin.last m, hnot_last⟩ = z' (Fin.last m) := by
    rw [← Fin.snoc_init_self z', eq_snoc_iff, hinit, hlast]
    simp
  by_cases hl : w' ⟨Fin.last m, hnot_last⟩ = z' (Fin.last m)
  · simp [heq, hl]
  · simp [heq, hl]

/-- **Realification simulates any well-formed oracle circuit on one extra qubit.** -/
theorem OracleCircuit.realSimulates_toRealOracleCodes {a b m : ℕ}
    (H : (Fin a → Bool) → Fin b → Bool) {codes : OracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed a b m) :
    (OracleCircuit.toCircuit (m + 1) H
      ((OracleCircuit.toRealOracleCodes m codes).map realInstToOracleGate)).RealSimulates
      (OracleCircuit.toCircuit m H codes) := by
  rw [OracleCircuit.toCircuit, List.filterMap_map, OracleCircuit.toRealOracleCodes,
    OracleCircuit.toCircuit]
  refine realSimulates_filterMap_flatMap (P := OracleGateCode.WellFormed a b m)
    (fun inst hwf => ?_) hcodes
  cases inst with
  | gate c =>
    have hleft :
        ((PhaseGateCode.realCodes m c).map some).filterMap
          (OracleGateCode.toPlacedGate? (m + 1) H ∘ realInstToOracleGate) =
        Circuit.ofCodes (m + 1) (PhaseGateCode.toRealCodes m [c]) := by
      simp [List.filterMap_map, Circuit.ofCodes, PhaseGateCode.toRealCodes, Function.comp_def,
        realInstToOracleGate, OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?]
    rw [hleft]
    exact PhaseGateCode.realSimulates_toRealCodes fun c' hc' =>
      (List.mem_singleton.mp hc') ▸ hwf
  | query =>
    have hq : a + b ≤ m := hwf
    have hq' : a + b ≤ m + 1 := Nat.le_succ_of_le hq
    simpa only [List.filterMap_cons, List.filterMap_nil, Function.comp_apply,
      realInstToOracleGate, OracleGateCode.toPlacedGate?, dite_eq_left hq, dite_eq_left hq'] using
      realSimulates_xorQuery H hq

theorem OracleCircuit.computableInPolyTime_toRealOracleCodes {γ : Type} {encIn : γ ↪ List Bool}
    {r : γ → ℕ} {codes : γ → OracleCircuit}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hcodes : ComputableInPolyTime codes encIn (encList encOracleGateCode)) :
    ComputableInPolyTime (fun c => OracleCircuit.toRealOracleCodes (r c) (codes c))
      encIn (encList (encOption encGateCode)) := by
  have hopt : ComputableInPolyTime
      (fun g : OracleGateCode => match g with | .gate c => some c | .query => none)
      encOracleGateCode (encOption encPhaseGateCode) :=
    ComputableInPolyTime.id'.of_enc_eq fun g => by cases g <;> rfl
  have hstep : ComputableInPolyTime
      (fun p : γ × OracleGateCode =>
        (match p.2 with | .gate c => some c | .query => none).elim
          ([none] : List (Option GateCode))
          (fun c => (PhaseGateCode.realCodes (r p.1) c).map some))
      (encProd encIn encOracleGateCode) (encList (encOption encGateCode)) := by
    refine ComputableInPolyTime.optionElimWithInput
      (hopt.comp (ComputableInPolyTime.snd _ _)) (.const [none]) ?_
    unfold PhaseGateCode.realCodes PhaseGateCode.phaseCodes
    fun_prop
  have hstep' : ComputableInPolyTime
      (fun p : γ × OracleGateCode =>
        match p.2 with
        | .gate c => (PhaseGateCode.realCodes (r p.1) c).map some
        | .query => [none])
      (encProd encIn encOracleGateCode) (encList (encOption encGateCode)) :=
    hstep.of_enc_eq fun ⟨_, g⟩ => by cases g <;> rfl
  unfold OracleCircuit.toRealOracleCodes
  exact ComputableInPolyTime.flatMapWith hstep' ComputableInPolyTime.id' hcodes

/-! ### Path-sum simulation of realified oracle circuits -/

/-- Number of Hadamard gates in a realified oracle-circuit instruction list. -/
@[expose] def oracleHadamardCount : List (Option GateCode) → ℕ
  | [] => 0
  | some (true, _, _) :: gs => oracleHadamardCount gs + 1
  | some (false, _, _) :: gs => oracleHadamardCount gs
  | none :: gs => oracleHadamardCount gs

theorem oracleHadamardCount_eq_countP (gs : List (Option GateCode)) :
    oracleHadamardCount gs =
      gs.countP fun inst => inst.elim false fun g => g.1 := by
  induction gs with
  | nil => rfl
  | cons inst gs ih =>
    cases inst with
    | none => simp [oracleHadamardCount, ih]
    | some g =>
      obtain ⟨_ | _, _, _⟩ := g <;>
        (rw [oracleHadamardCount, List.countP_cons, ih]; simp)

/-- One step of the signed path simulation against language oracle `A` with `(a, b)` query/response
widths: elementary gates follow `pathStep`, and `.query` (`none`) flips qubit `a` by the membership
bit of `decodeQueryWord (s.take a)` when `0 < b` and `a < s.length`. -/
@[expose] noncomputable def oraclePathStep (A : Set (List Bool)) (a b : ℕ) :
    (List Bool × List Bool × Bool) → Option GateCode → List Bool × List Bool × Bool
  | st, some g => pathStep st g
  | (s, π, σ), none =>
    open Classical in
    if 0 < b ∧ a < s.length then
      let ans := (decodeQueryWord (s.take a)).elim false fun w => decide (w ∈ A)
      (s.set a (s.getD a false ^^ ans), π, σ)
    else (s, π, σ)

/-- Full path run from initial register `x` along Hadamard-branching bits `π`. -/
@[expose] noncomputable def oraclePathRun (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x π : List Bool) : List Bool × Bool :=
  match gs.foldl (oraclePathStep A a b) (x, π, false) with
  | (s, _, σ) => (s, σ)

/-- Signed pair-path acceptance gap for qubit `0`. -/
@[expose] noncomputable def oracleAcceptGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x : List Bool) : ℤ :=
  ∑ π : Fin (oracleHadamardCount gs) → Bool,
    ∑ π' : Fin (oracleHadamardCount gs) → Bool,
      let r₁ := oraclePathRun A a b gs x (List.ofFn π)
      let r₂ := oraclePathRun A a b gs x (List.ofFn π')
      if r₁.1 = r₂.1 ∧ r₁.1.headD false = true then
        (if r₁.2 ^^ r₂.2 then -1 else 1) else 0

/-- Express `oracleAcceptGap` as `instOnesPairGap id _ [0]` so `BQP^A` counting shares
`Cslib.Complexity.instOnesPairGap_mem_GapPWithOracle`. -/
theorem oracleAcceptGap_eq_instOnesPairGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x : List Bool) :
    oracleAcceptGap A a b gs x =
      instOnesPairGap id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false))
        [0] gs x x := by
  have hstep : oraclePathStep A a b =
      instPathStep id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false)) := by
    funext ⟨s, π, σ⟩ inst
    cases inst with
    | some g => rfl
    | none =>
      simp only [oraclePathStep, instPathStep, id_eq, Bool.xor_false]
      split_ifs <;> rfl
  have hrun (π : List Bool) : oraclePathRun A a b gs x π =
      instPathRun id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false)) gs x π := by
    unfold oraclePathRun instPathRun
    conv_lhs => rw [hstep]
  have hcnt : oracleHadamardCount gs = instHadamardCount id gs := oracleHadamardCount_eq_countP gs
  unfold oracleAcceptGap instOnesPairGap
  simp only [hrun, List.all_cons, List.all_nil, Bool.and_true]
  generalize oracleHadamardCount gs = n at *
  subst hcnt
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun π' _ => ?_
  rcases instPathRun id (fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false))
    gs x (List.ofFn π) with ⟨_ | _, _⟩ <;> rfl

private theorem xorQuery_languageOracleTable_ket {a b m : ℕ} (A : Set (List Bool))
    (h : a + b ≤ m) (x : Fin m → Bool) :
    (xorQuery (languageOracleTable A a b) (Fin.castLEEmb h)).eval (ket x) =
      ket (if hb : 0 < b then
        Function.update x ⟨a, by omega⟩
          (x ⟨a, by omega⟩ ^^
            open Classical in
            (decodeQueryWord ((List.ofFn x).take a)).elim false fun w => decide (w ∈ A))
        else x) := by
  set emb := Fin.castLEEmb h
  obtain ⟨⟨q, y, w⟩, hx⟩ := (queryRegisters emb).symm.surjective x
  rw [← hx, xorQuery_eval_ket]
  congr 1
  have htake : (List.ofFn x).take a = List.ofFn q := by
    apply List.ext_getElem (by simp; omega)
    intro i hi₁ hi₂
    have him : i < m := by simp at hi₁; omega
    have hiq : i < a := by simpa using hi₂
    rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
    change x ⟨i, him⟩ = q ⟨i, hiq⟩
    rw [← hx]
    exact queryRegisters_symm_query emb q y w ⟨i, hiq⟩
  split_ifs with hb
  · funext k
    by_cases hk : (k : ℕ) < a
    · have hk_eq : k = emb (Fin.castAdd b ⟨k.val, hk⟩) := Fin.ext rfl
      rw [hk_eq, queryRegisters_symm_query,
        Function.update_of_ne (Fin.ne_of_val_ne (by simp [emb]; omega)),
        queryRegisters_symm_query]
    · by_cases hka : (k : ℕ) = a
      · have hk_eq : k = emb (Fin.natAdd a ⟨0, hb⟩) := Fin.ext (by simp [emb, hka])
        have hemb0 : emb (Fin.natAdd a ⟨0, hb⟩) = ⟨a, by omega⟩ := Fin.ext (by simp [emb])
        rw [hk_eq, queryRegisters_symm_response]
        conv_rhs => rw [hemb0, Function.update_self]
        simp only [Pi.add_apply, Bool.add_eq_xor]
        rw [languageOracleTable, show decide ((⟨0, hb⟩ : Fin b).val = 0) = true from rfl,
          Bool.true_and, languageOracleBit, hx, htake]
        congr 1
        rw [← hx, ← hemb0]
        exact (queryRegisters_symm_response emb q y w ⟨0, hb⟩).symm
      · by_cases hkab : (k : ℕ) < a + b
        · have hk_eq : k = emb (Fin.natAdd a ⟨k.val - a, by omega⟩) :=
            Fin.ext (by simp [emb]; omega)
          rw [hk_eq, queryRegisters_symm_response,
            Function.update_of_ne (Fin.ne_of_val_ne (by simp [emb]; omega)),
            queryRegisters_symm_response]
          simp only [Pi.add_apply, Bool.add_eq_xor]
          rw [languageOracleTable, decide_eq_false (by simp; omega), Bool.false_and, Bool.xor_false]
        · have hnot : ¬∃ i, emb i = k := by
            rintro ⟨i, rfl⟩
            have hi := i.isLt
            simp only [emb, Fin.castLEEmb_apply, Fin.val_castLE] at hkab
            omega
          rw [queryRegisters_symm_workspace emb q _ w k hnot,
            Function.update_of_ne (Fin.ne_of_val_ne hka),
            queryRegisters_symm_workspace emb q y w k hnot]
  · have hb0 : b = 0 := by omega
    subst hb0
    congr 2
    refine Prod.ext (funext fun i => Fin.elim0 i) rfl

/-- **Acceptance probability of a realified oracle circuit equals `oracleAcceptGap / 2^h`.** -/
theorem acceptProb_toRealOracleCodes_eq_gap {a b m : ℕ} (A : Set (List Bool))
    (gs : List (Option GateCode)) (hgs : ∀ inst ∈ gs, RealOracleWellFormed a b m inst)
    (x : Fin m → Bool) :
    measureProb
      (Circuit.run
        (OracleCircuit.toCircuit m (languageOracleTable A a b)
          (gs.map realInstToOracleGate)) x)
      (accepting m) =
      (oracleAcceptGap A a b gs (List.ofFn x) : ℝ) / 2 ^ oracleHadamardCount gs := by
  let qAction : Option GateCode → List Bool → List Bool × Bool :=
    fun _ s => ((oraclePathStep A a b (s, [], false) none).1, false)
  rw [OracleCircuit.toCircuit, List.filterMap_map, oracleAcceptGap_eq_instOnesPairGap,
    oracleHadamardCount_eq_countP]
  refine measureProb_onesAt_inst_eq_pairGap (asGate := id)
    (toPlaced := OracleGateCode.toPlacedGate? m (languageOracleTable A a b) ∘ realInstToOracleGate)
    (instWf := RealOracleWellFormed a b m) qAction
    (fun inst g hg hwf => by subst hg; exact ⟨hwf, rfl⟩)
    (fun inst hnone hwf => by
      subst hnone
      have hle : a + b ≤ m := hwf
      refine ⟨xorQuery (languageOracleTable A a b) (Fin.castLEEmb hle),
        by simp [realInstToOracleGate, OracleGateCode.toPlacedGate?, hle], fun z => ?_⟩
      refine ⟨if hb : 0 < b then
          Function.update z ⟨a, by omega⟩
            (z ⟨a, by omega⟩ ^^
              open Classical in
              (decodeQueryWord ((List.ofFn z).take a)).elim false fun w => decide (w ∈ A))
          else z, ?_, ?_⟩
      · by_cases hb : 0 < b
        · have ha : a < m := by omega
          have ha' : a < (List.ofFn z).length := by simpa using ha
          simp only [hb, ↓reduceDIte, qAction, oraclePathStep, ha', and_self, ↓reduceIte,
            List.getD_ofFn_of_lt z ha false, List.set_ofFn z ⟨a, ha⟩]
        · simp only [hb, ↓reduceDIte, qAction, oraclePathStep, false_and, ↓reduceIte]
      · simp only [qAction, Bool.false_eq_true, ↓reduceIte, one_smul]
        exact xorQuery_languageOracleTable_ket A hle z)
    (fun _ _ s => by
      dsimp only [qAction, oraclePathStep]
      split_ifs <;> simp [List.length_set])
    [0] gs hgs x

end Cslib.Quantum
