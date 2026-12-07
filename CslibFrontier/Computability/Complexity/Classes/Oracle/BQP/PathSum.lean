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
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Real simulation and Feynman path sums for quantum oracle circuits

1. **Real simulation of oracle circuits (`Cslib.Quantum.OracleCircuit.toRealOracleCodes`).**
   Replacing each phase gate by Aharonov's four-gate real block on an extra encoding qubit `m`
   (`Cslib.Quantum.PhaseGateCode.realCodes`, [Aharonov][Aharonov2003], Definition 1 and Theorem 2)
   while keeping every `.query` instruction unchanged simulates the oracle circuit through
   `Cslib.Quantum.realEncode`: by `Cslib.Quantum.xorQuery_matrix_apply`, `xorQuery` is a `0`–`1`
   permutation matrix with zero imaginary part leaving `Fin.last m` untouched, so
   `Cslib.Quantum.Circuit.realSimulates_of_matrix` certifies its real simulation.
2. **Oracle path sum (`Cslib.Quantum.oracleAcceptGap`).** Along a branching path `π` of one bit per
   Hadamard gate, Hadamard and classical gates step via `Cslib.Quantum.pathStep` while each `.query`
   flips response qubit `a` by the membership answer of `A` on the `10*`-decoded query prefix.
   Summing signed pairs of paths expresses the acceptance probability as `oracleAcceptGap / 2^h`
   (the uniform-circuit counterpart of [Fortnow and Rogers][FortnowRogers1999], Lemma 3.2).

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

private theorem xorQuery_matrix_apply {a b n : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (h : a + b ≤ n) (z z' : Fin n → Bool) :
    ((Circuit.matrix [xorQuery H (Fin.castLEEmb h)] : Matrix _ _ ℂ) z z') =
      if (∀ i : Fin a, z ⟨i.val, by omega⟩ = z' ⟨i.val, by omega⟩) ∧
         (∀ i : Fin b,
           (z ⟨a + i.val, by omega⟩ + H (fun k => z ⟨k.val, by omega⟩) i) =
             z' ⟨a + i.val, by omega⟩) ∧
         (∀ j : Fin n, a + b ≤ j.val → z j = z' j)
      then 1 else 0 := by
  rw [← Circuit.eval_ket_apply, Circuit.eval_cons, Circuit.eval_nil]
  set e := Fin.castLEEmb h
  have he1 (i : Fin a) : e (Fin.castAdd b i) = ⟨i.val, by omega⟩ := Fin.ext rfl
  have he2 (i : Fin b) : e (Fin.natAdd a i) = ⟨a + i.val, by omega⟩ :=
    Fin.ext (by simp [e])
  obtain ⟨⟨q, y, w⟩, hz⟩ := (queryRegisters e).symm.surjective z
  have hqzw : (q, y, w) = queryRegisters e z := (queryRegisters e).symm_apply_eq.mp hz
  have hq : q = fun k : Fin a => z ⟨k.val, by omega⟩ :=
    (congrArg Prod.fst hqzw).trans (by rw [queryRegisters_apply]; funext k; dsimp only; rw [he1])
  have hy : y = fun i : Fin b => z ⟨a + i.val, by omega⟩ :=
    (congrArg (fun p => p.2.1) hqzw).trans
      (by rw [queryRegisters_apply]; funext i; dsimp only; rw [he2])
  have hw : w = fun j : {j // ¬∃ i, e i = j} => z j.val := by
    simpa [queryRegisters_apply] using congrArg (Prod.snd ∘ Prod.snd) hqzw
  conv_lhs => rw [← hz, xorQuery_eval_apply, ket_apply]
  refine if_congr ?_ rfl rfl
  rw [(queryRegisters e).symm_apply_eq, queryRegisters_apply, Prod.ext_iff, Prod.ext_iff,
    funext_iff, funext_iff, funext_iff, Subtype.forall]
  simp only [hq, hy, hw, he1, he2, Pi.add_apply]
  have hws : (∀ (j : Fin n), (¬∃ i : Fin (a + b), e i = j) → z j = z' j) ↔
      ∀ j : Fin n, a + b ≤ j.val → z j = z' j := by
    refine forall_congr' fun j => imp_congr_left ⟨fun hnot => ?_, fun hle ⟨i, hi⟩ => ?_⟩
    · by_contra hlt
      exact hnot ⟨⟨j.val, Nat.lt_of_not_le hlt⟩, Fin.ext rfl⟩
    · have : i.val = j.val := by simpa [e] using congrArg Fin.val hi
      omega
  rw [hws]

private theorem realSimulates_xorQuery {a b m : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (hq : a + b ≤ m) :
    Circuit.RealSimulates [xorQuery H (Fin.castLEEmb (Nat.le_succ_of_le hq))]
      [xorQuery H (Fin.castLEEmb hq)] := by
  have hq' : a + b ≤ m + 1 := Nat.le_succ_of_le hq
  refine Circuit.realSimulates_of_matrix fun z z' => ?_
  rw [xorQuery_matrix_apply H hq' z z', xorQuery_matrix_apply H hq (Fin.init z) (Fin.init z'),
    realEntry_of_im_eq_zero (by split_ifs <;> simp)]
  have hws : (∀ j : Fin (m + 1), a + b ≤ j.val → z j = z' j) ↔
      (z (Fin.last m) = z' (Fin.last m) ∧
        ∀ j : Fin m, a + b ≤ j.val → (Fin.init z) j = (Fin.init z') j) :=
    ⟨fun h => ⟨h (Fin.last m) (by simp [hq]), fun j hj => h j.castSucc (by simpa using hj)⟩,
      fun ⟨hlast, hinit⟩ j => Fin.lastCases (fun _ => hlast)
        (fun j₀ hj => hinit j₀ (by simpa using hj)) j⟩
  by_cases hlast : z (Fin.last m) = z' (Fin.last m)
  · rw [ite_eq_left hlast]
    refine if_congr ?_ rfl rfl
    simp only [hws, hlast, true_and, Fin.init]
    rfl
  · rw [ite_eq_right hlast]
    exact ite_eq_right fun ⟨_, _, hall⟩ => hlast (hws.mp hall).1

/-- **Realification simulates any well-formed oracle circuit on one extra qubit.** -/
theorem OracleCircuit.realSimulates_toRealOracleCodes {a b m : ℕ}
    (H : (Fin a → Bool) → Fin b → Bool) {codes : OracleCircuit}
    (hcodes : ∀ inst ∈ codes, inst.WellFormed a b m) :
    (OracleCircuit.toCircuit (m + 1) H
      ((OracleCircuit.toRealOracleCodes m codes).map realInstToOracleGate)).RealSimulates
      (OracleCircuit.toCircuit m H codes) := by
  induction codes with
  | nil => exact Circuit.RealSimulates.nil
  | cons inst rest ih =>
    simp only [toRealOracleCodes, List.flatMap_cons, List.map_append, toCircuit_append]
    have hwf := hcodes inst List.mem_cons_self
    have hrest : OracleCircuit.toCircuit m H (inst :: rest) =
        OracleCircuit.toCircuit m H [inst] ++ OracleCircuit.toCircuit m H rest :=
      List.filterMap_append (l := [inst]) (l' := rest)
    rw [hrest]
    refine Circuit.RealSimulates.append ?_
      (ih fun c hc => hcodes c (List.mem_cons_of_mem _ hc))
    cases inst with
    | gate c =>
      have hmap : ((PhaseGateCode.realCodes m c).map some).map realInstToOracleGate =
          (PhaseGateCode.toRealCodes m [c]).map fun g => OracleGateCode.gate (false, g) := by
        simp [PhaseGateCode.toRealCodes, List.map_map, realInstToOracleGate]
      rw [hmap, OracleCircuit.toCircuit_map_gateCode]
      have hpc : OracleCircuit.toCircuit m H [.gate c] = Circuit.ofPhaseCodes m [c] :=
        OracleCircuit.toCircuit_map_gate H [c]
      rw [hpc]
      exact PhaseGateCode.realSimulates_toRealCodes fun c' hc' =>
        (List.mem_singleton.mp hc') ▸ hwf
    | query =>
      have hq : a + b ≤ m := hwf
      have hq' : a + b ≤ m + 1 := Nat.le_succ_of_le hq
      simp only [List.map_cons, List.map_nil, realInstToOracleGate, OracleCircuit.toCircuit,
        List.filterMap_cons, List.filterMap_nil, OracleGateCode.toPlacedGate?, hq, hq', ↓reduceDIte]
      exact realSimulates_xorQuery H hq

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

/-- Signed amplitude count for outcome `y` from basis state `x`. -/
private noncomputable def oraclePathGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x y : List Bool) : ℤ :=
  ∑ π : Fin (oracleHadamardCount gs) → Bool,
    match oraclePathRun A a b gs x (List.ofFn π) with
    | (s, σ) => if s = y then (if σ then -1 else 1) else 0

/-- Signed pair-path acceptance gap for qubit `0`. -/
@[expose] noncomputable def oracleAcceptGap (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x : List Bool) : ℤ :=
  ∑ π : Fin (oracleHadamardCount gs) → Bool,
    ∑ π' : Fin (oracleHadamardCount gs) → Bool,
      let r₁ := oraclePathRun A a b gs x (List.ofFn π)
      let r₂ := oraclePathRun A a b gs x (List.ofFn π')
      if r₁.1 = r₂.1 ∧ r₁.1.headD false = true then
        (if r₁.2 ^^ r₂.2 then -1 else 1) else 0

private theorem length_foldl_oraclePathStep (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (s π : List Bool) (σ : Bool) :
    (gs.foldl (oraclePathStep A a b) (s, π, σ)).1.length = s.length := by
  induction gs generalizing s π σ with
  | nil => rfl
  | cons inst gs ih =>
    cases inst with
    | some g =>
      obtain ⟨_ | _, t, cs⟩ := g <;>
        simp only [List.foldl_cons, oraclePathStep, pathStep, ih, List.length_set]
    | none =>
      simp only [List.foldl_cons, oraclePathStep]
      split_ifs <;> simp only [ih, List.length_set]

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

private noncomputable def oracleTerm (A : Set (List Bool)) (a b : ℕ)
    (gs : List (Option GateCode)) (x y : List Bool) (σ : Bool) (π : List Bool) : ℤ :=
  if (gs.foldl (oraclePathStep A a b) (x, π, σ)).1 = y then
    (if (gs.foldl (oraclePathStep A a b) (x, π, σ)).2.2 then -1 else 1)
  else 0

private theorem sgn_mul_run_realOracle_apply {a b m : ℕ} (A : Set (List Bool))
    (gs : List (Option GateCode)) (hgs : ∀ inst ∈ gs, RealOracleWellFormed a b m inst)
    (x y : Fin m → Bool) (σ : Bool) :
    (if σ then (-1 : ℂ) else 1) *
        (Circuit.run
          (OracleCircuit.toCircuit m (languageOracleTable A a b)
            (gs.map realInstToOracleGate)) x).ofLp y =
      (∑ π : Fin (oracleHadamardCount gs) → Bool,
        (oracleTerm A a b gs (List.ofFn x) (List.ofFn y) σ (List.ofFn π) : ℂ)) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ oracleHadamardCount gs := by
  induction gs generalizing x σ with
  | nil =>
    have hterm (π : List Bool) : oracleTerm A a b [] (List.ofFn x) (List.ofFn y) σ π =
        if x = y then (if σ then -1 else 1) else 0 := by
      by_cases h : x = y <;> simp [oracleTerm, h]
    simp only [List.map_nil, OracleCircuit.toCircuit, List.filterMap_nil, Circuit.run,
      Circuit.eval_nil, ket_apply, hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp only [oracleHadamardCount, pow_zero, one_smul, mul_one]
    rcases eq_or_ne x y with rfl | hne
    · cases σ <;> simp
    · simp [hne, Ne.symm hne]
  | cons inst gs ih =>
    have hgs' : ∀ i ∈ gs, RealOracleWellFormed a b m i :=
      fun i hi => hgs i (List.mem_cons_of_mem _ hi)
    have hwf := hgs inst List.mem_cons_self
    cases inst with
    | none =>
      have hq : a + b ≤ m := hwf
      simp only [List.map_cons, realInstToOracleGate, OracleCircuit.toCircuit,
        List.filterMap_cons, OracleGateCode.toPlacedGate?, hq, ↓reduceDIte,
        Circuit.run, Circuit.eval_cons]
      rw [xorQuery_languageOracleTable_ket A hq x, ← Circuit.run, ← OracleCircuit.toCircuit,
        ih hgs']
      simp only [oracleHadamardCount]
      congr 1
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      by_cases hb : 0 < b
      · have ha : a < m := by omega
        have ha' : a < (List.ofFn x).length := by simpa using ha
        have hstep : oraclePathStep A a b (List.ofFn x, List.ofFn π, σ) none =
            (List.ofFn (Function.update x ⟨a, ha⟩
              (x ⟨a, ha⟩ ^^
                open Classical in
                (decodeQueryWord ((List.ofFn x).take a)).elim false fun w => decide (w ∈ A))),
              List.ofFn π, σ) := by
          simp only [oraclePathStep, hb, ha', and_self, ↓reduceIte,
            List.getD_ofFn_of_lt x ha false, List.set_ofFn x ⟨a, ha⟩]
        rw [dite_eq_left hb]
        simp only [oracleTerm, List.foldl_cons, hstep]
      · have hnot : ¬(0 < b ∧ a < (List.ofFn x).length) := fun h => hb h.1
        rw [dite_eq_right hb]
        simp only [oracleTerm, List.foldl_cons, oraclePathStep, hnot, ↓reduceIte]
    | some g =>
      obtain ⟨pg, hpg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hwf)
      have hrun (z : Fin m → Bool) :
          Circuit.run (OracleCircuit.toCircuit m (languageOracleTable A a b)
            ((some g :: gs).map realInstToOracleGate)) z =
          Circuit.eval (OracleCircuit.toCircuit m (languageOracleTable A a b)
            (gs.map realInstToOracleGate)) (pg.eval (ket z)) := by
        rw [List.map_cons, realInstToOracleGate, OracleCircuit.toCircuit, List.filterMap_cons,
          OracleGateCode.toPlacedGate?, PhaseGateCode.toPlacedGate?, hpg,
          Circuit.run, Circuit.eval_cons, ← OracleCircuit.toCircuit]
      obtain ⟨hflag, t, cs⟩ := g
      cases hflag
      · have ht : t < m := hwf.2.2 t List.mem_cons_self
        rw [hrun, GateCode.eval_toPlacedGate_ket hpg ht, ← Circuit.run, ih hgs']
        simp only [oracleHadamardCount, oracleTerm, List.foldl_cons, oraclePathStep, pathStep,
          List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rfl
      · have ht : t < m := hwf.1
        cases hwf.2
        have hterm (c : Bool) (π' : Fin (oracleHadamardCount gs) → Bool) :
            oracleTerm A a b (some (true, t, []) :: gs) (List.ofFn x) (List.ofFn y) σ
              (List.ofFn (Fin.cons c π' : Fin (oracleHadamardCount gs + 1) → Bool)) =
            oracleTerm A a b gs (List.ofFn (Function.update x ⟨t, ht⟩ c)) (List.ofFn y)
              (σ ^^ (x ⟨t, ht⟩ && c)) (List.ofFn π') := by
          simp only [oracleTerm, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons,
            oraclePathStep, pathStep, List.headD_cons, List.tail_cons,
            List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨t, ht⟩]
        rw [hrun, GateCode.eval_toPlacedGate_hadamard_ket hpg ht, map_sum, oracleHadamardCount,
          ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
          WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Fin.consEquiv_apply, hterm, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        have hih := ih hgs' (Function.update x ⟨t, ht⟩ c) (σ ^^ (x ⟨t, ht⟩ && c))
        have hsgn : (if σ ^^ (x ⟨t, ht⟩ && c) then (-1 : ℂ) else 1) =
            (if σ then (-1 : ℂ) else 1) * (if x ⟨t, ht⟩ && c then (-1 : ℂ) else 1) := by
          cases σ <;> cases (x ⟨t, ht⟩ && c) <;> simp
        rw [Circuit.run, hsgn] at hih
        rw [pow_succ]
        linear_combination (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * hih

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
  have hamp (y : Fin m → Bool) :
      (Circuit.run
        (OracleCircuit.toCircuit m (languageOracleTable A a b)
          (gs.map realInstToOracleGate)) x).ofLp y =
      (oraclePathGap A a b gs (List.ofFn x) (List.ofFn y) : ℂ) *
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ oracleHadamardCount gs := by
    have h := sgn_mul_run_realOracle_apply A gs hgs x y false
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
    rw [h, oraclePathGap, Int.cast_sum]
    rfl
  have hnorm (g : ℤ) :
      ‖(g : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ oracleHadamardCount gs‖ ^ 2 =
        (g : ℝ) ^ 2 / 2 ^ oracleHadamardCount gs := by
    rw [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, sq_abs, ← pow_mul, mul_comm _ 2, pow_mul,
      inv_pow, Real.sq_sqrt (by norm_num), inv_pow, ← div_eq_mul_inv]
  rw [measureProb]
  simp only [hamp, hnorm, ← Finset.sum_div]
  congr 1
  have hsum :
      ∑ y ∈ accepting m, oraclePathGap A a b gs (List.ofFn x) (List.ofFn y) ^ 2 =
        oracleAcceptGap A a b gs (List.ofFn x) := by
    simp only [sq, oraclePathGap, Finset.sum_mul_sum, oracleAcceptGap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π' _ => ?_
    have hs : (oraclePathRun A a b gs (List.ofFn x) (List.ofFn π)).1.length = m := by
      unfold oraclePathRun
      rcases hr : gs.foldl (oraclePathStep A a b) (List.ofFn x, List.ofFn π, false) with ⟨s, _, σ⟩
      have hlen := length_foldl_oraclePathStep A a b gs (List.ofFn x) (List.ofFn π) false
      rw [hr] at hlen
      simpa using hlen
    rcases hr₁ : oraclePathRun A a b gs (List.ofFn x) (List.ofFn π) with ⟨s, σ⟩
    rcases hr₂ : oraclePathRun A a b gs (List.ofFn x) (List.ofFn π') with ⟨s', σ'⟩
    rw [hr₁] at hs
    dsimp only at hs ⊢
    let ys : Fin m → Bool := fun i => s[i.val]'(by omega)
    have hs₀ : s = List.ofFn ys := by
      refine List.ext_getElem (by simp [hs]) fun i _ _ => ?_
      simp [ys]
    have hiff (y : Fin m → Bool) : s = List.ofFn y ↔ y = ys := by
      rw [hs₀, List.ofFn_inj, eq_comm]
    simp only [hiff, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' (accepting m) ys]
    have hacc : ys ∈ accepting m ↔ s.headD false = true := by
      by_cases hm : 0 < m
      · rw [mem_accepting hm]
        rcases s with _ | ⟨b₀, _⟩
        · simp at hs
          omega
        · rfl
      · have hs_nil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        simp [hs_nil, accepting, onesAt, hm]
    by_cases h₀ : ys ∈ accepting m
    · simp only [h₀, ↓reduceIte, ← hs₀, hacc.mp h₀, and_true]
      rcases eq_or_ne s s' with rfl | hne
      · cases σ <;> cases σ' <;> simp
      · simp [hne, Ne.symm hne]
    · simp only [h₀, ↓reduceIte, mt hacc.mpr h₀, Bool.false_eq_true, and_false]
  exact_mod_cast hsum

end Cslib.Quantum
