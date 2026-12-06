/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.TreeEval.Ary.Packed.QueryGate
public import CslibFrontier.Computability.TreeEval.Ary.Packed.GateInterpolationSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import CslibFrontier.Tactic.EncLen

/-!
# Native components of the same-input packed interpolation loop

All parameters, assignment and sum counters, the point and the supplier context are charged in
the encoded caller state. Supplier initialization and extracting its answer have explicit native
space premises. These local certificates feed the existing query-machine compiler; the supplier
run-state bounds and the assignment limit are additional obligations of its consumer.
-/

public section

namespace Cslib.TreeEval.Ary.Packed.QueryGate

open Turing MultiTapeTM ComputableInSpace Reader

variable {γ τ : Type}

/-- Binary grid parameters: framed modulus, framed alphabet size, and unframed coordinate count. -/
enc_structure encGridParams : GridParams where
  modulus : encNat, alphabet : encNat, coords : encNat

/-- Binary parameters: framed supplier context, framed grid parameters, framed point, and unframed
assignment limit. -/
enc_structure encParams (encG : γ ↪ List Bool) : Params γ where
  context : encG, grid : encGridParams, point : (encList encNat), limit : encNat

/-- One caller state: framed parameters, framed assignment counter, and unframed accumulator. -/
enc_structure encState (encG : γ ↪ List Bool) : State γ where
  params : (encParams encG), counter : encNat, acc : encNat

/-- The active caller or one suspended caller with one callee state. -/
abbrev encMachineState (encG : γ ↪ List Bool) (encT : τ ↪ List Bool) :
    State γ ⊕ (State γ × τ) ↪ List Bool :=
  encSum (encState encG) (encProd (encState encG) encT)

/-- A completed-call prefix stores only its parameters and binary counters. In particular,
the number of table assignments does not multiply the retained point or context. -/
theorem sumState_encoding_le (encG : γ ↪ List Bool) (q : Params γ)
    (table : ℕ → ℕ) (j : ℕ) (hj : j ≤ q.limit) (hp : 0 < q.grid.modulus) :
    (encState encG (sumState q table j)).length ≤
      8 * ((encParams encG q).length + 1) := by
  have hk := (length_encNat_mono hj).trans (encParams_limit_length_le encG q)
  have ha := (length_encNat_mono (sumState_acc_lt q table j hp).le).trans
    ((encGridParams_modulus_length_le q.grid).trans (encParams_grid_length_le encG q))
  have hc : (sumState q table j).counter = j := sumState_counter q table j
  have hpar : (sumState q table j).params = q := rfl
  enc_len [encState_apply, encStateFields, hpar, hc]

/-- Every physical prefix of one returned table call pays for one caller and the actual
callee state. The retained point and context are not multiplied by the number of assignments. -/
theorem runFrom_one_encoding_le (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ)
    (w : List Bool) (table : ℕ → ℕ) (j T B : ℕ) (hj : j < q.limit)
    (hp : 0 < q.grid.modulus)
    (hpre : ∀ i < T, N.halted (N.runFrom w (start (sumState q table j)) i) = false)
    (hhalt : N.halted (N.runFrom w (start (sumState q table j)) T) = true)
    (hanswer : answer (N.runFrom w (start (sumState q table j)) T) = table j)
    (hsize : ∀ i ≤ T,
      (encT (N.runFrom w (start (sumState q table j)) i)).length ≤ B)
    (i : ℕ) (hi : i ≤ T + 2) :
    (encMachineState encG encT
      ((machine q N start answer).runFrom w (.inl (sumState q table j)) i)).length ≤
      16 * ((encParams encG q).length + 1) + B + 2 := by
  have hcaller := sumState_encoding_le encG q table j hj.le hp
  have hnext := sumState_encoding_le encG q table (j + 1) (by omega) hp
  rw [← resume_sumState q table j answer _ hanswer] at hnext
  refine (QueryMachine.withCalls_runFrom_call_encoding_le (controller q) N (request start)
    (resume answer) w (encState encG) encT ?_ ?_ hpre hhalt hcaller hnext hsize i hi).trans
    (by omega)
  · change decide (q.limit ≤ (sumState q table j).counter) = false
    rw [sumState_counter]
    exact decide_eq_false (by omega)
  · change (if (sumState q table j).counter < q.limit then
      some (start (sumState q table j)) else none) = _
    rw [sumState_counter]
    simp only [hj, ↓reduceIte]

/-- Concatenating table calls preserves one uniform physical-state bound for the whole
assignment loop, including all callee steps rather than only completed-call boundaries. -/
theorem exists_runFrom_sumState_encoding_le (encG : γ ↪ List Bool)
    (encT : τ ↪ List Bool) (q : Params γ) (N : QueryMachine τ)
    (start : State γ → τ) (answer : τ → ℕ) (w : List Bool) (table : ℕ → ℕ)
    (B : ℕ) (hp : 0 < q.grid.modulus)
    (hsupplier : ∀ j < q.limit, ∃ T,
      (∀ i < T, N.halted (N.runFrom w (start (sumState q table j)) i) = false) ∧
      N.halted (N.runFrom w (start (sumState q table j)) T) = true ∧
      answer (N.runFrom w (start (sumState q table j)) T) = table j ∧
      (∀ i ≤ T, (encT (N.runFrom w (start (sumState q table j)) i)).length ≤ B))
    (j : ℕ) (hj : j ≤ q.limit) :
    ∃ T, (machine q N start answer).runFrom w (.inl (initial q)) T =
      .inl (sumState q table j) ∧
      ∀ i ≤ T, (encMachineState encG encT
        ((machine q N start answer).runFrom w (.inl (initial q)) i)).length ≤
        16 * ((encParams encG q).length + 1) + B + 2 := by
  have h0 := sumState_encoding_le encG q table 0 (Nat.zero_le _) hp
  refine QueryMachine.exists_runFrom_chain_encoding_le (encMachineState encG encT)
    (fun j => .inl (sumState q table j)) j
    (by simp only [encMachineState, encSum_inl, List.length_cons]; omega) fun i hi => ?_
  obtain ⟨U, hpre, hhalt, hans, hsize⟩ := hsupplier i (by omega)
  exact ⟨U + 2, runFrom_one q N start answer w table i U (by omega) hpre hhalt hans,
    runFrom_one_encoding_le encG encT q N start answer w table i U B (by omega) hp
      hpre hhalt hans hsize⟩

/-- Supplier initialization is charged before making each request. -/
theorem request_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (start : State γ → τ)
    (hstart : ComputableInSpace start (encState encG) encT
      fun q => (encState encG q).length) :
    ComputableInSpace (request start) (encState encG) (encSilentOption encT)
      (fun q => (encState encG q).length) := by
  have hid := budget_id (enc := encState encG) (.refl _)
  have hlimit := encParams_limit_budget encG (encState_params_budget encG hid)
  have hk := encState_counter_budget encG hid
  have hsome := budget_comp_linear
    (of_inO (ComputableInDegree.optionSome (enc₁ := encT) (enc := encSilentOption encT)).inO_one)
      hstart
  refine (budget_ite (budget_natLt hk hlimit) hsome
    (budget_const (encB := encSilentOption encT) none)).of_enc_eq ?_
  intro q
  by_cases h : q.counter < q.params.limit <;> simp [request, h]

/-- Resumption computes the complete existing coordinate weight and one modular sum update.
The cost of extracting the returned table value is explicitly required. -/
theorem resume_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (answer : τ → ℕ)
    (hanswer : ComputableInSpace answer encT encNat fun t => (encT t).length) :
    ComputableInSpace (fun q : State γ × τ => resume answer q.1 q.2)
      (encProd (encState encG) encT) (encState encG)
      (fun q => (encProd (encState encG) encT q).length) := by
  have hq := fst (encState encG) encT
  have ht := snd (encState encG) encT
  have hpar := encState_params_budget encG hq
  have hgrid := encParams_grid_budget encG hpar
  have hp := encGridParams_modulus_budget hgrid
  have hs := encGridParams_alphabet_budget hgrid
  have hn := encGridParams_coords_budget hgrid
  have hx := encParams_point_budget encG hpar
  have hk := encState_counter_budget encG hq
  have hacc := encState_acc_budget encG hq
  have hweight := budget_comp_linear gridWeight_inSpace
    (budget_prod (budget_prod hp (budget_prod hs (budget_prod hn hk))) hx)
  have hvalue := budget_comp_linear hanswer ht
  have hmul := budget_comp_linear mulMod_inSpace
    (budget_prod hp (budget_prod hvalue hweight))
  have hsum := budget_comp_linear addMod_inSpace
    (budget_prod hp (budget_prod hacc hmul))
  have hnew := budget_ite (budget_natIsZero hp)
    (budget_const (encB := encNat) 0) hsum
  refine (encState_mk_budget encG hpar (budget_natSucc hk) hnew).of_enc_eq ?_
  intro q
  by_cases h : q.1.params.grid.modulus = 0 <;> simp [resume, gridSumStep, h]

/-- Testing the limit uses only binary comparison of the counter and the supplied limit. -/
theorem controller_halted_inSpace (encG : γ ↪ List Bool) (q : Params γ) :
    ComputableInSpace (controller q).halted (encState encG) encBool
      (fun st => (encState encG st).length) := by
  have hid := budget_id (enc := encState encG) (.refl _)
  have hlimit := encParams_limit_budget encG (encState_params_budget encG hid)
  have hk := encState_counter_budget encG hid
  refine (budget_finite (encC := encBool) Bool.not (budget_natLt hk hlimit)).of_enc_eq ?_
  intro st
  simp only [controller]
  by_cases h : st.counter < st.params.limit
  · simp [h, Nat.not_le_of_gt h]
  · simp [h, Nat.le_of_not_gt h]

/-- The assignment caller's query component, including supplier initialization. -/
theorem machine_query_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ)
    (hquery : ComputableInSpace N.query encT encNat fun t => (encT t).length)
    (hstart : ComputableInSpace start (encState encG) encT
      fun st => (encState encG st).length) :
    ComputableInSpace (machine q N start answer).query (encMachineState encG encT) encNat
      (fun st => (encMachineState encG encT st).length) :=
  QueryMachine.withCalls_query_inSpace _ _ _ _ _ _
    (budget_const 0) hquery (request_inSpace encG encT start hstart)

/-- The complete returned-table update has a native linear local-space certificate. -/
theorem machine_next_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ)
    (hnext : ComputableInSpace N.next (encProd encT (encSilentOption encBool)) encT
      fun p => (encProd encT (encSilentOption encBool) p).length)
    (hhalted : ComputableInSpace N.halted encT encBool fun t => (encT t).length)
    (hstart : ComputableInSpace start (encState encG) encT
      fun st => (encState encG st).length)
    (hanswer : ComputableInSpace answer encT encNat fun t => (encT t).length) :
    ComputableInSpace (machine q N start answer).next
      (encProd (encMachineState encG encT) (encSilentOption encBool))
      (encMachineState encG encT)
      (fun st => (encProd (encMachineState encG encT) (encSilentOption encBool) st).length) :=
  QueryMachine.withCalls_next_inSpace _ _ _ _ _ _
    (fst _ _) hnext hhalted (request_inSpace encG encT start hstart)
    (resume_inSpace encG encT answer hanswer)

/-- Both the table subroutine's output and the assignment caller's output are silent. -/
theorem machine_emit_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ)
    (hstart : ComputableInSpace start (encState encG) encT
      fun st => (encState encG st).length) :
    ComputableInSpace (machine q N start answer).emit
      (encProd (encMachineState encG encT) (encSilentOption encBool)) encBits
      (fun st => (encProd (encMachineState encG encT) (encSilentOption encBool) st).length) :=
  QueryMachine.withCalls_emit_inSpace _ _ _ _ _ _
    (budget_const []) (request_inSpace encG encT start hstart)

/-- The composite halts exactly when the assignment caller reaches its supplied limit. -/
theorem machine_halted_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ) :
    ComputableInSpace (machine q N start answer).halted (encMachineState encG encT) encBool
      (fun st => (encMachineState encG encT st).length) :=
  QueryMachine.withCalls_halted_inSpace _ _ _ _ _ _ (controller_halted_inSpace encG q)

/-- The result is retained in the state rather than emitted as an uncharged return word. -/
theorem machine_finish_inSpace (encG : γ ↪ List Bool) (encT : τ ↪ List Bool)
    (q : Params γ) (N : QueryMachine τ) (start : State γ → τ) (answer : τ → ℕ) :
    ComputableInSpace (machine q N start answer).finish (encMachineState encG encT) encBits
      (fun st => (encMachineState encG encT st).length) :=
  QueryMachine.withCalls_finish_inSpace _ _ _ _ _ _ (budget_const [])

end Cslib.TreeEval.Ary.Packed.QueryGate
