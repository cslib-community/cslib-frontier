/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Memory
public import CslibFrontier.Algorithms.WordRAM.VariableElimination.Radix
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Factor Entry Capacity (`capFactor`, `stateCap`) and Horner Scope Evaluation

Multiplicative capacity bounds (`capFactor` and `stateCap`) bounding intermediate table values and
bucket products, paired with `evalScopeIdx` implementing Horner mixed-radix index evaluation.

## Main definitions

* `Cslib.Algorithms.WordRAM.VariableElimination.capFactor`: per-factor entry ceiling `≥ 1`.
* `Cslib.Algorithms.WordRAM.VariableElimination.stateCap`: product capacity across live factors.
* `Cslib.Algorithms.WordRAM.VariableElimination.evalScopeIdx`: Horner radix-index evaluator.
-/

public section

namespace Cslib.Algorithms.WordRAM.VariableElimination

open Cslib.Logic.PL Cslib.Logic.PL.CSP
open Cslib.Algorithms.Lean.CSP
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Multiplicative factor capacity and Horner scope evaluation -/

/-- Multiplicative upper bound `max 1 (maxEntry f)` on entries of factor `f`. -/
@[expose] def capFactor (f : FactorTable ℕ ℕ) : ℕ :=
  max 1 (f.entries.toList.foldl max 0)

theorem one_le_capFactor (f : FactorTable ℕ ℕ) : 1 ≤ capFactor f :=
  le_max_left 1 _

private theorem mem_entries_le_capFactor {f : FactorTable ℕ ℕ} {v : ℕ}
    (hv : v ∈ f.entries.toList) : v ≤ capFactor f :=
  (List.mem_le_foldl_max hv).trans (le_max_right 1 _)

private theorem evalAt_le_capFactor (d : ℕ) (f : FactorTable ℕ ℕ) (σ : ℕ → ℕ) :
    f.evalAt d σ ≤ capFactor f := by
  rw [FactorTable.evalAt, Array.getD]
  split_ifs with hlt
  · exact mem_entries_le_capFactor (Array.getElem_mem_toList hlt)
  · exact Nat.zero_le _

theorem holdsFactor_read_entry_le {descAddr : ℕ} {f : FactorTable ℕ ℕ} {s : Memory.State}
    (hf : HoldsFactor descAddr f s) (fIdx : ℕ) :
    (if fIdx < s.mem (descAddr + 3) then s.mem (s.mem (descAddr + 2) + fIdx) else 0) ≤
      capFactor f := by
  obtain ⟨_, _, hel, _, hent⟩ := hf
  rw [hel]
  split_ifs with hlt
  · have hlt' : fIdx < f.entries.toList.length := by simpa using hlt
    rw [hent.2.get fIdx hlt']
    exact mem_entries_le_capFactor (List.getElem_mem hlt')
  · exact Nat.zero_le _

/-- Arguments for evaluating a factor's radix index via Horner's rule. -/
structure EvalScopeArgs where
  /-- Field `dom` of `EvalScopeArgs`. -/
  dom : ℕ
  /-- Field `x` of `EvalScopeArgs`. -/
  x : ℕ
  /-- Field `a` of `EvalScopeArgs`. -/
  a : ℕ
  /-- Field `outPtr` of `EvalScopeArgs`. -/
  outPtr : ℕ
  /-- Field `outLen` of `EvalScopeArgs`. -/
  outLen : ℕ
  /-- Field `idx` of `EvalScopeArgs`. -/
  idx : ℕ
  /-- Field `scopePtr` of `EvalScopeArgs`. -/
  scopePtr : ℕ
  /-- Field `scopeLen` of `EvalScopeArgs`. -/
  scopeLen : ℕ

/-- Faithful eight-word encoding of `EvalScopeArgs`. -/
word_enc_structure encEvalScopeArgs : EvalScopeArgs where
  dom : wordWords, x : wordWords, a : wordWords, outPtr : wordWords, outLen : wordWords,
  idx : wordWords, scopePtr : wordWords, scopeLen : wordWords

instance : WordEncoding EvalScopeArgs := ⟨8, encEvalScopeArgs⟩

/-- Read-only environment record forwarded into Horner scope-index iteration. -/
structure EvalScopeEnv where
  /-- Field `dom` of `EvalScopeEnv`. -/
  dom : ℕ
  /-- Field `x` of `EvalScopeEnv`. -/
  x : ℕ
  /-- Field `a` of `EvalScopeEnv`. -/
  a : ℕ
  /-- Field `outPtr` of `EvalScopeEnv`. -/
  outPtr : ℕ
  /-- Field `outLen` of `EvalScopeEnv`. -/
  outLen : ℕ
  /-- Field `idx` of `EvalScopeEnv`. -/
  idx : ℕ

/-- Faithful six-word encoding of `EvalScopeEnv`. -/
word_enc_structure encEvalScopeEnv : EvalScopeEnv where
  dom : wordWords, x : wordWords, a : wordWords, outPtr : wordWords, outLen : wordWords,
  idx : wordWords

instance : WordEncoding EvalScopeEnv := ⟨6, encEvalScopeEnv⟩

private def evalScopeBody (x : (EvalScopeArgs × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((a, k), (acc, pow)) := x
  Memory.read (a.scopePtr + k) >>= fun v =>
    (if v = a.x then pure a.a
      else lookupAssign ⟨a.dom, v, a.outPtr, a.outLen, a.idx⟩) >>= fun valV =>
      pure (acc + valV * pow, pow * a.dom)

/-- Compute the flat table index of `f.scope` under an assignment via Horner. -/
def evalScopeIdx (args : EvalScopeArgs) : Memory.Prog ℕ := do
  let res ← forRangeFoldProg evalScopeBody args args.scopeLen (0, 1)
  pure res.1

private theorem evalScopeBody_state (a : EvalScopeArgs) (k : ℕ) (st : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalScopeBody ((a, k), st)) = s := by
  unfold evalScopeBody
  rw [clientState_bind_read, StateTransitionSpec.clientState_bind]
  split_ifs
  · rfl
  · rw [lookupAssign_state]; rfl

private theorem evalScopeBody_result (a : EvalScopeArgs) (k : ℕ) (st : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (evalScopeBody ((a, k), st)) =
      (st.1 + (if s.mem (a.scopePtr + k) = a.x then a.a else
        (Memory.spec 0).clientResult s
          (lookupAssign ⟨a.dom, s.mem (a.scopePtr + k), a.outPtr, a.outLen, a.idx⟩)) * st.2,
        st.2 * a.dom) := by
  unfold evalScopeBody
  rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind]
  split_ifs
  · rfl
  · rw [lookupAssign_state]; rfl

theorem evalScopeIdx_state (args : EvalScopeArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (evalScopeIdx args) = s := by
  unfold evalScopeIdx
  rw [StateTransitionSpec.clientState_bind, forRangeFoldProg_state (evalScopeBody_state args)]
  rfl

theorem evalScopeIdx_cost (args : EvalScopeArgs) (s : Memory.State) :
    memoryCost (evalScopeIdx args) s ≤ args.scopeLen * (args.outLen + 1) := by
  unfold evalScopeIdx
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero, Nat.mul_comm]
  refine memoryCost_forRangeFoldProg_le (fun _ _ _ => True) trivial fun k _ st t _ =>
    ⟨?_, trivial⟩
  have hlk := lookupAssign_cost ⟨args.dom, t.mem (args.scopePtr + k), args.outPtr, args.outLen,
    args.idx⟩ t
  dsimp only at hlk
  prog_cost [evalScopeBody]

theorem evalScopeIdx_valid {w : ℕ} (args : EvalScopeArgs) {s : Memory.State}
    (hout : args.outPtr + args.outLen ≤ s.frontier)
    (hsc : args.scopePtr + args.scopeLen ≤ s.frontier) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (evalScopeIdx args)) := by
  unfold evalScopeIdx
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  refine validHistory_forRangeFoldProg (fun _ _ t => t = s) rfl fun k hk st t ht => ?_
  subst t
  refine ⟨?_, evalScopeBody_state args k st s⟩
  have hlt : args.scopePtr + k < s.frontier := by omega
  unfold evalScopeBody
  valid_prog
  exact lookupAssign_valid _ hout

theorem evalScopeIdx_result {args : EvalScopeArgs} {outScope fScope : List ℕ}
    {s : Memory.State}
    (hout : Block.HoldsList args.outPtr outScope s.mem) (hout_len : outScope.length = args.outLen)
    (hsc : Block.HoldsList args.scopePtr fScope s.mem) (hsc_len : fScope.length = args.scopeLen) :
    (Memory.spec 0).clientResult s (evalScopeIdx args) =
      Nat.ofDigits args.dom (fScope.map fun v =>
        if v = args.x then args.a
        else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v) := by
  unfold evalScopeIdx
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  let σ : ℕ → ℕ := fun v =>
    if v = args.x then args.a
    else assignScope outScope (lsbDecode args.dom outScope.length args.idx) v
  have hinv := forRangeFoldProg_inv (body := evalScopeBody) (env := args) (n := args.scopeLen)
    (init := (0, 1)) (s := s)
    (fun k st t => t = s ∧ st.1 = Nat.ofDigits args.dom ((fScope.take k).map σ) ∧
      st.2 = args.dom ^ k)
    ⟨rfl, rfl, rfl⟩ fun k hk st t ⟨ht, hacc, hpow⟩ => by
      subst t
      rw [evalScopeBody_state, evalScopeBody_result]
      have hk_lt : k < fScope.length := hsc_len ▸ hk
      have hmem : s.mem (args.scopePtr + k) = fScope[k] := hsc.get k hk_lt
      have hval : (if s.mem (args.scopePtr + k) = args.x then args.a else
          (Memory.spec 0).clientResult s (lookupAssign
            ⟨args.dom, s.mem (args.scopePtr + k), args.outPtr, args.outLen, args.idx⟩)) =
          σ fScope[k] := by
        rw [hmem]
        by_cases hvx : fScope[k] = args.x
        · simp [σ, hvx]
        · simp only [σ, hvx, ↓reduceIte]
          exact lookupAssign_result hout hout_len
      refine ⟨rfl, ?_, by rw [hpow, pow_succ]⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append,
        List.map_singleton, Nat.ofDigits_append, List.length_map,
        List.length_take_of_le hk_lt.le, Nat.ofDigits_singleton, hacc, hpow, hval]
      ring
  simpa [← hsc_len, List.take_length] using hinv.2.1

theorem evalScopeIdx_realizes :
    Realizes .exact evalScopeIdx WordEncoding.encode WordEncoding.encode
      (fun w args _ => 0 < args.dom ∧ args.a < args.dom ∧ Fits w 1 ∧
        Fits w (args.outPtr + args.outLen) ∧ Fits w (args.scopePtr + args.scopeLen) ∧
        Fits w (args.dom ^ args.scopeLen))
      (fun _ _ => 0) := by
  have hbody : Realizes .exact evalScopeBody WordEncoding.encode WordEncoding.encode
      (fun w ((a, k), (acc, pow)) t =>
        let valV := if t.mem (a.scopePtr + k) = a.x then a.a else
          (Memory.spec 0).clientResult t
            (lookupAssign ⟨a.dom, t.mem (a.scopePtr + k), a.outPtr, a.outLen, a.idx⟩)
        0 < a.dom ∧ Fits w 1 ∧ Fits w (a.outPtr + a.outLen) ∧ Fits w (a.scopePtr + k) ∧
        Fits w (acc + valV * pow) ∧ Fits w (pow * a.dom))
      (fun _ _ => 0) := by
    unfold evalScopeBody
    realize [lookupAssign_realizes]
    all_goals
      obtain ⟨hdom, h1, hout, hsc, hacc, hpow⟩ := h
      first
      | assumption
      | (split_ifs at hacc ⊢ <;> exact hacc)
  have hloop := realizes_forRangeFoldProg hbody fun _ _ => one_le_memoryCost_liftBind _ _ _
  unfold evalScopeIdx
  realize [hloop]
  · exact h.2.2.1
  · obtain ⟨hdom, ha, h1, hout, hsc, hpow_fit⟩ := h
    refine forRangeFoldSafe_of_inv (fun k st _ => st.1 < d.dom ^ k ∧ st.2 = d.dom ^ k)
      ⟨Nat.zero_lt_one, rfl⟩ fun k hk ⟨acc, pow⟩ t ⟨hacc, hpow⟩ => ?_
    set valV := if t.mem (d.scopePtr + k) = d.x then d.a else
      (Memory.spec 0).clientResult t
        (lookupAssign ⟨d.dom, t.mem (d.scopePtr + k), d.outPtr, d.outLen, d.idx⟩)
    have hval_lt : valV < d.dom := by
      dsimp only [valV]
      split_ifs
      · exact ha
      · exact lookupAssign_lt hdom t
    have hpow_le : d.dom ^ (k + 1) ≤ d.dom ^ d.scopeLen := Nat.pow_le_pow_right hdom hk
    have hacc_lt : acc + valV * d.dom ^ k < d.dom ^ (k + 1) := by
      have hmul : (1 + valV) * d.dom ^ k ≤ d.dom * d.dom ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      calc acc + valV * d.dom ^ k < d.dom ^ k + valV * d.dom ^ k := Nat.add_lt_add_right hacc _
        _ = (1 + valV) * d.dom ^ k := by ring
        _ ≤ d.dom * d.dom ^ k := hmul
        _ = d.dom ^ (k + 1) := by rw [pow_succ']
    refine ⟨⟨hdom, h1, hout, hsc.of_le (Nat.add_le_add_left hk.le _),
      hpow_fit.of_le ((hpow ▸ hacc_lt).le.trans hpow_le),
      hpow_fit.of_le ((hpow ▸ (pow_succ d.dom k).symm) ▸ hpow_le)⟩, ?_⟩
    rw [evalScopeBody_result]
    exact ⟨hpow ▸ hacc_lt, by rw [hpow, pow_succ]⟩

/-! ### Multiplicative state-capacity budget (`stateCap`), `elimVarProg`, and `elimOrderLoop` -/

private theorem capFactor_elimBucketTable (d x : ℕ) (bucket : List (FactorTable ℕ ℕ)) :
    capFactor (elimBucketTable d x bucket) ≤ max 1 d * (bucket.map capFactor).prod := by
  rw [capFactor]
  refine max_le (Nat.mul_le_mul (le_max_left 1 d)
    (List.one_le_prod_of_one_le (by simp [one_le_capFactor]))) ?_
  refine List.foldl_max_le (Nat.zero_le _) fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  rw [Array.getElem_toList]
  simp only [elimBucketTable, Array.getElem_ofFn]
  have hsum : (∑ a : Fin d,
      (bucket.map fun f => f.evalAt d fun u =>
        if u = x then a.val
        else assignScope (bucketOutScope x bucket)
          (lsbDecode d (bucketOutScope x bucket).length i) u).prod) ≤
      ∑ _ : Fin d, (bucket.map capFactor).prod := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => Nat.zero_le _)
      fun f _ => evalAt_le_capFactor d f _
  calc _ ≤ ∑ _ : Fin d, (bucket.map capFactor).prod := hsum
    _ = d * (bucket.map capFactor).prod := by simp
    _ ≤ max 1 d * (bucket.map capFactor).prod := Nat.mul_le_mul_right _ (le_max_right 1 d)

/-- Product of `capFactor` over all live factors in `ElimState`. -/
@[expose] def stateCap (s : ElimState ℕ ℕ) : ℕ :=
  max 1 s.scalar * (s.live.map capFactor).prod

private theorem max_one_mul_le (a d : ℕ) : max 1 (a * d) ≤ max 1 d * max 1 a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [max_eq_right (Nat.mul_pos ha hd), max_eq_right hd, max_eq_right ha, Nat.mul_comm]

theorem bucket_prod_le_stateCap (x : ℕ) (s : ElimState ℕ ℕ) :
    (((s.live.filter fun f => decide (x ∈ f.scope)).map capFactor).prod) ≤ stateCap s := by
  have hsplit :=
    ((List.filter_append_perm (fun f => decide (x ∈ f.scope)) s.live).map capFactor).prod_eq
  rw [List.map_append, List.prod_append] at hsplit
  have h1 : 1 ≤ ((s.live.filter fun f => !decide (x ∈ f.scope)).map capFactor).prod :=
    List.one_le_prod_of_one_le fun _ hn => by
      rcases List.mem_map.mp hn with ⟨f, _, rfl⟩
      exact one_le_capFactor f
  have hle_live : ((s.live.filter fun f => decide (x ∈ f.scope)).map capFactor).prod ≤
      (s.live.map capFactor).prod := by
    calc _ ≤ _ * ((s.live.filter fun f => !decide (x ∈ f.scope)).map capFactor).prod :=
          Nat.le_mul_of_pos_right _ h1
      _ = (s.live.map capFactor).prod := hsplit
  exact hle_live.trans (Nat.le_mul_of_pos_left _ (le_max_left 1 s.scalar))

theorem stateCap_elimVar_le (d x : ℕ) (s : ElimState ℕ ℕ) :
    stateCap (elimVar d x s) ≤ max 1 d * stateCap s := by
  by_cases hx : x ∈ s.remaining
  · simp only [elimVar, hx, ↓reduceIte]
    split_ifs with hb
    · exact (Nat.mul_le_mul_right _ (max_one_mul_le s.scalar d)).trans_eq (Nat.mul_assoc _ _ _)
    · unfold stateCap
      dsimp only
      simp only [List.map_cons, List.prod_cons]
      have hcap := capFactor_elimBucketTable d x (s.live.filter fun f => decide (x ∈ f.scope))
      have hsplit :=
        ((List.filter_append_perm (fun f => decide (x ∈ f.scope)) s.live).map capFactor).prod_eq
      rw [List.map_append, List.prod_append] at hsplit
      rw [List.filter_congr fun _ _ => decide_not, ← hsplit]
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcap)).trans_eq (by ring)
  · simp only [elimVar, hx, ↓reduceIte]
    exact Nat.le_mul_of_pos_left _ (le_max_left 1 d)

end Cslib.Algorithms.WordRAM.VariableElimination
