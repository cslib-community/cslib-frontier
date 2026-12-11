/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.Circuit.Encoding.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Evaluating unbounded fan-in threshold circuits in polynomial time

Certifies polynomial-time evaluation of typed single-output circuits over the extended unbounded
fan-in basis (`Unbounded.extSignature`, encoded by `Unbounded.encExtCircuit 1`) interpreted with
unbounded fan-in `majority` gates on raw bit lists (`encBits`), parallel to
`CslibFrontier.Computability.Circuit.Boolean.EvaluationTime`.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.computableInPolyTime_evalExtMajorityCircuit`: evaluating an
  efficiently computed `Unbounded.extSignature` circuit under `majority` on an efficiently computed
  bit list is polynomial-time.
-/

public section

namespace Cslib.Circuits.Boolean.Unbounded

open Turing.MultiTapeTM ComputableInPolyTime

private theorem list_all_getD_eq_decide {vals : List Bool} {ws : List ℕ} {k : ℕ}
    (hlen : ws.length = k) :
    (ws.all fun w => vals.getD w false) =
      decide (∀ j : Fin k, ws[j.val]?.elim false (vals.getD · false) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h j => ?_, fun h w hw => ?_⟩
  · have hj : j.val < ws.length := hlen.symm ▸ j.isLt
    simp only [List.getElem?_eq_getElem hj, Option.elim_some]
    exact h ws[j.val] (List.getElem_mem hj)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simpa only [List.getElem?_eq_getElem hi, Option.elim_some] using h ⟨i, hlen ▸ hi⟩

private theorem list_any_getD_eq_decide {vals : List Bool} {ws : List ℕ} {k : ℕ}
    (hlen : ws.length = k) :
    (ws.any fun w => vals.getD w false) =
      decide (∃ j : Fin k, ws[j.val]?.elim false (vals.getD · false) = true) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨w, hw, htrue⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨⟨i, hlen ▸ hi⟩, by simpa only [List.getElem?_eq_getElem hi, Option.elim_some]⟩
  · have hj' : j.val < ws.length := hlen.symm ▸ j.isLt
    simp only [List.getElem?_eq_getElem hj', Option.elim_some] at hj
    exact ⟨ws[j.val], List.getElem_mem hj', hj⟩

/-- Evaluate one well-formed `Unbounded.ExtOp` gate under `majority` from wire trace `vals`. -/
private def evalExtMajStep (vals : List Bool) (g : ExtOp × List ℕ) : List Bool :=
  let tag := g.1.toNat
  let bit :=
    if tag = 0 then
      !(vals.getD (g.2.headD 0) false)
    else if tag % 3 = 1 then
      g.2.all fun w => vals.getD w false
    else if tag % 3 = 2 then
      g.2.any fun w => vals.getD w false
    else
      decide ((g.2.length + 1) / 2 ≤ g.2.countP fun w => vals.getD w false)
  vals ++ [bit]

private theorem evalExtMajStep_eq_evalCodeStep (vals : List Bool) (op : ExtOp)
    (ws : List ℕ) (hlen : ws.length = op.arity) :
    evalExtMajStep vals (op, ws) =
      evalCodeStep (extInterpretation majority) false (vals, (op, ws)) := by
  unfold evalExtMajStep evalCodeStep
  refine congrArg (fun b => vals ++ [b]) ?_
  rcases op with (_ | k | k) | k
  · rcases ws with _ | ⟨w0, ws'⟩
    · simp at hlen
    · simp only [ExtOp.toNat, ↓reduceIte, List.headD_cons, Fin.val_zero,
        List.getElem?_cons_zero, Option.elim_some, extInterpretation_ac, interpretation_not]
  · simp only [ExtOp.toNat, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.mul_add_mod_self_left, Nat.one_mod, extInterpretation_ac, interpretation_and,
      list_all_getD_eq_decide hlen]
  · simp only [ExtOp.toNat, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.mul_add_mod_self_left, show (2 : ℕ) % 3 = 2 by decide, OfNat.ofNat_ne_one,
      extInterpretation_ac, interpretation_or, list_any_getD_eq_decide hlen]
  · simp only [ExtOp.toNat, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      Nat.mul_add_mod_self_left, Nat.mod_self, Nat.zero_ne_one, show (0 : ℕ) ≠ 2 by decide,
      extInterpretation_gate, majority, threshold_apply, hlen, ExtOp.arity]
    congr 2
    rw [List.countP_eq_card_filter_getElem, BitString.weight]
    refine Finset.card_equiv (finCongr hlen) fun a => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply, Fin.val_cast,
      List.getElem?_eq_getElem a.isLt, Option.elim_some]
    rfl

private theorem computableInPolyTime_evalExtMajStep :
    ComputableInPolyTime
      (fun p : List Bool × (ExtOp × List ℕ) => evalExtMajStep p.1 p.2)
      (encProd (encList encBool) (Circuit.encGate encExtOp)) (encList encBool) := by
  let encP := encProd (encList encBool) (Circuit.encGate encExtOp)
  have hread : ComputableInPolyTime
      (fun q : (List Bool × (ExtOp × List ℕ)) × ℕ => q.1.1.getD q.2 false)
      (encProd encP encNat) encBool :=
    listGetD_binary false (by polytime) (by polytime)
  have hnot : ComputableInPolyTime
      (fun p : List Bool × (ExtOp × List ℕ) => !(p.1.getD (p.2.2.headD 0) false))
      encP encBool :=
    bool_not.comp (listGetD_binary false (by polytime)
      ((headD (encA := encNat) (encL := encList encNat) 0).comp (by polytime)))
  have hall : ComputableInPolyTime
      (fun p : List Bool × (ExtOp × List ℕ) => p.2.2.all fun w => p.1.getD w false)
      encP encBool := allWithInput (by polytime) hread
  have hany : ComputableInPolyTime
      (fun p : List Bool × (ExtOp × List ℕ) => p.2.2.any fun w => p.1.getD w false)
      encP encBool := anyWithInput (by polytime) hread
  have hcnt : ComputableInPolyTime
      (fun p : List Bool × (ExtOp × List ℕ) => p.2.2.countP fun w => p.1.getD w false)
      encP encUnary := countPWithInput (by polytime) hread
  polytime [evalExtMajStep]

/-- **Polynomial-time evaluation** of an efficiently computed `Unbounded.extSignature` circuit under
`majority` on an efficiently computed bit list (padding/truncating inputs to arity). -/
@[fun_prop]
theorem computableInPolyTime_evalExtMajorityCircuit {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → Σ n, Circuit extSignature n 1} {x : γ → List Bool}
    (hc : ComputableInPolyTime c encIn (encExtCircuit 1))
    (hx : ComputableInPolyTime x encIn encBits) :
    ComputableInPolyTime
      (fun a => (c a).2.eval (extInterpretation majority) (BitString.ofList (c a).1 (x a)) 0)
      encIn encBool := by
  have hfold_aux : ∀ (gs : List (ExtOp × List ℕ)),
      (∀ g ∈ gs, g.2.length = extSignature.Arity g.1) → ∀ v : List Bool,
        gs.foldl evalExtMajStep v = evalCode (extInterpretation majority) false v gs := by
    intro gs
    induction gs with
    | nil => intro _ _; rfl
    | cons g gs ih =>
      intro hlen v
      change (g :: gs).foldl evalExtMajStep v =
        (g :: gs).foldl (fun values gate => evalCodeStep (extInterpretation majority) false
          (values, gate)) v
      simp only [List.foldl_cons]
      rw [evalExtMajStep_eq_evalCodeStep v g.1 g.2 (hlen g (List.mem_cons_self ..))]
      exact ih (fun g' hg' => hlen g' (List.mem_cons_of_mem g hg')) _
  have hfold_eq {n : ℕ} (circ : Circuit extSignature n 1) (v : List Bool) :
      circ.code.1.foldl evalExtMajStep v =
        evalCode (extInterpretation majority) false v circ.code.1 := by
    have hwf : Program.IsCodeFrom extSignature n 0 circ.code.1 :=
      (Circuit.isSome_ofCode_iff.mp (by rw [Circuit.ofCode_code]; rfl)).1
    exact hfold_aux circ.code.1 (fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      exact (hwf.getElem j hj).1) v
  have hparts := (Circuit.computableInPolyTime_arity_code (σ := extSignature) encExtOp 1).comp hc
  have hn : ComputableInPolyTime (fun a => (c a).1) encIn encUnary := hparts.fst'
  have hgates : ComputableInPolyTime (fun a => (c a).2.code.1) encIn
      (encList (Circuit.encGate encExtOp)) := hparts.snd'.fst'
  have houts : ComputableInPolyTime (fun a => (c a).2.code.2) encIn (encList encNat) :=
    hparts.snd'.snd'
  have hpad : ComputableInPolyTime
      (fun a => ((x a ++ List.replicate (c a).1 false).take (c a).1)) encIn (encList encBool) := by
    polytime
  have htrace : ComputableInPolyTime
      (fun a => (c a).2.code.1.foldl evalExtMajStep
        ((x a ++ List.replicate (c a).1 false).take (c a).1))
      encIn (encList encBool) :=
    foldl_of_bounded_growth hgates hpad computableInPolyTime_evalExtMajStep (growth := 3)
      fun vals g => by
        enc_len [evalExtMajStep, encList_append, List.append_nil, List.length_singleton]
  have hout : ComputableInPolyTime
      (fun a => ((c a).2.code.1.foldl evalExtMajStep
        ((x a ++ List.replicate (c a).1 false).take (c a).1)).getD
          ((c a).2.code.2.getD 0 0) false)
      encIn encBool :=
    listGetD_binary (encA := encBool) false htrace
      (listGetD_binary (encA := encNat) 0 houts (const 0))
  refine hout.of_enc_eq fun a => congrArg encBool ?_
  rw [hfold_eq (c a).2,
    Circuit.eval_eq_getD (c a).2 (extInterpretation majority) false
      (BitString.ofList (c a).1 (x a)) 0,
    BitString.ofFn_ofList_eq_take]
  congr 1

end Cslib.Circuits.Boolean.Unbounded
