/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Symmetric
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Symmetric.ConfigGraph
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Reversibility
import CslibFrontier.Computability.Complexity.Classes.Space.LangeMcKenzieTapp.Simulation
import CslibFrontier.Computability.Complexity.Problems.UDistance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Relation.Transport
import CslibFrontier.Tactic.LogSpace

/-!
# Symmetric logarithmic space: Lewis–Papadimitriou reduction and deterministic simulation

Connects symmetric multi-tape Turing machines (`Turing.MultiTapeSTM`) in logarithmic space with
undirected `s`–`t` connectivity (`Cslib.Complexity.USTCON`) and deterministic logarithmic space
(`Cslib.Complexity.L`):

* `Cslib.Complexity.eqvGen_logSpaceReducible_USTCON`: equivalence closure of any logspace-decidable
  edge predicate over a logspace-computable vertex range reduces in logspace to `USTCON`.
* `Cslib.Complexity.MultiTapeSTM.logSpaceReducible_USTCON` [LewisPapadimitriou1982]: any problem
  recognized by a finite-state binary `MultiTapeSTM` within space `c * (Nat.log2 n + 1)` reduces
  in deterministic logarithmic space to `USTCON` via its fixed-window base-4 configuration graph.
* `Cslib.Complexity.exists_multiTapeSTM_of_mem_L`: every problem in `L` is recognized by a
  finite-state binary `MultiTapeSTM` within logarithmic space, obtained by symmetrizing the
  reversible Lange–McKenzie–Tapp simulation (`lmtTM`).

## Main results

* `Cslib.Complexity.eqvGen_logSpaceReducible_USTCON`: logspace reduction from equivalence closure
  to `USTCON`.
* `Cslib.Complexity.MultiTapeSTM.logSpaceReducible_USTCON`: logspace reduction from any symmetric
  logspace Turing machine to `USTCON`.
* `Cslib.Complexity.exists_multiTapeSTM_of_mem_L`: every problem in `L` is recognized by a
  symmetric logspace multi-tape Turing machine.

## References

* [H. R. Lewis, C. H. Papadimitriou, *Symmetric space-bounded computation*, Theoretical Computer
  Science 19(2):161–187, 1982][LewisPapadimitriou1982]
* [K.-J. Lange, P. McKenzie, A. Tapp, *Reversible Space Equals Deterministic Space*, JCSS
  60(2):354–367, 2000][LangeMcKenzieTapp2000]
-/

public section

namespace Cslib.Complexity

open Relation Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInLogSpace
open Cslib.ForMathlib.Relation (reflTransGen_onFun_iff)

/-- Logspace many-one reduction from equivalence closure of a logspace edge predicate over
`0, …, N a - 1` to undirected `s`–`t` connectivity `USTCON`. -/
theorem eqvGen_logSpaceReducible_USTCON {α : Type} {e : α ↪ List Bool}
    {N s t : α → ℕ} {E : Set (α × ℕ × ℕ)}
    (hN : ComputableInLogSpace N e encUnary) (hs : ComputableInLogSpace s e encUnary)
    (ht : ComputableInLogSpace t e encUnary)
    (hE : E ∈ L (encProd e (encProd encUnary encUnary))) :
    LogSpaceReducible e encUSTCON
      {a | s a < N a ∧ t a < N a ∧
        EqvGen (fun x y => x < N a ∧ y < N a ∧ (a, x, y) ∈ E) (s a) (t a)} USTCON := by
  obtain ⟨f, hf, spec⟩ := hE
  let I (a : α) (h : s a < N a ∧ t a < N a) : STCONInstance :=
    ⟨N a, fun x y => f (a, x, y), ⟨_, h.1⟩, ⟨_, h.2⟩⟩
  let query (a : α) := if h : s a < N a ∧ t a < N a then (I a h).undirected
    else USTCONInstance.emptyTwo
  refine ⟨query, ?_, ?_⟩
  · let entry (a : α) (x y : ℕ) := !decide (x = y) && (f (a, x, y) || f (a, y, x))
    have cell : ComputableInLogSpace (fun z : α × ℕ =>
        entry z.1 (z.2 / N z.1) (z.2 % N z.1)) (encProd e encUnary) encBool := by
      logspace [entry]
    let matrix a := (List.range (N a * N a)).map fun i => entry a (i / N a) (i % N a)
    have hm : ComputableInLogSpace matrix e encBits := (hN.unaryMul hN).mapToBits_range cell
    let prepend (i : ℕ) (w : List Bool) := List.replicate i true ++ ([false] ++ w)
    have word : ComputableInLogSpace (fun a =>
        if decide (s a < N a) && decide (t a < N a) then
          prepend (N a) (prepend (s a) (prepend (t a) (matrix a)))
        else USTCONInstance.emptyTwo.encode) e encBits := by
      unfold prepend
      logspace
    refine word.congr fun a => ?_
    by_cases h : s a < N a ∧ t a < N a
    · have table := (I a h).undirected.toSTCONInstance.matrix_eq_map_range (entry a)
        (fun x y => by
          change (decide (x ≠ y) && (f (a, x, y) || f (a, y, x))) = _
          simp [entry, ne_eq, Fin.ext_iff])
      simp only [query, h, encBits_apply, Bool.and_eq_true, decide_eq_true_eq]
      change (I a h).undirected.toSTCONInstance.encode = _
      rw [STCONInstance.encode, table]
      rfl
    · simp [query, h, encUSTCON]
  · intro a
    by_cases h : s a < N a ∧ t a < N a
    · rw [show query a = (I a h).undirected from dite_eq_left h]
      let Ia := I a h
      let Ea := fun x y => x < Ia.n ∧ y < Ia.n ∧ (a, x, y) ∈ E
      have hrange (y : ℕ) (p : ReflTransGen (SymmGen Ea) Ia.s.val y) :
          ∃ x : Fin Ia.n, x.val = y := by
        cases p with
        | refl => exact ⟨Ia.s, rfl⟩
        | tail _ e => exact ⟨⟨y, e.elim (fun u => u.2.1) (fun u => u.1)⟩, rfl⟩
      have hsym := Std.Symm.comap (r := SymmGen Ea) (Fin.val : Fin Ia.n → ℕ)
      let G : SimpleGraph (Fin Ia.n) := Ia.undirected.graph
      have hgraph : G = SimpleGraph.fromEdgeSet (Sym2.fromRel hsym) := by
        ext x y
        refine (Ia.undirected_adj_iff x y).trans ?_
        rw [show Ia.Adj x y ↔ (a, x.val, y.val) ∈ E from (spec (a, x.val, y.val)).symm,
          show Ia.Adj y x ↔ (a, y.val, x.val) ∈ E from (spec (a, y.val, x.val)).symm,
          SimpleGraph.fromEdgeSet_adj, Sym2.fromRel_prop, and_comm]
        simp [Function.onFun, SymmGen, Ea]
      have hiff : Ia.undirected ∈ USTCON ↔ EqvGen Ea Ia.s.val Ia.t.val := by
        change G.Reachable Ia.s Ia.t ↔ EqvGen Ea Ia.s.val Ia.t.val
        rw [← reflTransGen_symmGen, ← reflTransGen_onFun_iff Fin.val_injective hrange,
          ← SimpleGraph.reachable_fromEdgeSet_fromRel_eq_reflTransGen hsym, ← hgraph]
      exact ⟨fun p => hiff.mpr p.2.2, fun p => ⟨h.1, h.2, hiff.mp p⟩⟩
    · simp only [Set.mem_ofPred_eq, query, h, ↓reduceDIte, USTCONInstance.emptyTwo_notMem_USTCON]
      exact iff_false_intro fun p => h ⟨p.1, p.2.1⟩

/-- **Lewis–Papadimitriou (1982) logspace reduction**: every problem recognized by a finite-state
binary symmetric multi-tape Turing machine within space `c * (Nat.log2 n + 1)` is logspace
many-one reducible to `USTCON` [LewisPapadimitriou1982]. -/
theorem MultiTapeSTM.logSpaceReducible_USTCON {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {k c : ℕ} {State : Type} [Finite State] (stm : MultiTapeSTM k Bool State)
    (hrec : stm.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)) :
    LogSpaceReducible enc encUSTCON A USTCON := by
  classical
  let _ : Fintype State := Fintype.ofFinite State
  let eQ : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  have hqPos : 0 < Fintype.card State := Fintype.card_pos_iff.mpr ⟨stm.q₀⟩
  let trList : List (SymTransition k Bool State) := (Finset.univ.filter stm.Tr).toList
  have htrMem : ∀ t, t ∈ trList ↔ stm.Tr t := fun t => by simp [trList]
  let accList : List ℕ :=
    ((Finset.univ.filter fun q : State => stm.accept q = true).image fun q => (eQ q).val).toList
  have haccMem : ∀ u,
      (accList.any fun q => decide (SymCfgGraph.stateIdx (Fintype.card State) u = q)) =
      stm.accept (eQ.symm ⟨SymCfgGraph.stateIdx (Fintype.card State) u, Nat.mod_lt _ hqPos⟩) :=
    fun u => by
      apply Bool.eq_iff_iff.mpr
      simp only [accList, List.any_eq_true, Finset.mem_toList, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun ⟨_, ⟨q, hq, rfl⟩, heq⟩ => by
          have : eQ.symm ⟨SymCfgGraph.stateIdx (Fintype.card State) u, Nat.mod_lt _ hqPos⟩ = q :=
            eQ.injective (Fin.ext (by simpa using heq))
          rwa [this],
        fun hacc => ⟨_, ⟨_, hacc, rfl⟩, by simp⟩⟩
  have hV := SymCfgGraph.computableInLogSpace_vBound (enc := enc) k (Fintype.card State) c
  have hN : ComputableInLogSpace (fun a : α =>
      SymCfgGraph.vBound k (Fintype.card State) c (enc a).length + 1) enc encUnary := by logspace
  have hstart := SymCfgGraph.computableInLogSpace_startCfg (enc := enc) eQ c stm
  have hE : {z : α × ℕ × ℕ |
      SymCfgGraph.cfgEdgeBool eQ c trList accList (enc z.1) z.2.1 z.2.2 = true} ∈
      L (encProd enc (encProd encUnary encUnary)) :=
    ⟨_, SymCfgGraph.computableInLogSpace_cfgEdgeBool eQ c trList accList, fun _ => Iff.rfl⟩
  obtain ⟨red, hredLog, hredSpec⟩ := eqvGen_logSpaceReducible_USTCON hN hstart hV hE
  refine ⟨red, hredLog, fun a =>
    (hrec a).2.trans ((?_ : stm.Accepts (enc a) ↔ _).trans (hredSpec a))⟩
  have hstart_head : ∀ i : Fin k, -(SymCfgGraph.sBound c (enc a).length : ℤ) ≤
      (stm.initCfg (enc a)).workTapePos i ∧ (stm.initCfg (enc a)).workTapePos i ≤
      SymCfgGraph.sBound c (enc a).length := fun _ => ⟨by simp, by simp⟩
  exact ⟨fun h => ⟨(SymCfgGraph.encodeCfg_lt eQ c _ hstart_head).trans (Nat.lt_succ_self _),
      Nat.lt_succ_self _,
      SymCfgGraph.cfgGraph_eqvGen_of_accepts eQ hqPos c stm htrMem haccMem (hrec a).1 h⟩,
    fun h => SymCfgGraph.cfgGraph_accepts_of_eqvGen eQ hqPos c stm htrMem haccMem h.2.2⟩

/-! ### Deterministic logarithmic space inside symmetric logarithmic space -/

section DeterministicToSymmetric

open LangeMcKenzieTapp

private theorem lmt_runFrom_output_nil {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool) {input : List Bool} {T : ℕ}
    (hnotHalt : ∀ j ≤ T, ¬ ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).Halted)
    {j : ℕ} (hj : j ≤ T) :
    ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).output = [] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp (hnotHalt j (by omega))
    have hl := hnotHalt (j + 1) hj
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq] at hl ⊢
    have ho := lmtTM_output_none_of_isSome M emptyAns q _ _ (Option.isSome_iff_ne_none.mpr hl)
    rw [Action.apply_output, ho, Option.toList_none, List.append_nil]
    exact ih (by omega)

private theorem symmetrizeLmt_runsInSpace {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeTM (k + 1) Bool State) (emptyAns : Bool)
    (accept : LmtState (k + 1) State M → Bool) {input : List Bool} {T B : ℕ}
    (hcomp : ∀ c : SymCfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State M) input,
      Relation.ReflTransGen (symmetrizeTM (lmtTM M emptyAns) accept).Step
          ((symmetrizeTM (lmtTM M emptyAns) accept).initCfg input) c ↔
        ∃ j ≤ T, c.toCfg = (lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)
    (hT_range : ∀ j ≤ T,
      InRange B ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j)) :
    (symmetrizeTM (lmtTM M emptyAns) accept).RunsInSpace input
      (((k + 1) + (k + 1)) * (2 * B + 1)) := by
  intro p
  have hsum : PeekingMultiTapeNTM.RunPath.totalWorkSpace p.toRunPath ≤
      ∑ _i : Fin ((k + 1) + (k + 1)), (Finset.Icc (-(B : ℤ)) (B : ℤ)).card :=
    Finset.sum_le_sum fun i _ => Finset.card_le_card fun z hz => by
      obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨j, hj, hcfg⟩ := (hcomp (p.toRunPath idx)).mp (p.reachable_at idx)
      have hpos : (p.toRunPath idx).workTapePos i =
          ((lmtTM M emptyAns).runFrom ((lmtTM M emptyAns).initCfg input) j).workTapePos i :=
        congrFun (congrArg Cfg.workTapePos hcfg) i
      exact Finset.mem_Icc.mpr (hpos ▸ hT_range j hj i)
  simp only [Int.card_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  rwa [show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega] at hsum

/-- Every language in deterministic logarithmic space `L` is recognized by a finite-state binary
symmetric multi-tape Turing machine within logarithmic space, obtained by symmetrizing the
reversible Lange–McKenzie–Tapp simulation (`lmtTM`). -/
theorem exists_multiTapeSTM_of_mem_L {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ L enc) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (stm : MultiTapeSTM k Bool State) (c : ℕ),
      stm.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1) := by
  classical
  obtain ⟨c₁, c₂, t, k, State, hfin, tm, htm⟩ := mem_L_iff_mem_DSPACE.mp hA
  have _ : Fintype State := Fintype.ofFinite State
  let tm' := padOneTape tm
  let emptyAns : Bool :=
    if h : ∃ a : α, enc a = [] then indicator A (Classical.choose h) else false
  let Ltm := lmtTM tm' emptyAns
  let stm := symmetrizeTM Ltm (fun q => decide (q = .haltFinal true))
  refine ⟨(k + 1) + (k + 1), LmtState (k + 1) State tm', inferInstance, stm,
    4 * (k + 1) * (c₁ + c₂ + 4), fun a => ?_⟩
  have ha := padOneTape_spec tm (htm a)
  have hempty : enc a = [] → emptyAns = indicator A a := fun hnil => by
    have hex : ∃ a' : α, enc a' = [] := ⟨a, hnil⟩
    simp only [emptyAns, hex, ↓reduceDIte]
    rw [enc.injective ((Classical.choose_spec hex).trans hnil.symm)]
  obtain ⟨T, hT_st, hT_range, hT_nb, hT_live, hT_notHaltF⟩ :=
    lmtTM_spec_reaches_haltFinal tm' emptyAns ha hempty
  have hT_halt : (Ltm.runFrom (Ltm.initCfg (enc a)) (T + 1)).Halted := by
    rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hT_st, lmtTM_tr]; rfl
  have hcomp := symmetrizeTM_reachable_iff (tm := Ltm) (input := enc a)
    (fun q => decide (q = .haltFinal true)) (lmtTM_isReversible tm' emptyAns)
    (lmtTM_output_none_of_isSome tm' emptyAns) hT_live hT_nb hT_halt
  constructor
  · intro p
    have hsp := symmetrizeLmt_runsInSpace tm' emptyAns _ hcomp hT_range p
    set B := c₁ * Nat.log2 (enc a).length + c₂ + 1 + 2
    have h1 : 2 * B + 1 ≤ 2 * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1) := by
      dsimp only [B]; nlinarith [Nat.zero_le (Nat.log2 (enc a).length)]
    calc PeekingMultiTapeNTM.RunPath.totalWorkSpace p.toRunPath
        ≤ ((k + 1) + (k + 1)) * (2 * B + 1) := hsp
      _ = 2 * (k + 1) * (2 * B + 1) := by ring
      _ ≤ 2 * (k + 1) * (2 * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = 4 * (k + 1) * (c₁ + c₂ + 4) * (Nat.log2 (enc a).length + 1) := by ring
  · constructor
    · intro haA
      have hind : indicator A a = true := by simp [indicator, haA]
      rw [hind] at hT_st
      set rT := Ltm.runFrom (Ltm.initCfg (enc a)) T
      let cT : SymCfg ((k + 1) + (k + 1)) Bool (LmtState (k + 1) State tm') (enc a) :=
        ⟨.haltFinal true, rT.inputPos, rT.workTapes, rT.workTapePos⟩
      have hcT : cT.toCfg = rT :=
        Cfg.ext hT_st.symm rfl rfl rfl (lmt_runFrom_output_nil tm' emptyAns hT_live le_rfl).symm
      exact ⟨cT, (hcomp cT).mpr ⟨T, le_rfl, hcT⟩, by simp [stm, symmetrizeTM, cT]⟩
    · rintro ⟨cAcc, hreach, hacc⟩
      obtain ⟨j, hj, hcfg⟩ := (hcomp cAcc).mp hreach
      have hst_acc : cAcc.state = .haltFinal true := by simpa [stm, symmetrizeTM] using hacc
      have hrun_st : (Ltm.runFrom (Ltm.initCfg (enc a)) j).state = some (.haltFinal true) := by
        rw [← hcfg]; simp [SymCfg.toCfg, hst_acc]
      have hjT : j = T := by
        by_contra hne
        exact hT_notHaltF j (by omega) true hrun_st
      subst hjT
      have htrue : indicator A a = true := by
        have h := Option.some.inj (hT_st.symm.trans hrun_st)
        injection h
      simpa [indicator] using htrue

end DeterministicToSymmetric

end Cslib.Complexity
