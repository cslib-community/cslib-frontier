/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.VertexSeparator
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.Realization.ArrayFill
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Word-RAM program for minimum vertex separators

Uniform `Basis.exact` flat program and `O((n + 1) ^ 5)` runtime bound for minimum vertex
separators with side-labelling certificates (`exists_minSeparator_program`) by vertex splitting and
reduction to `ekProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.encodeBoolVec`, `encodeSepInput`, `sepOutAddr`,
  `sepSideAddr`: input encoding and output separator/side-labelling addresses.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_minSeparator_program`: uniform `O((n + 1) ^ 5)`
  Word-RAM minimum vertex separator program.

## References

* [Menger1927]
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Karger
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Uniform minimum vertex separator by vertex splitting -/

section UniformVertexSeparator

/-- Encode a Boolean vector of length `n` as `n` words (`1` for `true`, `0` for `false`). -/
@[expose] def encodeBoolVec {n : ℕ} (v : Vector Bool n) : List ℕ :=
  (List.finRange n).map fun i => if vget v i then 1 else 0

/-- Word-RAM input for minimum vertex separator: `n :: (encodeBoolVec Z ++ encodeBoolVec A ++
encodeBoolVec B ++ flattenMatrix (fun u v => if G.Adj u v then 1 else 0))`. Address `1` stores `n`;
`2 + v` stores `Z[v]`; `2 + n + v` stores `A[v]`; `2 + 2 * n + v` stores `B[v]`; and
`2 + 3 * n + u * n + v` stores `G.Adj u v`. -/
@[expose] def encodeSepInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) : List ℕ :=
  n :: (encodeBoolVec Z ++ encodeBoolVec A ++ encodeBoolVec B ++
    flattenMatrix (fun u v : Fin n => if G.Adj u v then 1 else 0))

private abbrev sepNodes (n : ℕ) : ℕ := n + n + 2
private abbrev sepMatBase (n : ℕ) : ℕ := 2 + 3 * n + n * n
private abbrev sepScrBase (n : ℕ) : ℕ := sepMatBase n + sepNodes n * sepNodes n
private abbrev sepOutBase (n : ℕ) : ℕ := sepScrBase n + ekScratch (sepNodes n)
private abbrev sepSideBase (n : ℕ) : ℕ := sepOutBase n + n
private abbrev sepScratch (n : ℕ) : ℕ :=
  sepNodes n * sepNodes n + ekScratch (sepNodes n) + n + n

/-- Output address of the separator indicator for `v` (`1` iff `v ∈ out.sep`). -/
@[expose] def sepOutAddr (n v : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + v

/-- Output address of the side-labelling indicator for `v` (`1` iff `vget out.side v = true`). -/
@[expose] def sepSideAddr (n v : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + n + v

private abbrev sepWorkspace (n : ℕ) : ℕ :=
  2 + 3 * n + n * n + 2 * ((n + n + 2) * (n + n + 2)) + 2 * (n + n + 2) + n + n

attribute [local wram_arith] sepWorkspace sepScratch sepOutAddr sepSideAddr sepSideBase sepOutBase
  sepScrBase sepMatBase sepNodes ekScratch ekBound CtxFits

private theorem length_encodeBoolVec {n : ℕ} (v : Vector Bool n) :
    (encodeBoolVec v).length = n := by
  simp [encodeBoolVec]

private theorem getElem_encodeBoolVec {n : ℕ} (v : Vector Bool n) (i : Fin n) :
    (encodeBoolVec v)[i.val]'((length_encodeBoolVec v).symm ▸ i.isLt) =
      if vget v i then 1 else 0 := by
  simp [encodeBoolVec]

private theorem length_encodeSepInput {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) :
    (encodeSepInput G Z A B).length = 1 + 3 * n + n * n := by
  simp only [encodeSepInput, List.length_cons, List.length_append, length_encodeBoolVec,
    length_flattenMatrix]
  omega

private theorem mem_init_cons_middle {n : ℕ} (pre mid suf : List ℕ) {i : ℕ}
    (hi : i < mid.length) :
    (Memory.State.init (n :: (pre ++ mid ++ suf))).mem (2 + pre.length + i) = mid[i]'hi := by
  change (if 2 + pre.length + i = 0 then (n :: (pre ++ mid ++ suf)).length
    else (n :: (pre ++ mid ++ suf)).getD (2 + pre.length + i - 1) 0) = _
  rw [ite_eq_right (by omega), show 2 + pre.length + i - 1 = (pre.length + i) + 1 by omega]
  change (pre ++ mid ++ suf).getD (pre.length + i) 0 = _
  rw [List.getD_eq_getElem?_getD, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem sepInit_mem_Z {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + v.val) =
      if vget Z v then 1 else 0 := by
  have h := mem_init_cons_middle (n := n) [] (encodeBoolVec Z)
    (encodeBoolVec A ++ encodeBoolVec B ++
      flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [length_encodeBoolVec])
  simpa only [encodeSepInput, List.nil_append, List.append_assoc, List.length_nil, Nat.add_zero,
    getElem_encodeBoolVec] using h

private theorem sepInit_mem_A {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + n + v.val) =
      if vget A v then 1 else 0 := by
  have h := mem_init_cons_middle (n := n) (encodeBoolVec Z) (encodeBoolVec A)
    (encodeBoolVec B ++ flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [length_encodeBoolVec])
  simpa only [encodeSepInput, List.append_assoc, length_encodeBoolVec,
    getElem_encodeBoolVec] using h

private theorem sepInit_mem_B {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + 2 * n + v.val) =
      if vget B v then 1 else 0 := by
  have h := mem_init_cons_middle (n := n) (encodeBoolVec Z ++ encodeBoolVec A) (encodeBoolVec B)
    (flattenMatrix (fun u w : Fin n => if G.Adj u w then 1 else 0))
    (i := v.val) (by simp [length_encodeBoolVec])
  rw [List.length_append, length_encodeBoolVec, length_encodeBoolVec, ← Nat.two_mul] at h
  simpa only [encodeSepInput, getElem_encodeBoolVec] using h

private theorem sepInit_mem_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (u v : Fin n) :
    (Memory.State.init (encodeSepInput G Z A B)).mem (2 + 3 * n + u.val * n + v.val) =
      if G.Adj u v then 1 else 0 := by
  have hlt : u.val * n + v.val <
      (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)).length := by
    rw [length_flattenMatrix]
    exact List.mul_add_lt_sq u.isLt v.isLt
  have h := mem_init_cons_middle (n := n)
    (encodeBoolVec Z ++ encodeBoolVec A ++ encodeBoolVec B)
    (flattenMatrix (fun a b : Fin n => if G.Adj a b then 1 else 0)) [] hlt
  have hlen : (encodeBoolVec Z ++ encodeBoolVec A ++ encodeBoolVec B).length = 3 * n := by
    simp only [List.length_append, length_encodeBoolVec]
    omega
  rw [hlen, List.append_nil, ← Nat.add_assoc] at h
  simpa only [encodeSepInput, getElem_flattenMatrix] using h

private theorem inputFits_encodeSepInput {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) (hw : Fits w (sepWorkspace n)) :
    InputFits w (encodeSepInput G Z A B) := by
  have h1 : Fits w 1 := by wram_omega
  have hbv : ∀ (v : Vector Bool n) x, x ∈ encodeBoolVec v → Fits w x := by
    intro v x hx
    simp only [encodeBoolVec, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    split_ifs
    · exact h1
    · exact fits_zero w
  refine ⟨by
      rw [length_encodeSepInput]
      wram_omega,
    fun x hx => ?_⟩
  simp only [encodeSepInput, List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | (((hx | hx) | hx) | hx)
  · wram_omega
  · exact hbv Z x hx
  · exact hbv A x hx
  · exact hbv B x hx
  · obtain ⟨u, v, rfl⟩ := mem_flattenMatrix_iff.mp hx
    split_ifs
    · exact h1
    · exact fits_zero w

private def sepVertStep (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let v := d.2
  let nv := sepNodes n
  let z ← Memory.read (2 + v)
  let a ← Memory.read (2 + n + v)
  let b ← Memory.read (2 + 2 * n + v)
  let capA := if a = 0 then 0 else n + 1
  let capB := if b = 0 then 0 else n + 1
  let capZ := if z = 0 then 1 else 0
  Memory.write (sepMatBase n + (v + 2)) capA
  Memory.write (sepMatBase n + (v + n + 2) * nv + 1) capB
  Memory.write (sepMatBase n + (v + 2) * nv + (v + n + 2)) capZ
  pure (v + 1)

private def sepEdgeInner (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ := do
  let n := d.1.1
  let u := d.1.2
  let v := d.2
  let nv := sepNodes n
  let e ← Memory.read (2 + 3 * n + u * n + v)
  let cap := if e = 0 then 0 else n + 1
  Memory.write (sepMatBase n + (u + n + 2) * nv + (v + 2)) cap
  pure (v + 1)

private def sepEdgeOuter (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let _ ← iterate sepEdgeInner d d.1 0
  pure (d.2 + 1)

private def sepExtractStep (d : ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let v := d.2
  let nv := sepNodes n
  let z ← Memory.read (2 + v)
  let din ← Memory.read (sepScrBase n + nv * nv + (v + 2))
  let dout ← Memory.read (sepScrBase n + nv * nv + (v + n + 2))
  let inSep := if z = 0 ∧ din < nv ∧ nv ≤ dout then 1 else 0
  let inSide := if dout < nv then 1 else 0
  Memory.write (sepOutBase n + v) inSep
  Memory.write (sepSideBase n + v) inSide
  pure (v + 1)

private def sepMain (n : ℕ) : Memory.Prog ℕ := do
  let nv := sepNodes n
  let _ ← Memory.alloc (sepScratch n)
  fillConstProg (sepMatBase n) 0 (nv * nv)
  let _ ← iterate sepVertStep n n 0
  let _ ← iterate sepEdgeOuter n n 0
  let res ← ekProg (⟨nv, sepMatBase n, sepScrBase n, n + 1⟩, (0, 1))
  let _ ← iterate sepExtractStep n n 0
  pure res

private def sepProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  sepMain n

private theorem clientResult_sepEdgeOuter (d : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (sepEdgeOuter d) = d.2 + 1 := by
  unfold sepEdgeOuter
  rw [clientResult_bind_read, clientResult_bind, clientResult_pure]

private theorem sepVertStep_realizes :
    Realizes .exact sepVertStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (sepWorkspace d.1) ∧ d.2 < d.1) (fun _ _ => 0) := by
  unfold sepVertStep
  realize
  all_goals
    obtain ⟨hw, hv⟩ := h
    have h1 : (d.2 + d.1 + 2) * (d.1 + d.1 + 2) + 1 <
        (d.1 + d.1 + 2) * (d.1 + d.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
    have h2 : (d.2 + 2) * (d.1 + d.1 + 2) + (d.2 + d.1 + 2) <
        (d.1 + d.1 + 2) * (d.1 + d.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
    wram_omega

private theorem sepEdgeInner_realizes :
    Realizes .exact sepEdgeInner (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (sepWorkspace d.1.1) ∧ d.1.2 < d.1.1 ∧ d.2 < d.1.1)
      (fun _ _ => 0) := by
  unfold sepEdgeInner
  realize
  all_goals
    obtain ⟨hw, hu, hv⟩ := h
    have h1 : d.1.2 * d.1.1 + d.2 < d.1.1 * d.1.1 := List.mul_add_lt_sq hu hv
    have h2 : (d.1.2 + d.1.1 + 2) * (d.1.1 + d.1.1 + 2) + (d.2 + 2) <
        (d.1.1 + d.1.1 + 2) * (d.1.1 + d.1.1 + 2) := List.mul_add_lt_sq (by omega) (by omega)
    wram_omega

private theorem sepEdgeOuter_realizes :
    Realizes .exact sepEdgeOuter (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (sepWorkspace d.1) ∧ d.2 < d.1) (fun _ _ => 0) := by
  unfold sepEdgeOuter
  realize [sepEdgeInner_realizes]
  all_goals
    obtain ⟨hw, hu⟩ := h
    try wram_omega
  exact iterationSafe_of_stateless_step _ _ (fun _ hv _ => ⟨hw, hu, hv⟩)
    (fun _ _ _ => rfl) _ _ _ (Nat.zero_add _).le

private theorem sepExtractStep_realizes :
    Realizes .exact sepExtractStep (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => Fits w (sepWorkspace d.1) ∧ d.2 < d.1) (fun _ _ => 0) := by
  unfold sepExtractStep
  realize
  all_goals
    obtain ⟨hw, hv⟩ := h
    wram_omega

private theorem sepMain_realizes :
    Realizes .exact sepMain (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w n _ => Fits w (sepWorkspace n) ∧ Fits w (ekBound (n + n + 2) (n + 1)))
      (fun _ _ => 0) := by
  unfold sepMain
  realize [realizes_fillConstProg_of_fits, sepVertStep_realizes, sepEdgeOuter_realizes,
    ekProg_realizes, sepExtractStep_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    try wram_omega
    try
      exact iterationSafe_of_stateless_step _ _ (fun _ hi _ => ⟨hw, hi⟩)
        (fun _ _ _ => rfl) _ _ _ (Nat.zero_add _).le
  exact iterationSafe_of_stateless_step _ _ (fun _ hi _ => ⟨hw, hi⟩)
    (fun _ _ _ => by exact clientResult_sepEdgeOuter _ _) _ _ _ (Nat.zero_add _).le

private theorem sepProg_realizes :
    Realizes .exact sepProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => Fits w (sepWorkspace (st.mem 1)) ∧
        Fits w (ekBound (st.mem 1 + st.mem 1 + 2) (st.mem 1 + 1))) (fun _ _ => 0) := by
  unfold sepProg
  realize [sepMain_realizes]
  all_goals
    obtain ⟨hw, hwB⟩ := h
    wram_omega

private theorem memoryCost_sepMain_le (n : ℕ) (s : Memory.State) :
    memoryCost (sepMain n) s ≤ 5200 * (n + 1) ^ 5 := by
  have hv : ∀ (v : ℕ) t, memoryCost (sepVertStep (n, v)) t ≤ 6 := fun _ _ => by
    prog_cost [sepVertStep]
  have hei : ∀ u v t, memoryCost (sepEdgeInner ((n, u), v)) t ≤ 2 := fun _ _ _ => by
    prog_cost [sepEdgeInner]
  have heo : ∀ (u : ℕ) t, memoryCost (sepEdgeOuter (n, u)) t ≤ 1 + 2 * n := fun u t => by
    have hit := memoryCost_iterate_le_of sepEdgeInner 2 (n, u) (hei u) n 0 t
    prog_cost [sepEdgeOuter, StateTransitionSpec.clientState, runClient_read]
  have hex : ∀ (v : ℕ) t, memoryCost (sepExtractStep (n, v)) t ≤ 5 := fun _ _ => by
    prog_cost [sepExtractStep]
  have htot : memoryCost (sepMain n) s ≤
      (sepScratch n + 1) + (sepNodes n * sepNodes n + (6 * n + ((1 + 2 * n) * n +
        (ekCost (sepNodes n) + (5 * n + 0))))) := by
    unfold sepMain
    dsimp only
    refine memoryCost_bind_le (memoryCost_alloc _ _).le fun _ t1 => ?_
    refine memoryCost_bind_le (memoryCost_fillConstProg_le _ _ _ t1) fun _ t2 => ?_
    refine memoryCost_bind_le (memoryCost_iterate_le_of sepVertStep 6 n hv n 0 t2) fun _ t3 => ?_
    refine memoryCost_bind_le
      (memoryCost_iterate_le_of sepEdgeOuter (1 + 2 * n) n heo n 0 t3) fun _ t4 => ?_
    refine memoryCost_bind_le (memoryCost_ekProg_le _ 0 1 t4) fun _ t5 => ?_
    refine memoryCost_bind_le
      (memoryCost_iterate_le_of sepExtractStep 5 n hex n 0 t5) fun _ _ => le_refl 0
  refine htot.trans ?_
  set k := n + 1 with hk
  have hek := Internal.ekCost_three_mul_le (nv := sepNodes n) (k := k) (by
    dsimp only [sepNodes, k]
    omega)
  dsimp only [sepScratch, sepNodes, ekScratch]
  have hk2 : k ^ 2 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hk1 : 1 ≤ k ^ 5 := Nat.one_le_pow _ _ (by omega)
  have hn2 : n * n ≤ k ^ 2 := by
    rw [hk]
    nlinarith
  have hnv2 : (n + n + 2) * (n + n + 2) ≤ 9 * k ^ 2 := by
    rw [hk]
    nlinarith
  nlinarith

private abbrev SepReady (w n : ℕ) (s : Memory.State) : Prop :=
  Memory.WellFormed w s ∧ sepWorkspace n ≤ s.frontier

private theorem validHistory_sepMain {w n : ℕ} {st : Memory.State}
    (hwf : Memory.WellFormed w st) (hfr : st.frontier = 2 + 3 * n + n * n)
    (hw : Fits w (sepWorkspace n)) (hwB : Fits w (ekBound (sepNodes n) (n + 1))) :
    (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (sepMain n)) := by
  unfold sepMain
  dsimp only
  have halloc : (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st (Memory.alloc (sepScratch n))) :=
    validHistory_alloc (by wram_omega)
  refine validHistory_bind_step halloc ?_
  set s1 := (Memory.spec 0).clientState st (Memory.alloc (sepScratch n))
  have hs1 : SepReady w n s1 :=
    ⟨wellFormed_clientState hwf halloc, by
      change sepWorkspace n ≤ st.frontier + sepScratch n
      wram_omega⟩
  have hfill := validHistory_fillConstProg (base := sepMatBase n) (val := 0)
    (count := sepNodes n * sepNodes n) hs1.1 (by wram_omega [hs1.2]) (fits_zero w)
  refine validHistory_bind_step hfill ?_
  set s2 := (Memory.spec 0).clientState s1
    (fillConstProg (sepMatBase n) 0 (sepNodes n * sepNodes n))
  have hs2 : SepReady w n s2 := MonotoneMemInv.pres hs1 hfill
  have h1fit : Fits w 1 := by wram_omega
  have hn1fit : Fits w (n + 1) := by wram_omega
  have hvert : (Memory.spec w).ValidHistory s2
      ((Memory.spec w).clientHistory s2 (iterate sepVertStep n n 0)) := by
    refine validHistory_iterate_nat (Inv := SepReady w n) n 0 (fun v hv t ht => ⟨?_, ?_⟩) hs2
    · unfold sepVertStep
      have h1 : (v + n + 2) * sepNodes n + 1 < sepNodes n * sepNodes n :=
        List.mul_add_lt_sq (by wram_omega) (by wram_omega)
      have h2 : (v + 2) * sepNodes n + (v + n + 2) < sepNodes n * sepNodes n :=
        List.mul_add_lt_sq (by wram_omega) (by wram_omega)
      valid_prog
      all_goals first
        | wram_omega [ht.2]
        | (split_ifs <;> first | exact fits_zero w | exact hn1fit | exact h1fit)
    · rfl
  refine validHistory_bind_step hvert ?_
  set s3 := (Memory.spec 0).clientState s2 (iterate sepVertStep n n 0)
  have hs3 : SepReady w n s3 := MonotoneMemInv.pres hs2 hvert
  have hedge : (Memory.spec w).ValidHistory s3
      ((Memory.spec w).clientHistory s3 (iterate sepEdgeOuter n n 0)) := by
    refine validHistory_iterate_nat (Inv := SepReady w n) n 0 (fun u hu t ht => ⟨?_, ?_⟩) hs3
    · unfold sepEdgeOuter
      refine validHistory_read_bind (by wram_omega [ht.2]) ?_
      refine validHistory_bind_step
        (validHistory_iterate_nat (Inv := SepReady w n) n 0 (fun v hv t' ht' => ⟨?_, ?_⟩) ht)
        (validHistory_pure _ _ _)
      · unfold sepEdgeInner
        have h1 : u * n + v < n * n := List.mul_add_lt_sq (by omega) (by omega)
        have h2 : (u + n + 2) * sepNodes n + (v + 2) < sepNodes n * sepNodes n :=
          List.mul_add_lt_sq (by wram_omega) (by wram_omega)
        valid_prog
        all_goals first
          | wram_omega [ht'.2]
          | (split_ifs <;> first | exact fits_zero w | exact hn1fit)
      · rfl
    · exact clientResult_sepEdgeOuter _ t
  refine validHistory_bind_step hedge ?_
  set s4 := (Memory.spec 0).clientState s3 (iterate sepEdgeOuter n n 0)
  have hs4 : SepReady w n s4 := MonotoneMemInv.pres hs3 hedge
  have hek := validHistory_ekProg (c := ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩)
    (src := 0) (snk := 1) ⟨by wram_omega, by wram_omega, hwB⟩
    (by wram_omega) (by wram_omega) hs4.1 (by wram_omega [hs4.2])
  refine validHistory_bind_step hek ?_
  set s5 := (Memory.spec 0).clientState s4
    (ekProg (⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩, (0, 1)))
  have hs5 : SepReady w n s5 := MonotoneMemInv.pres hs4 hek
  have hex : (Memory.spec w).ValidHistory s5
      ((Memory.spec w).clientHistory s5 (iterate sepExtractStep n n 0)) := by
    refine validHistory_iterate_nat (Inv := SepReady w n) n 0 (fun v hv t ht => ⟨?_, ?_⟩) hs5
    · unfold sepExtractStep
      valid_prog
      all_goals first
        | wram_omega [ht.2]
        | (split_ifs <;> first | exact h1fit | exact fits_zero w)
    · rfl
  exact validHistory_bind_step hex (validHistory_pure _ _ _)

private theorem splitNode_equivFin_val {n : ℕ} :
    (SplitNode.equivFin n .src).val = 0 ∧
    (SplitNode.equivFin n .snk).val = 1 ∧
    (∀ v : Fin n, (SplitNode.equivFin n (.inV v)).val = v.val + 2) ∧
    (∀ v : Fin n, (SplitNode.equivFin n (.outV v)).val = v.val + n + 2) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private def sepCapF (n : ℕ) (st : Memory.State) (kA kB kZ ku kv x y : ℕ) : ℕ :=
  if x = 0 ∧ 2 ≤ y ∧ y < kA + 2 then if st.mem (2 + n + (y - 2)) = 0 then 0 else n + 1
  else if n + 2 ≤ x ∧ x < kB + n + 2 ∧ y = 1 then
    if st.mem (2 + 2 * n + (x - n - 2)) = 0 then 0 else n + 1
  else if 2 ≤ x ∧ x < kZ + 2 ∧ y = x + n then if st.mem (2 + (x - 2)) = 0 then 1 else 0
  else if (n + 2 ≤ x ∧ x < ku + n + 2 ∧ 2 ≤ y ∧ y < n + 2) ∨
      (x = ku + n + 2 ∧ 2 ≤ y ∧ y < kv + 2) then
    if st.mem (2 + 3 * n + (x - n - 2) * n + (y - 2)) = 0 then 0 else n + 1
  else 0

private abbrev SepMatInv (n : ℕ) (st : Memory.State) (f : ℕ → ℕ → ℕ) (t : Memory.State) : Prop :=
  (∀ a < sepMatBase n, t.mem a = st.mem a) ∧
    ∀ x y : Fin (sepNodes n), t.mem (sepMatBase n + x.val * sepNodes n + y.val) = f x.val y.val

private theorem sepMatWrite_inv {n a b v : ℕ} {st t : Memory.State} {f f' : ℕ → ℕ → ℕ}
    (ha : a < sepNodes n) (hb : b < sepNodes n) (hI : SepMatInv n st f t)
    (hv : f' a b = v) (hF : ∀ x y, ¬(x = a ∧ y = b) → f x y = f' x y) :
    SepMatInv n st f' ⟨Function.update t.mem (sepMatBase n + a * sepNodes n + b) v, t.frontier⟩ :=
  ⟨fun a' ha' => (Function.update_of_ne (by omega) _ _).trans (hI.1 a' ha'),
    Internal.rowMajor_update_eq ha hb hI.2 fun x y _ _ => by
      by_cases h : x = a ∧ y = b
      · rw [ite_eq_left h, h.1, h.2, hv]
      · exact (ite_eq_right h).trans (hF x y h)⟩

private theorem sepVertLoop_spec {n : ℕ} {st st1 : Memory.State}
    (h1 : SepMatInv n st (sepCapF n st 0 0 0 0 0) st1) :
    SepMatInv n st (sepCapF n st n n n 0 0)
      ((Memory.spec 0).clientState st1 (iterate sepVertStep n n 0)) := by
  have h2 := iterate_invariant_of sepVertStep n
    (fun rem (k : ℕ) t => k + rem = n ∧ SepMatInv n st (sepCapF n st k k k 0 0) t)
    (fun rem k t ⟨hsum, hI⟩ => by
      unfold sepVertStep
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, clientResult_bind_write,
        clientResult_pure,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, clientState_bind_write,
        clientState_pure]
      dsimp only
      rw [hI.1 (2 + k) (by wram_omega), hI.1 (2 + n + k) (by wram_omega),
        hI.1 (2 + 2 * n + k) (by wram_omega)]
      have hA := sepMatWrite_inv (a := 0) (b := k + 2)
        (v := if st.mem (2 + n + k) = 0 then 0 else n + 1)
        (f' := sepCapF n st (k + 1) k k 0 0) (by wram_omega) (by wram_omega) hI
        (by
          dsimp only [sepCapF]
          rw [ite_eq_left (by omega), Nat.add_sub_cancel])
        fun x y h => if_congr (by omega) rfl rfl
      rw [Nat.zero_mul, Nat.add_zero] at hA
      have hB := sepMatWrite_inv (a := k + n + 2) (b := 1)
        (v := if st.mem (2 + 2 * n + k) = 0 then 0 else n + 1)
        (f' := sepCapF n st (k + 1) (k + 1) k 0 0) (by wram_omega) (by wram_omega) hA
        (by
          dsimp only [sepCapF]
          rw [ite_eq_right (by omega), ite_eq_left (by omega),
            show k + n + 2 - n - 2 = k by omega])
        fun x y h => if_congr Iff.rfl rfl (if_congr (by omega) rfl rfl)
      exact ⟨by omega, sepMatWrite_inv (a := k + 2) (b := k + n + 2)
        (v := if st.mem (2 + k) = 0 then 1 else 0)
        (f' := sepCapF n st (k + 1) (k + 1) (k + 1) 0 0) (by wram_omega) (by wram_omega) hB
        (by
          dsimp only [sepCapF]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
            Nat.add_sub_cancel])
        fun x y h => if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr (by omega) rfl rfl))⟩)
    (n := n) (a := 0) (s := st1) ⟨Nat.zero_add _, h1⟩
  obtain ⟨hk2, hI2⟩ := h2
  rw [Nat.add_zero] at hk2
  rwa [hk2] at hI2

private theorem sepEdgeLoop_spec {n : ℕ} {st st2 : Memory.State}
    (h2 : SepMatInv n st (sepCapF n st n n n 0 0) st2) :
    SepMatInv n st (sepCapF n st n n n n 0)
      ((Memory.spec 0).clientState st2 (iterate sepEdgeOuter n n 0)) := by
  have h3 := iterate_invariant_of sepEdgeOuter n
    (fun rem (ku : ℕ) t => ku + rem = n ∧ SepMatInv n st (sepCapF n st n n n ku 0) t)
    (fun rem ku t ⟨hsum, hI⟩ => by
      have hku : ku < n := by omega
      obtain ⟨hkv, hI'⟩ := iterate_invariant_of sepEdgeInner (n, ku)
        (fun remv (kv : ℕ) t' =>
          kv + remv = n ∧ SepMatInv n st (sepCapF n st n n n ku kv) t')
        (fun remv kv t' ⟨hsumv, hI'⟩ => by
          have hlt : ku * n + kv < n * n := List.mul_add_lt_sq hku (by omega)
          unfold sepEdgeInner
          rw [clientResult_bind_read, clientState_bind_read, clientResult_bind_write,
            clientState_bind_write, clientResult_pure, clientState_pure]
          dsimp only
          rw [hI'.1 _ (by wram_omega)]
          exact ⟨by omega, sepMatWrite_inv (a := ku + n + 2) (b := kv + 2)
            (v := if st.mem (2 + 3 * n + ku * n + kv) = 0 then 0 else n + 1)
            (f' := sepCapF n st n n n ku (kv + 1)) (by wram_omega) (by wram_omega) hI'
            (by
              dsimp only [sepCapF]
              rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_left (Or.inr ⟨rfl, by omega, by omega⟩),
                show ku + n + 2 - n - 2 = ku by omega, Nat.add_sub_cancel])
            fun x y h => if_congr Iff.rfl rfl <| if_congr Iff.rfl rfl <| if_congr Iff.rfl rfl <|
              if_congr (by omega) rfl rfl⟩)
        (n := n) (a := 0) (s := t) ⟨Nat.zero_add _, hI⟩
      unfold sepEdgeOuter
      rw [clientResult_bind_read, clientResult_bind, clientResult_pure,
        clientState_bind_read, clientState_bind, clientState_pure]
      refine ⟨by omega, hI'.1, fun x y => ?_⟩
      exact (hI'.2 x y).trans <| if_congr Iff.rfl rfl <| if_congr Iff.rfl rfl <|
        if_congr Iff.rfl rfl <| if_congr (by omega) rfl rfl)
    (n := n) (a := 0) (s := st2) ⟨Nat.zero_add _, h2⟩
  obtain ⟨hk3, hI3⟩ := h3
  rw [Nat.add_zero] at hk3
  rwa [hk3] at hI3

private theorem sepCapF_eq_vertexSplitNetwork_cap {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (Z A B : Vector Bool n) {st : Memory.State}
    (hZ : ∀ v : Fin n, st.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hA : ∀ v : Fin n, st.mem (2 + n + v.val) = if vget A v then 1 else 0)
    (hB : ∀ v : Fin n, st.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0)
    (hG : ∀ u v : Fin n, st.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0)
    (x y : Fin (sepNodes n)) :
    sepCapF n st n n n n 0 x.val y.val =
      ((vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)).cap x y := by
  obtain ⟨hsrc0, hsnk1, hinV, houtV⟩ := splitNode_equivFin_val (n := n)
  have hx_eq : x = SplitNode.equivFin n ((SplitNode.equivFin n).symm x) :=
    ((SplitNode.equivFin n).apply_symm_apply x).symm
  have hy_eq : y = SplitNode.equivFin n ((SplitNode.equivFin n).symm y) :=
    ((SplitNode.equivFin n).apply_symm_apply y).symm
  change _ = (vertexSplitNetwork G Z A B).cap ((SplitNode.equivFin n).symm x)
    ((SplitNode.equivFin n).symm y)
  generalize (SplitNode.equivFin n).symm x = sx at hx_eq
  generalize (SplitNode.equivFin n).symm y = sy at hy_eq
  have hxval : x.val = (SplitNode.equivFin n sx).val := congrArg Fin.val hx_eq
  have hyval : y.val = (SplitNode.equivFin n sy).val := congrArg Fin.val hy_eq
  cases sx <;> cases sy <;>
    simp only [hsrc0, hsnk1, hinV, houtV, vertexSplitNetwork, vertexSplitCap] at hxval hyval ⊢ <;>
    dsimp only [sepCapF]
  all_goals try (split_ifs <;> omega)
  · rename_i v
    have hv := v.isLt
    rw [ite_eq_left (by omega), show y.val - 2 = v.val by omega, hA v]
    cases vget A v <;> rfl
  · rename_i u v
    have hu := u.isLt
    have hv := v.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left (by omega), show x.val - 2 = u.val by omega, hZ u]
      cases vget Z u <;> simp
    · have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (fun h => huv h.1)]
  · rename_i u
    have hu := u.isLt
    rw [ite_eq_right (by omega), ite_eq_left (by omega), show x.val - n - 2 = u.val by omega, hB u]
    cases vget B u <;> rfl
  · rename_i u v
    have hu := u.isLt
    have hv := v.isLt
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (Or.inl (by omega)), show x.val - n - 2 = u.val by omega,
      show y.val - 2 = v.val by omega, hG u v]
    by_cases h : G.Adj u v <;> simp [h]

private theorem sepBuild_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) {st : Memory.State}
    (hZ : ∀ v : Fin n, st.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hA : ∀ v : Fin n, st.mem (2 + n + v.val) = if vget A v then 1 else 0)
    (hB : ∀ v : Fin n, st.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0)
    (hG : ∀ u v : Fin n, st.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0) :
    let st1 := (Memory.spec 0).clientState st
      (fillConstProg (sepMatBase n) 0 (sepNodes n * sepNodes n))
    let st2 := (Memory.spec 0).clientState st1 (iterate sepVertStep n n 0)
    let st3 := (Memory.spec 0).clientState st2 (iterate sepEdgeOuter n n 0)
    (∀ a < sepMatBase n, st3.mem a = st.mem a) ∧
      ∀ x y : Fin (sepNodes n),
        st3.mem (sepMatBase n + x.val * sepNodes n + y.val) =
          ((vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)).cap x y := by
  intro st1 st2 st3
  have h1 := fillConstProg_state (sepMatBase n) 0 (sepNodes n * sepNodes n) st
  have hI1 : SepMatInv n st (sepCapF n st 0 0 0 0 0) st1 :=
    ⟨fun a ha => h1.2 a (Or.inl ha), fun x y => by
      rw [Nat.add_assoc, h1.1 _ (List.mul_add_lt_sq x.isLt y.isLt)]
      dsimp only [sepCapF]
      split_ifs <;> omega⟩
  obtain ⟨hlo3, hmat3⟩ := sepEdgeLoop_spec (sepVertLoop_spec hI1)
  exact ⟨hlo3, fun x y =>
    (hmat3 x y).trans (sepCapF_eq_vertexSplitNetwork_cap G Z A B hZ hA hB hG x y)⟩

private theorem sepExtract_spec {n : ℕ} (st : Memory.State) :
    let st' := (Memory.spec 0).clientState st (iterate sepExtractStep n n 0)
    (∀ v : Fin n, st'.mem (sepOutBase n + v.val) =
      if st.mem (2 + v.val) = 0 ∧
         st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
         sepNodes n ≤ st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
      then 1 else 0) ∧
    (∀ v : Fin n, st'.mem (sepSideBase n + v.val) =
      if st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
      then 1 else 0) := by
  have h := iterate_invariant_of sepExtractStep n
    (fun rem (k : ℕ) t => k + rem = n ∧
      (∀ a < sepOutBase n, t.mem a = st.mem a) ∧
      (∀ v : Fin n, v.val < k → t.mem (sepOutBase n + v.val) =
        if st.mem (2 + v.val) = 0 ∧
           st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
           sepNodes n ≤ st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
        then 1 else 0) ∧
      (∀ v : Fin n, v.val < k → t.mem (sepSideBase n + v.val) =
        if st.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
        then 1 else 0))
    (fun rem k t ⟨hsum, hlo, hout, hside⟩ => by
      have hz : t.mem (2 + k) = st.mem (2 + k) := hlo _ (by wram_omega)
      have hdin : t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + 2)) =
          st.mem (sepScrBase n + sepNodes n * sepNodes n + (k + 2)) := hlo _ (by wram_omega)
      have hdout : t.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2)) =
          st.mem (sepScrBase n + sepNodes n * sepNodes n + (k + n + 2)) := hlo _ (by wram_omega)
      unfold sepExtractStep
      rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
        clientResult_bind_write, clientResult_bind_write, clientResult_pure,
        clientState_bind_read, clientState_bind_read, clientState_bind_read,
        clientState_bind_write, clientState_bind_write, clientState_pure]
      dsimp only
      refine ⟨by omega, fun a ha => ?_, fun v hv => ?_, fun v hv => ?_⟩
      · update_simp using hlo a ha
      · rw [Function.update_of_ne (by wram_omega [v.isLt])]
        by_cases hvk : v.val = k
        · rw [hvk, Function.update_self, hz, hdin, hdout]
        · update_simp using hout v (by omega)
      · by_cases hvk : v.val = k
        · rw [hvk, Function.update_self, hdout]
        · update_simp using hside v (by omega))
    (n := n) (a := 0) (s := st)
    ⟨Nat.zero_add _, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨fun v => h.2.2.1 v (by omega), fun v => h.2.2.2 v (by omega)⟩

private theorem sepOut_mem_decode {n : ℕ} (Z : Vector Bool n) {st4 st5 : Memory.State}
    (hZ4 : ∀ v : Fin n, st4.mem (2 + v.val) = if vget Z v then 1 else 0)
    (hOut_mem : ∀ v : Fin n, st5.mem (sepOutBase n + v.val) =
      if st4.mem (2 + v.val) = 0 ∧
         st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ∧
         sepNodes n ≤ st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2))
      then 1 else 0)
    (hSide_mem : ∀ v : Fin n, st5.mem (sepSideBase n + v.val) =
      if st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) < sepNodes n
      then 1 else 0) :
    let CFin : Finset (Fin (sepNodes n)) := Finset.univ.filter fun x =>
      st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩ x.val) < sepNodes n
    let out := separatorOfCut Z (Network.cutOfReindex (SplitNode.equivFin n) CFin)
    (∀ v : Fin n, st5.mem (sepOutAddr n v.val) = if v ∈ out.sep then 1 else 0) ∧
      (∀ v : Fin n, st5.mem (sepSideAddr n v.val) = if vget out.side v then 1 else 0) := by
  intro CFin out
  set S : Finset (SplitNode n) := Network.cutOfReindex (SplitNode.equivFin n) CFin
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have haddr : sepOutAddr n v.val = sepOutBase n + v.val := by wram_omega
    rw [haddr, hOut_mem v]
    have hin_iff : st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + 2)) < sepNodes n ↔
        SplitNode.inV v ∈ S := by
      have : (SplitNode.equivFin n (.inV v)).val = v.val + 2 := rfl
      rw [← this]
      simp [S, Network.cutOfReindex, CFin, distAddr]
    have hout_iff :
        sepNodes n ≤ st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) ↔
          SplitNode.outV v ∉ S := by
      have : (SplitNode.equivFin n (.outV v)).val = v.val + n + 2 := rfl
      rw [← this]
      simp [S, Network.cutOfReindex, CFin, distAddr]
    have hZ_iff : st4.mem (2 + v.val) = 0 ↔ vget Z v = false := by
      rw [hZ4 v]
      cases vget Z v <;> simp
    have hmem_sep : v ∈ out.sep ↔
        vget Z v = false ∧ SplitNode.inV v ∈ S ∧ SplitNode.outV v ∉ S := by
      simp only [out, S, separatorOfCut, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, and_assoc]
    exact if_congr ((and_congr hZ_iff (and_congr hin_iff hout_iff)).trans hmem_sep.symm) rfl rfl
  · have haddr : sepSideAddr n v.val = sepSideBase n + v.val := by wram_omega
    rw [haddr, hSide_mem v]
    have hout_iff : st4.mem (sepScrBase n + sepNodes n * sepNodes n + (v.val + n + 2)) <
        sepNodes n ↔ vget out.side v = true := by
      have : (SplitNode.equivFin n (.outV v)).val = v.val + n + 2 := rfl
      rw [← this]
      simp [out, separatorOfCut, vget, Network.cutOfReindex, CFin, distAddr]
    exact if_congr hout_iff rfl rfl

private theorem sepMain_spec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Z A B : Vector Bool n) :
    let st := Memory.State.init (encodeSepInput G Z A B)
    let st' := (Memory.spec 0).clientState st (sepMain n)
    let res := (Memory.spec 0).clientResult st (sepMain n)
    ∃ S : Finset (SplitNode n),
      (vertexSplitNetwork G Z A B).IsMinCut S ∧
      res = (separatorOfCut Z S).sep.length ∧
      (∀ v : Fin n, st'.mem (sepOutAddr n v.val) = if v ∈ (separatorOfCut Z S).sep then 1 else 0) ∧
      (∀ v : Fin n, st'.mem (sepSideAddr n v.val) =
        if vget (separatorOfCut Z S).side v then 1 else 0) := by
  intro st st' res
  have hfr : st.frontier = 2 + 3 * n + n * n := by
    simp only [st, Memory.State.init, length_encodeSepInput]
    omega
  set st0 := (Memory.spec 0).clientState st (Memory.alloc (sepScratch n))
  have hlo0 : ∀ a < sepMatBase n, st0.mem a = st.mem a := fun a ha =>
    Memory.mem_step_of_lt_frontier st (.alloc (sepScratch n)) (by wram_omega) (by simp)
  have hZ0 : ∀ v : Fin n, st0.mem (2 + v.val) = if vget Z v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_Z G Z A B v)
  have hA0 : ∀ v : Fin n, st0.mem (2 + n + v.val) = if vget A v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_A G Z A B v)
  have hB0 : ∀ v : Fin n, st0.mem (2 + 2 * n + v.val) = if vget B v then 1 else 0 := fun v =>
    (hlo0 _ (by wram_omega [v.isLt])).trans (sepInit_mem_B G Z A B v)
  have hG0 : ∀ u v : Fin n,
      st0.mem (2 + 3 * n + u.val * n + v.val) = if G.Adj u v then 1 else 0 := fun u v => by
    have hlt := List.mul_add_lt_sq u.isLt v.isLt
    exact (hlo0 _ (by wram_omega)).trans (sepInit_mem_edge G Z A B u v)
  obtain ⟨hlo3, hmat3⟩ := sepBuild_spec G Z A B hZ0 hA0 hB0 hG0
  set st1 := (Memory.spec 0).clientState st0
    (fillConstProg (sepMatBase n) 0 (sepNodes n * sepNodes n))
  set st2 := (Memory.spec 0).clientState st1 (iterate sepVertStep n n 0)
  set st3 := (Memory.spec 0).clientState st2 (iterate sepEdgeOuter n n 0)
  set NFin := (vertexSplitNetwork G Z A B).reindex (SplitNode.equivFin n)
  have hst_ne : NFin.s ≠ NFin.t :=
    (SplitNode.equivFin n).injective.ne (by simp [vertexSplitNetwork])
  have hcap_le : ∀ x y : Fin (sepNodes n), NFin.cap x y ≤ n + 1 := fun x y => by
    change vertexSplitCap G Z A B ((SplitNode.equivFin n).symm x)
      ((SplitNode.equivFin n).symm y) ≤ n + 1
    cases (SplitNode.equivFin n).symm x <;> cases (SplitNode.equivFin n).symm y <;>
      simp only [vertexSplitCap] <;> first | omega | (split_ifs <;> omega)
  have hEk := ekProg_spec (mb := sepMatBase n) (sb := sepScrBase n) (B := n + 1)
    (W := NFin.cap) (s := NFin.s) (t := NFin.t) hst_ne hcap_le (le_refl _) hmat3
  have hs0 : NFin.s.val = 0 := rfl
  have ht1 : NFin.t.val = 1 := rfl
  rw [hs0, ht1] at hEk
  obtain ⟨hEk_frame, hminBtw, hres_ek⟩ := hEk
  set st4 := (Memory.spec 0).clientState st3
    (ekProg (⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩, (0, 1)))
  set CFin : Finset (Fin (sepNodes n)) := Finset.univ.filter fun x =>
    st4.mem (distAddr ⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩ x.val) < sepNodes n
  have hminFin : NFin.IsMinCut CFin :=
    ⟨⟨hminBtw.left_mem, hminBtw.right_notMem⟩, fun T hT => hminBtw.le hT.1 hT.2⟩
  set S : Finset (SplitNode n) := Network.cutOfReindex (SplitNode.equivFin n) CFin
  have hS_min : (vertexSplitNetwork G Z A B).IsMinCut S :=
    Network.isMinCut_cutOfReindex (SplitNode.equivFin n) hminFin
  obtain ⟨hOut_mem, hSide_mem⟩ := sepExtract_spec (n := n) st4
  set st5 := (Memory.spec 0).clientState st4 (iterate sepExtractStep n n 0)
  have heval : Internal.clientEval st (sepMain n) =
      (st5, (Memory.spec 0).clientResult st3
        (ekProg (⟨sepNodes n, sepMatBase n, sepScrBase n, n + 1⟩, (0, 1)))) := by
    unfold sepMain
    dsimp only
    rw [Internal.clientEval_bind, Internal.clientEval_bind, Internal.clientEval_bind,
      Internal.clientEval_bind, Internal.clientEval_bind, Internal.clientEval_bind,
      Internal.clientEval_pure]
  have hst_eq := congrArg Prod.fst heval
  have hres_eq := congrArg Prod.snd heval
  dsimp only [Internal.clientEval] at hst_eq hres_eq
  have hZ4 : ∀ v : Fin n, st4.mem (2 + v.val) = if vget Z v then 1 else 0 := fun v => by
    rw [hEk_frame _ (Or.inl (by wram_omega [v.isLt])), hlo3 _ (by wram_omega [v.isLt])]
    exact hZ0 v
  obtain ⟨hout_dec, hside_dec⟩ := sepOut_mem_decode Z hZ4 hOut_mem hSide_mem
  refine ⟨S, hS_min, ?_, fun v => ?_, fun v => ?_⟩
  · dsimp only [res]
    rw [hres_eq, hres_ek]
    change NFin.cutCapacity CFin = (separatorOfCut Z S).sep.length
    rw [← Network.cutCapacity_cutOfReindex (SplitNode.equivFin n),
      separatorOfCut_length_sep_eq_cutCapacity hS_min]
  · dsimp only [st']
    rw [hst_eq]
    exact hout_dec v
  · dsimp only [st']
    rw [hst_eq]
    exact hside_dec v

/-- **Minimum vertex separator by vertex splitting on the Word-RAM:** one uniform flat program over
`Basis.exact` that, on `encodeSepInput G Z A B` for any `G : SimpleGraph (Fin n)` and `Z A B :
Vector Bool n`, halts within `C * (n + 1) ^ 5` instructions at every word width fitting
`ekBound (n + n + 2) (n + 1)`. It returns the minimum separator size `out.sep.length`, stores the
`0`/`1` separator indicator at `sepOutAddr`, and stores the side labelling certificate `out.side` at
`sepSideAddr`. -/
theorem exists_minSeparator_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n w : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Z A B : Vector Bool n),
        Fits w (ekBound (n + n + 2) (n + 1)) →
        ∃ (y : Data R) (steps res : ℕ) (out : SeparatorOutput n),
          Runs w prog (State.init (encodeSepInput G Z A B)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          out.sep.Nodup ∧
          (∀ v ∈ out.sep, vget Z v = false) ∧
          G.IsSeparator {v | vget A v = true} {v | vget B v = true}
            ({v | vget Z v = true} ∪ {v | v ∈ out.sep}) ∧
          (∀ Y : Finset (Fin n),
            G.IsSeparator {v | vget A v = true} {v | vget B v = true}
              ({v | vget Z v = true} ∪ ↑Y) → out.sep.length ≤ Y.card) ∧
          (∀ {u v : Fin n}, G.Adj u v → vget Z u = false → vget Z v = false →
            u ∉ out.sep → v ∉ out.sep → vget out.side u = vget out.side v) ∧
          (∀ {v : Fin n}, vget A v = true → vget Z v = false → v ∉ out.sep →
            vget out.side v = true) ∧
          (∀ {v : Fin n}, vget B v = true → vget out.side v = false) ∧
          res = out.sep.length ∧
          (∀ v : Fin n, y.mem (sepOutAddr n v.val) = if v ∈ out.sep then 1 else 0) ∧
          (∀ v : Fin n, y.mem (sepSideAddr n v.val) = if vget out.side v then 1 else 0) := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    sepProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 5204 * C₀ + 2, pc, by omega, prog, ?_⟩
  intro n w G _ Z A B hwB
  have hw : Fits w (sepWorkspace n) := hwB.of_le (by
    dsimp only [sepWorkspace, ekBound]
    nlinarith)
  set st := Memory.State.init (encodeSepInput G Z A B)
  have hfr : st.frontier = 2 + 3 * n + n * n := by
    simp only [st, Memory.State.init, length_encodeSepInput]
    omega
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeSepInput]
  have hlen : Fits w ((encodeSepInput G Z A B).length + 1) := by
    rw [length_encodeSepInput]
    wram_omega
  have hwf : Memory.WellFormed w st :=
    Memory.wellFormed_init (inputFits_encodeSepInput G Z A B hw) hlen
  have hvh : (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st (sepProg ())) := by
    unfold sepProg
    refine validHistory_read_bind (by omega) ?_
    rw [h1]
    exact validHistory_sepMain hwf hfr hw hwB
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeSepInput G Z A B) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeSepInput G Z A B hw) ⟨h1.symm ▸ hw, h1.symm ▸ hwB⟩ hvh
  rw [clientState_width w (sepProg ())] at hmem
  rw [clientResult_width w (sepProg ())] at hhalt
  have heval_prog : Internal.clientEval st (sepProg ()) = Internal.clientEval st (sepMain n) := by
    unfold sepProg
    rw [Internal.clientEval_bind_read, h1]
  have hst_prog := congrArg Prod.fst heval_prog
  have hres_prog := congrArg Prod.snd heval_prog
  dsimp only [Internal.clientEval] at hst_prog hres_prog
  obtain ⟨S, hS_min, hres_main, hout_mem, hside_mem⟩ := sepMain_spec G Z A B
  have hymem : y.mem = ((Memory.spec 0).clientState st (sepMain n)).mem := by
    rw [← hst_prog]
    exact congrArg Memory.State.mem hmem
  have hmc : memoryCost (sepProg ()) st ≤ 5202 * (n + 1) ^ 5 := by
    have h1p : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    have := memoryCost_sepMain_le n st
    prog_cost [sepProg, clientResult_read, StateTransitionSpec.clientState, runClient_read, h1]
  have hp : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  exact ⟨y, steps, (Memory.spec 0).clientResult st (sepProg ()), separatorOfCut Z S, hruns, hhalt,
    Internal.step_bound_of_cost_le hp (by simpa only [Nat.add_zero] using hbound) hmc (by omega),
    separatorOfCut_nodup_sep Z S,
    fun v hv => separatorOfCut_vget_eq_false_of_mem_sep hv,
    separatorOfCut_isSeparator hS_min,
    fun Y hY => separatorOfCut_length_sep_le hS_min hY,
    fun huv hu hv hus hvs => separatorOfCut_side_eq_of_adj hS_min huv hu hv hus hvs,
    fun hA hZ hvs => separatorOfCut_side_eq_true hS_min hA hZ hvs,
    fun hB => separatorOfCut_side_eq_false hS_min hB,
    hres_prog.trans hres_main,
    fun v => hymem.symm ▸ hout_mem v,
    fun v => hymem.symm ▸ hside_mem v⟩

end UniformVertexSeparator

end Cslib.Algorithms.WordRAM.EdmondsKarp
