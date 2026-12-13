/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.PushRelabel.Core
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Algorithms.WordRAM.PushRelabel.Discharge
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Relabel-to-Front Maximum Flow in `O(|V|³)` Word-RAM Time

Lowers the executable Goldberg–Tarjan relabel-to-front maximum-flow algorithm
(`Cslib.Algorithms.Lean.MaxFlow.relabelToFrontDense`, [GoldbergTarjan1988], Sections 3–4;
[CLRS2009], Sections 26.4–26.5) to the standard-basis word RAM (`Cslib.WordRAM.Basis.standard`),
proving `O(n³)` instruction bounds for both scalar maximum-flow value (`Program.ComputesInTime`)
and joint value + minimum `s`–`t` gap cut + maximum-flow matrix output
(`Program.ComputesListInTime`).

## Input, workspace layout, and word bound

An instance (`Cslib.Algorithms.WordRAM.PushRelabel.Instance`) specifies `n : ℕ`, terminals
`s t : Fin n`, and an `n × n` integer capacity matrix `cap : Fin n → Fin n → ℕ`. Its word-list
encoding `Instance.encode` (`n :: s :: t :: flattenMatrix cap`, length `3 + n * n`) stores `n`, `s`,
`t` at addresses `1, 2, 3` and `cap u v` at `4 + u * n + v`.

For `s ≠ t`, the structured solver `solver` allocates contiguous arrays past the input:
* `baseF = 4 + n * n`: current preflow matrix `flow[u, v] ≤ maxCap` (`n * n` words);
* `baseE = 4 + 2 * n * n`: vertex excesses `(excess v).toNat ≤ n * maxCap` for `v ≠ s` (`n` words);
* `baseH = 4 + 2 * n * n + n`: vertex heights `height[v] ≤ 2 * n - 1` (`n` words);
* `baseC = 4 + 2 * n * n + 2 * n`: current-arc scan indices `cur[v] ≤ n` (`n` words);
* `baseO = 4 + 2 * n * n + 3 * n`: active-list vertex order `done ++ todo` (`n - 2` words);
* `outBase = 4 + 2 * n * n + 4 * n`: list output `[1 + n + n², value, cut[0..n), flow[0..n²)]`.

Every array address, counter, height, capacity, residual capacity (`≤ 2 * maxCap`), excess
(`≤ n * maxCap`), and flow value fits below `Instance.wordBound`, i.e. `O(log n + log maxCap)`
word width (`w = O(log n + log maxCap)`). Both inner `discharge` and outer move-to-front loops
execute via `ExecWithin.loop_potential` against the `PushRelabel` operation run and pure state
potentials `curPotential` and `rtfMeasure` of `RelabelToFront`, paying `O(1)` per push, vertex-list
step, and current-arc advance and `O(n)` per relabel scan/list-shift, yielding total time
`prTime n = 720 * n ^ 3 + 40` (`O(n³)`).

## Main definitions

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.toNetwork`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxCap`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.answerWords`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.encode`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.prTime`,
  `Cslib.Algorithms.WordRAM.PushRelabel.outBase`,
  `Cslib.Algorithms.WordRAM.PushRelabel.acc`,
  `Cslib.Algorithms.WordRAM.PushRelabel.solver`,
  `Cslib.Algorithms.WordRAM.PushRelabel.program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.flowProgram`: `O(n³)` instruction budget, output
  registers (`14` and `31`), structured solver, list-output flat program (value, minimum gap
  cut, and flow), and scalar flow-value flat program over `Basis.standard`.

## Main results

* `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMaxFlow_out`,
  `Cslib.Algorithms.WordRAM.PushRelabel.Instance.isMinCut_out`: maximum-flow and minimum-cut
  correctness of `inst.out` when `inst.s ≠ inst.t`.
* `Cslib.Algorithms.WordRAM.PushRelabel.program_spec`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesListInTime_pushRelabel`: `O(n³)` list execution
  (`Program.ComputesListInTime`) outputting `inst.answerWords` at any width admitting
  `inst.wordBound`.
* `Cslib.Algorithms.WordRAM.PushRelabel.executes_maxFlowValue`,
  `Cslib.Algorithms.WordRAM.PushRelabel.computesInTime_maxFlowValue`: `O(n³)` scalar execution
  (`Program.ComputesInTime`) returning `inst.maxFlowValue`.
* `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_program`,
  `Cslib.Algorithms.WordRAM.PushRelabel.not_readsWidth_flowProgram`,
  `Cslib.Algorithms.WordRAM.PushRelabel.isRandFree_flowProgram`: width-independence and determinism.

## References

* [A. V. Goldberg and R. E. Tarjan,
  *A New Approach to the Maximum-Flow Problem*][GoldbergTarjan1988]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.PushRelabel

open Cslib.WordRAM
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.Network
open Cslib.Algorithms.Lean.MaxFlow.Network.Preflow
open Cslib.Algorithms.Lean.MaxFlow.Network.PushRelabel
open Cslib.Algorithms.Lean.MaxFlow.Network.RelabelToFront
open Cslib.Algorithms.WordRAM.PushRelabel.Internal

/-! ### Top-level Word-RAM solver and compiled programs -/

/-- Structured standard-basis Word-RAM relabel-to-front solver: writes
`[1 + n + n², maxFlowValue, cut..., flow...]` starting at `outBase` and leaves `maxFlowValue` in
register `acc` (`31`). -/
def solver : Code .standard 32 :=
  setupCode.seq (Code.branch (.eq rs rt) zeroOutCode
    (initNonTermCode.seq (outerCode.seq cutAndOutputCode)))

/-- Flat Word-RAM relabel-to-front program computing `inst.answerWords` (`[maxFlowValue,
cutIndicators..., flowMatrix...]`) via `ExecutesList`. -/
def program : Program .standard 32 :=
  solver.program outBase

/-- Flat Word-RAM relabel-to-front program computing scalar `inst.maxFlowValue` in register `acc`
via `Executes`. -/
def flowProgram : Program .standard 32 :=
  solver.program acc

/-! ### Local pure-to-machine helpers -/

section LocalHelpers

private theorem init_mem_n {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 1 = inst.n := rfl

private theorem init_mem_s {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 2 = inst.s.val := rfl

private theorem init_mem_t {r : ℕ} (inst : Instance) :
    (Data.init inst.encode : Data r).mem 3 = inst.t.val := rfl

private theorem two_le_n_of_ne (inst : Instance) (hst : inst.s ≠ inst.t) : 2 ≤ inst.n := by
  simpa [Finset.card_pair hst] using Finset.card_le_univ ({inst.s, inst.t} : Finset (Fin inst.n))

private theorem initial_excess_eq (inst : Instance) (v : Fin inst.n) (hvs : v ≠ inst.s) :
    (Preflow.initial inst.toNetwork).excess v = inst.cap inst.s v := by
  unfold Preflow.excess Preflow.initial
  rw [Finset.sum_eq_single inst.toNetwork.s (fun _ _ hu => by simp [hu])
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_zero fun _ _ => by simp [show v ≠ inst.toNetwork.s from hvs]]
  simp [Instance.toNetwork]

private theorem excess_sink_eq_value (inst : Instance) (f : inst.toNetwork.Preflow)
    (hst : inst.s ≠ inst.t) (hz : ∀ v, v ≠ inst.s → v ≠ inst.t → f.excess v = 0) :
    (f.toFlow hz).value = f.excess inst.t := by
  have hsum : ∑ v : Fin inst.n, f.excess v = 0 := by
    unfold Preflow.excess
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    omega
  rw [Fintype.sum_eq_add inst.s inst.t hst fun v hv => hz v hv.1 hv.2] at hsum
  unfold Preflow.excess at hsum
  unfold Network.Flow.value Network.Flow.netOut Preflow.excess
  change (∑ w : Fin inst.n, (f inst.s w : ℤ)) - ∑ u : Fin inst.n, (f u inst.s : ℤ) = _
  omega

private theorem rtfInv_length_eq {inst : Instance} {st : RTFState inst.toNetwork}
    (hinv : RTFInv (defaultAdj inst.n) st) (hst : inst.s ≠ inst.t) :
    (st.done ++ st.todo).length = inst.n - 2 := by
  have hfs : (st.done ++ st.todo).toFinset = (Finset.univ.erase inst.s).erase inst.t := by
    ext v
    have hm : v ∈ st.done ++ st.todo ↔ v ≠ inst.s ∧ v ≠ inst.t := hinv.mem_iff v
    simpa [and_comm] using hm
  rw [← List.toFinset_card_of_nodup hinv.nodup, hfs]
  finset_card

private theorem gapLevel_minimal {V : Type*} [Fintype V] {h : V → ℕ} {j : ℕ}
    (hj0 : 0 < j) (hj : ∀ v, h v ≠ j) :
    gapLevel h ≤ j := by
  unfold gapLevel
  cases hfind : (List.range (Fintype.card V)).find? (fun k => decide (0 < k ∧ ∀ v, h v ≠ k)) with
  | none => simp
  | some g =>
    simp only [Option.getD_some]
    obtain ⟨_, i, _, hig, hbef⟩ := List.find?_eq_some_iff_getElem.mp hfind
    have hi_eq : i = g := by simpa using hig
    subst hi_eq
    by_contra hlt
    simpa [hj0, hj] using hbef j (by omega)

private theorem outputList_eq_answerWords (inst : Instance) (mem : ℕ → ℕ)
    (hlen : mem (outAddr inst.n) = 1 + inst.n + inst.n * inst.n)
    (hval : mem (outAddr inst.n + 1) = inst.maxFlowValue)
    (hcut : ∀ v : Fin inst.n,
      mem (outAddr inst.n + 2 + v.val) = if v ∈ inst.out.cut then 1 else 0)
    (hflow : ∀ u v : Fin inst.n,
      mem (outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val)) = inst.out.flow u v) :
    outputList mem (outAddr inst.n) = inst.answerWords := by
  have hn := inst.s.pos
  rw [outputList_eq_iff, Instance.answerWords, ← Instance.answerWords]
  refine ⟨hlen.trans inst.length_answerWords.symm, ?_⟩
  rw [Instance.answerWords, Block.holdsList_cons_iff, Block.holdsList_append_iff]
  refine ⟨hval, fun i => ?_, fun i => ?_⟩
  · have hi : i.val < inst.n := by simpa using i.isLt
    change mem (outAddr inst.n + 1 + 1 + i.val) = _
    simpa [Nat.add_assoc, hi] using hcut ⟨i.val, hi⟩
  · have hi : i.val < inst.n * inst.n := by
      have hlen_fl :
          ((List.finRange inst.n).flatMap fun a =>
            (List.finRange inst.n).map fun b => inst.out.flow a b).length = inst.n * inst.n := by
        rw [List.length_flatMap_of_forall_length_eq (k := inst.n) (fun _ _ => by simp),
          List.length_finRange]
      simpa only [hlen_fl] using i.isLt
    let u : Fin inst.n := ⟨i.val / inst.n, Nat.div_lt_of_lt_mul hi⟩
    let v : Fin inst.n := ⟨i.val % inst.n, Nat.mod_lt _ hn⟩
    have hk : u.val * inst.n + v.val = i.val := by
      simpa [u, v, Nat.mul_comm] using Nat.div_add_mod i.val inst.n
    have haddr : outAddr inst.n + 1 + 1 +
        ((List.finRange inst.n).map (fun v => if v ∈ inst.out.cut then 1 else 0)).length + i.val =
        outAddr inst.n + 2 + inst.n + (u.val * inst.n + v.val) := by
      simp only [List.length_map, List.length_finRange]
      omega
    change mem _ = _
    rw [haddr, hflow u v]
    have hget := List.getElem_flatMap_finRange (fun a b => inst.out.flow a b) u v (hk ▸ i.isLt)
    exact (hget.symm).trans (getElem_congr_idx hk)

private theorem WP.of_fillConst {w b k val : ℕ} {m : ℕ → ℕ}
    {base len vreg one idx addr : Fin 32} {x : Data 32} {Q : Data 32 → ℕ → Prop}
    (hm : x.mem = m) (hb : x.regs base = b) (hk : x.regs len = k)
    (hv : x.regs vreg = val) (h1 : x.regs one = 1)
    (hfit_end : Fits w (b + k)) (hfit_len : Fits w k)
    (hib : idx ≠ base := by decide) (hil : idx ≠ len := by decide)
    (hiv : idx ≠ vreg := by decide) (hio : idx ≠ one := by decide)
    (hab : addr ≠ base := by decide) (hal : addr ≠ len := by decide)
    (hav : addr ≠ vreg := by decide) (hao : addr ≠ one := by decide)
    (hai : addr ≠ idx := by decide)
    (hQ : ∀ r, Q (x.havoc (fillConst base len vreg one idx addr) r (fill m b k val))
      (5 * k + 3)) :
    WP w (fillConst base len vreg one idx addr) x Q := by
  obtain ⟨y, hy, -, -, hmem⟩ := fillConst_exec hib hil hiv hio hab hal hav hao hai h1
    (hb ▸ hk ▸ hfit_end) (hk ▸ hfit_len)
  have he := hy.within.eq_havoc
  rw [hmem, hm, hb, hk, hv] at he
  exact WP.of_execWithin (hk ▸ hy.within) (he ▸ hQ y.regs)

end LocalHelpers

/-! ### Initialization specifications -/

section Initialization

private theorem setupCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w setupCode (Data.init inst.encode) y 20 ∧ CtxInv inst y := by
  have hfa := fits_addrBound hw
  wram_exec * [setupCode, Data.init_regs, init_mem_n (r := 32) inst,
    init_mem_s (r := 32) inst, init_mem_t (r := 32) inst]
  · have hst : inst.s = inst.t := Fin.ext hc
    constructor <;> try exact fun _ _ => rfl
    all_goals wram_simp [hst]
    all_goals wram_omega
  · have hst : inst.s ≠ inst.t := fun h => hc (congrArg Fin.val h)
    constructor <;> try exact fun _ _ => rfl
    all_goals wram_simp [hst]
    all_goals wram_omega

private theorem zeroOutCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s = inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w zeroOutCode x y (5 * inst.n * inst.n + 5 * inst.n + 15) ∧
      CtxInv inst y ∧ y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hfa := fits_addrBound hw
  have hout_def : inst.out = ⟨[], Flow.zero inst.toNetwork, ∅⟩ := by
    unfold Instance.out relabelToFrontDense relabelToFront relabelToFrontWith
    rw [ite_eq_left (show inst.toNetwork.s = inst.toNetwork.t from hst)]
  have hval0 : inst.maxFlowValue = 0 := by
    simp [Instance.maxFlowValue, hout_def, Network.Flow.value, Network.Flow.netOut,
      Network.Flow.zero]
  set m₁ := Function.update (Function.update x.mem (outAddr inst.n)
      (inst.n + inst.n * inst.n + 1)) (outAddr inst.n + 1) 0
  wram_exec * [zeroOutCode, zeroOutPfx, writeOutHdr]
  refine WP.of_fillConst (m := m₁) (b := outAddr inst.n + 2)
    (k := inst.n + inst.n * inst.n) (val := 0)
    rfl (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *)
    (by wram_omega) (by wram_omega) (hQ := fun v => ?_)
  wram_exec *
  have hno {a : ℕ} (ha : a < outAddr inst.n + 2) :
      fill m₁ (outAddr inst.n + 2) (inst.n + inst.n * inst.n) 0 a = m₁ a :=
    fill_of_not_owns fun h => absurd h.1 (not_le.mpr ha)
  have hyes {k : ℕ} (hk : k < inst.n + inst.n * inst.n) :
      fill m₁ (outAddr inst.n + 2) (inst.n + inst.n * inst.n) 0 (outAddr inst.n + 2 + k) = 0 :=
    fill_of_owns ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hk _⟩
  refine ⟨by nlinarith, by struct_frame hx, by wram_simp [hval0], ?_⟩
  wram_simp *
  refine outputList_eq_answerWords inst _
    (by
      rw [hno (by omega)]
      update_simp
      omega)
    (by
      rw [hno (by omega)]
      update_simp using hval0.symm)
    (fun v => (hyes (lt_add_of_lt_of_nonneg v.isLt (Nat.zero_le _))).trans (by simp [hout_def]))
    fun u v => ?_
  rw [Nat.add_assoc (outAddr inst.n + 2),
    hyes (Nat.add_lt_add_left (List.mul_add_lt_sq u.isLt v.isLt) _), hout_def]
  rfl

private theorem initNonTermCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w initNonTermCode x y (5 * inst.n * inst.n + 40 * inst.n + 18) ∧
      CtxInv inst y ∧ RTFMem inst (initRTF inst) y := by
  have hfa := fits_addrBound hw
  have h2mc := fits_two_maxCap hw
  have hsn_le : inst.s.val * inst.n ≤ inst.n * inst.n := Nat.mul_le_mul_right _ inst.s.isLt.le
  wram_exec * [initNonTermCode, initPrefix1]
  refine WP.of_fillConst (m := x.mem) (b := fBase inst.n)
    (k := inst.n * inst.n + 3 * inst.n) (val := 0)
    rfl (by wram_simp *) (by
      wram_simp *
      omega) (by wram_simp *) (by wram_simp *)
    (by wram_omega) (by wram_omega) (hQ := fun v₁ => ?_)
  wram_exec * [initMid]
  set m₀ := Function.update
    (fill x.mem (fBase inst.n) (inst.n * inst.n + 3 * inst.n) 0) (hBase inst.n + inst.s.val) inst.n
  have hm₀_low : ∀ a < fBase inst.n,
      m₀ a = (Data.init inst.encode : Data 32).mem a := fun a ha => by
    update_simp using
      (fill_of_not_owns fun h => absurd h.1 (not_le.mpr ha)).trans (hx.mem_input a ha)
  have hm₀_zero : ∀ a, fBase inst.n ≤ a → a < oBase inst.n → a ≠ hBase inst.n + inst.s.val →
      m₀ a = 0 := fun a h1 h2 hne => by
    update_simp using fill_of_owns ⟨h1, by wram_omega⟩
  let P1 (k : ℕ) (z : Data 32) : Prop :=
    (∀ a, a < fBase inst.n ∨ hBase inst.n ≤ a → z.mem a = m₀ a) ∧
    (∀ u v : Fin inst.n, z.mem (fBase inst.n + (u.val * inst.n + v.val)) =
      if u = inst.s ∧ v.val < k then inst.cap u v else 0) ∧
    (∀ v : Fin inst.n, v ≠ inst.s → z.mem (eBase inst.n + v.val) =
      if v.val < k then inst.cap inst.s v else 0)
  wram_loop_count P1 limit inst.n cost 10
  · wram_simp [Data.write_mem]
    exact ⟨fun _ _ => rfl,
      fun u v => by
        simpa using hm₀_zero (fBase inst.n + (u.val * inst.n + v.val))
          (by omega) (by wram_omega [List.mul_add_lt_sq u.isLt v.isLt])
          (by wram_omega [List.mul_add_lt_sq u.isLt v.isLt]),
      fun v _ => fill_of_owns ⟨by wram_omega, by wram_omega [v.isLt]⟩⟩
  · intro k hk v₂ m₂ hidx ⟨hframe, hfl, hex⟩
    let vk : Fin inst.n := ⟨k, hk⟩
    have hsnk := List.mul_add_lt_sq inst.s.isLt vk.isLt
    have hcap_le := inst.cap_le_maxCap inst.s vk
    have hcap_mem : m₂ (4 + (inst.s.val * inst.n + k)) = inst.cap inst.s vk :=
      (hframe _ (Or.inl (by wram_omega))).trans
        ((hm₀_low _ (by wram_omega)).trans (init_mem_cap inst inst.s vk))
    have hflow_step : ∀ u v : Fin inst.n,
        Function.update m₂ (fBase inst.n + (inst.s.val * inst.n + k)) (inst.cap inst.s vk)
          (fBase inst.n + (u.val * inst.n + v.val)) =
          if u = inst.s ∧ v.val < k + 1 then inst.cap u v else 0 := fun u v => by
      by_cases huv : u = inst.s ∧ v.val = k
      · obtain ⟨rfl, hvk⟩ := huv
        simp [show v = vk from Fin.ext hvk, vk]
      · rw [Function.update_of_ne (fun h => huv <| by
          obtain ⟨hu, hv⟩ := List.fin_mul_add_inj.mp
            (by lia : u.val * inst.n + v.val = inst.s.val * inst.n + vk.val)
          exact ⟨hu, congrArg Fin.val hv⟩), hfl u v]
        by_cases hu : u = inst.s
        · simp [hu, le_iff_lt_or_eq, show v.val ≠ k from fun h => huv ⟨hu, h⟩]
        · simp [hu]
    wram_exec * [saturateBody, hidx, hcap_mem]
    · wram_simp [P1, Data.set_mem, Data.write_mem]
      refine ⟨fun a ha => by update_simp using hframe a ha,
        hflow_step, fun v hvs => by
          update_simp
          simpa [le_iff_lt_or_eq, show v.val ≠ k from fun h => hvs (Fin.ext (h.trans hc))] using
            hex v hvs⟩
    · wram_simp [P1, Data.set_mem, Data.write_mem]
      refine ⟨fun a ha => by update_simp using hframe a ha,
        fun u v => by update_simp using hflow_step u v,
        fun v hvs => by
          by_cases hvk : v.val = k
          · simp [show v = vk from Fin.ext hvk, vk]
          · update_simp
            simpa [le_iff_lt_or_eq, hvk] using hex v hvs⟩
  · intro v₂ m₂ _ ⟨hframe, hfl, hex⟩
    have hca : CAMem inst (CAState.init inst.toNetwork (defaultAdj inst.n)) m₂ :=
      { hflow := fun u v => by
          rw [hfl u v]
          by_cases hus : u = inst.s <;>
            simp [CAState.init, PushRelabel.init, Preflow.initial, Instance.toNetwork, v.isLt, hus]
        hexcess := fun v hv => by
          rw [hex v hv, ite_eq_left v.isLt]
          simp only [CAState.init, PushRelabel.init]
          rw [initial_excess_eq inst v hv, Int.toNat_natCast]
        hheight := fun v => by
          rw [hframe _ (Or.inr (by omega))]
          unfold CAState.init PushRelabel.init Preflow.initialHeight
          simp only [Fintype.card_fin]
          by_cases hvs : v = inst.s
          · subst hvs
            simp [m₀, Instance.toNetwork]
          · rw [ite_eq_right (show v ≠ inst.toNetwork.s from hvs)]
            exact hm₀_zero _ (by wram_omega) (by wram_omega [v.isLt])
              (fun h => hvs (Fin.ext (by omega)))
        hcur := fun v => ⟨0, Nat.zero_le _,
          (hframe _ (Or.inr (by wram_omega))).trans (hm₀_zero _ (by wram_omega)
            (by wram_omega [v.isLt]) (by wram_omega [inst.s.isLt])),
          by simp [CAState.init, defaultAdj]⟩ }
    wram_exec *
    let pfx (k : ℕ) := ((List.finRange inst.n).take k).filter (fun v => v ≠ inst.s ∧ v ≠ inst.t)
    let P2 (k : ℕ) (z : Data 32) : Prop :=
      (∀ a < oBase inst.n, z.mem a = m₂ a) ∧ z.regs rPos = (pfx k).length ∧
      ∀ (i : ℕ) (hi : i < (pfx k).length), z.mem (oBase inst.n + i) = ((pfx k)[i]'hi).val
    wram_loop_count P2 limit inst.n cost 8
    · simp [pfx]
    · intro k hk v₃ m₃ hidx ⟨hmlow, hpos, hmem_p⟩
      let vk : Fin inst.n := ⟨k, hk⟩
      have hpfx_le : (pfx k).length ≤ k := (List.length_filter_le _ _).trans (by simp)
      have htake : pfx (k + 1) = if vk ≠ inst.s ∧ vk ≠ inst.t then pfx k ++ [vk] else pfx k := by
        dsimp only [pfx]
        rw [List.take_succ_finRange hk, List.filter_append]
        by_cases hnt : vk ≠ inst.s ∧ vk ≠ inst.t <;> simp [vk, hnt]
      wram_exec * [buildOrderBody, hidx, hpos]
      · have hpeq : pfx (k + 1) = pfx k := by simp [htake, show vk = inst.s from Fin.ext hc]
        wram_simp [P2, Data.set_mem, hpos, hpeq]
        exact ⟨hmlow, hmem_p⟩
      · have hpeq : pfx (k + 1) = pfx k := by simp [htake, show vk = inst.t from Fin.ext hc]
        wram_simp [P2, Data.set_mem, hpos, hpeq]
        exact ⟨hmlow, hmem_p⟩
      · rename_i hks
        have hpeq : pfx (k + 1) = pfx k ++ [vk] := by
          simp [htake, show vk ≠ inst.s from fun h => hks (congrArg Fin.val h),
            show vk ≠ inst.t from fun h => hc (congrArg Fin.val h)]
        wram_simp [P2, hpeq]
        refine ⟨fun a ha => by update_simp using hmlow a ha, by simp, fun i hi => ?_⟩
        by_cases hil : i < (pfx k).length
        · rw [List.getElem_append_left hil]
          update_simp using hmem_p i hil
        · obtain rfl : i = (pfx k).length := by
            simp at hi
            omega
          simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          update_simp
    · intro v₃ m₃ _ ⟨hmlow, _, hmem_p⟩
      wram_exec *
      have hinit_inv : RTFInv (defaultAdj inst.n) (initRTF inst) :=
        rtfInv_init (N := inst.toNetwork) hst (nodup_nonTermFin inst.toNetwork)
          (mem_nonTermFin inst.toNetwork)
      have hpfx_n : pfx inst.n = nonTermFin inst.toNetwork := by
        dsimp only [pfx]
        rw [List.take_of_length_le (by simp)]
        rfl
      rw [hpfx_n] at hmem_p
      refine ⟨by nlinarith, by struct_frame hx,
        { hinv := hinit_inv
          hca := hca.of_mem_eq fun a _ ha2 => by wram_simp [Data.set_mem, hmlow a ha2]
          hord :=
            { hrPos := by
                wram_simp [RTFState.init]
                rfl
              hlen := rtfInv_length_eq hinit_inv hst
              hmem := fun i hi => by
                wram_simp [Data.set_mem]
                exact hmem_p i hi } }⟩

end Initialization

/-! ### Output extraction and main Word-RAM correctness / complexity theorems -/

section OutputAndMain

private theorem cutAndOutputCode_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hst : inst.s ≠ inst.t) {x : Data 32} (hx : CtxInv inst x)
    (hcaInv : CAInv (defaultAdj inst.n) (runRTF inst).2.ca)
    (hnot_act : ∀ v : Fin inst.n, ¬ (runRTF inst).2.ca.pr.flow.IsActive v)
    (hxca : CAMem inst (runRTF inst).2.ca x.mem) :
    ∃ y, ExecWithin w cutAndOutputCode x y (19 * inst.n * inst.n + 24 * inst.n + 20) ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hfa := fits_addrBound hw
  have h2n := two_le_n_of_ne inst hst
  have hout_of := out_eq_ofState inst hst
  set st_end := (runRTF inst).2
  have hz : ∀ v, v ≠ inst.toNetwork.s → v ≠ inst.toNetwork.t → st_end.ca.pr.flow.excess v = 0 :=
    excess_eq_zero_of_forall_not_isActive _ hnot_act
  have hval := hcaInv.prInv.valid
  have hout_flow : inst.out.flow = st_end.ca.pr.flow.toFlow hz := by
    rw [hout_of]
    simp only [RelabelToFrontOutput.ofState]
    rw [dite_eq_left hz]
  have hflow_val : inst.maxFlowValue = (st_end.ca.pr.flow.excess inst.t).toNat := by
    have := inst.natCast_maxFlowValue
    have : inst.out.flow.value = st_end.ca.pr.flow.excess inst.t :=
      hout_flow ▸ excess_sink_eq_value inst st_end.ca.pr.flow hst hz
    omega
  let h := st_end.ca.pr.height
  let EmptyLevel (j : ℕ) : Prop := 0 < j ∧ j < inst.n ∧ ∀ v : Fin inst.n, h v ≠ j
  let GInv (y : Data 32) : Prop :=
    y.mem = x.mem ∧ y.regs rCur < inst.n ∧ y.regs rCur < y.regs rMinH ∧ y.regs rMinH ≤ inst.n ∧
    (y.regs rMinH < inst.n → EmptyLevel (y.regs rMinH)) ∧
    (∀ j, y.regs rCur < j → j < y.regs rMinH → ¬ EmptyLevel j)
  wram_exec * [cutAndOutputCode, cutPfx, hxca.hexcess inst.t hst.symm, ← hflow_val]
  wram_loop_invariant GInv measure (fun y => y.regs rCur) cost (8 * inst.n + 8) [hx.hzero]
  · exact ⟨by omega, by omega, le_rfl, fun _ _ _ => by omega⟩
  · intro v₁ m₁ ⟨hymem, hycur_lt, hycur_min, hymin_le, hym_emp, hym_none⟩ hc
    subst hymem
    set k := v₁ rCur
    let SInv (idx : ℕ) (s : Data 32) : Prop :=
      s.mem = x.mem ∧
      (s.regs rRel = 0 ∧ (∀ v : Fin inst.n, v.val < idx → h v ≠ k) ∨
       s.regs rRel = 1 ∧ (∃ v : Fin inst.n, v.val < idx ∧ h v = k))
    wram_exec * [gapOuterBody]
    wram_loop_count SInv limit inst.n cost 6
    · intro idx hidx_lt v₂ m₂ hidx ⟨hsmem, hsrel⟩
      subst hsmem
      let v : Fin inst.n := ⟨idx, hidx_lt⟩
      have hhv : x.mem (hBase inst.n + idx) = h v := hxca.hheight v
      wram_exec * [scanGapInner, hidx, hhv]
      · wram_simp [SInv, Data.set_mem]
        exact Or.inr ⟨v, by simp [v], hc⟩
      · wram_simp [SInv, Data.set_mem]
        rcases hsrel with ⟨hr0, hall⟩ | ⟨hr1, w, hw_lt, hwk⟩
        · exact Or.inl ⟨hr0, fun w hw_lt => (Nat.lt_succ_iff_lt_or_eq.mp hw_lt).elim
            (hall w) fun hweq => (show w = v from Fin.ext hweq) ▸ hc⟩
        · exact Or.inr ⟨hr1, w, Nat.lt_succ_of_lt hw_lt, hwk⟩
    · intro v₂ m₂ _ ⟨hsmem, hsrel⟩
      subst hsmem
      rcases hsrel with ⟨hr0, hall⟩ | ⟨hr1, v, _, hvk⟩
      · wram_exec * [gapTail, hr0]
        wram_simp [GInv, Data.set_mem]
        exact ⟨⟨by omega, by omega, by omega,
          fun _ => ⟨by omega, hycur_lt, fun v => hall v v.isLt⟩, fun _ _ _ => by omega⟩, by omega⟩
      · have hne_emp : ¬ EmptyLevel k := fun ⟨_, _, hne⟩ => hne v hvk
        wram_exec * [gapTail, hr1]
        wram_simp [GInv, Data.set_mem]
        exact ⟨⟨by omega, by omega, hymin_le, hym_emp, fun j hj₁ hj₂ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_pred_lt hj₁)).elim (fun hkj => hym_none j hkj hj₂)
            fun hkj => hkj ▸ hne_emp⟩, by omega⟩
  · intro v₁ m₁ ⟨hmem, hcur_lt, hcur_min, hmin_le, hmemp, hnone⟩ hgap_stop
    subst hmem
    have hk0 : v₁ rCur = 0 := by omega
    have hgap_eq : v₁ rMinH = gapLevel h := by
      obtain ⟨g, hg0, hgn, hgne⟩ := hval.exists_gap
      have hm_emp := hmemp <| lt_of_le_of_ne hmin_le fun heq =>
        hnone g (by omega) (by simpa [heq] using hgn) ⟨hg0, by simpa using hgn, hgne⟩
      have hle1 := gapLevel_minimal hm_emp.1 hm_emp.2.2
      obtain ⟨hg_0, hg_lt, hg_ne⟩ := hval.gapLevel_spec
      have hle2 : v₁ rMinH ≤ gapLevel h := by_contra fun hlt =>
        hnone (gapLevel h) (by simpa [hk0] using hg_0) (by omega)
          ⟨hg_0, by simpa using hg_lt, hg_ne⟩
      omega
    wram_exec * [cutHdr, writeOutHdr]
    set m₃ := Function.update (Function.update x.mem (outAddr inst.n)
        (inst.n + inst.n * inst.n + 1)) (outAddr inst.n + 1) inst.maxFlowValue
    have hm₃_low : ∀ a < outAddr inst.n, m₃ a = x.mem a := fun a ha => by update_simp
    let PCut (k : ℕ) (s : Data 32) : Prop :=
      (∀ a < outAddr inst.n + 2, s.mem a = m₃ a) ∧
      (∀ v : Fin inst.n, v.val < k →
        s.mem (outAddr inst.n + 2 + v.val) = if v ∈ inst.out.cut then 1 else 0)
    wram_loop_count PCut limit inst.n cost 8
    · wram_simp [Data.write_mem]
      exact fun _ _ => rfl
    · intro k hk v₂ m₂ hidx ⟨hslow, hscut⟩
      let v : Fin inst.n := ⟨k, hk⟩
      have hhv : m₂ (hBase inst.n + k) = h v :=
        (hslow _ (by wram_omega)).trans ((hm₃_low _ (by wram_omega)).trans (hxca.hheight v))
      have hv_in : v ∈ inst.out.cut ↔ gapLevel h < h v := by
        rw [show inst.out.cut = gapCut h from congrArg RelabelToFrontOutput.cut hout_of, mem_gapCut]
      wram_exec * [writeCutBody, hidx, hhv, hgap_eq]
      all_goals
        refine ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun w hw_lt => ?_⟩
        by_cases hwv : w.val = k
        · obtain rfl : w = v := Fin.ext hwv
          update_simp
          simp [v, hv_in, hc]
        · update_simp using hscut w (by omega)
    · intro v₂ m₂ _ ⟨hx₄_low, hx₄_cut⟩
      wram_exec *
      let PFlow (k : ℕ) (s : Data 32) : Prop :=
        (∀ a < outAddr inst.n + 2 + inst.n, s.mem a = m₂ a) ∧
        (∀ j < k, s.mem (outAddr inst.n + 2 + inst.n + j) = m₂ (fBase inst.n + j))
      wram_loop_count PFlow limit (inst.n * inst.n) cost 7
      · intro k hk v₃ m₃' hidx ⟨hslow, hsfl⟩
        have hread : m₃' (fBase inst.n + k) = m₂ (fBase inst.n + k) := hslow _ (by wram_omega)
        wram_exec * [copyFlowBody, hidx, hread]
        refine ⟨by wram_simp, fun a ha => by update_simp using hslow a ha, fun j hj => ?_⟩
        by_cases hjk : j = k
        · subst hjk
          update_simp
        · update_simp using hsfl j (by omega)
      · intro v₃ m₃' _ ⟨hy_low, hy_fl⟩
        wram_simp *
        refine ⟨by
            have := Nat.mul_le_mul_right (8 * inst.n + 8 + 2) (Nat.sub_le inst.n 1)
            nlinarith,
          outputList_eq_answerWords inst m₃'
            (by
              rw [hy_low _ (by omega), hx₄_low _ (by omega)]
              update_simp
              omega)
            (by
              rw [hy_low _ (by omega), hx₄_low _ (by omega)]
              update_simp)
            (fun v => (hy_low _ (by wram_omega [v.isLt])).trans (hx₄_cut v v.isLt))
            fun u v => by
              have hlt := List.mul_add_lt_sq u.isLt v.isLt
              rw [hy_fl _ hlt, hx₄_low _ (by wram_omega), hm₃_low _ (by wram_omega),
                hxca.hflow u v, hout_flow]
              rfl⟩

/-- Structured execution of `solver` completes within `prTime inst.n - 1` instructions at any
word width admitting `inst.wordBound`, writing `inst.answerWords` at `outBase` and
`inst.maxFlowValue` in register `acc`. -/
private theorem solver_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ y, ExecWithin w solver (Data.init inst.encode) y (prTime inst.n - 1) ∧
      y.regs outBase = outAddr inst.n ∧
      y.regs acc = inst.maxFlowValue ∧
      outputList y.mem (y.regs outBase) = inst.answerWords := by
  have hn := inst.s.pos
  have hsub : 720 * inst.n ^ 3 + 40 - 1 = 720 * inst.n ^ 3 + 39 := by omega
  refine WP.exists_execWithin ?_
  unfold solver
  wram_call (setupCode_spec inst hw) with y₁ hy₁_ctx
  wram_exec *
  · have hst : inst.s = inst.t := Fin.ext hc
    wram_call (zeroOutCode_spec inst hw hst hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_acc, hy₂_out⟩
    refine ⟨?_, hy₂_ctx.houtBase, hy₂_acc, hy₂_out⟩
    unfold prTime
    rw [hsub]
    have : inst.n * inst.n ≤ inst.n ^ 3 := by nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) inst.n]
    nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) inst.n]
  · have hst : inst.s ≠ inst.t := fun h => hc (congrArg Fin.val h)
    have h2n := two_le_n_of_ne inst hst
    wram_call (initNonTermCode_spec inst hw hst hy₁_ctx) with y₂ ⟨hy₂_ctx, hy₂_rtf⟩
    wram_call (outerCode_spec inst hw hst hy₂_ctx hy₂_rtf) framed with v₃ m₃
      ⟨hcaInv, hnot_act, hy₃_ca, hy₃_low⟩
    wram_call (cutAndOutputCode_spec inst hw hst ..) framed with v₄ m₄ ⟨hy₄_acc, hy₄_out⟩
    · refine ⟨?_, by wram_simp [hy₂_ctx.houtBase], hy₄_acc, hy₄_out⟩
      unfold prTime
      rw [hsub]
      nlinarith
    · struct_frame hy₂_ctx

/-- **`O(|V|³)` Word-RAM relabel-to-front maximum flow & minimum gap cut (`ExecutesList`).**
For any instance `inst` and word width `w` satisfying `Fits w inst.wordBound`, `program` halts
within `prTime inst.n = 720 * n ^ 3 + 40` instructions (final `halt` included) and outputs
`inst.answerWords = [maxFlowValue, cutIndicators..., flowMatrix...]`. -/
theorem program_spec (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps ≤ prTime inst.n,
      ExecutesList w program (.init inst.encode) inst.answerWords steps := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, hyout, _, hylist⟩ := solver_spec inst hw
  have hfit_out : Fits w (y.regs outBase + (outputList y.mem (y.regs outBase)).length) := by
    have := fits_addrBound hw
    rw [hylist, hyout, inst.length_answerWords]
    wram_omega
  refine ⟨steps + 1, by
      unfold prTime at hsteps ⊢
      omega, ?_⟩
  have hex := hexec.executesList outBase hfit_out
  rwa [hylist] at hex

/-- Fixed-program `Program.ComputesListInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.answerWords` (`maxFlowValue`, minimum gap cut, and maximum flow matrix). -/
theorem computesListInTime_pushRelabel :
    program.ComputesListInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.answerWords := by
  intro inst w hw _
  obtain ⟨steps, hle, hex⟩ := program_spec inst hw
  exact ⟨steps, hex, hle⟩

/-- **`O(|V|³)` Word-RAM scalar maximum-flow value (`Executes`).** -/
theorem executes_maxFlowValue (inst : Instance) {w : ℕ} (hw : Fits w inst.wordBound) :
    ∃ steps, Executes w flowProgram (.init inst.encode) inst.maxFlowValue steps ∧
      steps ≤ prTime inst.n := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, _, hyacc, _⟩ := solver_spec inst hw
  refine ⟨steps + 1, hyacc ▸ hexec.executes acc, ?_⟩
  unfold prTime at hsteps ⊢
  omega

/-- Fixed-program `Program.ComputesInTime` certificate for `O(n³)` Word-RAM relabel-to-front
returning `inst.maxFlowValue`. -/
theorem computesInTime_maxFlowValue :
    flowProgram.ComputesInTime (fun _ inst => inst.encode)
      (fun inst _ => prTime inst.n) (fun inst w => Fits w inst.wordBound)
      Instance.maxFlowValue :=
  fun inst _ hw _ => executes_maxFlowValue inst hw

/-- `program` does not inspect the word width (`width%`). -/
theorem not_readsWidth_program : ¬ program.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `program` is deterministic (`rand`-free). -/
theorem isRandFree_program : program.IsRandFree := by
  rw [program, Code.isRandFree_program]
  decide +kernel

/-- `flowProgram` does not inspect the word width (`width%`). -/
theorem not_readsWidth_flowProgram : ¬ flowProgram.ReadsWidth := by
  apply Code.not_readsWidth_program
  decide +kernel

/-- `flowProgram` is deterministic (`rand`-free). -/
theorem isRandFree_flowProgram : flowProgram.IsRandFree := by
  rw [flowProgram, Code.isRandFree_program]
  decide +kernel

end OutputAndMain

end Cslib.Algorithms.WordRAM.PushRelabel
