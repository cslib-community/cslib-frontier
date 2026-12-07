/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Defs
public import CslibFrontier.Computability.WordRAM.Time
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Factored Word-RAM traces, balanced three-way splits, and integer-coded cross-load tables

Operational layer for the Hopcroft–Paul–Valiant Word-RAM simulation over any basis `B`: factored
`CPUState`/`stepQuery`/`stepAdvance`/`execTrace` on canonical `Cslib.WordRAM.step`, the balanced
three-way RAW split lemma, and base-`(hi * V)` integer-coded cross-load tables.

## Main definitions

* `Cslib.WordRAM.HPV.CPUState`, `Cslib.WordRAM.HPV.WriteInfo`: factored CPU state and write.
* `Cslib.WordRAM.HPV.stepQuery`, `Cslib.WordRAM.HPV.stepAdvance`, `Cslib.WordRAM.HPV.execTrace`:
  factored `WordRAM.step` transition and ground-truth trace.
* `Cslib.WordRAM.HPV.internalLoads`, `Cslib.WordRAM.HPV.crossLoads`: internal and cross-cut loads.
* `Cslib.WordRAM.HPV.decodeTable`, `Cslib.WordRAM.HPV.encodeTable`, `Cslib.WordRAM.HPV.codeLookup`,
  `Cslib.WordRAM.HPV.codeStrictInc`: base-`(hi * V)` integer table codec.

## Main results

* `Cslib.WordRAM.HPV.execTrace_of_executes`: exact correspondence with `Cslib.WordRAM.Executes`.
* `Cslib.WordRAM.HPV.exists_balanced_three_way_split`: balanced 3-way split by internal loads.
* `Cslib.WordRAM.HPV.decodeTable_encodeTable`, `Cslib.WordRAM.HPV.encodeTable_lt`,
  `Cslib.WordRAM.HPV.codeLookup_eq_lookup`, `Cslib.WordRAM.HPV.codeStrictInc_iff`,
  `Cslib.WordRAM.HPV.exists_finset_code`: integer table codec theorems.
-/

@[expose] public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM

/-! ### Factored CPU state and canonical `WordRAM.step` bridge -/

/-- Memory-free CPU state of an `r`-register Word-RAM: running, halted (absorbing), or faulted. -/
inductive CPUState (r : ℕ) where
  | running (pc : ℕ) (regs : Fin r → ℕ) | halted (out : ℕ) | faulted
  deriving Inhabited
/-- Whether a CPU state has faulted. -/
def CPUState.isFaulted {r : ℕ} : CPUState r → Bool | .faulted => true | _ => false
/-- Optional single-cell memory write emitted by a Word-RAM step. -/
structure WriteInfo where
  /-- Whether the step performed a memory store. -/ hasWrite : Bool
  /-- Target memory address of the store. -/ addr : ℕ
  /-- Stored word value. -/ val : ℕ
  deriving DecidableEq, Inhabited
/-- Empty write descriptor. -/
def WriteInfo.none : WriteInfo := ⟨false, 0, 0⟩
/-- Initial running CPU state with `r` zero registers. -/
def initCPU (r : ℕ) : CPUState r := .running 0 (fun _ => 0)
/-- Initial memory of `State.init (x.map Bool.toNat)` directly from input bits `x`. -/
def initMem (x : List Bool) (a : ℕ) : ℕ :=
  if a = 0 then x.length else (x.getD (a - 1) false).toNat
/-- Memory address read by `σ` if the current instruction is `.op (.load _ a)`, else `none`. -/
def stepQuery {B : Basis} {r : ℕ} (p : Program B r) : CPUState r → Option ℕ
  | .running pc regs => match p[pc]? with | some (.op (.load _ a)) => some (regs a) | _ => none
  | _ => none
/-- Execute one instruction of `p` at word width `w` via canonical `Cslib.WordRAM.step`, supplying
`loadedVal` if `stepQuery` is `some _`. Halted states are absorbing no-ops. -/
def stepAdvance {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (σ : CPUState r) (loadedVal : ℕ) :
    CPUState r × WriteInfo :=
  match σ with
  | .halted v => (.halted v, WriteInfo.none) | .faulted => (.faulted, WriteInfo.none)
  | .running pc regs =>
    match step w p ⟨pc, ⟨regs, fun _ => loadedVal⟩⟩ with
    | .fault => (.faulted, WriteInfo.none) | .halt v => (.halted v, WriteInfo.none)
    | .next t =>
      let wr := match p[pc]? with | some (.op (.store a s)) => ⟨true, regs a, regs s⟩
                                  | _ => WriteInfo.none
      (.running t.pc t.data.regs, wr)
/-- Ground-truth execution trace of `p` from `(σ₀, mem₀)` at word width `w`. -/
def execTrace {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) :
    ℕ → CPUState r × (ℕ → ℕ)
  | 0 => (σ₀, mem₀)
  | t + 1 =>
    let (σ, m) := execTrace p w σ₀ mem₀ t
    let lv := match stepQuery p σ with | some a => m a | none => 0
    let (σ', wr) := stepAdvance p w σ lv
    (σ', if wr.hasWrite then Function.update m wr.addr wr.val else m)
theorem execTrace_add {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (σ₀ : CPUState r)
    (mem₀ : ℕ → ℕ) (a b : ℕ) :
    execTrace p w σ₀ mem₀ (a + b) =
      execTrace p w (execTrace p w σ₀ mem₀ a).1 (execTrace p w σ₀ mem₀ a).2 b := by
  induction b with | zero => rfl | succ b ih => rw [← Nat.add_assoc]; simp only [execTrace, ih]
theorem execTrace_halt_absorb {B : Basis} {r : ℕ} (p : Program B r) (w v : ℕ) (mem₀ : ℕ → ℕ)
    (t : ℕ) : execTrace p w (.halted v) mem₀ t = (.halted v, mem₀) := by
  induction t with | zero => rfl | succ t ih => simp [execTrace, ih, stepAdvance, WriteInfo.none]
private lemma stepAdvance_ofState {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (s : State r) :
    let lv := match stepQuery p (.running s.pc s.data.regs) with
      | some a => s.data.mem a | none => 0
    let (σ', wr) := stepAdvance p w (.running s.pc s.data.regs) lv
    let m' := if wr.hasWrite then Function.update s.data.mem wr.addr wr.val else s.data.mem
    (∀ t, step w p s = .next t → σ' = .running t.pc t.data.regs ∧ m' = t.data.mem) ∧
    (∀ v, step w p s = .halt v → σ' = .halted v ∧ m' = s.data.mem) := by
  dsimp only; cases hp : p[s.pc]? with | none => simp [step, hp] | some ins =>
  cases ins with
  | rand _ _ => simp [step, hp]
  | halt _ | jump _ => simp [step, hp, stepAdvance, WriteInfo.none]
  | branch c _ =>
    cases c with
    | eq i j => by_cases h : s.data.regs i = s.data.regs j <;>
                  simp [step, hp, stepAdvance, WriteInfo.none, Cond.Holds, h]
    | lt i j => by_cases h : s.data.regs i < s.data.regs j <;>
                  simp [step, hp, stepAdvance, WriteInfo.none, Cond.Holds, h]
  | op o =>
    cases o with
    | const _ c => by_cases hc : Fits w c <;>
                     simp [step, hp, Op.eval, Data.put, hc, stepAdvance, WriteInfo.none]
    | copy _ _ | load _ _ => simp [step, hp, Op.eval, stepQuery, stepAdvance, WriteInfo.none]
    | store _ _ => simp [step, hp, Op.eval, stepAdvance, Data.write]
    | alu f _ args =>
      cases hi : B.interp w f (s.data.regs ∘ args) with
      | none => simp [step, hp, Op.eval, hi]
      | some val => by_cases hv : Fits w val <;>
                      simp [step, hp, Op.eval, hi, Data.put, hv, stepAdvance, WriteInfo.none]
private lemma execTrace_of_runs {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) {s t : State r}
    {m : ℕ} (hr : Runs w p s t m) (hb : s.data.Bounded w) :
    execTrace p w (.running s.pc s.data.regs) s.data.mem m =
      (.running t.pc t.data.regs, t.data.mem) ∧
      ∀ k ≤ m, (execTrace p w (.running s.pc s.data.regs) s.data.mem k).1.isFaulted = false ∧
        (∀ v, (execTrace p w (.running s.pc s.data.regs) s.data.mem k).1 ≠ .halted v) ∧
        ∀ a, (execTrace p w (.running s.pc s.data.regs) s.data.mem k).2 a < 2 ^ w := by
  induction hr with
  | refl =>
    exact ⟨rfl, fun k hk => by
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      exact ⟨rfl, (fun _ h => by cases h), fun a => fits_iff.mp (hb.2 a)⟩⟩
  | @tail a b n hab hstep ih =>
    have h1 := (stepAdvance_ofState p w a).1 b hstep
    have hstep1 : execTrace p w (.running s.pc s.data.regs) s.data.mem (n + 1) =
        (.running b.pc b.data.regs, b.data.mem) := by
      simp only [execTrace, ih.1]; exact Prod.ext h1.1 h1.2
    have hbb := Next.bounded hstep (Runs.bounded hab hb)
    refine ⟨hstep1, fun k hk => (eq_or_lt_of_le hk).elim (fun h => by
      rw [h, hstep1]; exact ⟨rfl, (fun _ h' => by cases h'), fun a => fits_iff.mp (hbb.2 a)⟩)
      (fun hlt => ih.2 k (by omega))⟩

/-- Exact bridge between canonical `Cslib.WordRAM.Executes` and `execTrace` for any basis `B`. -/
theorem execTrace_of_executes {B : Basis} {r : ℕ} {p : Program B r} {w v m : ℕ}
    {x : List Bool} (hex : Executes w p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits w (x.map Bool.toNat)) :
    (∀ t, (execTrace p w (initCPU r) (initMem x) t).1.isFaulted = false) ∧
    (∀ t a, (execTrace p w (initCPU r) (initMem x) t).2 a < 2 ^ w) ∧
    (∀ T, m ≤ T → (execTrace p w (initCPU r) (initMem x) T).1 = .halted v) ∧
    (∀ T v', (execTrace p w (initCPU r) (initMem x) T).1 = .halted v' → v' = v) := by
  have hinit_mem : (State.init (r := r) (x.map Bool.toNat)).data.mem = initMem x := by
    funext a
    cases a with
    | zero => simp [State.init, Data.init, initMem]
    | succ j =>
      simp only [State.init, Data.init, initMem, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rcases lt_or_ge j x.length with hj | hj
      · simp [List.getD_eq_getElem?_getD, hj]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj]
  obtain ⟨u, k, hr, hhalt, rfl⟩ := hex
  have hub := hr.bounded_init hfit
  obtain ⟨hrun, hrun_st⟩ := execTrace_of_runs p w hr (Data.Bounded.init hfit)
  change execTrace p w (initCPU r) (State.init (r := r) (x.map Bool.toNat)).data.mem k = _ at hrun
  change ∀ j ≤ k,
    (execTrace p w (initCPU r) (State.init (r := r) (x.map Bool.toNat)).data.mem j).1.isFaulted =
      false ∧ _ at hrun_st
  rw [hinit_mem] at hrun hrun_st
  have hhalt1 := (stepAdvance_ofState p w u).2 v hhalt
  have hstep_halt : execTrace p w (initCPU r) (initMem x) (k + 1) = (.halted v, u.data.mem) := by
    rw [execTrace_add, hrun]
    simpa only [execTrace] using Prod.ext hhalt1.1 hhalt1.2
  have hge : ∀ T, k + 1 ≤ T →
      execTrace p w (initCPU r) (initMem x) T = (.halted v, u.data.mem) := fun T hT => by
    rw [show T = (k + 1) + (T - (k + 1)) by omega, execTrace_add, hstep_halt]
    exact execTrace_halt_absorb p w v u.data.mem (T - (k + 1))
  refine ⟨fun t => (le_or_gt t k).elim (fun h => (hrun_st t h).1) (fun h => by rw [hge t h]; rfl),
    fun t a => (le_or_gt t k).elim (fun h => (hrun_st t h).2.2 a)
      (fun h => by rw [hge t h]; exact fits_iff.mp (hub.2 a)),
    fun T hT => by rw [hge T hT],
    fun T v' hv' => (le_or_gt T k).elim (fun h => absurd hv' ((hrun_st T h).2.1 v')) fun h => ?_⟩
  rw [hge T h] at hv'
  cases hv'
  rfl

/-! ### Internal read-after-write loads and Balanced Three-Way Split -/

section RawLoads
variable {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)

/-- Write descriptor emitted at step `t` along trace `tr`. -/
def stepWriteAt (tr : ℕ → CPUState r × (ℕ → ℕ)) (t : ℕ) : WriteInfo :=
  let lv := match stepQuery p (tr t).1 with | some a => (tr t).2 a | none => 0
  (stepAdvance p w (tr t).1 lv).2
/-- One-step memory update along `execTrace` expressed via `stepWriteAt`. -/
theorem execTrace_mem_succ (σ₀ : CPUState r) (mem₀ : ℕ → ℕ) (n a : ℕ) :
    let wr := stepWriteAt p w (execTrace p w σ₀ mem₀) n
    (execTrace p w σ₀ mem₀ (n + 1)).2 a =
      if wr.hasWrite then Function.update (execTrace p w σ₀ mem₀ n).2 wr.addr wr.val a
      else (execTrace p w σ₀ mem₀ n).2 a := by
  simp only [execTrace, stepWriteAt]
  by_cases h : (stepAdvance p w (execTrace p w σ₀ mem₀ n).1
      (match stepQuery p (execTrace p w σ₀ mem₀ n).1 with
        | some a => (execTrace p w σ₀ mem₀ n).2 a | none => 0)).2.hasWrite = true <;> simp [h]
/-- Step `t` along `tr` stores to address `a`. -/
def writesTo (tr : ℕ → CPUState r × (ℕ → ℕ)) (t a : ℕ) : Prop :=
  (stepWriteAt p w tr t).hasWrite = true ∧ (stepWriteAt p w tr t).addr = a
instance (tr : ℕ → CPUState r × (ℕ → ℕ)) (t a : ℕ) : Decidable (writesTo p w tr t a) := by
  unfold writesTo; infer_instance
/-- Step `τ` loads an address written by some step in `[L, τ)`. -/
def hasInternalRaw (tr : ℕ → CPUState r × (ℕ → ℕ)) (L τ : ℕ) : Prop :=
  match stepQuery p (tr τ).1 with | some a => ∃ τ' ∈ Finset.Ico L τ, writesTo p w tr τ' a
                                  | none => False
instance (tr : ℕ → CPUState r × (ℕ → ℕ)) (L τ : ℕ) : Decidable (hasInternalRaw p w tr L τ) := by
  unfold hasInternalRaw; cases stepQuery p (tr τ).1 <;> infer_instance
/-- Set of internal read-after-write load timestamps in `[L, R)`. -/
def internalLoads (tr : ℕ → CPUState r × (ℕ → ℕ)) (L R : ℕ) : Finset ℕ :=
  (Finset.Ico L R).filter (hasInternalRaw p w tr L)
/-- Cross-cut load timestamps in `[tMid + 1, R)` whose most recent write lies in `[L, tMid)`. -/
def crossLoads (tr : ℕ → CPUState r × (ℕ → ℕ)) (L tMid R : ℕ) : Finset ℕ :=
  letI : DecidablePred fun τ =>
      match stepQuery p (tr τ).1 with
      | some a => (∃ τ' ∈ Finset.Ico L tMid, writesTo p w tr τ' a) ∧ ¬ writesTo p w tr tMid a ∧
          ¬ (∃ τ' ∈ Finset.Ico (tMid + 1) τ, writesTo p w tr τ' a)
      | none => False := fun τ => by dsimp only; cases stepQuery p (tr τ).1 <;> infer_instance
  (Finset.Ico (tMid + 1) R).filter fun τ =>
    match stepQuery p (tr τ).1 with
    | some a => (∃ τ' ∈ Finset.Ico L tMid, writesTo p w tr τ' a) ∧ ¬ writesTo p w tr tMid a ∧
        ¬ (∃ τ' ∈ Finset.Ico (tMid + 1) τ, writesTo p w tr τ' a)
    | none => False
theorem internalLoads_mono (tr : ℕ → CPUState r × (ℕ → ℕ)) {L₁ L₂ R₁ R₂ : ℕ} (hL : L₁ ≤ L₂)
    (hR : R₂ ≤ R₁) : internalLoads p w tr L₂ R₂ ⊆ internalLoads p w tr L₁ R₁ := fun τ hτ => by
  simp only [internalLoads, Finset.mem_filter, Finset.mem_Ico] at hτ ⊢
  refine ⟨⟨by omega, by omega⟩, ?_⟩; unfold hasInternalRaw at hτ ⊢
  cases hq : stepQuery p (tr τ).1 with | none => simp [hq] at hτ | some a =>
    simp only [hq] at hτ; obtain ⟨τ', hτ', hw⟩ := hτ.2
    exact ⟨τ', Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp hτ').1; omega,
      (Finset.mem_Ico.mp hτ').2⟩, hw⟩
theorem length_ge_two_of_internalLoads_pos (tr : ℕ → CPUState r × (ℕ → ℕ)) {L R : ℕ}
    (hE : 1 ≤ (internalLoads p w tr L R).card) : L + 2 ≤ R := by
  obtain ⟨τ, hτ⟩ := Finset.card_pos.mp hE
  simp only [internalLoads, Finset.mem_filter, Finset.mem_Ico] at hτ; unfold hasInternalRaw at hτ
  cases hq : stepQuery p (tr τ).1 with | none => simp [hq] at hτ | some a =>
    simp only [hq] at hτ; obtain ⟨τ', hτ', -⟩ := hτ.2; have := Finset.mem_Ico.mp hτ'; omega

/-- **Balanced Three-Way Split Lemma:** every interval `[L, R)` with `E ≥ 1` internal RAW loads
admits `tMid ∈ [L, R)` with `E(S₁), E(S₂) ≤ E / 2` and `E(S₁) + E(S₂) + |E_cross| ≤ E`. -/
theorem exists_balanced_three_way_split (tr : ℕ → CPUState r × (ℕ → ℕ)) {L R : ℕ}
    (hE : 1 ≤ (internalLoads p w tr L R).card) :
    ∃ tMid, L ≤ tMid ∧ tMid < R ∧
      (internalLoads p w tr L tMid).card ≤ (internalLoads p w tr L R).card / 2 ∧
      (internalLoads p w tr (tMid + 1) R).card ≤ (internalLoads p w tr L R).card / 2 ∧
      (internalLoads p w tr L tMid).card + (internalLoads p w tr (tMid + 1) R).card +
        (crossLoads p w tr L tMid R).card ≤ (internalLoads p w tr L R).card := by
  set E := (internalLoads p w tr L R).card
  have hLR : L < R := by
    have := length_ge_two_of_internalLoads_pos p w tr hE
    omega
  let S : Finset ℕ := (Finset.Ico L R).filter fun t => (internalLoads p w tr L t).card ≤ E / 2
  have hLmem : L ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hLR⟩, by simp [internalLoads]⟩
  let tMid := S.max' ⟨L, hLmem⟩
  have htMem : tMid ∈ S := Finset.max'_mem S ⟨L, hLmem⟩
  simp only [S, Finset.mem_filter, Finset.mem_Ico] at htMem
  obtain ⟨⟨hLt, htR⟩, hE1⟩ := htMem
  have hE1_succ : E / 2 + 1 ≤ (internalLoads p w tr L (tMid + 1)).card := by
    by_cases ht1 : tMid + 1 < R
    · by_contra hle
      have hle' := Finset.le_max' S (tMid + 1) (by
        simp only [S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, ht1⟩, by omega⟩)
      omega
    · rw [show tMid + 1 = R by omega]
      change E / 2 + 1 ≤ E
      omega
  have hsub1 := internalLoads_mono p w tr (L₁ := L) (L₂ := L) (R₁ := R) (R₂ := tMid + 1)
    le_rfl (by omega)
  have hsub2 := internalLoads_mono p w tr (L₁ := L) (L₂ := tMid + 1) (R₁ := R) (R₂ := R)
    (by omega) le_rfl
  have hdisj : ∀ {a b c d : ℕ} {s₁ s₂ : Finset ℕ},
      s₁ ⊆ Finset.Ico a b → s₂ ⊆ Finset.Ico c d → b ≤ c → Disjoint s₁ s₂ := fun hs1 hs2 hbc =>
    Finset.disjoint_left.mpr fun τ h1 h2 => by
      have h1' := Finset.mem_Ico.mp (hs1 h1)
      have h2' := Finset.mem_Ico.mp (hs2 h2)
      omega
  have hd_left_right :
      Disjoint (internalLoads p w tr L (tMid + 1)) (internalLoads p w tr (tMid + 1) R) :=
    hdisj (Finset.filter_subset _ _) (Finset.filter_subset _ _) le_rfl
  have hE2 : (internalLoads p w tr (tMid + 1) R).card ≤ E / 2 := by
    have hcard_le :
        (internalLoads p w tr L (tMid + 1)).card + (internalLoads p w tr (tMid + 1) R).card ≤
          (internalLoads p w tr L R).card := by
      finset_card
    omega
  have hsub_cr : crossLoads p w tr L tMid R ⊆ internalLoads p w tr L R := fun τ hτ => by
    simp only [crossLoads, internalLoads, Finset.mem_filter, Finset.mem_Ico] at hτ ⊢
    refine ⟨⟨by omega, hτ.1.2⟩, ?_⟩
    unfold hasInternalRaw
    cases hq : stepQuery p (tr τ).1 with
    | none => simp [hq] at hτ
    | some a =>
      simp only [hq] at hτ
      obtain ⟨τ', hτ', hw⟩ := hτ.2.1
      exact ⟨τ', Finset.mem_Ico.mpr ⟨hτ'.1, by omega⟩, hw⟩
  have hd_2_c : Disjoint (internalLoads p w tr (tMid + 1) R) (crossLoads p w tr L tMid R) :=
    Finset.disjoint_left.mpr fun τ h1 h2 => by
      simp only [internalLoads, crossLoads, Finset.mem_filter, Finset.mem_Ico] at h1 h2
      unfold hasInternalRaw at h1
      cases hq : stepQuery p (tr τ).1 with
      | none => simp [hq] at h1
      | some a =>
        simp only [hq] at h1 h2
        obtain ⟨τ', hτ', hw⟩ := h1.2
        exact h2.2.2.2 ⟨τ', Finset.mem_Ico.mp hτ', hw⟩
  have hsub1' := internalLoads_mono p w tr (L₁ := L) (L₂ := L) (R₁ := R) (R₂ := tMid)
    le_rfl htR.le
  have hd_1_c : Disjoint (internalLoads p w tr L tMid) (crossLoads p w tr L tMid R) :=
    hdisj (Finset.filter_subset _ _)
      (fun _ hτ => by simp only [crossLoads, Finset.mem_filter] at hτ; exact hτ.1)
      (Nat.le_succ tMid)
  have hd_1_2 : Disjoint (internalLoads p w tr L tMid) (internalLoads p w tr (tMid + 1) R) :=
    hdisj (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Nat.le_succ tMid)
  have hsum : (internalLoads p w tr L tMid).card + (internalLoads p w tr (tMid + 1) R).card +
      (crossLoads p w tr L tMid R).card ≤ (internalLoads p w tr L R).card := by
    finset_card
  exact ⟨tMid, hLt, htR, hE1, hE2, hsum⟩

end RawLoads

/-! ### Base-`(hi * V)` integer-coded cross-load tables -/

/-- Decode `M` `(key, val)` pairs from integer `code` in base `hi * V` (least significant first). -/
def decodeTable (hi V : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | M + 1, code => let d := code % (hi * V); (d / V, d % V) :: decodeTable hi V M (code / (hi * V))
/-- Encode a list of `(key, val)` pairs into a single natural number in base `hi * V`. -/
def encodeTable (hi V : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (k, v) :: rest => (k * V + v) + (hi * V) * encodeTable hi V rest
/-- Lookup timestamp `tau` in an integer-coded `M`-entry table (base `hi * V`). -/
def codeLookup (hi V : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | M + 1, code, tau =>
    let d := code % (hi * V)
    if d / V = tau then some (d % V) else codeLookup hi V M (code / (hi * V)) tau
/-- Check whether an integer-coded `M`-entry table has strictly increasing keys in `[lo, hi)`. -/
def codeStrictInc (hi V : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | M + 1, code, lo =>
    let k := code % (hi * V) / V
    decide (lo ≤ k ∧ k < hi) && codeStrictInc hi V M (code / (hi * V)) (k + 1)
theorem decodeTable_encodeTable {hi V : ℕ} :
    ∀ tbl : List (ℕ × ℕ), (∀ e ∈ tbl, e.1 < hi ∧ e.2 < V) →
      decodeTable hi V tbl.length (encodeTable hi V tbl) = tbl
  | [], _ => rfl
  | (k, v) :: rest, htbl => by
    have h0 := htbl (k, v) List.mem_cons_self
    have hV : 0 < V := Nat.zero_lt_of_lt h0.2
    have hkv_lt : k * V + v < hi * V := by have : k + 1 ≤ hi := h0.1; nlinarith
    simp only [List.length_cons, decodeTable, encodeTable]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkv_lt,
      Nat.add_mul_div_left _ _ (by nlinarith), Nat.div_eq_of_lt hkv_lt, zero_add,
      Nat.mul_comm k V, Nat.mul_add_div hV, Nat.div_eq_of_lt h0.2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt h0.2]
    exact congrArg ((k, v) :: ·)
      (decodeTable_encodeTable rest fun e' he' => htbl e' (List.mem_cons_of_mem _ he'))
theorem encodeTable_lt {hi V : ℕ} :
    ∀ tbl : List (ℕ × ℕ), (∀ e ∈ tbl, e.1 < hi ∧ e.2 < V) →
      encodeTable hi V tbl < (hi * V) ^ tbl.length
  | [], _ => by simp [encodeTable]
  | (k, v) :: rest, htbl => by
    have h0 := htbl (k, v) List.mem_cons_self
    have hkv_lt : k * V + v < hi * V := by have : k + 1 ≤ hi := h0.1; nlinarith
    have hrest := encodeTable_lt rest fun e' he' => htbl e' (List.mem_cons_of_mem _ he')
    simp only [List.length_cons, encodeTable, pow_succ']
    nlinarith [Nat.mul_le_mul_left (hi * V) hrest]
theorem codeLookup_eq_lookup (hi V M code tau : ℕ) :
    codeLookup hi V M code tau = (decodeTable hi V M code).lookup tau := by
  induction M generalizing code with | zero => rfl | succ M ih =>
    simp only [codeLookup, decodeTable, List.lookup]
    by_cases h : code % (hi * V) / V = tau; · simp [h]
    simp [h, beq_false_of_ne (Ne.symm h), ih]
theorem codeStrictInc_iff (hi V : ℕ) :
    ∀ M code lo, codeStrictInc hi V M code lo = true ↔
      (decodeTable hi V M code).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ e ∈ decodeTable hi V M code, lo ≤ e.1 ∧ e.1 < hi
  | 0, _, _ => by simp [codeStrictInc, decodeTable]
  | M + 1, code, lo => by
    simp only [codeStrictInc, decodeTable, Bool.and_eq_true, decide_eq_true_eq,
      codeStrictInc_iff hi V M, List.pairwise_cons, List.mem_cons]
    refine ⟨fun ⟨⟨hlo, hhi⟩, hpw, hmem⟩ => ⟨⟨fun e he => by have := (hmem e he).1; omega, hpw⟩,
      fun e he => he.elim (fun h => h ▸ ⟨hlo, hhi⟩) fun he' =>
        ⟨by have := (hmem e he').1; omega, (hmem e he').2⟩⟩,
      fun ⟨⟨hlt, hpw⟩, hmem⟩ => ⟨hmem _ (Or.inl rfl), hpw, fun e he =>
        ⟨by have := hlt e he; omega, (hmem e (Or.inr he)).2⟩⟩⟩

/-- Encode any finite set of keys `s ⊆ [lo, hi)` with values `f : ℕ → ℕ` in `[0, V)` as a single
strictly increasing base-`(hi * V)` integer code `< (hi * V) ^ s.card`. -/
theorem exists_finset_code {lo hi V : ℕ} (s : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ k ∈ s, lo ≤ k ∧ k < hi ∧ f k < V) :
    ∃ code < (hi * V) ^ s.card, codeStrictInc hi V s.card code lo = true ∧
      ∀ k, codeLookup hi V s.card code k = if k ∈ s then some (f k) else none := by
  let tbl : List (ℕ × ℕ) := (s.sort (· ≤ ·)).map fun k => (k, f k)
  have hlen : tbl.length = s.card := by simp [tbl, Finset.length_sort]
  have hmem : ∀ e ∈ tbl, lo ≤ e.1 ∧ e.1 < hi ∧ e.2 < V := fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    exact hs k ((Finset.mem_sort _).mp hk)
  have hdec : decodeTable hi V s.card (encodeTable hi V tbl) = tbl := by
    rw [← hlen]
    exact decodeTable_encodeTable tbl fun e he => ⟨(hmem e he).2.1, (hmem e he).2.2⟩
  have hpw : tbl.Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mpr
    (((Finset.pairwise_sort s (· ≤ ·)).and (List.nodup_iff_pairwise_ne.mp
      (Finset.sort_nodup s (· ≤ ·)))).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)
  have hlook : ∀ (l : List (ℕ × ℕ)) (k v : ℕ),
      l.Pairwise (fun a b => a.1 < b.1) → (k, v) ∈ l → l.lookup k = some v := by
    intro l k v hl hm
    induction l with
    | nil => cases hm
    | cons e rest ihl =>
      rw [List.pairwise_cons] at hl
      simp only [List.lookup]
      rcases List.mem_cons.mp hm with rfl | hrest
      · simp
      · simp [beq_false_of_ne (Nat.ne_of_gt (hl.1 _ hrest)), ihl hl.2 hrest]
  refine ⟨encodeTable hi V tbl, hlen ▸ encodeTable_lt tbl fun e he =>
      ⟨(hmem e he).2.1, (hmem e he).2.2⟩,
    (codeStrictInc_iff hi V s.card _ lo).mpr
      ⟨by rw [hdec]; exact hpw,
        fun e he => by rw [hdec] at he; exact ⟨(hmem e he).1, (hmem e he).2.1⟩⟩, fun k => ?_⟩
  rw [codeLookup_eq_lookup, hdec]
  by_cases hk : k ∈ s
  · rw [ite_eq_left hk]
    exact hlook tbl k (f k) hpw (List.mem_map.mpr ⟨k, (Finset.mem_sort _).mpr hk, rfl⟩)
  · rw [ite_eq_right hk]
    refine List.lookup_eq_none_iff.mpr fun e he => ?_
    obtain ⟨k', hk', rfl⟩ := List.mem_map.mp he
    exact bne_iff_ne.mpr fun heq => hk (heq ▸ (Finset.mem_sort _).mp hk')

end Cslib.WordRAM.HPV
