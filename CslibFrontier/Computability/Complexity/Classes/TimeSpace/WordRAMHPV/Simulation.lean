/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.Basic
public import CslibFrontier.Computability.Complexity.Classes.Time.WordRAM
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.BasisSpace
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Evaluator
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Machine
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Potential
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Oracle
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.TryC2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`)

Lowers `Cslib.WordRAM.HPV.evalHPV` to the explicit-stack multi-tape Turing machine body `hpvBody`
via `Turing.MultiTapeTM.ComputableInSpaceWithOutput.recWithRuns`, and drives the resulting
space-bounded evaluator through a binary-exponential horizon-doubling loop via
`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith_of_invariant` to establish
`RAMTIME B enc t ⊆ DSPACE enc t` for every `LinearSpaceBasis B` and `t` with `∀ n, n ≤ t n`.

The explicit-stack call-tree lowering is decomposed across `WordRAMHPV/Simulation/`:
`Core` (space caps, `Prop`-valued frame/CPU invariants, and CPS `SimRuns`/`SimStep` combinators),
`Oracle` (`oracleDispatch`), `Base` (`baseBody`/`baseRun`), `MidSplit` (`stepMidSplit` and
`combineRet`), `TryC1` (`tryC1Body`), and `TryC2` (`tryC2Body`).

## Main results

* `Cslib.WordRAM.HPV.evalHPV_inSpace`: for `LinearSpaceBasis B`, `evalHPV` at word width
  `w = logWidth k x.length` and budget `hpvBudgetMax T` is computable in space
  `O(hpvBudgetMax T * (w + Nat.log2 (T + 2) + 1) + 1)`.
* `Cslib.WordRAM.HPV.RAMTIME_subset_DSPACE`: for every `LinearSpaceBasis B`, every encoding `enc`,
  and every `t : ℕ → ℕ` satisfying `∀ n, n ≤ t n`, `RAMTIME B enc t ⊆ DSPACE enc t`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpaceWithOutput Turing.MultiTapeTM.CallStack

/-! ### Top-level recursive lowering (`evalHPV_inSpace`) -/

private lemma evalHPV_calls_strong {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (T_root : ℕ) (hw : 0 < w) (hx : x.length < 2 ^ w) (M : ℕ) :
    EvalSpec p w x T_root M := by
  induction M using Nat.strong_induction_on with | _ M ih =>
  intro l L R targetA budget σL hBM hL hR htAw hBT hσ hlmem hPot
  exact baseBody_calls (oracle_calls hw hx ih) ⟨hlmem, hL, hR, htAw, hBT, hσ, hBM, hPot⟩
    (fun _ => by omega) fun _ _ => tryC2_calls ih (oracle_calls hw hx ih)
      ⟨hlmem, hL, hR, htAw, hBT, hσ, hBM, hPot⟩

private lemma evalHPV_root_runs {B : Basis} {r : ℕ} (p : Program B r) {k : ℕ} (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    ∃ res : HPVRet,
      Turing.MultiTapeTM.Runs (hpvBody p) hpvBodyBudget encHPVFrame (x, T) []
        ((evalFrame 0 T 0 (hpvBudgetMax T) (initCPU r).toTM, none), (w, 2 ^ w))
        (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
          Nat.log2 (encProd encBits encNat (x, T)).length + 32))
        (res, (w, 2 ^ w)) ∧
      res.toEval r = evalHPV p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) ∧
      res.endCPU.ValidRegs r := by
  set w := logWidth k x.length
  obtain ⟨res, hcalls, hv, heq⟩ :=
    evalHPV_calls_strong p w x T (Nat.mul_pos hk (Nat.succ_pos _))
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
        (by simpa only [w, logWidth, Nat.log2_eq_log_two] using Nat.le_mul_of_pos_left _ hk)))
      (2 * hpvBudgetMax T) [] 0 T 0 (hpvBudgetMax T) (initCPU r).toTM (by simp) (Nat.zero_le T)
      le_rfl (Nat.two_pow_pos w) le_rfl CPUBounded.init (fun _ h => by cases h) (by simp [nRootCap])
  exact ⟨res, by simpa only [cost_nil, Nat.sub_zero] using hpvCalls_runs hcalls,
    by simpa only [TMCPU.toCPU_toTM, oracleEnv_nil] using heq, hv.cpu.validRegs⟩

private lemma init_hpv_inSpace (r k : ℕ) :
    ComputableInSpaceWithOutput
      (fun q : List Bool × ℕ =>
        (evalFrame 0 q.2 0 (hpvBudgetMax q.2) (initCPU r).toTM,
          (logWidth k q.1.length, 2 ^ logWidth k q.1.length)))
      (encProd encBits encNat) (encProd encHPVFrame (encProd encNat encNat))
      (fun q => logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
        Nat.log2 (encProd encBits encNat q).length + 1) := by
  set S : List Bool × ℕ → ℕ := fun q =>
    logWidth k q.1.length + Nat.log2 q.1.length + (encNat q.2).length +
      Nat.log2 (encProd encBits encNat q).length + 1
  have _ : ComputableInSpaceWithOutput _ _ _ S :=
    ((budget_id (enc := encNat) (.refl _)).comp_logSpace
      (ComputableInLogSpace.snd encBits encNat)).mono_le fun q => by simp only [S]; omega
  have _ : ComputableInSpaceWithOutput _ _ _ S := (hpvBudgetMax_inSpace.comp_logSpace
    (ComputableInLogSpace.snd encBits encNat)).mono_le fun q => by simp only [S]; omega
  have _ : ComputableInSpaceWithOutput _ _ _ S :=
    ((logWidth_inSpace k).comp_logSpace (ComputableInLogSpace.fst encBits encNat)).mono_le
      fun q => by simp only [encBits_apply, S]; omega
  have _ : ComputableInSpaceWithOutput _ _ _ S :=
    ((twoPowLogWidth_inSpace k).comp_logSpace (ComputableInLogSpace.fst encBits encNat)).mono_le
      fun q => by simp only [encBits_apply, S]; omega
  simp only [evalFrame_eq]
  space [TMCPU.defaultCPU, WriteInfo.none]

private lemma evalHPV_cap_sum_le {B : Basis} {r k : ℕ} (p : Program B r) (hk : 0 < k)
    (x : List Bool) (T : ℕ) :
    let w := logWidth k x.length
    let u := unitU w T
    let B₀ := hpvBudgetMax T
    (w + Nat.log2 x.length + (encNat T).length +
      Nat.log2 (encProd encBits encNat (x, T)).length + 1) +
      (nRootCap p w T + (16 * wFrameCap p w T + 8 * wRetCap p w T + 8 * nRootCap p w T +
        Nat.log2 (encProd encBits encNat (x, T)).length + 32)) +
      Nat.log2 (encProd encBits encNat (x, T)).length ≤
      (32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10)) *
        (B₀ * u + 1) := by
  dsimp only
  set w := logWidth k x.length
  set u := unitU w T
  set B₀ := hpvBudgetMax T
  have hlogx : Nat.log2 x.length ≤ w := by
    simpa only [w, logWidth, Nat.log2_eq_log_two] using
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hk)
  have hlenT' : (encNat T).length ≤ Nat.log2 (T + 2) + 1 :=
    (length_encNat_le_log2 le_rfl).trans (Nat.add_le_add_right (Nat.log2_mono_le (by omega)) 1)
  have hlogp : Nat.log2 (encProd encBits encNat (x, T)).length ≤ u + 5 := by
    have hlen : (encProd encBits encNat (x, T)).length =
        2 * x.length + ((encNat T).length + 1) := by enc_len
    rw [hlen]
    dsimp only [u, unitU]
    linarith [Nat.log2_two_mul_le x.length, Nat.log2_le_self ((encNat T).length + 1),
      Nat.log2_add_le_sum (2 * x.length) ((encNat T).length + 1)]
  have hu_le : u ≤ B₀ * u := Nat.le_mul_of_pos_left u (one_le_hpvBudgetMax T)
  unfold nRootCap stepSlope wFrameCap wRetCap
  dsimp only [u, B₀] at *
  nlinarith [one_le_hpvBudgetMax T, one_le_unitU w T, le_unitU_left w T, log2_succ_le_unitU w T,
    Nat.mul_le_mul_left (frameBaseConst p) hu_le,
    Nat.mul_le_mul_left (r + (encNat (programPCBound p)).length + 10) hu_le,
    Nat.mul_pos (one_le_hpvBudgetMax T) (one_le_unitU w T)]

/-- **Lowered `evalHPV` in multi-tape TM space.** For any `LinearSpaceBasis B`, width multiplier
`k > 0`, and fixed Word-RAM program `p`, there is a function `evalTM` computable on a multi-tape TM
within space `O(hpvBudgetMax T * (logWidth k x.length + Nat.log2 (T + 2) + 1) + 1)` that agrees
with `evalHPV` at word size `logWidth k x.length` and root budget `hpvBudgetMax T`. -/
theorem evalHPV_inSpace {B : Basis} (hB : LinearSpaceBasis B) {r k : ℕ} (hk : 0 < k)
    (p : Program B r) :
    ∃ evalTM : List Bool × ℕ → HPVRet,
      ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
        (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1) ∧
      ∀ q : List Bool × ℕ,
        (evalTM q).toEval r =
          evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r) ∧
        (evalTM q).endCPU.ValidRegs r := by
  classical
  let fPair (q : List Bool × ℕ) : HPVRet × (ℕ × ℕ) :=
    (Classical.choose (evalHPV_root_runs p hk q.1 q.2),
      (logWidth k q.1.length, 2 ^ logWidth k q.1.length))
  have hrec := recWithRuns (init_hpv_inSpace r k) (hpvBody_inSpace hB p) fun q => by
    simpa only [fPair] using (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).1
  refine ⟨fun q => (fPair q).1, (fst' hrec).weaken
    ⟨32 * frameBaseConst p + 8000 + 512 * (r + (encNat (programPCBound p)).length + 10),
      fun q => (evalHPV_cap_sum_le p hk q.1 q.2).trans (Nat.le_add_right _ _)⟩, fun q =>
    (Classical.choose_spec (evalHPV_root_runs p hk q.1 q.2)).2⟩

/-! ### Horizon-doubling driver and `RAMTIME B enc t ⊆ DSPACE enc t` -/

private lemma natDouble_inLogSpace :
    ComputableInLogSpace (fun n : ℕ => 2 * n) encNat encNat :=
  ComputableInLogSpace.of_isEmpty_ite 0
    (fun n hn => by
      rw [encNat_apply, Nat.bits_eq_nil] at hn
      simp [hn])
    (ComputableInLogSpace.append (ComputableInLogSpace.const (encMid := encBool) false)
      (ComputableInLogSpace.of_eq fun _ : {n : ℕ // (encNat n).isEmpty = false} => rfl)
      fun ⟨n, hn⟩ => by
        have hne : n ≠ 0 := fun h0 => by simp [h0] at hn
        simp only [Function.comp_apply, encNat_apply, encBool_apply, List.singleton_append,
          Nat.bit0_bits n hne]
        rfl)

private def hpvStep (evalTM : List Bool × ℕ → HPVRet) (q : (ℕ × HPVRet) × List Bool) :
    Option (ℕ × HPVRet) :=
  if q.1.2.ok && !q.1.2.endCPU.faulted && q.1.2.endCPU.halted then none
  else some (2 * q.1.1, evalTM (q.2, 2 * q.1.1))

private lemma hpvStep_eq_some_imp {evalTM : List Bool × ℕ → HPVRet} {st st' : ℕ × HPVRet}
    {x : List Bool} (hs : hpvStep evalTM (st, x) = some st') :
    st' = (2 * st.1, evalTM (x, 2 * st.1)) := by
  unfold hpvStep at hs
  split_ifs at hs
  exact Option.some.inj hs.symm

private lemma hpvStep_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ}
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (hpvStep evalTM) (encProd (encProd encNat encHPVRet) encBits)
      (encSilentOption (encProd encNat encHPVRet))
      (fun q => hpvBudgetMax (2 * q.1.1) *
        (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
        (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1) := by
  set Bs : (ℕ × HPVRet) × List Bool → ℕ := fun q =>
    hpvBudgetMax (2 * q.1.1) * (logWidth k q.2.length + Nat.log2 (2 * q.1.1 + 2) + 1) +
      (encProd encNat encHPVRet q.1).length + Nat.log2 (encBits q.2).length + 1
  have _ := budget_registers (⟨1, fun q => by simp only [Bs]; omega⟩ :
    CoversContext (encProd encNat encHPVRet) encBits Bs)
  have _ : ComputableInSpaceWithOutput _ _ _ Bs := (hevalTM.comp_logSpace
    (ComputableInLogSpace.pair (ComputableInLogSpace.snd (encProd encNat encHPVRet) encBits)
      (natDouble_inLogSpace.comp' ((ComputableInLogSpace.fst encNat encHPVRet).comp'
        (ComputableInLogSpace.fst (encProd encNat encHPVRet) encBits))))).weaken
    ⟨5, fun q => by
      have := Turing.MultiTapeTM.log2_length_encProd_le (encProd encNat encHPVRet) encBits q
      simp only [Bs]; omega⟩
  space [hpvStep, TMCPU.faulted, TMCPU.halted]

private lemma hpvInit_inSpace {evalTM : List Bool × ℕ → HPVRet} {k : ℕ} (hk : 0 < k)
    (hevalTM : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1)) :
    ComputableInSpaceWithOutput (fun x : List Bool => (1, evalTM (x, 1)))
      encBits (encProd encNat encHPVRet) (fun x => logWidth k x.length + 1) := by
  refine budget_prod (budget_const 1) ((hevalTM.comp_logSpace (ComputableInLogSpace.pair
    ComputableInLogSpace.id (ComputableInLogSpace.const 1))).weaken ⟨hpvBudgetMax 1 * 4 + 4,
      fun x => ?_⟩)
  have hlogx : Nat.log2 (encBits x).length ≤ logWidth k x.length := by
    simpa only [encBits_apply, logWidth, Nat.log2_eq_log_two] using
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hk)
  have : (1 + 2).log2 = 1 := rfl
  dsimp only
  nlinarith

private lemma evalTM_of_executes {B : Basis} {r k v m : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {x : List Bool}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) (T : ℕ) :
    (evalTM (x, T)).ok = true ∧
      (m ≤ T → (evalTM (x, T)).endCPU.faulted = false ∧ (evalTM (x, T)).endCPU.halted = true) ∧
      ((evalTM (x, T)).endCPU.faulted = false →
        (evalTM (x, T)).endCPU.halted = true → (evalTM (x, T)).endCPU.pc = v) := by
  set w := logWidth k x.length
  obtain ⟨hnf, hmemB, hhalt, huniq⟩ := execTrace_of_executes hex hfit
  have hok := evalHPV_complete p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x)
    (fun _ _ _ _ _ => oracleHPV_nil ..) (fun j _ => hnf j) (fun j _ a => hmemB j a)
    (hpvPhi_le_hpvBudgetMax (by
      simpa only [internalLoads, Nat.sub_zero] using
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)))
  have hs := evalHPV_sound p w x [] 0 T 0 (hpvBudgetMax T) (initCPU r) (initMem x)
    (fun _ _ _ _ _ => oracleHPV_nil ..) hok
  have hcpuTM : (evalTM (x, T)).endCPU.toCPU r = (execTrace p w (initCPU r) (initMem x) T).1 := by
    simpa only [HPVRet.toEval, Nat.sub_zero] using
      (congrArg EvalRet.endCPU (hevalTM_eq (x, T))).trans hs.2.1
  refine ⟨by simpa [HPVRet.toEval] using (congrArg EvalRet.ok (hevalTM_eq (x, T))).trans hok,
    fun hmT => ?_, fun hnfT hhT => huniq T _ (hcpuTM.symm.trans (by simp [TMCPU.toCPU, hnfT, hhT]))⟩
  have hh := hcpuTM.trans (hhalt T hmT)
  cases hfl : (evalTM (x, T)).endCPU.faulted <;> cases hhl : (evalTM (x, T)).endCPU.halted <;>
    simp [TMCPU.toCPU, hfl, hhl] at hh ⊢

private lemma hpvLoop_terminates_aux {B : Basis} {r k c : ℕ} {p : Program B r}
    {evalTM : List Bool × ℕ → HPVRet} {t : ℕ → ℕ}
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (x : List Bool) {v m : ℕ} (hm : m ≤ c * t x.length + c)
    (hex : Executes (logWidth k x.length) p (State.init (x.map Bool.toNat)) v m)
    (hfit : InputFits (logWidth k x.length) (x.map Bool.toNat)) :
    ∀ rem : ℕ, ∀ st : ℕ × HPVRet,
      1 ≤ st.1 → st.1 ≤ 2 * (c * t x.length + c) + 2 → st.2 = evalTM (x, st.1) →
      2 * (c * t x.length + c) + 2 - st.1 ≤ rem →
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, x)).getD st
      ∃ N : ℕ, hpvStep evalTM (G^[N] st, x) = none ∧
        (∀ j < N, (hpvStep evalTM (G^[j] st, x)).isSome = true) ∧
        ∀ j ≤ N, 1 ≤ (G^[j] st).1 ∧ (G^[j] st).1 ≤ 2 * (c * t x.length + c) + 2 ∧
          (G^[j] st).2 = evalTM (x, (G^[j] st).1)
  | 0, st, h1, hle, hev, hrem => by
    obtain ⟨hok, hres, _⟩ := evalTM_of_executes hevalTM_eq hex hfit st.1
    exact ⟨0, by simp [hpvStep, hev, hok, hres (by omega)], fun _ hj => by omega,
      fun j hj => Nat.le_zero.mp hj ▸ ⟨h1, hle, hev⟩⟩
  | rem + 1, st, h1, hle, hev, hrem => by
    cases hs : hpvStep evalTM (st, x) with
    | none =>
      exact ⟨0, hs, fun _ hj => by omega, fun j hj => Nat.le_zero.mp hj ▸ ⟨h1, hle, hev⟩⟩
    | some st' =>
      have hlt_m : st.1 < m := lt_of_not_ge fun h => by
        obtain ⟨hok, hres, _⟩ := evalTM_of_executes hevalTM_eq hex hfit st.1
        simp [hpvStep, hev, hok, hres h] at hs
      rcases hpvStep_eq_some_imp hs with rfl
      obtain ⟨N, hN, hltN, hbdN⟩ := hpvLoop_terminates_aux hevalTM_eq x hm hex hfit rem
        (2 * st.1, evalTM (x, 2 * st.1)) (by omega) (by omega) rfl (by omega)
      have hG : (hpvStep evalTM (st, x)).getD st = (2 * st.1, evalTM (x, 2 * st.1)) := by simp [hs]
      refine ⟨N + 1, by rwa [Function.iterate_succ_apply, hG],
        fun | 0, _ => by simp [hs]
            | j + 1, hj => by simpa only [Function.iterate_succ_apply, hG] using hltN j (by omega),
        fun | 0, _ => ⟨h1, hle, hev⟩
            | j + 1, hj => by simpa only [Function.iterate_succ_apply, hG] using hbdN j (by omega)⟩

private lemma hpvLoop_finalSt_inSpace {α : Type} {enc : α ↪ List Bool}
    {k c c_ev K_mul : ℕ} (hk : 0 < k) {evalTM : List Bool × ℕ → HPVRet}
    {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n)
    (hevalTM_space : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1))
    (hev_len : ∀ q : List Bool × ℕ,
      (encHPVRet (evalTM q)).length ≤
        c_ev * (hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 2))
    (hK_mul : ∀ n T, T ≤ 2 * ((2 * c + 1) * t n + (2 * c + 1)) + 2 →
      hpvBudgetMax T * (logWidth k n + Nat.log2 (T + 2) + 1) ≤ K_mul * t n + K_mul)
    (N_of : α → ℕ)
    (hterm : ∀ a : α,
      let G := fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st
      hpvStep evalTM (G^[N_of a] (1, evalTM (enc a, 1)), enc a) = none ∧
      (∀ j < N_of a, (hpvStep evalTM (G^[j] (1, evalTM (enc a, 1)), enc a)).isSome = true) ∧
      ∀ j ≤ N_of a, 1 ≤ (G^[j] (1, evalTM (enc a, 1))).1 ∧
        (G^[j] (1, evalTM (enc a, 1))).1 ≤ 2 * (c * t (enc a).length + c) + 2 ∧
        (G^[j] (1, evalTM (enc a, 1))).2 = evalTM (enc a, (G^[j] (1, evalTM (enc a, 1))).1)) :
    ComputableInSpaceWithOutput
      (fun a : α => ((fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st)^[N_of a]
        (1, evalTM (enc a, 1))))
      enc (encProd encNat encHPVRet)
      (fun a => (logWidth k (enc a).length + 1) +
        ((3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) * t (enc a).length +
          (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8)) + Nat.log2 (enc a).length) := by
  let G_of (a : α) (st : ℕ × HPVRet) : ℕ × HPVRet := (hpvStep evalTM (st, enc a)).getD st
  let Inv (a : α) (n : ℕ) (st : ℕ × HPVRet) : Prop :=
    ∃ j ≤ N_of a, st = (G_of a)^[j] (1, evalTM (enc a, 1)) ∧
      n = 2 * (c * t (enc a).length + c) + 2 - st.1
  refine loopWith_of_invariant Inv
    ((hpvInit_inSpace hk hevalTM_space).of_encIn_eq enc fun _ => rfl)
    ((hpvStep_inSpace hevalTM_space).of_encIn_eq (encIn' := encProd (encProd encNat encHPVRet) enc)
      (fun q => (q.1, enc q.2)) fun _ => rfl)
    (fun a => ⟨2 * (c * t (enc a).length + c) + 2 - 1, 0, Nat.zero_le _, rfl, rfl⟩)
    (fun a n st st' ⟨j, hj, hst, hn⟩ hstep => by
      have hj_lt : j < N_of a := lt_of_le_of_ne hj fun hEq => by
        simp [G_of, hst, hEq, (hterm a).1] at hstep
      have hG : (hpvStep evalTM (st, enc a)).getD st = st' := by simp [hstep]
      have hbd := hst ▸ (hterm a).2.2 j hj
      have hbd' := by
        simpa only [G_of, Function.iterate_succ_apply', ← hst, hG] using (hterm a).2.2 (j + 1) hj_lt
      rcases hpvStep_eq_some_imp hstep with rfl
      dsimp only at hbd' ⊢
      exact ⟨2 * (c * t (enc a).length + c) + 2 - 2 * st.1, by omega, j + 1, hj_lt,
        by simp only [G_of, Function.iterate_succ_apply', ← hst, hG], rfl⟩)
    (fun a _ _ ⟨j, hj, hst, _⟩ hnone => (eq_or_lt_of_le hj).elim (· ▸ hst) fun hlt =>
      absurd ((hterm a).2.1 j hlt) (by simp [G_of, ← hst, hnone]))
    (fun a _ st ⟨j, hj, hst, _⟩ => by
      obtain ⟨h1, hle, hev⟩ := hst ▸ (hterm a).2.2 j hj
      have hM1 := hK_mul (enc a).length st.1 (by nlinarith)
      have hM2 := hK_mul (enc a).length (2 * st.1) (by nlinarith)
      have hlen_ev : (encHPVRet st.2).length ≤ c_ev * (K_mul * t (enc a).length + K_mul + 2) :=
        hev ▸ (hev_len (enc a, st.1)).trans (Nat.mul_le_mul_left c_ev (by dsimp only; omega))
      have hlen_st1 := (length_encNat_le_log2 (j := st.1) le_rfl).trans
        (Nat.add_le_add_right (Nat.log2_mono_le (by omega : st.1 ≤ 2 * st.1 + 2)) 1)
      simp only [length_encProd, encBits_apply]
      nlinarith [Nat.le_mul_of_pos_left
        (logWidth k (enc a).length + Nat.log2 (2 * st.1 + 2) + 1) (one_le_hpvBudgetMax (2 * st.1)),
        (Nat.log2_le_self (enc a).length).trans (ht (enc a).length)])

private lemma hpvFinalDecide_inSpace :
    ComputableInSpaceWithOutput (fun st : ℕ × HPVRet => decide (st.2.endCPU.pc = 1))
      (encProd encNat encHPVRet) encBool
      fun st => (encProd encNat encHPVRet st).length := by
  have _ := budget_id (enc := encProd encNat encHPVRet) (.refl _)
  space

private lemma hpvLoop_inSpace {B : Basis} {α : Type} {enc : α ↪ List Bool}
    {r k c : ℕ} (hk : 0 < k) (p : Program B r) {evalTM : List Bool × ℕ → HPVRet}
    {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) {A : Set α}
    (hevalTM_space : ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
      (fun q => hpvBudgetMax q.2 * (logWidth k q.1.length + Nat.log2 (q.2 + 2) + 1) + 1))
    (hevalTM_eq : ∀ q : List Bool × ℕ,
      (evalTM q).toEval r =
        evalHPV p (logWidth k q.1.length) q.1 [] 0 q.2 0 (hpvBudgetMax q.2) (initCPU r))
    (hp : ∀ a : α, ∃ v m : ℕ, m ≤ c * t (enc a).length + c ∧ v ≤ 1 ∧ (v = 1 ↔ a ∈ A) ∧
      Executes (logWidth k (enc a).length) p (State.init ((enc a).map Bool.toNat)) v m ∧
      InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat)) :
    ∃ (f : α → Bool) (S_tot : ℕ),
      ComputableInSpaceWithOutput f enc encBool (fun a => S_tot * t (enc a).length + S_tot) ∧
      ∀ a, a ∈ A ↔ f a = true := by
  classical
  have hterm (a : α) :=
    let ⟨_, _, hm, _, _, hex, hfit⟩ := hp a
    hpvLoop_terminates_aux hevalTM_eq (enc a) hm hex hfit (2 * (c * t (enc a).length + c) + 2)
      (1, evalTM (enc a, 1)) (by omega) (by omega) rfl (by omega)
  let N_of (a : α) := Classical.choose (hterm a)
  let finalSt (a : α) :=
    ((fun st : ℕ × HPVRet => (hpvStep evalTM (st, enc a)).getD st)^[N_of a] (1, evalTM (enc a, 1)))
  have ⟨_, c_ev, _, hev_len⟩ := hevalTM_space
  obtain ⟨K_mul, hK_mul⟩ := hpvBudgetMax_mul_unit_le k (2 * c + 1) 1
  have hdec := budget_comp_linear hpvFinalDecide_inSpace
    (hpvLoop_finalSt_inSpace hk ht hevalTM_space hev_len
      (fun n' T' hT' => hK_mul t n' T' (ht n') hT') N_of fun a => Classical.choose_spec (hterm a))
  refine ⟨fun a => decide ((finalSt a).2.endCPU.pc = 1),
    k + (3 * K_mul + c_ev * K_mul + 2 * c_ev + 8) + 2, hdec.weaken ⟨1, fun a => ?_⟩, fun a => ?_⟩
  · have hlogw : logWidth k (enc a).length ≤ k * (t (enc a).length + 1) :=
      Nat.mul_le_mul_left k (Nat.add_le_add_right
        (Nat.log2_eq_log_two ▸ (Nat.log2_le_self _).trans (ht (enc a).length)) 1)
    dsimp only
    nlinarith [(Nat.log2_le_self (enc a).length).trans (ht (enc a).length)]
  · obtain ⟨v, _, _, _, hiff, hex, hfit⟩ := hp a
    obtain ⟨hnone, _, hbd⟩ := Classical.choose_spec (hterm a)
    have hbdN := hbd (N_of a) le_rfl
    change hpvStep evalTM (finalSt a, enc a) = none at hnone
    rw [hpvStep] at hnone
    split_ifs at hnone with hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hpc := (evalTM_of_executes hevalTM_eq hex hfit (finalSt a).1).2.2
      (hbdN.2.2 ▸ hcond.1.2) (hbdN.2.2 ▸ hcond.2)
    simpa only [decide_eq_true_eq, finalSt, hbdN.2.2, hpc] using hiff.symm

/-- **Hopcroft–Paul–Valiant simulation (`RAMTIME ⊆ DSPACE`).**
For every Word-RAM instruction basis `B` satisfying `LinearSpaceBasis B`, every binary encoding
`enc : α ↪ List Bool`, and every time bound `t : ℕ → ℕ` with `∀ n, n ≤ t n`,
`RAMTIME B enc t ⊆ DSPACE enc t`. -/
theorem RAMTIME_subset_DSPACE {B : Basis} (hB : LinearSpaceBasis B) {α : Type}
    {enc : α ↪ List Bool} {t : ℕ → ℕ} (ht : ∀ n, n ≤ t n) :
    RAMTIME B enc t ⊆ DSPACE enc t := by
  rintro A ⟨c, k, hk, r, p, hp, _⟩
  obtain ⟨evalTM, hevalTM_space, hevalTM_eq⟩ := evalHPV_inSpace hB hk p
  obtain ⟨f, S_tot, ⟨time, C, hf_ts, _⟩, hf_iff⟩ :=
    hpvLoop_inSpace hk p ht hevalTM_space (fun q => (hevalTM_eq q).1) fun a => by
      have hfit : InputFits (logWidth k (enc a).length) ((enc a).map Bool.toNat) :=
        ⟨by rw [List.length_map]
            exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hk)),
         fun v hv => let ⟨b, _, hb⟩ := List.mem_map.mp hv
            hb ▸ (Bool.toNat_le b).trans_lt
              (Nat.one_lt_two_pow_iff.mpr (Nat.mul_pos hk (Nat.succ_pos _)).ne')⟩
      obtain ⟨v, m, hex, hm, hv1, hiff⟩ := hp a _ le_rfl hfit
      exact ⟨v, m, hm, hv1, hiff, hex, hfit⟩
  exact mem_DSPACE_iff.mpr ⟨C * S_tot, C * S_tot + C, time, decidableInTimeAndSpace_iff.mpr
    ⟨f, hf_ts.mono (fun _ => le_rfl) fun a => le_of_eq (by ring), hf_iff⟩⟩

end Cslib.WordRAM.HPV
