/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Obliviousness, Overflow, and Capacity Bounds for Path ORAM

This module lifts the non-adaptive obliviousness theorem (`pathORAM_accessPattern_oblivious`) and
single-endpoint exponential stash-overflow bound (`pathORAM_stash_overflow_bound`) of
`Cslib.Crypto.Protocols.ORAM.PathORAM` into the concrete game framework of
`Cslib.Crypto.Game` (`Game.IndistinguishableWithin`, `Game.SuccWithin`, and
`Game.Indistinguishable`), and establishes complementary parameter-sharpness separations.

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveAddrSchedule`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.AdaptiveORAMSchedule`: adaptive `q`-step Path ORAM schedules
  where each step's logical address or read/write operation may depend arbitrarily on all prior
  leaf accesses and returned logical values.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveORAMRun`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessGameLeft`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessGameRight`: adaptive chosen-operation
  leaf-access-pattern experiments.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessGameLeft`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapAccessGameRight`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapCollisionAdversary`: non-remapping counterpart
  omitting `posMap` resampling and its explicit two-query repeat distinguisher.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.oramStates`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeOverflowDist`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.stashOverflowGame`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflowGame`: single-endpoint and all-time
  `q`-step concrete stash-overflow experiments.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccessDist_eq_uniform`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.adaptiveAccess_indistinguishableWithin`:
  information-theoretic `0`-advantage adaptive access-pattern indistinguishability for arbitrary
  `Within` predicates.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.noRemapCollision_advantage_eq`: exact
  `1 - (2 ^ L)⁻¹` distinguishing advantage when `posMap` remapping is omitted (refuting
  `Game.IndistinguishableWithin` below `1 - (2 ^ L)⁻¹` via
  `Game.IndistinguishableWithin.not_of_lt`).
* `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAM_allTime_stash_overflow_bound`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.stashOverflow_succWithin`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflow_succWithin`: `Game.SuccWithin`
  concrete overflow bounds, including the `(q + 1) * 42 * (3 / 5) ^ R` all-time union bound.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.singleStepOverflowBound_lt_one_iff`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeOverflowBound_lt_one`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.allTimeStashOverflow_indistinguishable_pure_false`:
  non-trivial `< 1` regime thresholds (`8 ≤ R` single-step) and asymptotic `Negligible` recovery
  for polynomial `q` and linearly growing `R`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.card_pathNode`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.pathORAMInvariant_stash_length_ge`,
  `Cslib.Crypto.Protocols.ORAM.PathORAM.not_stashOverflow_succWithin_of_capacity_lt`: structural
  tree-capacity lower bound `N ≤ stash.length + Z * (2 ^ (L + 1) - 1)` and probability-`1`
  overflow refutations witnessing necessity of `Z ≥ 5` (e.g., `Z = 0` with `N ≤ 2 ^ L`) and
  `N ≤ 2 ^ L` (e.g., `Z = 5` with `Z * (2 ^ (L + 1) - 1) + R < N`).

## Scope

* **Access-pattern model**: As documented in `Core` and `PathORAM`, physical transcripts expose
  accessed leaf indices in `Fin q → Fin (2 ^ L)` from a pre-populated `initPathORAMState`; full
  [StefanovEtAl2013] / [StefanovEtAl2018] §3.6 ORAM security also requires encrypted dummy-padded
  buckets and §3.4 lazy empty-tree initialization (tracked in #13384, #5293).
* **Deterministic `Z < 5` vs. probabilistic `1 ≤ Z ≤ 4` witness**: The structural capacity lower
  bound refutes omitting `hZ : 5 ≤ Z` deterministically at `Z = 0` while `N ≤ 2 ^ L` holds (since
  every block is forced into the stash). For `1 ≤ Z ≤ 4` and `N ≤ 2 ^ L`, the `2 ^ (L + 1) - 1`
  tree buckets accommodate all `N` blocks, so showing tight probabilistic tail breakdowns requires
  non-worst-case subtree tail estimation.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3`).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

open scoped NNReal ENNReal BigOperators
open Cslib.Crypto
open Cslib.Probability.PMF

/-! ### Adaptive Access-Pattern Obliviousness -/

/-- Adaptive `q`-step logical-address schedule: step `k` chooses the next block address in `Fin N`
as an arbitrary function of the `k` previously accessed leaves `Fin k.val → Fin (2 ^ L)`. -/
abbrev AdaptiveAddrSchedule (L N q : ℕ) :=
  (k : Fin q) → (Fin k.val → Fin (2 ^ L)) → Fin N

/-- Residual `q`-step adaptive address schedule obtained after observing the first leaf `p₀`. -/
@[expose] def AdaptiveAddrSchedule.tail {L N q : ℕ}
    (sched : AdaptiveAddrSchedule L N (q + 1)) (p₀ : Fin (2 ^ L)) :
    AdaptiveAddrSchedule L N q :=
  fun j ps => sched j.succ (Fin.cons p₀ ps)

/-- Adaptive position-map trace recording accessed leaves and final position map when each step's
logical address depends arbitrarily on prior leaf accesses. -/
@[expose] def adaptivePosMapTrace {L N : ℕ} :
    ∀ {q : ℕ}, AdaptiveAddrSchedule L N q → (Fin N → Fin (2 ^ L)) → (Fin q → Fin (2 ^ L)) →
      PosMapTraceResult L N q
  | 0, _, pm, _ => ⟨Fin.elim0, pm⟩
  | _ + 1, sched, pm, fresh =>
    let a₀ := sched 0 Fin.elim0
    let p₀ := pm a₀
    let rest := adaptivePosMapTrace (sched.tail p₀) (Function.update pm a₀ (fresh 0))
      (fun i => fresh i.succ)
    ⟨Fin.cons p₀ rest.accesses, rest.finalPosMap⟩

/-- Adaptive `q`-step Path ORAM operation schedule: step `k` chooses the next read/write operation
in `ORAMOp N Val` as an arbitrary function of both the `k` previously accessed leaves and the `k`
previously returned logical values. -/
abbrev AdaptiveORAMSchedule (L N q : ℕ) (Val : Type*) :=
  (k : Fin q) → (Fin k.val → Fin (2 ^ L)) → (Fin k.val → Val) → ORAMOp N Val

/-- Residual `q`-step adaptive ORAM schedule obtained after observing leaf `p₀` and `out₀`. -/
@[expose] def AdaptiveORAMSchedule.tail {L N q : ℕ} {Val : Type*}
    (sched : AdaptiveORAMSchedule L N (q + 1) Val) (p₀ : Fin (2 ^ L)) (out₀ : Val) :
    AdaptiveORAMSchedule L N q Val :=
  fun j ps outs => sched j.succ (Fin.cons p₀ ps) (Fin.cons out₀ outs)

/-- Multi-step adaptive execution of `oramStep` where each operation may inspect all prior leaf
accesses and returned logical outputs. -/
@[expose] def adaptiveORAMRun {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ) :
    ∀ {q : ℕ}, PathORAMState L N Val → AdaptiveORAMSchedule L N q Val →
      (Fin q → Fin (2 ^ L)) → RunResult L N q Val
  | 0, st, _, _ => ⟨Fin.elim0, Fin.elim0, st⟩
  | _ + 1, st, sched, fresh =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let p₀ := st.posMap op₀.addr
    let step₀ := oramStep cap st op₀ (fresh 0)
    let rest := adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
      (fun i => fresh i.succ)
    ⟨Fin.cons p₀ rest.accesses, Fin.cons step₀.outVal rest.outputs, rest.finalState⟩

/-- Sequential logical memory evaluation of an adaptive operation schedule conditioned on the
observed leaf-access transcript `ps`. -/
@[expose] def adaptiveEvalMem {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → AdaptiveORAMSchedule L N q Val → (Fin q → Fin (2 ^ L)) →
      EvalResult N q Val
  | 0, mem, _, _ => ⟨Fin.elim0, mem⟩
  | _ + 1, mem, sched, ps =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    let rest := adaptiveEvalMem mem₁ (sched.tail (ps 0) out₀) (fun i => ps i.succ)
    ⟨Fin.cons out₀ rest.outputs, rest.finalMem⟩

/-- Pure address schedule induced by an adaptive ORAM operation schedule and initial logical memory
`mem`, resolving logical return values independently of the ORAM position map or tree state. -/
@[expose] def AdaptiveORAMSchedule.toAddrSchedule {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → AdaptiveORAMSchedule L N q Val → AdaptiveAddrSchedule L N q
  | 0, _, _, k, _ => Fin.elim0 k
  | _ + 1, mem, sched, k, ps =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    match k with
    | ⟨0, _⟩ => op₀.addr
    | ⟨m + 1, hk⟩ =>
      (sched.tail (ps ⟨0, Nat.succ_pos m⟩) out₀).toAddrSchedule mem₁
        ⟨m, Nat.lt_of_succ_lt_succ hk⟩ (fun i => ps ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private lemma toAddrSchedule_tail {L N q : ℕ} {Val : Type*} (mem : Fin N → Val)
    (sched : AdaptiveORAMSchedule L N (q + 1) Val) (p₀ : Fin (2 ^ L)) :
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    (sched.toAddrSchedule mem).tail p₀ = (sched.tail p₀ out₀).toAddrSchedule mem₁ := by
  funext j ps
  rcases j with ⟨j, hj⟩
  rfl

/-- Under `ORAMInvariant`, adaptive Path ORAM execution matches `adaptiveEvalMem` in outputs and
final logical memory, preserves `ORAMInvariant`, and agrees on its leaf-access trace and final
position map with `adaptivePosMapTrace` driven by `sched.toAddrSchedule mem₀`. -/
theorem adaptiveORAMRun_correct_and_posMap {L N q : ℕ} {Val : Type*} [Inhabited Val]
    {cap : Option ℕ} {mem₀ : Fin N → Val} {st₀ : PathORAMState L N Val}
    (hinv : ORAMInvariant cap mem₀ st₀) (sched : AdaptiveORAMSchedule L N q Val)
    (fresh : Fin q → Fin (2 ^ L)) :
    let res := adaptiveORAMRun cap st₀ sched fresh
    let eval := adaptiveEvalMem mem₀ sched res.accesses
    let tr := adaptivePosMapTrace (sched.toAddrSchedule mem₀) st₀.posMap fresh
    res.outputs = eval.outputs ∧
      ORAMInvariant cap eval.finalMem res.finalState ∧
      res.accesses = tr.accesses ∧
      res.finalState.posMap = tr.finalPosMap := by
  induction q generalizing mem₀ st₀ with
  | zero =>
    exact ⟨funext fun i => Fin.elim0 i, hinv, funext fun i => Fin.elim0 i, rfl⟩
  | succ q ih =>
    dsimp only [adaptiveORAMRun]
    set op₀ := sched 0 Fin.elim0 Fin.elim0
    set p₀ := st₀.posMap op₀.addr
    obtain ⟨hout₀, hinv₁, _⟩ := oramStep_invariant_preserved hinv op₀ (fresh 0)
    set step₀ := oramStep cap st₀ op₀ (fresh 0)
    set mem₁ := Function.update mem₀ op₀.addr (op₀.writeVal.getD (mem₀ op₀.addr))
    obtain ⟨houts, hinvF, hacc, hpm⟩ :=
      ih hinv₁ (sched.tail p₀ step₀.outVal) (fun i => fresh i.succ)
    have hp₀_addr : op₀.addr = (sched.toAddrSchedule mem₀) 0 Fin.elim0 := rfl
    have hstep_pm : step₀.state.posMap = Function.update st₀.posMap op₀.addr (fresh 0) := rfl
    have hout_eq : step₀.outVal = mem₀ op₀.addr := hout₀
    have htail_addr :
        (sched.tail p₀ step₀.outVal).toAddrSchedule mem₁ =
          (sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr) := by
      rw [hout_eq]
      exact (toAddrSchedule_tail mem₀ sched p₀).symm
    have hacc' : (adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
        (fun i => fresh i.succ)).accesses =
        (adaptivePosMapTrace ((sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr))
          (Function.update st₀.posMap op₀.addr (fresh 0)) (fun i => fresh i.succ)).accesses := by
      simpa [hstep_pm, htail_addr] using hacc
    have hpm' : (adaptiveORAMRun cap step₀.state (sched.tail p₀ step₀.outVal)
        (fun i => fresh i.succ)).finalState.posMap =
        (adaptivePosMapTrace ((sched.toAddrSchedule mem₀).tail (st₀.posMap op₀.addr))
          (Function.update st₀.posMap op₀.addr (fresh 0))
          (fun i => fresh i.succ)).finalPosMap := by
      simpa [hstep_pm, htail_addr] using hpm
    refine ⟨?_, ?_, ?_, hpm'⟩
    · funext k
      cases k using Fin.cases with
      | zero => simp [adaptiveEvalMem, hout_eq, op₀]
      | succ j => simpa [adaptiveEvalMem, hout_eq] using congrFun houts j
    · simpa [adaptiveEvalMem, Fin.cons_zero, Fin.cons_succ, hout_eq] using hinvF
    · funext k
      cases k using Fin.cases with
      | zero => simp [adaptivePosMapTrace, p₀, ← hp₀_addr]
      | succ j => simpa [adaptivePosMapTrace, ← hp₀_addr] using congrFun hacc' j

private def stepPosMapEquiv (L N : ℕ) (a : Fin N) :
    (Fin N → Fin (2 ^ L)) × Fin (2 ^ L) ≃ Fin (2 ^ L) × (Fin N → Fin (2 ^ L)) where
  toFun p := (p.1 a, Function.update p.1 a p.2)
  invFun q := (Function.update q.2 a q.1, q.2 a)
  left_inv p := Prod.ext (funext fun x => by by_cases hx : x = a <;> simp [hx]) (by simp)
  right_inv q := Prod.ext (by simp) (funext fun x => by by_cases hx : x = a <;> simp [hx])

/-- Under a uniform initial position map and independent uniform fresh leaves, the joint law of
`adaptivePosMapTrace sched pm₀ fresh` is independent uniform leaf accesses paired with a uniform
final position map, generalizing `posMapTrace_pmf_eq` to arbitrary adaptive address schedules. -/
theorem adaptivePosMapTrace_pmf_eq {L N q : ℕ} (sched : AdaptiveAddrSchedule L N q) :
    (do
      let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
      let fresh ← uniformOfFintype (Fin q → Fin (2 ^ L))
      pure (adaptivePosMapTrace sched pm₀ fresh)) =
    (do
      let ps ← uniformOfFintype (Fin q → Fin (2 ^ L))
      let pm ← uniformOfFintype (Fin N → Fin (2 ^ L))
      pure (PosMapTraceResult.mk ps pm)) := by
  induction q with
  | zero =>
    have h0 : uniformOfFintype (Fin 0 → Fin (2 ^ L)) = PMF.pure Fin.elim0 :=
      PMF.ext fun f => by
        rw [Subsingleton.elim f Fin.elim0, uniformOfFintype_apply, PMF.pure_apply]
        simp
    simp only [adaptivePosMapTrace, h0, PMF.pure_bind, Bind.bind, Pure.pure]
  | succ q ih =>
    have hsplit : ∀ {β : Type} (g : (Fin (q + 1) → Fin (2 ^ L)) → PMF β),
        (uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))).bind g =
          (uniformOfFintype (Fin (2 ^ L))).bind fun v₀ =>
            (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun vr =>
              g (Fin.cons v₀ vr) := fun g => by
      relabel_uniform (Fin.consEquiv (fun _ : Fin (q + 1) => Fin (2 ^ L))).symm
      exact congrArg g
        ((Fin.consEquiv (fun _ : Fin (q + 1) => Fin (2 ^ L))).apply_symm_apply _).symm
    calc (do
            let pm₀ ← uniformOfFintype (Fin N → Fin (2 ^ L))
            let fresh ← uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))
            pure (adaptivePosMapTrace sched pm₀ fresh))
        = (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
            (uniformOfFintype (Fin (2 ^ L))).bind fun f₀ =>
              (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
                let a₀ := sched 0 Fin.elim0
                let r := adaptivePosMapTrace (sched.tail (pm₀ a₀))
                  (Function.update pm₀ a₀ f₀) vr
                PosMapTraceResult.mk (Fin.cons (pm₀ a₀) r.accesses) r.finalPosMap := by
          congr 1
          funext pm₀
          change (uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))).bind _ = _
          rw [hsplit]
          simp only [PMF.map, Function.comp_def, Fin.cons_zero, Fin.cons_succ, adaptivePosMapTrace]
          rfl
      _ = (uniformOfFintype (Fin (2 ^ L))).bind fun p₀ =>
            (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₁ =>
              (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun vr =>
                let r := adaptivePosMapTrace (sched.tail p₀) pm₁ vr
                PosMapTraceResult.mk (Fin.cons p₀ r.accesses) r.finalPosMap := by
          relabel_uniform (stepPosMapEquiv L N (sched 0 Fin.elim0))
      _ = (uniformOfFintype (Fin (2 ^ L))).bind fun p₀ =>
            (uniformOfFintype (Fin q → Fin (2 ^ L))).bind fun ps =>
              (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm =>
                PosMapTraceResult.mk (Fin.cons p₀ ps) pm := by
          congr 1
          funext p₀
          have ih' := congrArg
            (PMF.map fun r : PosMapTraceResult L N q =>
              PosMapTraceResult.mk (Fin.cons p₀ r.accesses) r.finalPosMap)
            (ih (sched.tail p₀))
          simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def] using ih'
      _ = (do
            let ps ← uniformOfFintype (Fin (q + 1) → Fin (2 ^ L))
            let pm ← uniformOfFintype (Fin N → Fin (2 ^ L))
            pure (PosMapTraceResult.mk ps pm)) := by
          symm
          exact hsplit _

/-- Adaptive leaf-access-pattern distribution generated by `Z`-Path ORAM starting from
`initPathORAMState Z pm₀ mem₀` with uniform initial position map and independent uniform fresh
leaves. -/
@[expose] noncomputable def adaptiveAccessDist {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    PMF (Fin q → Fin (2 ^ L)) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      (adaptiveORAMRun (some Z) (initPathORAMState Z pm₀ mem₀) sched fresh).accesses

/-- Starting from `initPathORAMState Z pm₀ mem₀`, the physical leaf-access transcript of any
adaptive `q`-step Path ORAM operation schedule is distributed uniformly on `Fin q → Fin (2 ^ L)`,
independent of `mem₀`, `Z`, and `sched`. -/
theorem adaptiveAccessDist_eq_uniform {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    adaptiveAccessDist Z mem₀ sched = uniformOfFintype (Fin q → Fin (2 ^ L)) := by
  have h1 : ∀ pm₀ fresh,
      (adaptiveORAMRun (some Z) (initPathORAMState Z pm₀ mem₀) sched fresh).accesses =
        (adaptivePosMapTrace (sched.toAddrSchedule mem₀) pm₀ fresh).accesses := fun pm₀ fresh =>
    (adaptiveORAMRun_correct_and_posMap (initPathORAMState_invariant Z pm₀ mem₀) sched fresh).2.2.1
  have h2 := congrArg (PMF.map PosMapTraceResult.accesses)
    (adaptivePosMapTrace_pmf_eq (sched.toAddrSchedule mem₀))
  dsimp only [adaptiveAccessDist]
  simp only [h1]
  simpa [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.bind_const] using h2

/-- Chosen-operation adaptive access-pattern adversary for depth-`L`, `N`-block `Z`-Path ORAM over
`q` steps: specifies two initial logical memories, two adaptive operation schedules, and a
randomized Boolean distinguisher on the `q`-step physical leaf-access trace. -/
structure AdaptiveAccessAdversary (L N q : ℕ) (Val : Type*) where
  /-- Initial logical memory in the left world. -/
  mem₀ : Fin N → Val
  /-- Initial logical memory in the right world. -/
  mem₁ : Fin N → Val
  /-- Adaptive `q`-step operation schedule in the left world. -/
  sched₀ : AdaptiveORAMSchedule L N q Val
  /-- Adaptive `q`-step operation schedule in the right world. -/
  sched₁ : AdaptiveORAMSchedule L N q Val
  /-- Randomized distinguisher applied to the `q`-step physical leaf-access sequence. -/
  distinguish : ℕ → (Fin q → Fin (2 ^ L)) → Game

/-- Left adaptive access-pattern obliviousness game for `Z`-Path ORAM. -/
@[expose] noncomputable def adaptiveAccessGameLeft {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (adaptiveAccessDist Z adv.mem₀ adv.sched₀).bind (adv.distinguish n)

/-- Right adaptive access-pattern obliviousness game for `Z`-Path ORAM. -/
@[expose] noncomputable def adaptiveAccessGameRight {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (adaptiveAccessDist Z adv.mem₁ adv.sched₁).bind (adv.distinguish n)

/-- **Concrete adaptive access-pattern obliviousness**: `adaptiveAccessGameLeft` and
`adaptiveAccessGameRight` are identically distributed for every adversary, yielding `0`
distinguishing error under any `Within` predicate. -/
theorem adaptiveAccess_indistinguishableWithin {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → AdaptiveAccessAdversary L N q Val → Prop} :
    Game.IndistinguishableWithin (adaptiveAccessGameLeft (L := L) (N := N) (q := q) Z)
      (adaptiveAccessGameRight (L := L) (N := N) (q := q) Z) Within (fun _ _ => 0) := by
  intro n r adv _
  simp [adaptiveAccessGameLeft, adaptiveAccessGameRight, adaptiveAccessDist_eq_uniform]

/-- **Asymptotic adaptive access-pattern obliviousness**: exact `0`-error indistinguishability
recovers `Game.Indistinguishable` for any admissibility class. -/
theorem adaptiveAccess_indistinguishable {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (Admissible : AdaptiveAccessAdversary L N q Val → Prop) :
    Game.Indistinguishable (adaptiveAccessGameLeft (L := L) (N := N) (q := q) Z)
      (adaptiveAccessGameRight (L := L) (N := N) (q := q) Z) Admissible := by
  intro adv _
  have hadv : (fun n => Game.advantage (adaptiveAccessGameLeft Z adv n)
      (adaptiveAccessGameRight Z adv n)) = fun _ => 0 := by
    funext n
    simp [adaptiveAccessGameLeft, adaptiveAccessGameRight, adaptiveAccessDist_eq_uniform]
  rw [hadv]
  exact negligible_zero

/-! ### Non-Remapping Sharpness Separation -/

/-- Broken leaf-access trace that omits `posMap` remapping, repeatedly returning `pm₀ op.addr`
while advancing logical memory sequentially. -/
@[expose] def noRemapAdaptiveTrace {L N : ℕ} {Val : Type*} :
    ∀ {q : ℕ}, (Fin N → Val) → (Fin N → Fin (2 ^ L)) →
      AdaptiveORAMSchedule L N q Val → (Fin q → Fin (2 ^ L))
  | 0, _, _, _ => Fin.elim0
  | _ + 1, mem, pm₀, sched =>
    let op₀ := sched 0 Fin.elim0 Fin.elim0
    let p₀ := pm₀ op₀.addr
    let out₀ := mem op₀.addr
    let mem₁ := Function.update mem op₀.addr (op₀.writeVal.getD out₀)
    Fin.cons p₀ (noRemapAdaptiveTrace mem₁ pm₀ (sched.tail p₀ out₀))

/-- Physical leaf-access distribution when `posMap` remapping is omitted. -/
@[expose] noncomputable def noRemapAccessDist {L N q : ℕ} {Val : Type*}
    (mem₀ : Fin N → Val) (sched : AdaptiveORAMSchedule L N q Val) :
    PMF (Fin q → Fin (2 ^ L)) :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).map fun pm₀ => noRemapAdaptiveTrace mem₀ pm₀ sched

/-- Left obliviousness game for the non-remapping ORAM baseline. -/
@[expose] noncomputable def noRemapAccessGameLeft {L N q : ℕ} {Val : Type*}
    (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (noRemapAccessDist adv.mem₀ adv.sched₀).bind (adv.distinguish n)

/-- Right obliviousness game for the non-remapping ORAM baseline. -/
@[expose] noncomputable def noRemapAccessGameRight {L N q : ℕ} {Val : Type*}
    (adv : AdaptiveAccessAdversary L N q Val) (n : ℕ) : Game :=
  (noRemapAccessDist adv.mem₁ adv.sched₁).bind (adv.distinguish n)

/-- Explicit two-read collision adversary distinguishing non-remapping ORAM: reads address `0`
twice in the left world (`sched₀`) and distinct addresses `0, 1` in the right world (`sched₁`),
then tests whether both physical leaf indices coincide. -/
@[expose] noncomputable def noRemapCollisionAdversary (L : ℕ) {N : ℕ} {Val : Type*}
    [Inhabited Val] (hN : 2 ≤ N) : AdaptiveAccessAdversary L N 2 Val where
  mem₀ := fun _ => default
  mem₁ := fun _ => default
  sched₀ := fun _ _ _ => ⟨⟨0, by omega⟩, none⟩
  sched₁ := fun k _ _ => ⟨if k.val = 0 then ⟨0, by omega⟩ else ⟨1, hN⟩, none⟩
  distinguish := fun _ ps => PMF.pure (decide (ps 0 = ps 1))

private lemma noRemapCollision_left_eq_pure_true {L N : ℕ} {Val : Type*} [Inhabited Val]
    (hN : 2 ≤ N) (n : ℕ) :
    noRemapAccessGameLeft (noRemapCollisionAdversary L hN (Val := Val)) n = PMF.pure true := by
  have hconst : (fun pm₀ : Fin N → Fin (2 ^ L) =>
      (noRemapCollisionAdversary L hN (Val := Val)).distinguish n
        (noRemapAdaptiveTrace (noRemapCollisionAdversary L hN (Val := Val)).mem₀ pm₀
          (noRemapCollisionAdversary L hN (Val := Val)).sched₀)) =
      fun _ => PMF.pure true :=
    funext fun pm₀ => by
      simp [noRemapCollisionAdversary, noRemapAdaptiveTrace, AdaptiveORAMSchedule.tail]
  rw [noRemapAccessGameLeft, noRemapAccessDist, PMF.bind_map]
  dsimp only [Function.comp_def]
  rw [hconst, PMF.bind_const]

private lemma uniformOfFintype_two_eq_apply {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] :
    ((uniformOfFintype (Fin 2 → α)).bind fun f => PMF.pure (decide (f 0 = f 1))) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  let e : (Fin 2 → α) ≃ α × α :=
    ⟨fun f => (f 0, f 1), fun p => ![p.1, p.2],
      fun f => funext fun i => by fin_cases i <;> rfl, fun _ => rfl⟩
  have hsplit : (uniformOfFintype (Fin 2 → α)).bind (fun f => PMF.pure (decide (f 0 = f 1))) =
      (uniformOfFintype α).bind fun x =>
        (uniformOfFintype α).map fun y => decide (x = y) := by
    relabel_uniform e
  rw [hsplit, PMF.bind_apply]
  have hfiber : ∀ x : α, ((uniformOfFintype α).map fun y => decide (x = y)) true =
      (Fintype.card α : ℝ≥0∞)⁻¹ := fun x => by
    rw [PMF.map_apply, tsum_eq_single x]
    · simp [uniformOfFintype_apply]
    · intro y hy
      have hne : x ≠ y := Ne.symm hy
      simp [hne]
  simp_rw [hfiber, ENNReal.tsum_mul_right, _root_.PMF.tsum_coe, one_mul]

/-- The explicit non-remapping distinguisher `noRemapCollisionAdversary` achieves exact
advantage `1 - (2 ^ L : ℝ≥0)⁻¹`. -/
theorem noRemapCollision_advantage_eq {L N : ℕ} {Val : Type*} [Inhabited Val]
    (hN : 2 ≤ N) (n : ℕ) :
    Game.advantage (noRemapAccessGameLeft (noRemapCollisionAdversary L hN (Val := Val)) n)
      (noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n) =
      1 - (2 ^ L : ℝ≥0)⁻¹ := by
  have hl : Game.succProbability
      (noRemapAccessGameLeft (noRemapCollisionAdversary L hN (Val := Val)) n) = 1 := by
    rw [noRemapCollision_left_eq_pure_true, Game.succProbability, PMF.pure_apply]
    simp
  let a₀ : Fin N := ⟨0, by omega⟩
  let a₁ : Fin N := ⟨1, hN⟩
  let emb : Fin 2 ↪ Fin N := ⟨fun i => if i = 0 then a₀ else a₁, fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [a₀, a₁]⟩
  have hr_dist : noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n =
      (uniformOfFintype (Fin 2 → Fin (2 ^ L))).bind fun f => PMF.pure (decide (f 0 = f 1)) := by
    have hmap : noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n =
        ((uniformOfFintype (Fin N → Fin (2 ^ L))).map (fun pm₀ (i : Fin 2) => pm₀ (emb i))).bind
          fun f => PMF.pure (decide (f 0 = f 1)) := by
      rw [noRemapAccessGameRight, noRemapAccessDist]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def,
        noRemapCollisionAdversary, noRemapAdaptiveTrace, Fin.cons_zero]
      rfl
    rw [hmap, uniformOfFintype_pi_map_comp_embedding emb]
  have hr : Game.succProbability
      (noRemapAccessGameRight (noRemapCollisionAdversary L hN (Val := Val)) n) =
      (2 ^ L : ℝ≥0)⁻¹ := by
    have hcard : ((2 ^ L : ℕ) : ℝ≥0∞).toNNReal = (2 ^ L : ℝ≥0) := by
      rw [ENNReal.toNNReal_natCast]
      norm_cast
    rw [Game.succProbability, hr_dist, uniformOfFintype_two_eq_apply, Fintype.card_fin,
      ENNReal.toNNReal_inv, hcard]
  have hle : (2 ^ L : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow L 2 (by decide))
  rw [Game.advantage, NNReal.nnDist_eq, hl, hr, tsub_eq_zero_of_le hle,
    max_eq_left (show (0 : ℝ≥0) ≤ 1 - (2 ^ L : ℝ≥0)⁻¹ from bot_le)]

/-! ### Multi-Step Stash Overflow Bounds (`Game.SuccWithin`) and Regime Checks -/

private def takeOps {N q : ℕ} {Val : Type*} (ops : Fin q → ORAMOp N Val) {k : ℕ}
    (hk : k ≤ q) : Fin k → ORAMOp N Val :=
  fun i => ops (Fin.castLE hk i)

private def takeFresh {L q : ℕ} (fresh : Fin q → Fin (2 ^ L)) {k : ℕ}
    (hk : k ≤ q) : Fin k → Fin (2 ^ L) :=
  fun i => fresh (Fin.castLE hk i)

/-- Trajectory of all `q + 1` Path ORAM states visited during a `q`-step execution (`0` is the
initial state `st₀`, and step `k + 1` applies `oramStep` on `ops k` and `fresh k`). -/
@[expose] def oramStates {L N : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ) :
    ∀ {q : ℕ}, PathORAMState L N Val → (Fin q → ORAMOp N Val) → (Fin q → Fin (2 ^ L)) →
      Fin (q + 1) → PathORAMState L N Val
  | 0, st, _, _, _ => st
  | _ + 1, st, ops, fresh, k =>
    Fin.cases st (fun j =>
      oramStates cap (oramStep cap st (ops 0) (fresh 0)).state
        (fun i => ops i.succ) (fun i => fresh i.succ) j) k

private lemma oramStates_zero {L N q : ℕ} {Val : Type*} [Inhabited Val] (cap : Option ℕ)
    (st₀ : PathORAMState L N Val) (ops : Fin q → ORAMOp N Val) (fresh : Fin q → Fin (2 ^ L)) :
    oramStates cap st₀ ops fresh 0 = st₀ := by
  cases q <;> rfl

private lemma oramStates_eq_oramRun_take {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (cap : Option ℕ) (st₀ : PathORAMState L N Val) (ops : Fin q → ORAMOp N Val)
    (fresh : Fin q → Fin (2 ^ L)) {k : ℕ} (hk : k ≤ q) :
    oramStates cap st₀ ops fresh ⟨k, Nat.lt_succ_of_le hk⟩ =
      (oramRun cap st₀ (takeOps ops hk) (takeFresh fresh hk)).finalState := by
  induction k generalizing q st₀ with
  | zero =>
    cases q with
    | zero => rfl
    | succ q => rfl
  | succ k ih =>
    cases q with
    | zero => omega
    | succ q =>
      have hk' : k ≤ q := Nat.le_of_succ_le_succ hk
      change oramStates cap (oramStep cap st₀ (ops 0) (fresh 0)).state
        (fun i => ops i.succ) (fun i => fresh i.succ) ⟨k, Nat.lt_succ_of_le hk'⟩ =
        (oramRun cap (oramStep cap st₀ (ops 0) (fresh 0)).state
          (fun i => takeOps ops hk i.succ) (fun i => takeFresh fresh hk i.succ)).finalState
      rw [ih _ _ _ hk']
      congr 1

/-- Boolean experiment outputting `true` iff at least one intermediate state among steps `0, …, q`
of `Z`-Path ORAM has stash length strictly exceeding `R`. -/
@[expose] noncomputable def allTimeOverflowDist {L N q : ℕ} {Val : Type*} [Inhabited Val]
    (Z : ℕ) (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) (R : ℕ) : Game :=
  (uniformOfFintype (Fin N → Fin (2 ^ L))).bind fun pm₀ =>
    (uniformOfFintype (Fin q → Fin (2 ^ L))).map fun fresh =>
      decide (∃ k : Fin (q + 1),
        (oramStates (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh k).stash.length > R)

/-- **All-time stash-overflow union bound**: for `N ≤ 2 ^ L` and `5 ≤ Z`, the probability that any
state across steps `0, …, q` exceeds stash threshold `R` is at most `(q + 1) * 42 * (3 / 5) ^ R`. -/
theorem pathORAM_allTime_stash_overflow_bound {L N Z q : ℕ} {Val : Type*} [Inhabited Val]
    (hN : N ≤ 2 ^ L) (hZ : 5 ≤ Z) (mem₀ : Fin N → Val)
    (ops : Fin q → ORAMOp N Val) (R : ℕ) :
    ((allTimeOverflowDist (L := L) Z mem₀ ops R).toOuterMeasure {true}).toReal ≤
      ((q : ℝ) + 1) * (42 * (3 / 5 : ℝ) ^ R) := by
  classical
  let μ := uniformOfFintype ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L)))
  let B : Fin (q + 1) → Set ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L))) := fun k =>
    {pair | (oramStates (some Z) (initPathORAMState Z pair.1 mem₀) ops pair.2 k).stash.length > R}
  let E : Set ((Fin N → Fin (2 ^ L)) × (Fin q → Fin (2 ^ L))) := ⋃ k, B k
  have hev : (allTimeOverflowDist (L := L) Z mem₀ ops R).toOuterMeasure {true} =
      μ.toOuterMeasure E := by
    have hmap : allTimeOverflowDist (L := L) Z mem₀ ops R =
        μ.map (fun pair => decide (pair ∈ E)) := by
      dsimp only [allTimeOverflowDist, μ]
      rw [uniformOfFintype_bind_map]
      congr 1
      funext pair
      simp [E, B]
    rw [hmap, PMF.toOuterMeasure_map_apply]
    congr 1
    ext pair
    simp
  have hBk : ∀ k ∈ (Finset.univ : Finset (Fin (q + 1))),
      (μ.toOuterMeasure (B k)).toReal ≤ 42 * (3 / 5 : ℝ) ^ R := fun k _ => by
    have hk : k.val ≤ q := Nat.le_of_lt_succ k.isLt
    have hpush : μ.map (fun pair => oramStates (some Z) (initPathORAMState Z pair.1 mem₀)
        ops pair.2 k) = pathORAMRunDist (L := L) Z mem₀ (takeOps ops hk) := by
      dsimp only [μ, pathORAMRunDist]
      rw [← uniformOfFintype_bind_map (fun pm₀ fresh =>
        oramStates (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh k)]
      congr 1
      funext pm₀
      rw [← uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb hk), PMF.map_comp]
      congr 1
      funext fresh
      exact oramStates_eq_oramRun_take (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh hk
    rw [show B k = (fun pair => oramStates (some Z) (initPathORAMState Z pair.1 mem₀)
        ops pair.2 k) ⁻¹' {st | st.stash.length > R} from rfl,
      ← PMF.toOuterMeasure_map_apply, hpush]
    exact pathORAM_stash_overflow_bound hN hZ mem₀ (takeOps ops hk) R
  rw [hev]
  have hunion := toOuterMeasure_toReal_le_card_mul μ (Finset.univ : Finset (Fin (q + 1))) B
    (E := E) (fun x hx => by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      exact ⟨k, Finset.mem_univ k, hk⟩) hBk
  simpa [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hunion

/-- Adversary/workload family choosing initial memory and `q n`-step operations at security
parameter `n`. -/
structure StashOverflowInstance (L N q : ℕ → ℕ) (Val : Type*) where
  /-- Initial logical memory at security parameter `n`. -/
  mem₀ : (n : ℕ) → Fin (N n) → Val
  /-- Sequence of `q n` read/write operations at security parameter `n`. -/
  ops : (n : ℕ) → Fin (q n) → ORAMOp (N n) Val

/-- Single-endpoint stash-overflow experiment at security parameter `n`. -/
@[expose] noncomputable def stashOverflowGame {L N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Z R : ℕ → ℕ) (inst : StashOverflowInstance L N q Val) (n : ℕ) : Game :=
  (pathORAMRunDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n)).map fun st =>
    decide (st.stash.length > R n)

/-- All-time `q n`-step stash-overflow experiment at security parameter `n`. -/
@[expose] noncomputable def allTimeStashOverflowGame {L N q : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (Z R : ℕ → ℕ) (inst : StashOverflowInstance L N q Val) (n : ℕ) : Game :=
  allTimeOverflowDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **Single-endpoint concrete `Game.SuccWithin` bound**: for `N n ≤ 2 ^ L n` and `5 ≤ Z n`,
endpoint stash overflow succeeds with probability at most `42 * (3 / 5 : ℝ≥0) ^ R n` under any
`Within` predicate. -/
theorem stashOverflow_succWithin {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → StashOverflowInstance L N q Val → Prop}
    (hN : ∀ n, N n ≤ 2 ^ L n) (hZ : ∀ n, 5 ≤ Z n) :
    Game.SuccWithin (stashOverflowGame Z R) Within
      (fun n _ => (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R n) := by
  intro n _ inst _
  rw [← NNReal.coe_le_coe]
  have hreal : (Game.succProbability (stashOverflowGame Z R inst n) : ℝ) =
      ((pathORAMRunDist (L := L n) (Z n) (inst.mem₀ n) (inst.ops n)).toOuterMeasure
        {st | st.stash.length > R n}).toReal := by
    have hpre : (fun st : PathORAMState (L n) (N n) Val => decide (st.stash.length > R n)) ⁻¹'
        {true} = {st | st.stash.length > R n} := by
      ext st
      simp
    rw [Game.coe_succProbability, stashOverflowGame, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, hpre]
  rw [hreal]
  simpa using pathORAM_stash_overflow_bound (hN n) (hZ n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **All-time concrete `Game.SuccWithin` union bound**: for `N n ≤ 2 ^ L n` and `5 ≤ Z n`, the
probability of overflowing `R n` at any step `0, …, q n` is at most
`(q n + 1) * 42 * (3 / 5 : ℝ≥0) ^ R n` under any `Within` predicate. -/
theorem allTimeStashOverflow_succWithin {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    {Resource : Type*} {Within : ℕ → Resource → StashOverflowInstance L N q Val → Prop}
    (hN : ∀ n, N n ≤ 2 ^ L n) (hZ : ∀ n, 5 ≤ Z n) :
    Game.SuccWithin (allTimeStashOverflowGame Z R) Within
      (fun n _ => ((q n + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R n)) := by
  intro n _ inst _
  rw [← NNReal.coe_le_coe, Game.coe_succProbability, allTimeStashOverflowGame,
    ← PMF.toOuterMeasure_apply_singleton]
  simpa using pathORAM_allTime_stash_overflow_bound (hN n) (hZ n) (inst.mem₀ n) (inst.ops n) (R n)

/-- **Single-step `< 1` regime threshold**: `42 * (3 / 5 : ℝ≥0) ^ R < 1 ↔ 8 ≤ R`. -/
theorem singleStepOverflowBound_lt_one_iff (R : ℕ) :
    (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R < 1 ↔ 8 ≤ R := by
  constructor
  · intro hlt
    by_contra hnot
    have hR7 : R ≤ 7 := by omega
    have hpow : (3 / 5 : ℝ≥0) ^ 7 ≤ (3 / 5 : ℝ≥0) ^ R := by
      have : ((3 / 5 : ℝ) ^ 7 : ℝ) ≤ (3 / 5 : ℝ) ^ R :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hR7
      exact_mod_cast this
    have h7 : (1 : ℝ≥0) < (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 7 := by norm_num
    exact not_lt_of_ge (h7.le.trans (by gcongr)) hlt
  · intro hR8
    have hpow : (3 / 5 : ℝ≥0) ^ R ≤ (3 / 5 : ℝ≥0) ^ 8 := by
      have : ((3 / 5 : ℝ) ^ R : ℝ) ≤ (3 / 5 : ℝ) ^ 8 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hR8
      exact_mod_cast this
    have h8 : (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 8 < 1 := by norm_num
    exact (show (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R ≤ 42 * (3 / 5 : ℝ≥0) ^ 8 by gcongr).trans_lt h8

/-- **All-time `< 1` regime condition**: the `q`-step union bound is non-trivial (`< 1`) whenever
`(q + 1) * 42 * 3 ^ R < 5 ^ R`. -/
theorem allTimeOverflowBound_lt_one {q R : ℕ} (h : (q + 1) * 42 * 3 ^ R < 5 ^ R) :
    ((q + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R) < 1 := by
  have hreal : (((q + 1 : ℕ) : ℝ) * (42 * (3 / 5 : ℝ) ^ R)) < 1 := by
    rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast h
  exact_mod_cast hreal

/-- If `q` is polynomially bounded and `R n` grows at least linearly in `n`
(`∃ c > 0, ∀ᶠ n, n ≤ c * R n`), the all-time overflow bound `(q n + 1) * 42 * (3 / 5) ^ R n` is
`Negligible`. -/
theorem negligible_allTimeStashOverflowBound {q R : ℕ → ℕ} (hq : PolynomiallyBounded q)
    (hR : ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in Filter.atTop, n ≤ c * R n) :
    Negligible (fun n => ((q n + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ R n)) := by
  rcases hR with ⟨c, hc, hlin⟩
  have hgeom : Negligible (fun m => (3 / 5 : ℝ≥0) ^ m) :=
    negligible_geometric (by norm_num : (3 / 5 : ℝ≥0) < 1)
  have htend : Filter.Tendsto R Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hlin, Filter.eventually_ge_atTop (c * B + 1)] with n hn hge
    nlinarith
  have hdecay : Negligible (fun n => (3 / 5 : ℝ≥0) ^ R n) :=
    hgeom.comp_of_polynomial_bound htend (by fun_prop) hlin
  have hpoly : PolynomiallyBounded (fun n => (q n + 1) * 42) := by fun_prop
  convert hdecay.polynomiallyBounded_mul hpoly using 1
  funext n
  push_cast
  ring

/-- **Concrete-to-asymptotic stash-overflow recovery**: for polynomial workloads `q n`, linear
stash bounds `R n`, `N n ≤ 2 ^ L n`, and `5 ≤ Z n`, all-time stash overflow is
`Game.Indistinguishable` from `PMF.pure false` for any adversary admissibility class. -/
theorem allTimeStashOverflow_indistinguishable_pure_false
    {L N Z q R : ℕ → ℕ} {Val : Type*} [Inhabited Val]
    (hN : ∀ n, N n ≤ 2 ^ L n) (hZ : ∀ n, 5 ≤ Z n)
    (hq : PolynomiallyBounded q)
    (hR : ∃ c : ℕ, 0 < c ∧ ∀ᶠ n in Filter.atTop, n ≤ c * R n)
    (Admissible : StashOverflowInstance L N q Val → Prop) :
    Game.Indistinguishable
      (allTimeStashOverflowGame (L := L) (N := N) Z (q := q) R)
      (fun _ _ => PMF.pure false) Admissible :=
  (allTimeStashOverflow_succWithin (L := L) (N := N) (Z := Z) (q := q) (R := R)
    (Resource := Unit) (Within := fun _ _ _ => True) hN hZ).indistinguishable_pure_false
      (fun _ => True) (fun _ _ => ⟨fun _ => (), trivial, fun _ => trivial⟩)
      fun _ _ => negligible_allTimeStashOverflowBound hq hR

/-! ### Tree Capacity Lower Bound and Parameter Sharpness -/

/-- Exact node count of the depth-`L` full binary tree: `2 ^ (L + 1) - 1`. -/
theorem card_pathNode (L : ℕ) : Fintype.card (PathNode L) = 2 ^ (L + 1) - 1 := by
  let e : PathNode L ≃ Σ ℓ : Fin (L + 1), Fin (2 ^ ℓ.val) :=
    ⟨fun v => ⟨v.level, v.index⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpow : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ 2 (by decide)
    rw [pow_succ _ (L + 1)]
    omega

/-- **Structural capacity invariant**: under `PathORAMInvariant Z mem st`, all `N` logical blocks
are partitioned between `st.stash` and the `2 ^ (L + 1) - 1` capacity-`Z` tree buckets, forcing
`N ≤ st.stash.length + Z * (2 ^ (L + 1) - 1)`. -/
theorem pathORAMInvariant_stash_length_ge {L N Z : ℕ} {Val : Type*} {mem : Fin N → Val}
    {st : PathORAMState L N Val} (hinv : PathORAMInvariant Z mem st) :
    N ≤ st.stash.length + Z * (2 ^ (L + 1) - 1) := by
  have hsum_eq : st.stash.length + ∑ v : PathNode L, (st.tree v).length = N := by
    rw [length_eq_sum_countP]
    simp_rw [length_eq_sum_countP]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    simp_rw [hinv.count_eq_one]
    simp
  have htree_le : ∑ v : PathNode L, (st.tree v).length ≤ Z * (2 ^ (L + 1) - 1) := by
    calc ∑ v : PathNode L, (st.tree v).length
        ≤ ∑ _ : PathNode L, Z := Finset.sum_le_sum fun v _ => hinv.bucket_le Z rfl v
      _ = Fintype.card (PathNode L) * Z := by simp
      _ = Z * (2 ^ (L + 1) - 1) := by rw [card_pathNode, mul_comm]
  omega

/-- Whenever total tree capacity `Z * (2 ^ (L + 1) - 1)` leaves strictly more than `R` excess blocks
from `N`, `pathORAMRunDist` overflows threshold `R` with probability `1`. -/
theorem pathORAMRunDist_stash_overflow_eq_one_of_capacity_lt {L N Z q R : ℕ} {Val : Type*}
    [Inhabited Val] (hcap : Z * (2 ^ (L + 1) - 1) + R < N)
    (mem₀ : Fin N → Val) (ops : Fin q → ORAMOp N Val) :
    (pathORAMRunDist (L := L) Z mem₀ ops).toOuterMeasure {st | st.stash.length > R} = 1 := by
  have hgt : ∀ (pm₀ : Fin N → Fin (2 ^ L)) (fresh : Fin q → Fin (2 ^ L)),
      (oramRun (some Z) (initPathORAMState Z pm₀ mem₀)
        ops fresh).finalState.stash.length > R := by
    intro pm₀ fresh
    have hinv := (pathORAM_correct (initPathORAMState_invariant Z pm₀ mem₀) ops fresh).2
    have hge := pathORAMInvariant_stash_length_ge hinv
    omega
  have hdec : (pathORAMRunDist (L := L) Z mem₀ ops).map (fun st => decide (st.stash.length > R)) =
      PMF.pure true := by
    dsimp only [pathORAMRunDist]
    rw [PMF.map_bind]
    have hinner : ∀ pm₀ : Fin N → Fin (2 ^ L),
        ((uniformOfFintype (Fin q → Fin (2 ^ L))).map
          (fun fresh => decide ((oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops
            fresh).finalState.stash.length > R))) = PMF.pure true := fun pm₀ => by
      have hc : (fun fresh : Fin q → Fin (2 ^ L) =>
          decide ((oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops
            fresh).finalState.stash.length > R)) = Function.const _ true :=
        funext fun fresh => decide_eq_true (hgt pm₀ fresh)
      rw [hc, PMF.map_const]
    have houter : (fun pm₀ : Fin N → Fin (2 ^ L) =>
        PMF.map (fun st : PathORAMState L N Val => decide (st.stash.length > R))
          (PMF.map (fun fresh =>
            (oramRun (some Z) (initPathORAMState Z pm₀ mem₀) ops fresh).finalState)
            (uniformOfFintype (Fin q → Fin (2 ^ L))))) =
        fun _ => PMF.pure true := funext fun pm₀ => by
      rw [PMF.map_comp]
      exact hinner pm₀
    rw [houter, PMF.bind_const]
  have hpre : {st : PathORAMState L N Val | st.stash.length > R} =
      (fun st => decide (st.stash.length > R)) ⁻¹' {true} := by
    ext st
    simp
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hdec]
  simp

/-- Refuting `Game.SuccWithin` for `stashOverflowGame` whenever tree capacity overflows at `(n, r)`
(`Z n * (2 ^ (L n + 1) - 1) + R n < N n`) and `ε n r < 1`. In particular, instantiating `Z n = 0`
with `N n ≤ 2 ^ L n` refutes omitting `5 ≤ Z`, and instantiating `Z n = 5` with excess `N n` refutes
omitting `N n ≤ 2 ^ L n`. -/
theorem not_stashOverflow_succWithin_of_capacity_lt {L N Z q R : ℕ → ℕ} {Val : Type*}
    [Inhabited Val] {Resource : Type*}
    {Within : ℕ → Resource → StashOverflowInstance L N q Val → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (inst : StashOverflowInstance L N q Val) (hw : Within n r inst)
    (hcap : Z n * (2 ^ (L n + 1) - 1) + R n < N n) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (stashOverflowGame Z R) Within ε := by
  refine Game.SuccWithin.not_of_lt n r inst hw ?_
  have hs : Game.succProbability (stashOverflowGame Z R inst n) = 1 := by
    have h1 := pathORAMRunDist_stash_overflow_eq_one_of_capacity_lt hcap (inst.mem₀ n) (inst.ops n)
    have hpre : {st : PathORAMState (L n) (N n) Val | st.stash.length > R n} =
        (fun st => decide (st.stash.length > R n)) ⁻¹' {true} := by
      ext st
      simp
    rw [Game.succProbability, stashOverflowGame, ← PMF.toOuterMeasure_apply_singleton,
      PMF.toOuterMeasure_map_apply, ← hpre, h1]
    simp
  rwa [hs]

/-- Capacity-based `Game.SuccWithin` refutation for `allTimeStashOverflowGame`. -/
theorem not_allTimeStashOverflow_succWithin_of_capacity_lt {L N Z q R : ℕ → ℕ} {Val : Type*}
    [Inhabited Val] {Resource : Type*}
    {Within : ℕ → Resource → StashOverflowInstance L N q Val → Prop}
    {ε : ℕ → Resource → ℝ≥0} (n : ℕ) (r : Resource)
    (inst : StashOverflowInstance L N q Val) (hw : Within n r inst)
    (hcap : Z n * (2 ^ (L n + 1) - 1) + R n < N n) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (allTimeStashOverflowGame Z R) Within ε := by
  refine Game.SuccWithin.not_of_lt n r inst hw ?_
  have hgt0 : ∀ pm₀, (initPathORAMState (L := L n) (Z n) pm₀ (inst.mem₀ n)).stash.length > R n := by
    intro pm₀
    have hge := pathORAMInvariant_stash_length_ge (initPathORAMState_invariant (L := L n) (Z n)
      pm₀ (inst.mem₀ n))
    omega
  have hall : allTimeStashOverflowGame Z R inst n = PMF.pure true := by
    dsimp only [allTimeStashOverflowGame, allTimeOverflowDist]
    have houter : (fun pm₀ : Fin (N n) → Fin (2 ^ L n) =>
        PMF.map (fun fresh : Fin (q n) → Fin (2 ^ L n) =>
          decide (∃ k, (oramStates (some (Z n)) (initPathORAMState (Z n) pm₀ (inst.mem₀ n))
            (inst.ops n) fresh k).stash.length > R n))
          (uniformOfFintype (Fin (q n) → Fin (2 ^ L n)))) = fun _ => PMF.pure true := by
      funext pm₀
      have hconst : (fun fresh : Fin (q n) → Fin (2 ^ L n) =>
          decide (∃ k, (oramStates (some (Z n)) (initPathORAMState (Z n) pm₀ (inst.mem₀ n))
            (inst.ops n) fresh k).stash.length > R n)) = Function.const _ true := by
        funext fresh
        apply decide_eq_true
        refine ⟨0, ?_⟩
        rw [oramStates_zero]
        exact hgt0 pm₀
      rw [hconst, PMF.map_const]
    rw [houter, PMF.bind_const]
  rw [hall, Game.succProbability, PMF.pure_apply]
  simpa using hε

end Cslib.Crypto.Protocols.ORAM.PathORAM
