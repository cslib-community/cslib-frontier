/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Theory.PermAttractor
public import CslibFrontier.Algorithms.WordRAM.StochasticGame.LPFreeOrder.Code
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# LP-Free SSG Phase 2: Monotonic Nested MAX-Attractor BFS

Realizes and specifies Phase 2 (`runNestedAttrBFS`) of the LP-free permutation-order Simple
Stochastic Game solver over `Cslib.WordRAM.Basis.exact`: computes `rank[0..n) = G.permRank π` and
an acyclic witness strategy `strat[0..n)` satisfying `IsAttrWitness G π σ ord` in
`O((r + 1) * (n + m + 1))` Word-RAM operations.

## Main definitions and results

* `runNestedAttrBFS`, `RunAttrBFSSafe`, `AttrResultIntact`, `AttrResultIntact.of_modifies`.
* `realizes_runNestedAttrBFS`: `Basis.exact` realization certificate with zero local work.
* `runNestedAttrBFS_spec`: functional correctness and `(r + 1) * (7 * n + 9 * m + 5) + 5 * n`
  memory-cost bound.

## Implementation notes

* The BFS verification is decoupled from Bareiss M-matrix theory (`Theory.BareissMMatrix`,
  `Theory.PermEval`) and relies solely on `Theory.PermAttractor`.
* `runNestedAttrBFS_spec` is decomposed by stage: `attrResetLoop_spec`, `seedSink1Loop_spec`,
  `attrEdgeStep_spec` (via `attrEdgeStep_max_enqueue`, `attrEdgeStep_min_enqueue`,
  `attrEdgeStep_branch3`), `attrPopBody_spec`, `attrDrainQueue_spec`, `attrDrained_complete`,
  `attrLevelStep_zero_spec`, `attrLevelStep_pos_spec`, and `attrResultIntact_of_final_queue`.
-/

public section

namespace Cslib.Algorithms.WordRAM.StochasticGame

open Finset
open scoped BigOperators
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private abbrev writeMem (s : Memory.State) (a v : ℕ) : Memory.State :=
  { s with mem := Function.update s.mem a v }

private abbrev runState {α : Type} (s : Memory.State) (p : Memory.Prog α) : Memory.State :=
  (Memory.spec 0).clientState s p

private abbrev runRes {α : Type} (s : Memory.State) (p : Memory.Prog α) : α :=
  (Memory.spec 0).clientResult s p

local macro "ssg_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr]
  omega))

local macro "ssg_omega_all" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [pInst, writeMem, runRes, runState, ssgScratch, memEnd,
    metaBase, nextMagBase, nextSignBase, matMagBase, matSignBase, escBase, reachBase, queueBase,
    degBase, stratBase, rankBase, permBase, revEdgeBase, revCurBase, revOffBase, randBase, inEnd,
    avgRAddr, avgLAddr, edgeAddr, offAddr, vtypeAddr] at *
  omega))

private theorem rank_ne_strat {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ stratBase p + v := by ssg_omega

private theorem rank_ne_deg {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ degBase p + v := by ssg_omega

private theorem rank_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    rankBase p + u ≠ queueBase p + v := by ssg_omega

private theorem strat_ne_deg {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    stratBase p + u ≠ degBase p + v := by ssg_omega

private theorem strat_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    stratBase p + u ≠ queueBase p + v := by ssg_omega

private theorem deg_ne_queue {p : SSGParams} {u v : ℕ} (hu : u < p.n) :
    degBase p + u ≠ queueBase p + v := by ssg_omega

/-! ## Phase 2 program and safety predicates -/

private def attrResetStep (d : SSGParams × ℕ) : Memory.Prog ℕ := do
  let p := d.1
  let u := d.2
  let s0 ← Memory.read (offAddr p u)
  let s1 ← Memory.read (offAddr p (u + 1))
  Memory.write (rankBase p + u) 0
  Memory.write (stratBase p + u) 0
  Memory.write (degBase p + u) (s1 - s0)
  pure (u + 1)

private def seedSink1Step (d : SSGParams × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1
  let u := d.2.1
  let qTail := d.2.2
  let vt ← Memory.read (vtypeAddr u)
  if vt = 1 then
    Memory.write (rankBase p + u) (p.r + 1)
    Memory.write (queueBase p + qTail) u
    pure (u + 1, qTail + 1)
  else
    pure (u + 1, qTail)

private def attrEdgeStep (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let cur := d.1.2.1
  let lvl := d.1.2.2
  let e := d.2.1
  let qTail := d.2.2
  let pred ← Memory.read (revEdgeBase p + e)
  let rk ← Memory.read (rankBase p + pred)
  if rk = 0 then
    let vt ← Memory.read (vtypeAddr pred)
    if vt = 2 then
      Memory.write (rankBase p + pred) lvl
      Memory.write (stratBase p + pred) cur
      Memory.write (queueBase p + qTail) pred
      pure (e + 1, qTail + 1)
    else if vt = 3 then
      let dg ← Memory.read (degBase p + pred)
      let dg' := dg - 1
      Memory.write (degBase p + pred) dg'
      if dg' = 0 then
        Memory.write (rankBase p + pred) lvl
        Memory.write (queueBase p + qTail) pred
        pure (e + 1, qTail + 1)
      else
        pure (e + 1, qTail)
    else
      pure (e + 1, qTail)
  else
    pure (e + 1, qTail)

private def attrPopBody (d : (SSGParams × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let p := d.1.1
  let lvl := d.1.2
  let qHead := d.2.1
  let qTail := d.2.2
  let cur ← Memory.read (queueBase p + qHead)
  let e0 ← Memory.read (revOffBase p + cur)
  let e1 ← Memory.read (revOffBase p + cur + 1)
  let res ← iterate attrEdgeStep (p, cur, lvl) (e1 - e0) (e0, qTail)
  pure (qHead + 1, res.2)

private def attrLevelStep (d : SSGParams × (ℕ × ℕ × ℕ)) : Memory.Prog (ℕ × ℕ × ℕ) := do
  let p := d.1
  let t := d.2.1
  let qHead := d.2.2.1
  let qTail := d.2.2.2
  let _ ← Memory.read 0
  let lvl := p.r + 1 - t
  if t = 0 then
    let seeded ← iterate seedSink1Step p p.n (0, qTail)
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, seeded.2)
    pure (t + 1, drained.1, drained.2)
  else
    let pi ← Memory.read (permBase p + (p.r - t))
    let a ← Memory.read (randBase p + pi)
    Memory.write (rankBase p + a) lvl
    Memory.write (queueBase p + qTail) a
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, lvl) p.n (qHead, qTail + 1)
    pure (t + 1, drained.1, drained.2)

/-- Phase 2 memory program: monotonic nested MAX-attractor BFS computing `rank[0..n)` and
`strat[0..n)` for the current permutation in `O((r + 1) * (n + m + 1))` operations. -/
def runNestedAttrBFS (p : SSGParams) : Memory.Prog Unit := do
  let _ ← iterate attrResetStep p p.n 0
  let _ ← iterate attrLevelStep p (p.r + 1) (0, 0, 0)
  pure ()

private abbrev AttrResetSafe (w : ℕ) (d : SSGParams × ℕ) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
    s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1))

private abbrev SeedSink1Safe (w : ℕ) (d : SSGParams × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.n

private abbrev AttrEdgeSafe (w : ℕ) (d : (SSGParams × ℕ × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.m ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (revEdgeBase d.1.1 + d.2.1) < d.1.1.n ∧
    (s.mem (rankBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)) = 0 →
      s.mem (vtypeAddr (s.mem (revEdgeBase d.1.1 + d.2.1))) = 3 →
      1 ≤ s.mem (degBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)))

private abbrev AttrPopSafe (w : ℕ) (d : (SSGParams × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.n ∧ d.2.2 ≤ d.1.1.n ∧
    s.mem (queueBase d.1.1 + d.2.1) < d.1.1.n ∧
    let cur := s.mem (queueBase d.1.1 + d.2.1)
    s.mem (revOffBase d.1.1 + cur) ≤ s.mem (revOffBase d.1.1 + cur + 1) ∧
    s.mem (revOffBase d.1.1 + cur + 1) ≤ d.1.1.m ∧
    iterationSafe attrEdgeStep AttrEdgeSafe w (d.1.1, cur, d.1.2)
      (s.mem (revOffBase d.1.1 + cur + 1) - s.mem (revOffBase d.1.1 + cur))
      (s.mem (revOffBase d.1.1 + cur), d.2.2) s

private def AttrLevelSafe (w : ℕ) (d : SSGParams × (ℕ × ℕ × ℕ)) (s : Memory.State) : Prop :=
  let p := d.1
  let t := d.2.1
  let qh := d.2.2.1
  let qt := d.2.2.2
  let lvl := p.r + 1 - t
  ssgBaseSafe w p s ∧ t ≤ p.r ∧ qh ≤ p.n ∧ qt ≤ p.n ∧
    if t = 0 then
      let seeded := runRes s (iterate seedSink1Step p p.n (0, qt))
      let s1 := runState s (iterate seedSink1Step p p.n (0, qt))
      iterationSafe seedSink1Step SeedSink1Safe w p p.n (0, qt) s ∧
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, seeded.2) s1
    else
      let pi := s.mem (permBase p + (p.r - t))
      let a := s.mem (randBase p + pi)
      pi < p.r ∧ a < p.n ∧ qt < p.n ∧
        let s1 := writeMem (writeMem s (rankBase p + a) lvl) (queueBase p + qt) a
        whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe
          w (p, lvl) p.n (qh, qt + 1) s1

/-- Word-width and address safety precondition for `runNestedAttrBFS`. -/
def RunAttrBFSSafe (w : ℕ) (p : SSGParams) (s : Memory.State) : Prop :=
  let s1 := runState s (iterate attrResetStep p p.n 0)
  ssgBaseSafe w p s ∧
    iterationSafe attrResetStep AttrResetSafe w p p.n 0 s ∧
    iterationSafe attrLevelStep AttrLevelSafe w p (p.r + 1) (0, 0, 0) s1

/-! ## Word-RAM realization certificates -/

private theorem realizes_attrResetStep :
    Realizes .exact attrResetStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2 < d.1.n ∧
        s.mem (offAddr d.1 d.2) ≤ s.mem (offAddr d.1 (d.2 + 1)))
      (fun _ _ => 0) := by
  unfold attrResetStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hle⟩ := h
    first
    | exact hle
    | exact hw.of_le (by ssg_omega)

private theorem realizes_seedSink1Step :
    Realizes .exact seedSink1Step WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1 s ∧ d.2.1 < d.1.n ∧ d.2.2 ≤ d.1.n)
      (fun _ _ => 0) := by
  unfold seedSink1Step
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hu, hqt⟩ := h
    exact hw.of_le (by ssg_omega)

private theorem realizes_attrEdgeStep :
    Realizes .exact attrEdgeStep WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.m ∧ d.2.2 ≤ d.1.1.n ∧
        s.mem (revEdgeBase d.1.1 + d.2.1) < d.1.1.n ∧
        (s.mem (rankBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1)) = 0 →
          s.mem (vtypeAddr (s.mem (revEdgeBase d.1.1 + d.2.1))) = 3 →
          1 ≤ s.mem (degBase d.1.1 + s.mem (revEdgeBase d.1.1 + d.2.1))))
      (fun _ _ => 0) := by
  unfold attrEdgeStep
  realize
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, he, hqt, hpred, hdg⟩ := h
    first
    | exact hdg ‹_› ‹_›
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_attrPopBody :
    Realizes .exact attrPopBody WordEncoding.encode WordEncoding.encode
      (fun w d s => ssgBaseSafe w d.1.1 s ∧ d.2.1 < d.1.1.n ∧ d.2.2 ≤ d.1.1.n ∧
        s.mem (queueBase d.1.1 + d.2.1) < d.1.1.n ∧
        let cur := s.mem (queueBase d.1.1 + d.2.1)
        s.mem (revOffBase d.1.1 + cur) ≤ s.mem (revOffBase d.1.1 + cur + 1) ∧
        s.mem (revOffBase d.1.1 + cur + 1) ≤ d.1.1.m ∧
        iterationSafe attrEdgeStep
          (fun w' d' s' => ssgBaseSafe w' d'.1.1 s' ∧ d'.2.1 < d'.1.1.m ∧ d'.2.2 ≤ d'.1.1.n ∧
            s'.mem (revEdgeBase d'.1.1 + d'.2.1) < d'.1.1.n ∧
            (s'.mem (rankBase d'.1.1 + s'.mem (revEdgeBase d'.1.1 + d'.2.1)) = 0 →
              s'.mem (vtypeAddr (s'.mem (revEdgeBase d'.1.1 + d'.2.1))) = 3 →
              1 ≤ s'.mem (degBase d'.1.1 + s'.mem (revEdgeBase d'.1.1 + d'.2.1))))
          w (d.1.1, cur, d.1.2)
          (s.mem (revOffBase d.1.1 + cur + 1) - s.mem (revOffBase d.1.1 + cur))
          (s.mem (revOffBase d.1.1 + cur), d.2.2) s)
      (fun _ _ => 0) := by
  unfold attrPopBody
  realize [realizes_attrEdgeStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, hqh, hqt, hcur, hle, hlm, hiter⟩ := h
    first
    | exact hle
    | exact iterationSafe_imp hiter (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega_all)

private theorem realizes_attrLevelStep :
    Realizes .exact attrLevelStep WordEncoding.encode WordEncoding.encode
      AttrLevelSafe (fun _ _ => 0) := by
  unfold attrLevelStep
  realize [realizes_seedSink1Step, realizes_attrPopBody]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, ht, hqh, hqt, hbr⟩ := h
    first
    | omega
    | exact hw.of_le (by ssg_omega)
    | (by_cases ht0 : d.2.1 = 0
       · rw [ite_eq_left ht0] at hbr
         first
         | omega
         | exact iterationSafe_imp hbr.1 (fun _ => rfl) (fun _ _ hx => hx)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by ssg_omega)⟩, hx⟩) hbr.2
       · rw [ite_eq_right ht0] at hbr
         obtain ⟨hpi, ha, hqt', hwh⟩ := hbr
         first
         | omega
         | exact hw.of_le (by ssg_omega_all)
         | exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl)
             (fun _ _ _ hx => ⟨⟨by omega, hw.of_le (by ssg_omega)⟩, hx⟩) hwh)

/-- Exact Word-RAM realization certificate for `runNestedAttrBFS`. -/
theorem realizes_runNestedAttrBFS :
    Realizes .exact runNestedAttrBFS WordEncoding.encode WordEncoding.encode
      RunAttrBFSSafe (fun _ _ => 0) := by
  unfold runNestedAttrBFS
  realize [realizes_attrResetStep, realizes_attrLevelStep]
  all_goals
    obtain ⟨⟨hw, hwpow, hrn, hsn, hfr⟩, h1, h2⟩ := h
    first
    | exact h1
    | exact iterationSafe_imp h2 (fun _ => rfl) (fun _ _ hx => hx)
    | exact hw.of_le (by ssg_omega)

/-! ## Postcondition, BFS invariants, and pure combinatorics helpers -/

/-- Postcondition of `runNestedAttrBFS`: `rankBase` holds `G.permRank π` and `stratBase` induces an
exact `IsAttrWitness G π σ ord`. -/
structure AttrResultIntact (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (s : Memory.State) : Prop where
  /-- Rank array holds `G.permRank π` for every vertex. -/
  rank_eq : ∀ u : Fin inst.game.n,
    s.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  /-- Strategy array realizes an acyclic attractor witness `IsAttrWitness G π σ ord`. -/
  witness : ∃ (σ : Fin inst.game.n → Fin inst.game.n) (ord : Fin inst.game.n → ℕ),
    inst.game.IsAttrWitness π σ ord ∧
    ∀ u : Fin inst.game.n, inst.game.vtype u = .max → 0 < inst.game.permRank π u →
      s.mem (stratBase (pInst inst) + u.val) = (σ u).val

/-- Frame preservation for `AttrResultIntact` across modifications outside `[rankBase, degBase)`. -/
theorem AttrResultIntact.of_modifies {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {s t : Memory.State} {S : Set ℕ}
    (h : AttrResultIntact inst π s) (hfr : memEnd (pInst inst) ≤ s.frontier)
    (hm : Memory.Modifies S s t)
    (hS : ∀ a ∈ S, a < rankBase (pInst inst) ∨ degBase (pInst inst) ≤ a) :
    AttrResultIntact inst π t := by
  have heq : ∀ a, rankBase (pInst inst) ≤ a → a < degBase (pInst inst) → t.mem a = s.mem a :=
    fun a h1 h2 => hm.2 a (lt_of_lt_of_le (lt_of_lt_of_le h2 (by ssg_omega)) hfr) fun hmem => by
      rcases hS _ hmem with h3 | h4 <;> omega
  refine ⟨fun u => ?_, ?_⟩
  · have hu := u.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), h.rank_eq u]
  · obtain ⟨σ, ord, hw, hst⟩ := h.witness
    refine ⟨σ, ord, hw, fun u hvt hrk => ?_⟩
    have hu := u.isLt
    rw [heq _ (by ssg_omega) (by ssg_omega), hst u hvt hrk]

private structure AttrQueueInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (s : Memory.State) : Prop where
  qh_le : qh ≤ qt
  qt_le : qt ≤ inst.game.n
  q_lt : ∀ i < qt, s.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < qt, ∀ j < qt,
    s.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, s.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < qt, s.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ s.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < s.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < s.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, s.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < s.mem (rankBase (pInst inst) + u.val) →
      s.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    s.mem (rankBase (pInst inst) + u.val) = 0 →
      s.mem (degBase (pInst inst) + u.val) =
        ((inst.game.adj u).filter fun w =>
          decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val)).length
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    s.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < s.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, s.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        s.mem (rankBase (pInst inst) + w.val) = s.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, s.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < qt, ∀ u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, s.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    s.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < s.mem (rankBase (pInst inst) + u.val)

private structure AttrEdgeInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh : ℕ) (cur : Fin inst.game.n) (e0 : ℕ) (s : Memory.State)
    (d : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop where
  st1_eq : st.1 = e0 + d
  qh_lt : qh < st.2
  st2_le : st.2 ≤ inst.game.n
  q_pref : ∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)
  q_lt : ∀ i < st.2, t.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < st.2, ∀ j < st.2,
    t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < st.2, t.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ t.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, t.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < t.mem (rankBase (pInst inst) + u.val) →
      t.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_eq : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      t.mem (degBase (pInst inst) + u.val) +
        ((List.range d).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))).count u.val =
        ((inst.game.adj u).filter fun w =>
          decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val)).length
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < t.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < st.2, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, t.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        t.mem (rankBase (pInst inst) + w.val) = t.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < st.2, ∀ u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    t.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < t.mem (rankBase (pInst inst) + u.val)
  pref_closed : ∀ u : Fin inst.game.n, inst.game.vtype u = .max →
    u.val ∈ ((List.range d).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))) →
      0 < t.mem (rankBase (pInst inst) + u.val)
  rk_keep : ∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
    t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)

private structure AttrEnqueueCore (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl qh qt : ℕ) (t' : Memory.State) : Prop where
  q_lt : ∀ i < qt + 1, t'.mem (queueBase (pInst inst) + i) < inst.game.n
  q_inj : ∀ i < qt + 1, ∀ j < qt + 1,
    t'.mem (queueBase (pInst inst) + i) = t'.mem (queueBase (pInst inst) + j) → i = j
  rk_le : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1
  rk_pos_iff : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) ↔
      ∃ i < qt + 1, t'.mem (queueBase (pInst inst) + i) = u.val
  rk_ge_lvl : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) →
      inst.game.r + 1 - tLvl ≤ t'.mem (rankBase (pInst inst) + u.val)
  rk_gt_iff : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t'.mem (rankBase (pInst inst) + u.val) ↔
      inst.game.r + 1 - tLvl < inst.game.permRank π u
  rk_gt_popped : ∀ u : Fin inst.game.n,
    inst.game.r + 1 - tLvl < t'.mem (rankBase (pInst inst) + u.val) →
      ∃ i < qh, t'.mem (queueBase (pInst inst) + i) = u.val
  rk_sound : ∀ u : Fin inst.game.n,
    0 < t'.mem (rankBase (pInst inst) + u.val) →
      t'.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u
  deg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
    t'.mem (rankBase (pInst inst) + u.val) = 0 →
      0 < t'.mem (degBase (pInst inst) + u.val)
  max_witness : ∀ i < qt + 1, ∀ u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + u.val) = w.val ∧
        w ∈ inst.game.adj u ∧
        t'.mem (rankBase (pInst inst) + w.val) = t'.mem (rankBase (pInst inst) + u.val) ∧
        ∃ j < i, t'.mem (queueBase (pInst inst) + j) = w.val
  min_witness : ∀ i < qt + 1, ∀ u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
      ∀ w ∈ inst.game.adj u, ∃ j < i, t'.mem (queueBase (pInst inst) + j) = w.val
  max_popped_closed : ∀ i < qh, ∀ c u : Fin inst.game.n,
    t'.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
      c ∈ inst.game.adj u → 0 < t'.mem (rankBase (pInst inst) + u.val)

private theorem framedTriple_boundedWhile_potential {δ σ : Type}
    {guard : δ → σ → Prop} [∀ d a, Decidable (guard d a)]
    {body : δ × σ → Memory.Prog σ} {safe : ℕ → δ × σ → Memory.State → Prop}
    {w : ℕ} {d : δ} {S : Set ℕ}
    (inv : σ → Memory.State → Prop) (rank : σ → Memory.State → ℕ) (pot : σ → Memory.State → ℕ)
    (hstep : ∀ a t, inv a t → guard d a →
      safe w (d, a) t ∧
        ∃ c, Memory.FramedTriple w t (body (d, a)) c S
          (fun a' t' => inv a' t' ∧ rank a' t' < rank a t ∧ c + pot a' t' ≤ pot a t))
    (hterm : ∀ a t, inv a t → rank a t = 0 → ¬guard d a)
    {N : ℕ} {a₀ : σ} {s₀ : Memory.State}
    (h₀ : inv a₀ s₀) (hr₀ : rank a₀ s₀ ≤ N) :
    whileSafe guard body safe w d N a₀ s₀ ∧
      Memory.FramedTriple w s₀ (boundedWhile guard body d N a₀) (pot a₀ s₀) S
        (fun a t => inv a t ∧ ¬guard d a) := by
  obtain ⟨hws, hv, hng, hinv, hmod, hle⟩ :=
    boundedWhile_potential_spec guard body safe w d 0 inv rank pot S hterm
      (fun a t hI hg => by
        obtain ⟨hs, c, hft⟩ := hstep a t hI hg
        obtain ⟨hv', hc', hm', hinv', hr', hpot'⟩ := framedTriple_iff_realization.mp hft
        exact ⟨hs, hv', by omega, hm', hinv', hr'⟩)
      N a₀ s₀ h₀ hr₀
  exact ⟨hws, framedTriple_iff_realization.mpr ⟨hv, by omega, hmod, hinv, hng⟩⟩

private theorem mem_permAttr_of_max_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u w : Fin G.n} (hvt : G.vtype u = .max) (hw : w ∈ G.adj u)
    (hwA : w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hwA ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  exact (G.mem_maxAttrStep_iff _ u).mpr (Or.inr (by rw [hvt]; exact ⟨w, hw, hwA⟩))

private theorem mem_permAttr_of_min_step {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {k : ℕ} {u : Fin G.n} (hvt : G.vtype u = .min)
    (hall : ∀ w ∈ G.adj u, w ∈ G.permAttr π k) : u ∈ G.permAttr π k := by
  unfold SimpleStochasticGame.permAttr at hall ⊢
  rw [← G.maxAttr_fixed (G.permTarget π k)]
  exact (G.mem_maxAttrStep_iff _ u).mpr (Or.inr (by rw [hvt]; exact hall))

private theorem permRank_eq_of_mem_permAttr {G : SimpleStochasticGame} {π : Equiv.Perm (Fin G.r)}
    {tLvl : ℕ} (ht : tLvl ≤ G.r) {u : Fin G.n}
    (hnotgt : ¬(G.r + 1 - tLvl < G.permRank π u))
    (hmem : u ∈ G.permAttr π (G.r - tLvl)) :
    G.permRank π u = G.r + 1 - tLvl := by
  have hgt : G.r - tLvl < G.permRank π u :=
    (G.lt_permRank_iff_mem_permAttr π u (Nat.sub_le G.r tLvl)).mpr hmem
  omega

private theorem queue_len_lt_of_unranked {inst : SSGInstance} {qt : ℕ} {t : Memory.State}
    {v : Fin inst.game.n} (hqt_le : qt ≤ inst.game.n)
    (hq_lt : ∀ i < qt, t.mem (queueBase (pInst inst) + i) < inst.game.n)
    (hq_inj : ∀ i < qt, ∀ j < qt,
      t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j)
    (hnot : ∀ i < qt, t.mem (queueBase (pInst inst) + i) ≠ v.val) :
    qt < inst.game.n := by
  by_contra hge
  have hqt_eq : qt = inst.game.n := by omega
  let f : Fin inst.game.n → Fin inst.game.n := fun i =>
    ⟨t.mem (queueBase (pInst inst) + i.val), hq_lt i.val (by omega)⟩
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp fun i j hij =>
    Fin.ext (hq_inj i.val (by omega) j.val (by omega) (congrArg Fin.val hij))
  obtain ⟨i, hi⟩ := hf_surj v
  exact hnot i.val (by omega) (congrArg Fin.val hi)

private theorem list_count_le_filter_length {α : Type*} [BEq α] [LawfulBEq α]
    (p : α → Bool) {cur : α} (hp : p cur = true) (xs : List α) :
    xs.count cur ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases hzc : z = cur
    · subst z
      rw [hp, beq_self_eq_true]
      simp only [List.length_cons, ↓reduceIte]
      omega
    · rw [beq_eq_false_iff_ne.mpr hzc]
      cases p z
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

private theorem list_count_add_one_le_filter_length {α : Type*} [BEq α] [LawfulBEq α]
    (p : α → Bool) {cur w : α} (hwc : w ≠ cur) (hpc : p cur = true) (hpw : p w = true)
    {xs : List α} (hw : w ∈ xs) :
    xs.count cur + 1 ≤ (xs.filter p).length := by
  induction xs with
  | nil => cases hw
  | cons y ys ih =>
    simp only [List.count_cons, List.filter_cons]
    by_cases hyc : y = cur
    · subst y
      rw [hpc, beq_self_eq_true]
      have hw_ys : w ∈ ys := by
        rcases List.mem_cons.mp hw with rfl | h'
        · exact absurd rfl hwc
        · exact h'
      have := ih hw_ys
      simp only [List.length_cons, ↓reduceIte]
      omega
    · rw [beq_eq_false_iff_ne.mpr hyc]
      rcases List.mem_cons.mp hw with rfl | h'
      · rw [hpw]
        have := list_count_le_filter_length p hpc ys
        simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have := ih h'
        cases p y
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact this
        · simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega

private theorem list_filter_length_split_single {α : Type*} [BEq α] [LawfulBEq α]
    (p q : α → Bool) {cur : α} (hpc : p cur = true) (hqc : q cur = false)
    (heq : ∀ x, x ≠ cur → p x = q x) (xs : List α) :
    (xs.filter p).length = (xs.filter q).length + xs.count cur := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.count_cons]
    by_cases hxc : x = cur
    · subst x
      rw [hpc, hqc, beq_self_eq_true]
      simp only [List.length_cons, ↓reduceIte, Bool.false_eq_true]
      omega
    · rw [beq_eq_false_iff_ne.mpr hxc, heq x hxc]
      cases q x
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih
      · simp only [List.length_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

/-! ## Enqueue invariant preservation -/

private theorem enqueue_attr_core
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (ht : tLvl ≤ inst.game.r) (hqh_le : qh ≤ qt)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hq_lt : ∀ i < qt, t.mem (queueBase (pInst inst) + i) < inst.game.n)
    (hq_inj : ∀ i < qt, ∀ j < qt,
      t.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + j) → i = j)
    (hrk_le : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) ≤ inst.game.r + 1)
    (hrk_pos_iff : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) ↔
        ∃ i < qt, t.mem (queueBase (pInst inst) + i) = u.val)
    (hrk_ge_lvl : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) →
        inst.game.r + 1 - tLvl ≤ t.mem (rankBase (pInst inst) + u.val))
    (hrk_gt_iff : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) ↔
        inst.game.r + 1 - tLvl < inst.game.permRank π u)
    (hrk_gt_popped : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl < t.mem (rankBase (pInst inst) + u.val) →
        ∃ i < qh, t.mem (queueBase (pInst inst) + i) = u.val)
    (hrk_sound : ∀ u : Fin inst.game.n,
      0 < t.mem (rankBase (pInst inst) + u.val) →
        t.mem (rankBase (pInst inst) + u.val) = inst.game.permRank π u)
    (hdeg_pos : ∀ u : Fin inst.game.n, inst.game.vtype u = .min →
      t.mem (rankBase (pInst inst) + u.val) = 0 →
        0 < t.mem (degBase (pInst inst) + u.val))
    (hmax_wit : ∀ i < qt, ∀ u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .max →
        ∃ w : Fin inst.game.n, t.mem (stratBase (pInst inst) + u.val) = w.val ∧
          w ∈ inst.game.adj u ∧
          t.mem (rankBase (pInst inst) + w.val) = t.mem (rankBase (pInst inst) + u.val) ∧
          ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_wit : ∀ i < qt, ∀ u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = u.val → inst.game.vtype u = .min →
        ∀ w ∈ inst.game.adj u, ∃ j < i, t.mem (queueBase (pInst inst) + j) = w.val)
    (hmax_pop : ∀ i < qh, ∀ c u : Fin inst.game.n,
      t.mem (queueBase (pInst inst) + i) = c.val → inst.game.vtype u = .max →
        c ∈ inst.game.adj u → 0 < t.mem (rankBase (pInst inst) + u.val))
    (hm_q_lt : ∀ i < qt, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = v then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrEnqueueCore inst π tLvl qh qt t' := by
  have hv_not_q : ∀ i < qt, t.mem (queueBase (pInst inst) + i) ≠ v.val := fun i hi heq => by
    have := (hrk_pos_iff v).mpr ⟨i, hi, heq⟩
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hil : i = qt
    · subst hil
      rw [hm_q_last]
      exact v.isLt
    · rw [hm_q_lt i (by omega)]
      exact hq_lt i (by omega)
  · intro i hi j hj heq
    by_cases hi' : i = qt <;> by_cases hj' : j = qt
    · omega
    · subst hi'
      rw [hm_q_last, hm_q_lt j (by omega)] at heq
      exact absurd heq.symm (hv_not_q j (by omega))
    · subst hj'
      rw [hm_q_last, hm_q_lt i (by omega)] at heq
      exact absurd heq (hv_not_q i (by omega))
    · rw [hm_q_lt i (by omega), hm_q_lt j (by omega)] at heq
      exact hq_inj i (by omega) j (by omega) heq
  · intro u
    rw [hm_rk u]
    split_ifs <;> [omega; exact hrk_le u]
  · intro u
    rw [hm_rk u]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
      exact ⟨fun _ => ⟨qt, by omega, hm_q_last⟩, fun _ => by omega⟩
    · rw [ite_eq_right huv, hrk_pos_iff u]
      refine ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, by rw [hm_q_lt i hi]; exact h⟩, ?_⟩
      rintro ⟨i, hi, h⟩
      by_cases hil : i = qt
      · subst hil
        rw [hm_q_last] at h
        exact absurd (Fin.ext h.symm) huv
      · rw [hm_q_lt i (by omega)] at h
        exact ⟨i, by omega, h⟩
  · intro u hpos
    rw [hm_rk u] at hpos ⊢
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
    · rw [ite_eq_right huv] at hpos ⊢
      exact hrk_ge_lvl u hpos
  · intro u
    rw [hm_rk u]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, hv_rk]
    · rw [ite_eq_right huv]
      exact hrk_gt_iff u
  · intro u hgt
    rw [hm_rk u] at hgt
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl] at hgt
      omega
    · rw [ite_eq_right huv] at hgt
      obtain ⟨i, hi, heq⟩ := hrk_gt_popped u hgt
      exact ⟨i, hi, by rw [hm_q_lt i (by omega)]; exact heq⟩
  · intro u hpos
    rw [hm_rk u] at hpos ⊢
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl, hv_rk]
    · rw [ite_eq_right huv] at hpos ⊢
      exact hrk_sound u hpos
  · intro u hvt_u hrk_u
    have huv : u ≠ v := fun h => by
      subst h
      rw [hm_rk u, ite_eq_left rfl] at hrk_u
      omega
    rw [hm_rk u, ite_eq_right huv] at hrk_u
    rw [hm_dg_ne u huv]
    exact hdeg_pos u hvt_u hrk_u
  · intro i hi u hqi hvt_u
    by_cases hil : i = qt
    · subst hil
      rw [hm_q_last] at hqi
      have huv : u = v := Fin.ext hqi.symm
      subst huv
      obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hmax_new hvt_u
      exact ⟨w', hsw, hwa, by rw [hrw, hm_rk u, ite_eq_left rfl], j, hj, hqj⟩
    · rw [hm_q_lt i (by omega)] at hqi
      have huv : u ≠ v := fun h => by
        subst h
        exact hv_not_q i (by omega) hqi
      obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hmax_wit i (by omega) u hqi hvt_u
      have hwv : w' ≠ v := fun h => by
        subst h
        exact hv_not_q j (by omega) hqj
      exact ⟨w', by rw [hm_st_ne u huv, hsw], hwa,
        by rw [hm_rk w', ite_eq_right hwv, hm_rk u, ite_eq_right huv, hrw],
        j, hj, by rw [hm_q_lt j (by omega), hqj]⟩
  · intro i hi u hqi hvt_u w' hw'
    by_cases hil : i = qt
    · subst hil
      rw [hm_q_last] at hqi
      have huv : u = v := Fin.ext hqi.symm
      subst huv
      exact hmin_new hvt_u w' hw'
    · rw [hm_q_lt i (by omega)] at hqi
      obtain ⟨j, hj, hqj⟩ := hmin_wit i (by omega) u hqi hvt_u w' hw'
      exact ⟨j, hj, by rw [hm_q_lt j (by omega), hqj]⟩
  · intro i hi c u hqi hvt_u hc
    rw [hm_q_lt i (by omega)] at hqi
    rw [hm_rk u]
    by_cases huv : u = v
    · subst huv
      rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right huv]
      exact hmax_pop i hi c u hqi hvt_u hc

private theorem AttrQueueInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {t t' : Memory.State} {v : Fin inst.game.n}
    (hq : AttrQueueInv inst π tLvl qh qt t)
    (ht : tLvl ≤ inst.game.r) (hqt_lt : qt < inst.game.n)
    (hv_rk0 : t.mem (rankBase (pInst inst) + v.val) = 0)
    (hv_rk : inst.game.permRank π v = inst.game.r + 1 - tLvl)
    (hm_q_lt : ∀ i < qt, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + qt) = v.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = v then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ v →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype v = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + v.val) = w.val ∧
        w ∈ inst.game.adj v ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype v = .min →
      ∀ w ∈ inst.game.adj v, ∃ j < qt, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrQueueInv inst π tLvl qh (qt + 1) t' := by
  have hc := enqueue_attr_core ht hq.qh_le hv_rk0 hv_rk
    hq.q_lt hq.q_inj hq.rk_le hq.rk_pos_iff hq.rk_ge_lvl hq.rk_gt_iff hq.rk_gt_popped hq.rk_sound
    hq.deg_pos hq.max_witness hq.min_witness hq.max_popped_closed
    hm_q_lt hm_q_last hm_rk hm_st_ne hm_dg_ne hmax_new hmin_new
  refine ⟨by have := hq.qh_le; omega, by omega, hc.q_lt, hc.q_inj, hc.rk_le, hc.rk_pos_iff,
    hc.rk_ge_lvl, hc.rk_gt_iff, hc.rk_gt_popped, hc.rk_sound, fun u hvt_u hrk_u => ?_,
    hc.deg_pos, hc.max_witness, hc.min_witness, hc.max_popped_closed⟩
  have huv : u ≠ v := fun h => by
    subst h
    rw [hm_rk u, ite_eq_left rfl] at hrk_u
    omega
  rw [hm_rk u, ite_eq_right huv] at hrk_u
  rw [hm_dg_ne u huv, hq.deg_eq u hvt_u hrk_u]
  congr 1
  refine List.filter_congr fun w _ => ?_
  congr 1
  apply propext
  exact ⟨fun h ⟨i, hi, heq⟩ => h ⟨i, hi, by rwa [hm_q_lt i (lt_of_lt_of_le hi hq.qh_le)] at heq⟩,
    fun h ⟨i, hi, heq⟩ => h ⟨i, hi, by rw [hm_q_lt i (lt_of_lt_of_le hi hq.qh_le)]; exact heq⟩⟩

private theorem AttrEdgeInv.enqueue
    {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t t' : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (ht : tLvl ≤ inst.game.r) (hst2_lt : st.2 < inst.game.n)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hpred_rk : inst.game.permRank π pred = inst.game.r + 1 - tLvl)
    (hm_q_lt : ∀ i < st.2, t'.mem (queueBase (pInst inst) + i) = t.mem (queueBase (pInst inst) + i))
    (hm_q_last : t'.mem (queueBase (pInst inst) + st.2) = pred.val)
    (hm_rk : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u = pred then inst.game.r + 1 - tLvl else t.mem (rankBase (pInst inst) + u.val))
    (hm_st_ne : ∀ u : Fin inst.game.n, u ≠ pred →
      t'.mem (stratBase (pInst inst) + u.val) = t.mem (stratBase (pInst inst) + u.val))
    (hm_dg_ne : ∀ u : Fin inst.game.n, u ≠ pred →
      t'.mem (degBase (pInst inst) + u.val) = t.mem (degBase (pInst inst) + u.val))
    (hmax_new : inst.game.vtype pred = .max →
      ∃ w : Fin inst.game.n, t'.mem (stratBase (pInst inst) + pred.val) = w.val ∧
        w ∈ inst.game.adj pred ∧
        t'.mem (rankBase (pInst inst) + w.val) = inst.game.r + 1 - tLvl ∧
        ∃ j < st.2, t'.mem (queueBase (pInst inst) + j) = w.val)
    (hmin_new : inst.game.vtype pred = .min →
      ∀ w ∈ inst.game.adj pred, ∃ j < st.2, t'.mem (queueBase (pInst inst) + j) = w.val) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2 + 1) t' := by
  have hc := enqueue_attr_core ht (Nat.le_of_lt hE.qh_lt) hrk0 hpred_rk
    hE.q_lt hE.q_inj hE.rk_le hE.rk_pos_iff hE.rk_ge_lvl hE.rk_gt_iff hE.rk_gt_popped hE.rk_sound
    hE.deg_pos hE.max_witness hE.min_witness hE.max_popped_closed
    hm_q_lt hm_q_last hm_rk hm_st_ne hm_dg_ne hmax_new hmin_new
  have hpref_succ :
      ((List.range (d + 1)).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))) =
        ((List.range d).map fun j =>
          s.mem (revEdgeBase (pInst inst) + (e0 + j))) ++ [pred.val] := by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  refine ⟨by have := hE.st1_eq; omega, by have := hE.qh_lt; omega, by omega,
    fun i hi => by rw [hm_q_lt i (by have := hE.qh_lt; omega), hE.q_pref i hi],
    hc.q_lt, hc.q_inj, hc.rk_le, hc.rk_pos_iff, hc.rk_ge_lvl, hc.rk_gt_iff, hc.rk_gt_popped,
    hc.rk_sound, fun u hvt_u hrk_u => ?_, hc.deg_pos, hc.max_witness, hc.min_witness,
    hc.max_popped_closed, fun u hvt_u hum => ?_, fun u hpos => ?_⟩
  · have hup : u ≠ pred := fun h => by
      subst h
      rw [hm_rk u, ite_eq_left rfl] at hrk_u
      omega
    rw [hm_rk u, ite_eq_right hup] at hrk_u
    rw [hm_dg_ne u hup, hpref_succ, List.count_append, List.count_singleton,
      beq_eq_false_iff_ne.mpr (fun h => hup (Fin.ext h.symm))]
    simpa using hE.deg_eq u hvt_u hrk_u
  · rw [hm_rk u]
    rw [hpref_succ, List.mem_append, List.mem_singleton] at hum
    rcases hum with hprev | hnew
    · by_cases hup : u = pred
      · subst hup
        rw [ite_eq_left rfl]
        omega
      · rw [ite_eq_right hup]
        exact hE.pref_closed u hvt_u hprev
    · have hup : u = pred := Fin.ext hnew
      subst hup
      rw [ite_eq_left rfl]
      omega
  · rw [hm_rk u]
    have hup : u ≠ pred := fun h => by
      have hkp := hE.rk_keep u hpos
      rw [h] at hkp hpos
      omega
    rw [ite_eq_right hup]
    exact hE.rk_keep u hpos

/-! ## Edge-step and queue-pop specifications -/

private theorem attrEdgeStep_branch3 {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hvt3 : inst.game.vtype pred = .min)
    (hdg_gt1 : 1 < t.mem (degBase (pInst inst) + pred.val)) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2)
      ⟨Function.update t.mem (degBase (pInst inst) + pred.val)
        (t.mem (degBase (pInst inst) + pred.val) - 1), t.frontier⟩ := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let m' := Function.update t.mem (degBase p + pred.val) (t.mem (degBase p + pred.val) - 1)
  have hpred_isLt := pred.isLt
  have hm'_q : ∀ i, m' (queueBase p + i) = t.mem (queueBase p + i) := fun i =>
    Function.update_of_ne (by dsimp only [p]; ssg_omega) _ _
  have hm'_rk : ∀ u : Fin inst.game.n, m' (rankBase p + u.val) = t.mem (rankBase p + u.val) :=
    fun u => Function.update_of_ne (by have := u.isLt; dsimp only [p]; ssg_omega) _ _
  have hm'_st : ∀ u : Fin inst.game.n, m' (stratBase p + u.val) = t.mem (stratBase p + u.val) :=
    fun u => Function.update_of_ne (by have := u.isLt; dsimp only [p]; ssg_omega) _ _
  have hpref_succ : ((List.range (d + 1)).map fun j => s.mem (revEdgeBase p + (e0 + j))) =
      ((List.range d).map fun j => s.mem (revEdgeBase p + (e0 + j))) ++ [pred.val] := by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  change AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2) ⟨m', t.frontier⟩
  refine ⟨by have := hE.st1_eq; omega, hE.qh_lt, hE.st2_le,
    fun i hi => by dsimp only; rw [hm'_q]; exact hE.q_pref i hi,
    fun i hi => by dsimp only; rw [hm'_q]; exact hE.q_lt i hi,
    fun i hi j hj heq => by
      dsimp only at heq
      rw [hm'_q, hm'_q] at heq
      exact hE.q_inj i hi j hj heq,
    fun u => by dsimp only; rw [hm'_rk]; exact hE.rk_le u,
    fun u => by
      dsimp only
      rw [hm'_rk, hE.rk_pos_iff u]
      exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [hm'_q]; exact h⟩,
        fun ⟨i, hi, h⟩ => ⟨i, hi, by rw [hm'_q] at h; exact h⟩⟩,
    fun u hpos => by dsimp only at hpos ⊢; rw [hm'_rk] at hpos ⊢; exact hE.rk_ge_lvl u hpos,
    fun u => by dsimp only; rw [hm'_rk]; exact hE.rk_gt_iff u,
    fun u hgt => by
      dsimp only at hgt ⊢
      rw [hm'_rk] at hgt
      obtain ⟨i, hi, heq⟩ := hE.rk_gt_popped u hgt
      exact ⟨i, hi, by rw [hm'_q]; exact heq⟩,
    fun u hpos => by dsimp only at hpos ⊢; rw [hm'_rk] at hpos ⊢; exact hE.rk_sound u hpos,
    fun u hvt_u hrk_u => ?_, fun u hvt_u hrk_u => ?_,
    fun i hi u hqi hvt_u => by
      dsimp only at hqi ⊢
      rw [hm'_q] at hqi
      obtain ⟨w', hsw, hwa, hrw, j, hj, hqj⟩ := hE.max_witness i hi u hqi hvt_u
      exact ⟨w', by rw [hm'_st, hsw], hwa, by rw [hm'_rk, hm'_rk, hrw], j, hj, by rw [hm'_q, hqj]⟩,
    fun i hi u hqi hvt_u w' hw' => by
      dsimp only at hqi ⊢
      rw [hm'_q] at hqi
      obtain ⟨j, hj, hqj⟩ := hE.min_witness i hi u hqi hvt_u w' hw'
      exact ⟨j, hj, by rw [hm'_q, hqj]⟩,
    fun i hi c u hqi hvt_u hc => by
      dsimp only at hqi ⊢
      rw [hm'_q] at hqi
      rw [hm'_rk]
      exact hE.max_popped_closed i hi c u hqi hvt_u hc,
    fun u hvt_u hum => ?_,
    fun u hpos => by dsimp only; rw [hm'_rk]; exact hE.rk_keep u hpos⟩
  · dsimp only at hrk_u ⊢
    rw [hm'_rk] at hrk_u
    rw [hpref_succ, List.count_append, List.count_singleton]
    dsimp only [m']
    by_cases hup : u = pred
    · subst hup
      rw [Function.update_self, beq_self_eq_true]
      have hdg := hE.deg_eq u hvt_u hrk_u
      dsimp only [p] at *
      simp only [ite_true]
      omega
    · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
        beq_eq_false_iff_ne.mpr (fun h => hup (Fin.ext h.symm))]
      simpa using hE.deg_eq u hvt_u hrk_u
  · dsimp only at hrk_u ⊢
    rw [hm'_rk] at hrk_u
    dsimp only [m']
    by_cases hup : u = pred
    · subst hup
      rw [Function.update_self]
      omega
    · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h)))]
      exact hE.deg_pos u hvt_u hrk_u
  · dsimp only
    rw [hm'_rk]
    rw [hpref_succ, List.mem_append, List.mem_singleton] at hum
    rcases hum with hprev | hnew
    · exact hE.pref_closed u hvt_u hprev
    · have hup : u = pred := Fin.ext hnew
      subst hup
      rw [hvt3] at hvt_u
      exact absurd hvt_u (by decide)

private theorem attrEdgeStep_min_all_in {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hrev : RevCSRIntact inst s)
    (he0 : e0 = s.mem (revOffBase (pInst inst) + cur.val))
    (hd : d < s.mem (revOffBase (pInst inst) + (cur.val + 1)) - e0)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_not_prev : ∀ i < qh, s.mem (queueBase (pInst inst) + i) ≠ cur.val)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hvt : inst.game.vtype pred = .min)
    (hdg1 : t.mem (degBase (pInst inst) + pred.val) = 1) :
    ∀ w ∈ inst.game.adj pred, ∃ j < qh + 1, t.mem (queueBase (pInst inst) + j) = w.val := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  let prefEdges : ℕ → List ℕ := fun k =>
    (List.range k).map fun j => s.mem (revEdgeBase p + (e0 + j))
  have hpref_succ : prefEdges (d + 1) = prefEdges d ++ [pred.val] := by
    simp only [prefEdges, List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  intro w hw_adj
  by_cases hwc : w = cur
  · subst w
    exact ⟨qh, by omega, by dsimp only [p]; rw [hE.q_pref qh (by omega), hcur_q]⟩
  · by_contra hnot
    have hnot_s : ¬∃ i < qh, s.mem (queueBase p + i) = w.val := fun ⟨i, hi, heq⟩ =>
      hnot ⟨i, by omega, by dsimp only [p] at heq ⊢; rw [hE.q_pref i (by omega), heq]⟩
    have hcur_cnt : (prefEdges d).count pred.val + 1 ≤ (inst.game.adj pred).count cur := by
      have hcnt_all := hrev.edge_count cur pred
      dsimp only at hcnt_all
      rw [← he0] at hcnt_all
      have hsub : (prefEdges (d + 1)).Sublist
          ((List.range (e1 - e0)).map fun j => s.mem (revEdgeBase p + (e0 + j))) := by
        have htake : List.range (d + 1) = (List.range (e1 - e0)).take (d + 1) := by
          rw [List.take_range, Nat.min_eq_left (by omega)]
        simpa [prefEdges, htake] using (List.take_sublist (d + 1) (List.range (e1 - e0))).map _
      have hle := hsub.count_le pred.val
      rw [hcnt_all, hpref_succ, List.count_append, List.count_singleton_self] at hle
      exact hle
    have hnot_c : ¬∃ i < qh, s.mem (queueBase p + i) = cur.val :=
      fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq
    have hfilt_ge := list_count_add_one_le_filter_length
      (fun x : Fin inst.game.n => decide (¬∃ i < qh, s.mem (queueBase p + i) = x.val))
      hwc (decide_eq_true hnot_c) (decide_eq_true hnot_s) hw_adj
    have hdeq := hE.deg_eq pred hvt hrk0
    dsimp only [prefEdges, p] at hdeq hcur_cnt hfilt_ge hdg1 ⊢
    omega

private theorem attrEdgeStep_skip {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur pred : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hmin_ne : ∀ u, inst.game.vtype u = .min →
      t.mem (rankBase (pInst inst) + u.val) = 0 → u ≠ pred)
    (hmax_ok : inst.game.vtype pred = .max → 0 < t.mem (rankBase (pInst inst) + pred.val)) :
    AttrEdgeInv inst π tLvl qh cur e0 s (d + 1) (st.1 + 1, st.2) t := by
  have hpref_succ :
      ((List.range (d + 1)).map fun j => s.mem (revEdgeBase (pInst inst) + (e0 + j))) =
        ((List.range d).map fun j =>
          s.mem (revEdgeBase (pInst inst) + (e0 + j))) ++ [pred.val] := by
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, hpred_s]
  refine ⟨by rw [hE.st1_eq, Nat.add_assoc], hE.qh_lt, hE.st2_le, hE.q_pref,
    hE.q_lt, hE.q_inj, hE.rk_le, hE.rk_pos_iff, hE.rk_ge_lvl, hE.rk_gt_iff, hE.rk_gt_popped,
    hE.rk_sound, fun u hvt_u hrk_u => ?_, hE.deg_pos, hE.max_witness, hE.min_witness,
    hE.max_popped_closed, fun u hvt_u hum => ?_, hE.rk_keep⟩
  · rw [hpref_succ, List.count_append, List.count_singleton,
      beq_eq_false_iff_ne.mpr (fun h => hmin_ne u hvt_u hrk_u (Fin.ext h.symm))]
    simpa using hE.deg_eq u hvt_u hrk_u
  · rw [hpref_succ, List.mem_append, List.mem_singleton] at hum
    rcases hum with hprev | hnew
    · exact hE.pref_closed u hvt_u hprev
    · rw [Fin.ext hnew]
      exact hmax_ok (Fin.ext hnew ▸ hvt_u)

private theorem attrEdgeStep_max_enqueue {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {tLvl qh : ℕ} {cur pred : Fin inst.game.n}
    {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hw : Fits w (memEnd (pInst inst) + 8)) (hfr : memEnd (pInst inst) ≤ t.frontier)
    (ht : tLvl ≤ inst.game.r) (hst2_lt : st.2 < inst.game.n)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_rk_eq : s.mem (rankBase (pInst inst) + cur.val) = inst.game.r + 1 - tLvl)
    (hcur_adj : cur ∈ inst.game.adj pred)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hvt2 : inst.game.vtype pred = .max)
    (hpred_rk : inst.game.permRank π pred = inst.game.r + 1 - tLvl)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t) :
    Memory.FramedTriple w t (do
      Memory.write (rankBase (pInst inst) + pred.val) (inst.game.r + 1 - tLvl)
      Memory.write (stratBase (pInst inst) + pred.val) cur.val
      Memory.write (queueBase (pInst inst) + st.2) pred.val
      pure (st.1 + 1, st.2 + 1)) 6
      (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
      (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let lvl := inst.game.r + 1 - tLvl
  have hpred_isLt := pred.isLt
  have hcur_isLt := cur.isLt
  have hqh_lt := hE.qh_lt
  have hst2_le := hE.st2_le
  have hrn := inst.game.r_le_n
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
    (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
    (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
    (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  let m' := Function.update (Function.update (Function.update t.mem
    (rankBase p + pred.val) lvl) (stratBase p + pred.val) cur.val)
    (queueBase p + st.2) pred.val
  have hm'_q_lt : ∀ i < st.2, m' (queueBase p + i) = t.mem (queueBase p + i) := fun i hi => by
    dsimp only [m']
    rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
      Function.update_of_ne (Ne.symm (strat_ne_queue pred.isLt)),
      Function.update_of_ne (Ne.symm (rank_ne_queue pred.isLt))]
  have hm'_rk : ∀ u : Fin inst.game.n, m' (rankBase p + u.val) =
      if u = pred then lvl else t.mem (rankBase p + u.val) := fun u => by
    dsimp only [m']
    rw [Function.update_of_ne (rank_ne_queue u.isLt),
      Function.update_of_ne (rank_ne_strat u.isLt)]
    by_cases hup : u = pred
    · subst hup
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))), ite_eq_right hup]
  have hm'_st : ∀ u : Fin inst.game.n, m' (stratBase p + u.val) =
      if u = pred then cur.val else t.mem (stratBase p + u.val) := fun u => by
    dsimp only [m']
    rw [Function.update_of_ne (strat_ne_queue u.isLt)]
    by_cases hup : u = pred
    · subst hup
      rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
        Function.update_of_ne (Ne.symm (rank_ne_strat pred.isLt)), ite_eq_right hup]
  refine Memory.FramedTriple.pure (hE.enqueue (t' := ⟨m', t.frontier⟩) ht hst2_lt hpred_s hrk0
    hpred_rk hm'_q_lt (by dsimp only [m']; rw [Function.update_self]) hm'_rk
    (fun u hup => by dsimp only; rw [hm'_st u, ite_eq_right hup])
    (fun u _ => by
      dsimp only [m']
      rw [Function.update_of_ne (deg_ne_queue u.isLt),
        Function.update_of_ne (Ne.symm (strat_ne_deg pred.isLt)),
        Function.update_of_ne (Ne.symm (rank_ne_deg pred.isLt))])
    (fun _ => by
      have hcur_pos : 0 < s.mem (rankBase (pInst inst) + cur.val) := by rw [hcur_rk_eq]; omega
      have hcur_ne : cur ≠ pred := fun h => by
        have hkp := hE.rk_keep cur hcur_pos
        rw [hcur_rk_eq] at hkp
        rw [h] at hkp
        dsimp only [p] at hrk0
        omega
      refine ⟨cur, by dsimp only; rw [hm'_st pred, ite_eq_left rfl], hcur_adj, ?_,
        qh, hqh_lt,
        by dsimp only; rw [hm'_q_lt qh hqh_lt, hE.q_pref qh (Nat.lt_succ_self qh), hcur_q]⟩
      dsimp only
      rw [hm'_rk cur, ite_eq_right hcur_ne, hE.rk_keep cur hcur_pos, hcur_rk_eq])
    (fun h => by rw [hvt2] at h; cases h))

private theorem attrEdgeStep_min_enqueue {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {tLvl qh : ℕ} {cur pred : Fin inst.game.n}
    {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (hw : Fits w (memEnd (pInst inst) + 8)) (hfr : memEnd (pInst inst) ≤ t.frontier)
    (ht : tLvl ≤ inst.game.r) (hst2_lt : st.2 < inst.game.n)
    (hpred_s : s.mem (revEdgeBase (pInst inst) + (e0 + d)) = pred.val)
    (hrk0 : t.mem (rankBase (pInst inst) + pred.val) = 0)
    (hvt3 : inst.game.vtype pred = .min)
    (hpred_not_gt : ¬(inst.game.r + 1 - tLvl < inst.game.permRank π pred))
    (hall_in : ∀ w ∈ inst.game.adj pred, ∃ j < qh + 1, t.mem (queueBase (pInst inst) + j) = w.val)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t) :
    Memory.FramedTriple w
      ⟨Function.update t.mem (degBase (pInst inst) + pred.val)
        (t.mem (degBase (pInst inst) + pred.val) - 1), t.frontier⟩
      (do
        Memory.write (rankBase (pInst inst) + pred.val) (inst.game.r + 1 - tLvl)
        Memory.write (queueBase (pInst inst) + st.2) pred.val
        pure (st.1 + 1, st.2 + 1)) 4
      (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
      (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let lvl := inst.game.r + 1 - tLvl
  have hpred_isLt := pred.isLt
  have hqh_lt := hE.qh_lt
  have hrn := inst.game.r_le_n
  have hpred_rk : inst.game.permRank π pred = lvl :=
    permRank_eq_of_mem_permAttr ht hpred_not_gt
      (mem_permAttr_of_min_step hvt3 fun w hw_adj => by
        obtain ⟨j, hj, hqj⟩ := hall_in w hw_adj
        have hw_pos : 0 < t.mem (rankBase p + w.val) :=
          (hE.rk_pos_iff w).mpr ⟨j, lt_of_lt_of_le hj (Nat.succ_le_of_lt hqh_lt), hqj⟩
        have hw_ge : lvl ≤ inst.game.permRank π w := by
          rw [← hE.rk_sound w hw_pos]
          exact hE.rk_ge_lvl w hw_pos
        exact (inst.game.lt_permRank_iff_mem_permAttr π w (Nat.sub_le _ _)).mp (by omega))
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
    (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
    (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
  let m' := Function.update (Function.update (Function.update t.mem
    (degBase p + pred.val) (t.mem (degBase p + pred.val) - 1))
    (rankBase p + pred.val) lvl) (queueBase p + st.2) pred.val
  have hm'_q_lt : ∀ i < st.2, m' (queueBase p + i) = t.mem (queueBase p + i) := fun i hi => by
    dsimp only [m']
    rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
      Function.update_of_ne (Ne.symm (rank_ne_queue pred.isLt)),
      Function.update_of_ne (Ne.symm (deg_ne_queue pred.isLt))]
  refine Memory.FramedTriple.pure (hE.enqueue (t' := ⟨m', t.frontier⟩) ht hst2_lt hpred_s hrk0
    hpred_rk hm'_q_lt (by dsimp only [m']; rw [Function.update_self])
    (fun u => by
      dsimp only [m']
      rw [Function.update_of_ne (rank_ne_queue u.isLt)]
      by_cases hup : u = pred
      · subst hup
        rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h))),
          Function.update_of_ne (rank_ne_deg u.isLt), ite_eq_right hup])
    (fun u _ => by
      dsimp only [m']
      rw [Function.update_of_ne (strat_ne_queue u.isLt),
        Function.update_of_ne (Ne.symm (rank_ne_strat pred.isLt)),
        Function.update_of_ne (strat_ne_deg u.isLt)])
    (fun u hup => by
      dsimp only [m']
      rw [Function.update_of_ne (deg_ne_queue u.isLt),
        Function.update_of_ne (Ne.symm (rank_ne_deg pred.isLt)),
        Function.update_of_ne (fun h => hup (Fin.ext (Nat.add_left_cancel h)))])
    (fun h => by rw [hvt3] at h; cases h)
    (fun _ w' hw' => by
      obtain ⟨j, hj, hqj⟩ := hall_in w' hw'
      have hj2 : j < st.2 := lt_of_lt_of_le hj (Nat.succ_le_of_lt hqh_lt)
      exact ⟨j, hj2, by dsimp only; rw [hm'_q_lt j hj2, hqj]⟩))

private theorem attrEdgeStep_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {cur : Fin inst.game.n} {e0 d : ℕ} {st : ℕ × ℕ} {s t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (hrev : RevCSRIntact inst s)
    (hrev_t : ∀ a, revEdgeBase (pInst inst) ≤ a → a < permBase (pInst inst) → t.mem a = s.mem a)
    (ht : tLvl ≤ inst.game.r)
    (he0 : e0 = s.mem (revOffBase (pInst inst) + cur.val))
    (hd : d < s.mem (revOffBase (pInst inst) + (cur.val + 1)) - e0)
    (hcur_q : s.mem (queueBase (pInst inst) + qh) = cur.val)
    (hcur_not_prev : ∀ i < qh, s.mem (queueBase (pInst inst) + i) ≠ cur.val)
    (hcur_rk_eq : s.mem (rankBase (pInst inst) + cur.val) = inst.game.r + 1 - tLvl)
    (hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl)
    (hE : AttrEdgeInv inst π tLvl qh cur e0 s d st t) :
    AttrEdgeSafe w ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st) t ∧
      Memory.FramedTriple w t
        (attrEdgeStep ((pInst inst, cur.val, inst.game.r + 1 - tLvl), st)) 9
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := ht_base
  let lvl := p.r + 1 - tLvl
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hed_lt_m : e0 + d < p.m := by omega
  have hst1_lt_m : st.1 < p.m := by rw [hE.st1_eq]; exact hed_lt_m
  have hpred_eq : t.mem (revEdgeBase p + st.1) = s.mem (revEdgeBase p + (e0 + d)) := by
    rw [hE.st1_eq]
    exact hrev_t _ (by ssg_omega) (by ssg_omega)
  let pred : Fin inst.game.n := ⟨s.mem (revEdgeBase p + (e0 + d)), hrev.edge_lt _ hed_lt_m⟩
  have hpred_lt : t.mem (revEdgeBase p + st.1) < p.n := by rw [hpred_eq]; exact pred.isLt
  have hdg_ge1 : t.mem (rankBase p + t.mem (revEdgeBase p + st.1)) = 0 →
      t.mem (vtypeAddr (t.mem (revEdgeBase p + st.1))) = 3 →
      1 ≤ t.mem (degBase p + t.mem (revEdgeBase p + st.1)) := by
    intro hrk0 hvt3
    rw [hpred_eq] at hrk0 hvt3 ⊢
    have hvt_min : inst.game.vtype pred = .min := by
      rw [ht_in.vtype pred] at hvt3
      exact (vtype_tag_eq_iff _).2.2.2.1.mp hvt3
    exact hE.deg_pos pred hvt_min hrk0
  refine ⟨⟨ht_base, hst1_lt_m, hE.st2_le, hpred_lt, hdg_ge1⟩, ?_⟩
  have hcur_adj : cur ∈ inst.game.adj pred := by
    have hcnt := hrev.edge_count cur pred
    dsimp only at hcnt
    rw [← he0] at hcnt
    have hmem : pred.val ∈ (List.range (e1 - e0)).map fun j => s.mem (revEdgeBase p + (e0 + j)) :=
      List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩
    have hpos : 0 < ((List.range (e1 - e0)).map fun j =>
        s.mem (revEdgeBase p + (e0 + j))).count pred.val := List.count_pos_iff.mpr hmem
    rw [hcnt] at hpos
    exact List.count_pos_iff.mp hpos
  have hst2_lt_of_rk0 : t.mem (rankBase p + pred.val) = 0 → st.2 < inst.game.n := fun hrk0 =>
    queue_len_lt_of_unranked hE.st2_le hE.q_lt hE.q_inj fun i hi heq => by
      have := (hE.rk_pos_iff pred).mpr ⟨i, hi, heq⟩
      dsimp only [p] at hrk0
      omega
  have hpred_not_gt : t.mem (rankBase p + pred.val) = 0 →
      ¬(lvl < inst.game.permRank π pred) := fun hrk0 hgt => by
    have := (hE.rk_gt_iff pred).mpr hgt
    dsimp only [lvl, p] at *
    omega
  have hpred_isLt := pred.isLt
  unfold attrEdgeStep
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
  rw [hpred_eq]
  change Memory.FramedTriple w t (do
    let rk ← Memory.read (rankBase p + pred.val)
    if rk = 0 then
      let vt ← Memory.read (vtypeAddr pred.val)
      if vt = 2 then
        Memory.write (rankBase p + pred.val) lvl
        Memory.write (stratBase p + pred.val) cur.val
        Memory.write (queueBase p + st.2) pred.val
        pure (st.1 + 1, st.2 + 1)
      else if vt = 3 then
        let dg ← Memory.read (degBase p + pred.val)
        let dg' := dg - 1
        Memory.write (degBase p + pred.val) dg'
        if dg' = 0 then
          Memory.write (rankBase p + pred.val) lvl
          Memory.write (queueBase p + st.2) pred.val
          pure (st.1 + 1, st.2 + 1)
        else
          pure (st.1 + 1, st.2)
      else
        pure (st.1 + 1, st.2)
    else
      pure (st.1 + 1, st.2)) 8 (Set.Ico (rankBase p) (reachBase p))
    (AttrEdgeInv inst π tLvl qh cur e0 s (d + 1))
  refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
  by_cases hrk0 : t.mem (rankBase p + pred.val) = 0
  · rw [ite_eq_left hrk0]
    refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
    have hvt_eq : t.mem (vtypeAddr pred.val) = (inst.game.vtype pred).tag := ht_in.vtype pred
    by_cases hvt2_tag : t.mem (vtypeAddr pred.val) = 2
    · rw [ite_eq_left hvt2_tag]
      have hvt2 : inst.game.vtype pred = .max :=
        (vtype_tag_eq_iff _).2.2.1.mp (hvt_eq.symm.trans hvt2_tag)
      have hcur_mem_pa : cur ∈ inst.game.permAttr π (inst.game.r - tLvl) :=
        (inst.game.lt_permRank_iff_mem_permAttr π cur (Nat.sub_le _ _)).mp (by omega)
      have hpred_rk : inst.game.permRank π pred = lvl :=
        permRank_eq_of_mem_permAttr ht (hpred_not_gt hrk0)
          (mem_permAttr_of_max_step hvt2 hcur_adj hcur_mem_pa)
      exact attrEdgeStep_max_enqueue hw hfr ht (hst2_lt_of_rk0 hrk0) rfl hcur_q hcur_rk_eq
        hcur_adj hrk0 hvt2 hpred_rk hE
    · rw [ite_eq_right hvt2_tag]
      by_cases hvt3_tag : t.mem (vtypeAddr pred.val) = 3
      · rw [ite_eq_left hvt3_tag]
        have hvt3 : inst.game.vtype pred = .min :=
          (vtype_tag_eq_iff _).2.2.2.1.mp (hvt_eq.symm.trans hvt3_tag)
        have hdg_le : t.mem (degBase p + pred.val) ≤ p.m := by
          have hdeq := hE.deg_eq pred hvt3 hrk0
          have hfl := List.length_filter_le
            (fun w : Fin inst.game.n =>
              decide (¬∃ i < qh, s.mem (queueBase (pInst inst) + i) = w.val))
            (inst.game.adj pred)
          have h1 := ssgOffset_succ inst.game pred.isLt
          have h2 := ssgOffset_le_m (G := inst.game) (u := pred.val + 1) pred.isLt
          rw [Fin.eta pred pred.isLt] at h1
          dsimp only [p] at *
          omega
        refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr) ?_
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr)
          (hw.of_le ((Nat.sub_le _ 1).trans (hdg_le.trans (by ssg_omega))))
          (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        by_cases hdg0 : t.mem (degBase p + pred.val) - 1 = 0
        · rw [ite_eq_left hdg0]
          have hdg1 : t.mem (degBase p + pred.val) = 1 :=
            Nat.le_antisymm (Nat.le_of_sub_eq_zero hdg0) (hE.deg_pos pred hvt3 hrk0)
          exact attrEdgeStep_min_enqueue hw hfr ht (hst2_lt_of_rk0 hrk0) rfl hrk0 hvt3
            (hpred_not_gt hrk0)
            (attrEdgeStep_min_all_in hrev he0 hd rfl hcur_q hcur_not_prev hE hrk0 hvt3 hdg1) hE
        · rw [ite_eq_right hdg0]
          have hdg_gt1 : 1 < t.mem (degBase (pInst inst) + pred.val) :=
            Nat.lt_of_le_of_ne (hE.deg_pos pred hvt3 hrk0) (fun h => hdg0 (by rw [← h]))
          exact Memory.FramedTriple.pure (attrEdgeStep_branch3 hE rfl hvt3 hdg_gt1)
      · rw [ite_eq_right hvt3_tag]
        have hvt_ne2 : inst.game.vtype pred ≠ .max := fun h =>
          hvt2_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.1.mpr h))
        have hvt_ne3 : inst.game.vtype pred ≠ .min := fun h =>
          hvt3_tag (hvt_eq.trans ((vtype_tag_eq_iff _).2.2.2.1.mpr h))
        exact Memory.FramedTriple.pure (attrEdgeStep_skip (pred := pred) hE rfl
          (fun u hvt_u _ h => hvt_ne3 (h ▸ hvt_u)) (fun h => absurd h hvt_ne2))
  · rw [ite_eq_right hrk0]
    exact Memory.FramedTriple.pure (attrEdgeStep_skip (pred := pred) hE rfl
      (fun _ _ hrk_u h => hrk0 (h ▸ hrk_u)) (fun _ => Nat.pos_of_ne_zero hrk0))

private theorem attrPopBody_spec {inst : SSGInstance} {w : ℕ} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh qt : ℕ} {s : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s) (hin : InputIntact inst s)
    (hrev : RevCSRIntact inst s) (ht : tLvl ≤ inst.game.r)
    (hinv : AttrQueueInv inst π tLvl qh qt s) (hlt : qh < qt) :
    AttrPopSafe w ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)) s ∧
      let cur : Fin inst.game.n := ⟨s.mem (queueBase (pInst inst) + qh), hinv.q_lt qh hlt⟩
      Memory.FramedTriple w s (attrPopBody ((pInst inst, inst.game.r + 1 - tLvl), (qh, qt)))
        (3 + 9 * (revAdj inst.game cur).length)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun st t =>
          st.1 = qh + 1 ∧ AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
          (∀ i < qh + 1, t.mem (queueBase (pInst inst) + i) = s.mem (queueBase (pInst inst) + i)) ∧
          (∀ u : Fin inst.game.n, 0 < s.mem (rankBase (pInst inst) + u.val) →
            t.mem (rankBase (pInst inst) + u.val) = s.mem (rankBase (pInst inst) + u.val)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, hwpow, hrn, hsn, hfr⟩ := hbase
  let cur : Fin inst.game.n := ⟨s.mem (queueBase p + qh), hinv.q_lt qh hlt⟩
  let e0 := s.mem (revOffBase p + cur.val)
  let e1 := s.mem (revOffBase p + (cur.val + 1))
  have he1_eq : e1 = e0 + (revAdj inst.game cur).length := hrev.off_succ cur
  have he_le : e0 ≤ e1 := by omega
  have he1_le_m : e1 ≤ p.m := hrev.off_le_m cur.isLt
  have hdiff : e1 - e0 = (revAdj inst.game cur).length := by omega
  have hcur_not_prev : ∀ i < qh, s.mem (queueBase p + i) ≠ cur.val := fun i hi h => by
    have := hinv.q_inj i (lt_trans hi hlt) qh hlt h
    omega
  have hcur_rk_pos : 0 < s.mem (rankBase p + cur.val) :=
    (hinv.rk_pos_iff cur).mpr ⟨qh, hlt, rfl⟩
  have hcur_rk_eq : s.mem (rankBase p + cur.val) = inst.game.r + 1 - tLvl := by
    have hge := hinv.rk_ge_lvl cur hcur_rk_pos
    have hnotgt : ¬(inst.game.r + 1 - tLvl < s.mem (rankBase p + cur.val)) := fun hgt => by
      obtain ⟨i, hi, heq⟩ := hinv.rk_gt_popped cur hgt
      exact hcur_not_prev i hi heq
    dsimp only [p] at *
    omega
  have hcur_permRank : inst.game.permRank π cur = inst.game.r + 1 - tLvl := by
    rw [← hinv.rk_sound cur hcur_rk_pos, hcur_rk_eq]
  have hedge := Memory.FramedTriple.iterate (w := w) (s := s)
    (d := (p, cur.val, inst.game.r + 1 - tLvl)) (n := e1 - e0) (a₀ := (e0, qt))
    (body := attrEdgeStep) (safe := AttrEdgeSafe) (c := 9)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun st t => AttrQueueInv inst π tLvl (qh + 1) st.2 t ∧
      (∀ i < qh + 1, t.mem (queueBase p + i) = s.mem (queueBase p + i)) ∧
      (∀ u : Fin inst.game.n, 0 < s.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = s.mem (rankBase p + u.val)))
    (AttrEdgeInv inst π tLvl qh cur e0 s)
    ⟨by omega, hlt, hinv.qt_le, fun _ _ => rfl, hinv.q_lt, hinv.q_inj, hinv.rk_le,
      hinv.rk_pos_iff, hinv.rk_ge_lvl, hinv.rk_gt_iff, hinv.rk_gt_popped, hinv.rk_sound,
      fun u hvt hrk => by simpa using hinv.deg_eq u hvt hrk, hinv.deg_pos, hinv.max_witness,
      hinv.min_witness, hinv.max_popped_closed, fun _ _ h => by simp at h, fun _ _ => rfl⟩
    (fun d hd st t hE hmod => by
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      have hrev_t : ∀ a, revEdgeBase p ≤ a → a < permBase p → t.mem a = s.mem a := fun a _ h2 =>
        mem_eq_of_modifies_Ico_lt hfr hmod (lt_of_lt_of_le h2 (by ssg_omega))
          (lt_of_lt_of_le h2 (by ssg_omega))
      exact attrEdgeStep_spec ht_base ht_in hrev hrev_t ht rfl hd rfl hcur_not_prev
        hcur_rk_eq hcur_permRank hE)
    (fun st t hE _ => by
      refine ⟨⟨by have := hE.qh_lt; omega, hE.st2_le, hE.q_lt, hE.q_inj, hE.rk_le, hE.rk_pos_iff,
        hE.rk_ge_lvl, hE.rk_gt_iff,
        fun u hgt => by obtain ⟨i, hi, heq⟩ := hE.rk_gt_popped u hgt; exact ⟨i, by omega, heq⟩,
        hE.rk_sound, fun u hvt_u hrk_u => ?_, hE.deg_pos, hE.max_witness, hE.min_witness,
        fun i hi c u hqi hvt_u hc => ?_⟩, hE.q_pref, hE.rk_keep⟩
      · have hdeq := hE.deg_eq u hvt_u hrk_u
        have hcnt_cur : ((List.range (e1 - e0)).map fun j =>
            s.mem (revEdgeBase p + (e0 + j))).count u.val = (inst.game.adj u).count cur :=
          hrev.edge_count cur u
        have hfilt_split := list_filter_length_split_single
          (fun w : Fin inst.game.n => decide (¬∃ i < qh, s.mem (queueBase p + i) = w.val))
          (fun w : Fin inst.game.n => decide (¬∃ i < qh + 1, t.mem (queueBase p + i) = w.val))
          (decide_eq_true fun ⟨i, hi, heq⟩ => hcur_not_prev i hi heq)
          (decide_eq_false (not_not.mpr
            ⟨qh, by omega, by dsimp only [p]; exact hE.q_pref qh (by omega)⟩))
          (fun x hxc => by
            apply decide_eq_decide.mpr
            refine not_congr ⟨fun ⟨i, hi, heq⟩ => ⟨i, by omega, by
                dsimp only [p] at heq ⊢
                rw [hE.q_pref i (by omega), heq]⟩,
              fun ⟨i, hi, heq⟩ => by
                by_cases hiq : i = qh
                · subst i
                  dsimp only [p] at heq
                  rw [hE.q_pref qh (by omega)] at heq
                  exact absurd (Fin.ext heq.symm) hxc
                · exact ⟨i, by omega, by
                    dsimp only [p] at heq ⊢
                    rw [← hE.q_pref i (by omega), heq]⟩⟩)
          (inst.game.adj u)
        dsimp only [p] at hdeq hcnt_cur hfilt_split ⊢
        omega
      · by_cases hiq : i = qh
        · subst i
          rw [hE.q_pref qh (by omega)] at hqi
          have hceq : c = cur := Fin.ext hqi.symm
          subst c
          have hcnt_pos : 0 < ((List.range (e1 - e0)).map fun j =>
              s.mem (revEdgeBase p + (e0 + j))).count u.val := by
            rw [hrev.edge_count cur u]
            exact List.count_pos_iff.mpr hc
          exact hE.pref_closed u hvt_u (List.count_pos_iff.mp hcnt_pos)
        · exact hE.max_popped_closed i (by omega) c u hqi hvt_u hc)
  have hqh_lt_n : qh < p.n := lt_of_lt_of_le hlt hinv.qt_le
  refine ⟨⟨hbase, hqh_lt_n, hinv.qt_le, hinv.q_lt qh hlt, he_le, he1_le_m, hedge.1⟩, ?_⟩
  unfold attrPopBody
  refine (Memory.FramedTriple.call (c₂ := 1 + (1 + 9 * (e1 - e0)))
    (ssg_read_ft hfr (by ssg_omega) rfl) Set.Subset.rfl fun cval t ⟨hc, ht⟩ _ => ?_).mono
      (by dsimp only [cur, p] at hdiff ⊢; omega) fun _ _ h => h
  subst cval
  subst t
  refine Memory.FramedTriple.call
    (ssg_read_ft hfr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left cur.isLt _) (by ssg_omega)) rfl)
    Set.Subset.rfl fun v0 t ⟨hv0, ht⟩ _ => ?_
  subst v0
  subst t
  refine Memory.FramedTriple.call
    (ssg_read_ft (v := e1) hfr
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.add_lt_add_left cur.isLt _) 1) (by ssg_omega))
      (by rw [Nat.add_assoc])) Set.Subset.rfl
    fun v1 t ⟨hv1, ht⟩ _ => ?_
  subst v1
  subst t
  refine (Memory.FramedTriple.call (c₂ := 0) hedge.2 Set.Subset.rfl
    fun res t hpost _ => ?_).mono (by omega) fun _ _ h => h
  exact Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
    ⟨rfl, hpost.1, hpost.2.1, hpost.2.2⟩

/-! ## Stage specifications for `runNestedAttrBFS` -/

private theorem attrResetLoop_spec {inst : SSGInstance} {w : ℕ} {s₀ : Memory.State}
    (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀) :
    iterationSafe attrResetStep AttrResetSafe w (pInst inst) (pInst inst).n 0 s₀ ∧
      Memory.FramedTriple w s₀ (iterate attrResetStep (pInst inst) (pInst inst).n 0)
        (5 * (pInst inst).n) (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t =>
          (∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0) ∧
          (∀ u : Fin inst.game.n,
            t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr⟩ := hbase
  exact Memory.FramedTriple.iterate (w := w) (s := s₀) (d := p) (n := p.n)
    (a₀ := 0) (body := attrResetStep) (safe := AttrResetSafe) (c := 5)
    (S := Set.Ico (rankBase p) (reachBase p))
    (fun k idx t => idx = k ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (rankBase p + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, u.val < k → t.mem (degBase p + u.val) = (inst.game.adj u).length))
    ⟨rfl, fun _ h => by omega, fun _ h => by omega⟩
    (fun k hk idx t ⟨hidx, hrk, hdg⟩ hmod => by
      subst idx
      have ht_base := ssgBaseSafe_of_modifies hbase hmod
      have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
      have ht_in := hin.of_modifies_Ico hfr hmod (by ssg_omega)
      have hs0 : t.mem (offAddr p k) = ssgOffset inst.game k := ht_in.off ⟨k, by omega⟩
      have hs1 : t.mem (offAddr p (k + 1)) = ssgOffset inst.game (k + 1) :=
        ht_in.off ⟨k + 1, by omega⟩
      have hdiff : ssgOffset inst.game (k + 1) - ssgOffset inst.game k =
          (inst.game.adj ⟨k, hk⟩).length := by
        rw [ssgOffset_succ inst.game hk]
        omega
      have hle_m : (inst.game.adj ⟨k, hk⟩).length ≤ p.m := by
        have := ssgOffset_le_m (G := inst.game) (u := k + 1) hk
        rw [ssgOffset_succ inst.game hk] at this
        omega
      refine ⟨⟨ht_base, hk, by rw [hs0, hs1]; exact ssgOffset_mono (by omega)⟩, ?_⟩
      unfold attrResetStep
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t)
        (hw.of_le (by rw [hs0, hs1, hdiff]; ssg_omega))
        (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
      refine Memory.FramedTriple.pure ⟨rfl, fun u hu => ?_, fun u hu => ?_⟩
      · dsimp only
        rw [Function.update_of_ne (by have := u.isLt; ssg_omega),
          Function.update_of_ne (by have := u.isLt; ssg_omega)]
        by_cases huk : u.val = k
        · rw [huk, Function.update_self]
        · rw [Function.update_of_ne (by omega)]
          exact hrk u (by omega)
      · dsimp only
        by_cases huk : u.val = k
        · rw [huk, Function.update_self, hs0, hs1, hdiff]
          exact congrArg (fun x => (inst.game.adj x).length) (Fin.ext huk.symm)
        · have := u.isLt
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega),
            Function.update_of_ne (by ssg_omega)]
          exact hdg u (by omega))
    (fun _ t ⟨_, hrk, hdg⟩ _ => ⟨fun u => hrk u u.isLt, fun u => hdg u u.isLt⟩)

private theorem attrDrainQueue_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {tLvl qh qt : ℕ} {t_in : Memory.State}
    (ht : tLvl ≤ inst.game.r)
    (ht_base : ssgBaseSafe w (pInst inst) t_in) (ht_in : InputIntact inst t_in)
    (ht_rev : RevCSRIntact inst t_in) (hinv : AttrQueueInv inst π tLvl qh qt t_in) :
    whileSafe (fun _ st => st.1 < st.2) attrPopBody AttrPopSafe w
      (pInst inst, (pInst inst).r + 1 - tLvl) (pInst inst).n (qh, qt) t_in ∧
    Memory.FramedTriple w t_in
      (boundedWhile (fun _ st => st.1 < st.2) attrPopBody
        (pInst inst, (pInst inst).r + 1 - tLvl) (pInst inst).n (qh, qt))
      (3 * (pInst inst).n + 9 * (pInst inst).m)
      (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
      fun st t => st.1 = st.2 ∧ AttrQueueInv inst π tLvl st.1 st.2 t ∧
        ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase (pInst inst) + u.val) →
          t.mem (rankBase (pInst inst) + u.val) = t_in.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let popPot : ℕ × ℕ → Memory.State → ℕ := fun st t =>
    3 * (p.n - st.1) + 9 * ∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n =>
      ¬∃ i < st.1, t.mem (queueBase p + i) = u.val), (revAdj inst.game u).length
  have hpopPot_le : popPot (qh, qt) t_in ≤ 3 * p.n + 9 * p.m := by
    have hsum : (∑ u ∈ Finset.univ.filter (fun u : Fin inst.game.n =>
          ¬∃ i < qh, t_in.mem (queueBase p + i) = u.val), (revAdj inst.game u).length) ≤ p.m :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq (sum_revAdj_length inst.game)
    dsimp only [popPot]
    omega
  have hwh := framedTriple_boundedWhile_potential (w := w) (d := (p, p.r + 1 - tLvl))
    (guard := fun _ st => st.1 < st.2) (body := attrPopBody) (safe := AttrPopSafe)
    (S := Set.Ico (rankBase p) (reachBase p)) (N := p.n) (a₀ := (qh, qt))
    (inv := fun st t => ssgBaseSafe w p t ∧ InputIntact inst t ∧ RevCSRIntact inst t ∧
      AttrQueueInv inst π tLvl st.1 st.2 t ∧
      ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase p + u.val) →
        t.mem (rankBase p + u.val) = t_in.mem (rankBase p + u.val))
    (rank := fun st _ => p.n - st.1) (pot := popPot)
    (fun st t ⟨hb, hi, hr, hq, hkeep⟩ hg => by
      obtain ⟨hsafe, hft⟩ := attrPopBody_spec hb hi hr ht hq hg
      let cur : Fin inst.game.n := ⟨t.mem (queueBase p + st.1), hq.q_lt st.1 hg⟩
      refine ⟨hsafe, 3 + 9 * (revAdj inst.game cur).length, ?_⟩
      refine (framedTriple_and_modifies hft).mono le_rfl
        fun st' t' ⟨hmod', hst1', hq', hq_same, hrk_same⟩ => ?_
      have hb' := ssgBaseSafe_of_modifies hb hmod'
      have hi' := hi.of_modifies_Ico hb.2.2.2.2 hmod' (by ssg_omega)
      have hr' := hr.of_modifies_Ico hb.2.2.2.2 hmod' (by ssg_omega)
      have hkeep' : ∀ u : Fin inst.game.n, 0 < t_in.mem (rankBase p + u.val) →
          t'.mem (rankBase p + u.val) = t_in.mem (rankBase p + u.val) := fun u hpos => by
        have hprev := hkeep u hpos
        rw [hrk_same u (hprev ▸ hpos), hprev]
      let U : Finset (Fin inst.game.n) := Finset.univ.filter fun u =>
        ¬∃ i < st.1, t.mem (queueBase p + i) = u.val
      let U' : Finset (Fin inst.game.n) := Finset.univ.filter fun u =>
        ¬∃ i < st'.1, t'.mem (queueBase p + i) = u.val
      have hU_eq : U = insert cur U' := by
        ext u
        simp only [U, U', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hst1']
        constructor
        · intro hnot
          by_cases huc : u = cur
          · exact Or.inl huc
          · refine Or.inr fun ⟨i, hi, heq⟩ => ?_
            by_cases hi1 : i = st.1
            · subst i
              rw [hq_same st.1 (by omega)] at heq
              exact huc (Fin.ext heq.symm)
            · exact hnot ⟨i, by omega, by rw [← hq_same i (by omega), heq]⟩
        · rintro (rfl | hnot') ⟨i, hi, heq⟩
          · have := hq.q_inj i (lt_trans hi hg) st.1 hg heq
            omega
          · exact hnot' ⟨i, by omega, by rw [hq_same i (by omega), heq]⟩
      have hcur_not : cur ∉ U' := by
        simp only [U', Finset.mem_filter, Finset.mem_univ, true_and, hst1', not_not]
        exact ⟨st.1, by omega, hq_same st.1 (by omega)⟩
      have hsum_drop : (∑ u ∈ U, (revAdj inst.game u).length) =
          (revAdj inst.game cur).length + ∑ u ∈ U', (revAdj inst.game u).length := by
        rw [hU_eq, Finset.sum_insert hcur_not]
      have hst1_lt : st.1 < p.n := lt_of_lt_of_le hg hq.qt_le
      refine ⟨⟨hb', hi', hr', hst1'.symm ▸ hq', hkeep'⟩, by omega, ?_⟩
      change 3 + 9 * (revAdj inst.game cur).length +
          (3 * (p.n - st'.1) + 9 * ∑ u ∈ U', (revAdj inst.game u).length) ≤
        3 * (p.n - st.1) + 9 * ∑ u ∈ U, (revAdj inst.game u).length
      rw [hsum_drop, hst1']
      omega)
    (fun st t ⟨_, _, _, hq, _⟩ hr0 => by have := hq.qt_le; omega)
    ⟨ht_base, ht_in, ht_rev, hinv, fun _ _ => rfl⟩ (by omega)
  exact ⟨hwh.1, hwh.2.mono hpopPot_le fun st t ⟨⟨_, _, _, hq, hkeep⟩, hng⟩ =>
    ⟨by have := hq.qh_le; omega, hq, hkeep⟩⟩

private theorem attrDrained_complete {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qt : ℕ} {t : Memory.State} (ht : tLvl ≤ inst.game.r)
    (hq : AttrQueueInv inst π tLvl qt qt t)
    (hseed : if h0 : tLvl = 0 then
        ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
          0 < t.mem (rankBase (pInst inst) + u.val)
      else
        0 < t.mem (rankBase (pInst inst) +
          (inst.game.randomVertex (π ⟨inst.game.r - tLvl, by omega⟩)).val)) :
    ∀ u : Fin inst.game.n,
      inst.game.r + 1 - tLvl ≤ inst.game.permRank π u ↔
        0 < t.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  intro u
  constructor
  · intro hge
    have hmem : u ∈ inst.game.permAttr π (inst.game.r - tLvl) :=
      (inst.game.lt_permRank_iff_mem_permAttr π u (Nat.sub_le _ _)).mp (by omega)
    have hT_ok : ∀ w ∈ inst.game.permTarget π (inst.game.r - tLvl),
        0 < t.mem (rankBase p + w.val) := by
      intro w hw
      rw [inst.game.mem_permTarget_iff] at hw
      rcases hw with hs1 | ⟨j, hj, rfl⟩
      · by_cases h0 : tLvl = 0
        · rw [dite_eq_left h0] at hseed
          exact hseed w hs1
        · have hrk := inst.game.permRank_sink1 π hs1
          have := (hq.rk_gt_iff w).mpr (by omega)
          dsimp only [p]
          omega
      · by_cases h0 : tLvl = 0
        · have := j.isLt
          omega
        · rw [dite_eq_right h0] at hseed
          by_cases hjeq : j.val = inst.game.r - tLvl
          · have hj' : j = ⟨inst.game.r - tLvl, by omega⟩ := Fin.ext hjeq
            rw [hj']
            exact hseed
          · have hrk := inst.game.permRank_randomVertex π j
            have := (hq.rk_gt_iff (inst.game.randomVertex (π j))).mpr (by omega)
            dsimp only [p]
            omega
    have hind : ∀ d (w : Fin inst.game.n),
        w ∈ (inst.game.maxAttrStep^[d]) (inst.game.permTarget π (inst.game.r - tLvl)) →
        0 < t.mem (rankBase p + w.val) := by
      intro d
      induction d with
      | zero => exact hT_ok
      | succ d ih =>
        intro w hw
        rw [Function.iterate_succ_apply', inst.game.mem_maxAttrStep_iff] at hw
        rcases hw with hprev | hstep
        · exact ih w hprev
        · cases hvt : inst.game.vtype w with
          | sink0 | sink1 | avg =>
            rw [hvt] at hstep
            exact False.elim hstep
          | max =>
            rw [hvt] at hstep
            obtain ⟨z, hz_adj, hz_d⟩ := hstep
            obtain ⟨i, hi, hqi⟩ := (hq.rk_pos_iff z).mp (ih z hz_d)
            exact hq.max_popped_closed i hi z w hqi hvt hz_adj
          | min =>
            rw [hvt] at hstep
            by_contra hnotpos
            have hrk0 : t.mem (rankBase p + w.val) = 0 := by omega
            have hdeq := hq.deg_eq w hvt hrk0
            have hdpos := hq.deg_pos w hvt hrk0
            have hfilt_nil : ((inst.game.adj w).filter fun z =>
                decide (¬∃ i < qt, t.mem (queueBase p + i) = z.val)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro z hz
              simp only [decide_eq_true_eq, not_not]
              exact (hq.rk_pos_iff z).mp (ih z (hstep z hz))
            rw [hfilt_nil, List.length_nil] at hdeq
            omega
    exact hind inst.game.n u hmem
  · intro hpos
    rw [← hq.rk_sound u hpos]
    exact hq.rk_ge_lvl u hpos

private def prefSink1 (G : SimpleStochasticGame) (k : ℕ) : List (Fin G.n) :=
  ((List.finRange G.n).take k).filter fun u => G.vtype u == .sink1

private theorem prefSink1_len_le (G : SimpleStochasticGame) {k : ℕ} :
    (prefSink1 G k).length ≤ k :=
  (List.length_filter_le _ _).trans (by simp)

private theorem prefSink1_succ (G : SimpleStochasticGame) {k : ℕ} (hk : k < G.n) :
    prefSink1 G (k + 1) =
      if G.vtype ⟨k, hk⟩ == .sink1 then prefSink1 G k ++ [⟨k, hk⟩] else prefSink1 G k := by
  have htake : (List.finRange G.n).take (k + 1) = (List.finRange G.n).take k ++ [⟨k, hk⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hk)]
    simp [List.getElem_finRange]
  simp only [prefSink1, htake, List.filter_append, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

private theorem seedSink1_attrQueueInv {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {res : ℕ × ℕ} {t' : Memory.State}
    (hres : res = (inst.game.n, (prefSink1 inst.game inst.game.n).length))
    (hq_s : ∀ j (hj : j < (prefSink1 inst.game inst.game.n).length),
      t'.mem (queueBase (pInst inst) + j) = ((prefSink1 inst.game inst.game.n)[j]'hj).val)
    (hrk_s : ∀ u : Fin inst.game.n, t'.mem (rankBase (pInst inst) + u.val) =
      if u.val < inst.game.n ∧ inst.game.vtype u = .sink1 then inst.game.r + 1 else 0)
    (hdg_s : ∀ u : Fin inst.game.n,
      t'.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) :
    AttrQueueInv inst π 0 0 res.2 t' ∧
      ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
        0 < t'.mem (rankBase (pInst inst) + u.val) := by
  have hres2 : res.2 = (prefSink1 inst.game inst.game.n).length := congrArg Prod.snd hres
  have hnd : (prefSink1 inst.game inst.game.n).Nodup :=
    (List.nodup_finRange inst.game.n).take.filter _
  have hmem_ps1 : ∀ u : Fin inst.game.n,
      u ∈ prefSink1 inst.game inst.game.n ↔ inst.game.vtype u = .sink1 := by
    intro u
    have htake : (List.finRange inst.game.n).take inst.game.n = List.finRange inst.game.n :=
      List.take_of_length_le (by simp)
    simp [prefSink1, htake, List.mem_finRange]
  refine ⟨⟨Nat.zero_le _, by
      rw [hres2]
      exact prefSink1_len_le inst.game,
    fun i hi => by
      rw [hq_s i (by omega)]
      exact ((prefSink1 inst.game inst.game.n)[i]'(by omega)).isLt,
    fun i hi j hj heq => by
      rw [hq_s i (by omega), hq_s j (by omega)] at heq
      exact (List.Nodup.getElem_inj_iff hnd).mp (Fin.ext heq),
    fun u => by
      rw [hrk_s u]
      split_ifs <;> omega,
    fun u => ?_,
    fun u hpos => by
      rw [hrk_s u] at hpos ⊢
      split_ifs at hpos ⊢ <;> omega,
    fun u => by
      rw [hrk_s u]
      have hle := inst.game.permRank_le π u
      exact ⟨fun h => by split_ifs at h <;> omega, fun h => by omega⟩,
    fun u hgt => by
      rw [hrk_s u] at hgt
      split_ifs at hgt <;> omega,
    fun u hpos => by
      rw [hrk_s u] at hpos ⊢
      split_ifs at hpos ⊢ with hc
      · exact (inst.game.permRank_sink1 π hc.2).symm
      · omega,
    fun u _ _ => by
      rw [hdg_s u]
      simp,
    fun u _ _ => by
      rw [hdg_s u]
      exact List.length_pos_iff.mpr (inst.game.adj_ne_nil u),
    fun i hi u hqi hmax => by
      have hu_eq : u = (prefSink1 inst.game inst.game.n)[i]'(by omega) :=
        Fin.ext (by rw [← hqi, hq_s i (by omega)])
      rw [hu_eq, (hmem_ps1 _).mp (List.getElem_mem _)] at hmax
      exact absurd hmax (by decide),
    fun i hi u hqi hmin => by
      have hu_eq : u = (prefSink1 inst.game inst.game.n)[i]'(by omega) :=
        Fin.ext (by rw [← hqi, hq_s i (by omega)])
      rw [hu_eq, (hmem_ps1 _).mp (List.getElem_mem _)] at hmin
      exact absurd hmin (by decide),
    fun _ hi => by omega⟩,
    fun u hs1 => by
      rw [hrk_s u, ite_eq_left ⟨u.isLt, hs1⟩]
      omega⟩
  rw [hrk_s u]
  constructor
  · intro hpos
    have hs1 : inst.game.vtype u = .sink1 := by
      by_contra h
      rw [ite_eq_right (fun h' => h h'.2)] at hpos
      omega
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hmem_ps1 u).mpr hs1)
    exact ⟨i, by omega, by rw [hq_s i hi, hget]⟩
  · rintro ⟨i, hi, heq⟩
    have hs1 : inst.game.vtype ((prefSink1 inst.game inst.game.n)[i]'(by omega)) = .sink1 :=
      (hmem_ps1 _).mp (List.getElem_mem _)
    have hu_eq : u = (prefSink1 inst.game inst.game.n)[i]'(by omega) :=
      Fin.ext (by rw [← heq, hq_s i (by omega)])
    rw [hu_eq, ite_eq_left ⟨((prefSink1 inst.game inst.game.n)[i]'(by omega)).isLt, hs1⟩]
    omega

private theorem seedSink1Loop_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (hrk0 : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0)
    (hdg0 : ∀ u : Fin inst.game.n,
      t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) :
    iterationSafe seedSink1Step SeedSink1Safe w (pInst inst) (pInst inst).n (0, 0) t ∧
      Memory.FramedTriple w t (iterate seedSink1Step (pInst inst) (pInst inst).n (0, 0))
        (3 * (pInst inst).n) (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun res t' => AttrQueueInv inst π 0 0 res.2 t' ∧
          ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
            0 < t'.mem (rankBase (pInst inst) + u.val) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have ⟨hw, _, hrn, _, hfr_t⟩ := ht_base
  exact Memory.FramedTriple.iterate (w := w) (s := t) (d := p) (n := p.n)
    (a₀ := (0, 0)) (body := seedSink1Step) (safe := SeedSink1Safe) (c := 3)
    (S := Set.Ico (rankBase p) (reachBase p))
    (fun k res t' => res = (k, (prefSink1 inst.game k).length) ∧
      (∀ j (hj : j < (prefSink1 inst.game k).length),
        t'.mem (queueBase p + j) = ((prefSink1 inst.game k)[j]'hj).val) ∧
      (∀ u : Fin inst.game.n, t'.mem (rankBase p + u.val) =
        if u.val < k ∧ inst.game.vtype u = .sink1 then p.r + 1 else 0) ∧
      (∀ u : Fin inst.game.n, t'.mem (degBase p + u.val) = (inst.game.adj u).length))
    ⟨by simp [prefSink1], fun _ h => by simp [prefSink1] at h,
      fun u => by simp [hrk0 u], hdg0⟩
    (fun k hk res t' ⟨hres, hq_s, hrk_s, hdg_s⟩ hmod' => by
      subst hres
      have ht'_base := ssgBaseSafe_of_modifies ht_base hmod'
      have hfr_t' : memEnd p ≤ t'.frontier := ht'_base.2.2.2.2
      have ht'_in := ht_in.of_modifies_Ico hfr_t hmod' (by ssg_omega)
      have hlen_le : (prefSink1 inst.game k).length ≤ p.n :=
        (prefSink1_len_le inst.game).trans (Nat.le_of_lt hk)
      have hlen_lt : (prefSink1 inst.game k).length < p.n :=
        lt_of_le_of_lt (prefSink1_len_le inst.game) hk
      have hvt : t'.mem (vtypeAddr k) = (inst.game.vtype ⟨k, hk⟩).tag := ht'_in.vtype ⟨k, hk⟩
      refine ⟨⟨ht'_base, hk, hlen_le⟩, ?_⟩
      unfold seedSink1Step
      refine Memory.FramedTriple.read_bind (lt_of_lt_of_le (by ssg_omega) hfr_t') ?_
      by_cases h1 : t'.mem (vtypeAddr k) = 1
      · rw [ite_eq_left h1]
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
          (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        refine Memory.FramedTriple.write_bind_of_mem (lt_of_lt_of_le (by ssg_omega) hfr_t')
          (hw.of_le (by ssg_omega)) (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩) ?_
        have hs1 : inst.game.vtype ⟨k, hk⟩ = .sink1 :=
          (vtype_tag_eq_iff _).2.1.mp (hvt.symm.trans h1)
        have hbeq : (inst.game.vtype ⟨k, hk⟩ == .sink1) = true := by simp [hs1]
        have hs := prefSink1_succ inst.game hk
        rw [ite_eq_left hbeq] at hs
        refine Memory.FramedTriple.pure ⟨by rw [hs, List.length_append]; simp,
          fun j hj => ?_, fun u => ?_, fun u => ?_⟩
        · dsimp only
          by_cases hlast : j = (prefSink1 inst.game k).length
          · subst hlast
            simp [hs]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by ssg_omega)]
            have hj' : j < (prefSink1 inst.game k).length := by
              rw [hs, List.length_append] at hj
              simp at hj
              omega
            rw [hq_s j hj']
            simp [hs, List.getElem_append_left hj']
        · dsimp only
          rw [Function.update_of_ne (by have := u.isLt; ssg_omega)]
          by_cases huk : u.val = k
          · have huf : u = ⟨k, hk⟩ := Fin.ext huk
            rw [huk, Function.update_self, huf, hs1, ite_eq_left ⟨by omega, rfl⟩]
          · rw [Function.update_of_ne (by omega), hrk_s u]
            by_cases hu_lt : u.val < k
            · by_cases hvs : inst.game.vtype u = .sink1
              · rw [ite_eq_left ⟨hu_lt, hvs⟩, ite_eq_left ⟨by omega, hvs⟩]
              · rw [ite_eq_right (fun h => hvs h.2), ite_eq_right (fun h => hvs h.2)]
            · rw [ite_eq_right (fun h => hu_lt h.1), ite_eq_right (fun h => by omega)]
        · dsimp only
          rw [Function.update_of_ne (by have := u.isLt; ssg_omega),
            Function.update_of_ne (by have := u.isLt; ssg_omega)]
          exact hdg_s u
      · rw [ite_eq_right h1]
        have hns1 : inst.game.vtype ⟨k, hk⟩ ≠ .sink1 := fun h =>
          h1 (hvt.trans ((vtype_tag_eq_iff _).2.1.mpr h))
        have hbeq : ¬((inst.game.vtype ⟨k, hk⟩ == .sink1) = true) := by simp [hns1]
        have hs := prefSink1_succ inst.game hk
        rw [ite_eq_right hbeq] at hs
        refine Memory.FramedTriple.pure ⟨by rw [hs], fun j hj => ?_, fun u => ?_, hdg_s⟩
        · have hj' : j < (prefSink1 inst.game k).length := by rwa [hs] at hj
          rw [hq_s j hj']
          congr 1
          simp [hs]
        · rw [hrk_s u]
          by_cases hu_lt : u.val < k
          · by_cases hvs : inst.game.vtype u = .sink1
            · rw [ite_eq_left ⟨hu_lt, hvs⟩, ite_eq_left ⟨by omega, hvs⟩]
            · rw [ite_eq_right (fun h => hvs h.2), ite_eq_right (fun h => hvs h.2)]
          · rw [ite_eq_right (fun h => hu_lt h.1), ite_eq_right fun ⟨hlt, hvt_u⟩ => by
              have huk : u = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
              exact hns1 (huk ▸ hvt_u)])
    (fun res t' ⟨hres, hq_s, hrk_s, hdg_s⟩ _ => seedSink1_attrQueueInv hres hq_s hrk_s hdg_s)

private def AttrLevelInv (inst : SSGInstance) (π : Equiv.Perm (Fin inst.game.r))
    (tLvl : ℕ) (st : ℕ × ℕ × ℕ) (t : Memory.State) : Prop :=
  st.1 = tLvl ∧ st.2.1 = st.2.2 ∧
    if tLvl = 0 then
      st.2.1 = 0 ∧
      (∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0) ∧
      (∀ u : Fin inst.game.n, t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length)
    else
      AttrQueueInv inst π (tLvl - 1) st.2.1 st.2.2 t ∧
      ∀ u : Fin inst.game.n,
        inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank π u ↔
          0 < t.mem (rankBase (pInst inst) + u.val)

private theorem attrLevelStep_zero_spec {inst : SSGInstance} {w : ℕ}
    {π : Equiv.Perm (Fin inst.game.r)} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (ht_rev : RevCSRIntact inst t)
    (hrk0 : ∀ u : Fin inst.game.n, t.mem (rankBase (pInst inst) + u.val) = 0)
    (hdg0 : ∀ u : Fin inst.game.n,
      t.mem (degBase (pInst inst) + u.val) = (inst.game.adj u).length) :
    AttrLevelSafe w (pInst inst, (0, 0, 0)) t ∧
      Memory.FramedTriple w t (attrLevelStep (pInst inst, (0, 0, 0)))
        (7 * inst.game.n + 9 * inst.game.m + 5)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        (AttrLevelInv inst π 1) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr_t : memEnd p ≤ t.frontier := ht_base.2.2.2.2
  have hSeed := seedSink1Loop_spec (π := π) ht_base ht_in hrk0 hdg0
  obtain ⟨hsd_mod, hsd_post⟩ := framedTriple_runState_modifies_post hSeed.2
  let s_sd := runState t (iterate seedSink1Step p p.n (0, 0))
  let r_sd := runRes t (iterate seedSink1Step p p.n (0, 0))
  have hsd_base := ssgBaseSafe_of_modifies ht_base hsd_mod
  have hsd_in := ht_in.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
  have hsd_rev := ht_rev.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
  have hDr := attrDrainQueue_spec (Nat.zero_le _) hsd_base hsd_in hsd_rev hsd_post.1
  refine ⟨⟨ht_base, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by
    dsimp only
    rw [ite_eq_left rfl]
    exact ⟨hSeed.1, hDr.1⟩⟩, ?_⟩
  unfold attrLevelStep
  refine (Memory.FramedTriple.call (c₂ := 3 * p.n + (3 * p.n + 9 * p.m))
    (ssg_read0_ft hfr_t) Set.Subset.rfl fun _ t' ht' _ => ?_).mono (by dsimp only [p]; omega)
    fun _ _ h => h
  subst t'
  rw [ite_eq_left rfl]
  refine Memory.FramedTriple.seq (k := fun seeded => do
    let drained ← boundedWhile (fun _ st => st.1 < st.2) attrPopBody (p, p.r + 1 - 0) p.n
      (0, seeded.2)
    pure (0 + 1, drained.1, drained.2)) hSeed.2 Set.Subset.rfl ?_
  refine (Memory.FramedTriple.call (c₂ := 0) hDr.2 Set.Subset.rfl
    fun drained t'' ⟨hd_eq, hq_fin, hkeep_dr⟩ _ => ?_).mono (by ssg_omega) fun _ _ h => h
  rcases drained with ⟨d1, d2⟩
  dsimp only at hd_eq hq_fin ⊢
  subst d2
  have hs1_still : ∀ u : Fin inst.game.n, inst.game.vtype u = .sink1 →
      0 < t''.mem (rankBase p + u.val) := fun u hs1 => by
    have hpos := hsd_post.2 u hs1
    rw [hkeep_dr u hpos]
    exact hpos
  exact Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
    ⟨rfl, rfl, by
      rw [ite_eq_right (by omega : ¬(1 = 0))]
      exact ⟨hq_fin, attrDrained_complete (Nat.zero_le _) hq_fin
        (by rw [dite_eq_left rfl]; exact hs1_still)⟩⟩

private theorem seedRand_attrQueueInv {inst : SSGInstance} {π : Equiv.Perm (Fin inst.game.r)}
    {tLvl qh : ℕ} {t : Memory.State} (ht : tLvl ≤ inst.game.r) (ht0 : tLvl ≠ 0)
    (hq_prev : AttrQueueInv inst π (tLvl - 1) qh qh t)
    (hcomp_prev : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank π u ↔
        0 < t.mem (rankBase (pInst inst) + u.val))
    (hqh_lt_n : qh < inst.game.n) :
    let kIdx : Fin inst.game.r := ⟨inst.game.r - tLvl, by omega⟩
    let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
    let lvl := inst.game.r + 1 - tLvl
    let s_sd := writeMem (writeMem t (rankBase (pInst inst) + aVert.val) lvl)
      (queueBase (pInst inst) + qh) aVert.val
    AttrQueueInv inst π tLvl qh (qh + 1) s_sd := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let kIdx : Fin inst.game.r := ⟨inst.game.r - tLvl, by omega⟩
  let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
  let lvl := inst.game.r + 1 - tLvl
  let s_sd := writeMem (writeMem t (rankBase p + aVert.val) lvl) (queueBase p + qh) aVert.val
  have ha_rk_val : inst.game.permRank π aVert = lvl := by
    have := inst.game.permRank_randomVertex π kIdx
    dsimp only [aVert, kIdx, lvl] at this ⊢
    omega
  have ha_rk0 : t.mem (rankBase p + aVert.val) = 0 := by
    have hnot : ¬(inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank π aVert) := by omega
    have := (hcomp_prev aVert).not.mp hnot
    dsimp only [p] at *
    omega
  have ha_avg : inst.game.vtype aVert = .avg := inst.game.vtype_randomVertex (π kIdx)
  have hq_cur : AttrQueueInv inst π tLvl qh qh t :=
    ⟨hq_prev.qh_le, hq_prev.qt_le, hq_prev.q_lt, hq_prev.q_inj, hq_prev.rk_le,
      hq_prev.rk_pos_iff,
      fun u hpos => by
        have := hq_prev.rk_ge_lvl u hpos
        dsimp only [p] at *
        omega,
      fun u => by
        have hcomp := hcomp_prev u
        have hstep_eq : inst.game.r + 1 - (tLvl - 1) = inst.game.r + 1 - tLvl + 1 := by omega
        rw [hstep_eq] at hcomp
        dsimp only [p] at hcomp
        exact ⟨fun hgt => by
            have := hcomp.mpr (by omega)
            omega,
          fun hgt => by
            have hpos := hcomp.mp (by omega)
            rw [hq_prev.rk_sound u hpos]
            exact hgt⟩,
      fun u hgt => (hq_prev.rk_pos_iff u).mp (by omega),
      hq_prev.rk_sound, hq_prev.deg_eq, hq_prev.deg_pos, hq_prev.max_witness,
      hq_prev.min_witness, hq_prev.max_popped_closed⟩
  exact hq_cur.enqueue ht hqh_lt_n ha_rk0 ha_rk_val
    (fun i hi => by
      dsimp only [s_sd, writeMem]
      rw [Function.update_of_ne (fun h => Nat.ne_of_lt hi (Nat.add_left_cancel h)),
        Function.update_of_ne (Ne.symm (rank_ne_queue aVert.isLt))])
    (by
      dsimp only [s_sd, writeMem]
      rw [Function.update_self])
    (fun u => by
      dsimp only [s_sd, writeMem]
      rw [Function.update_of_ne (rank_ne_queue u.isLt)]
      by_cases hua : u = aVert
      · subst hua
        rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (fun h => hua (Fin.ext (Nat.add_left_cancel h))),
          ite_eq_right hua])
    (fun u _ => by
      dsimp only [s_sd, writeMem]
      rw [Function.update_of_ne (strat_ne_queue u.isLt),
        Function.update_of_ne (Ne.symm (rank_ne_strat aVert.isLt))])
    (fun u _ => by
      dsimp only [s_sd, writeMem]
      rw [Function.update_of_ne (deg_ne_queue u.isLt),
        Function.update_of_ne (Ne.symm (rank_ne_deg aVert.isLt))])
    (fun h => by
      rw [ha_avg] at h
      cases h)
    (fun h => by
      rw [ha_avg] at h
      cases h)

private theorem attrLevelStep_pos_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {tLvl qh : ℕ} {t : Memory.State}
    (ht_base : ssgBaseSafe w (pInst inst) t) (ht_in : InputIntact inst t)
    (ht_rand : RandListIntact inst t) (ht_rev : RevCSRIntact inst t)
    (ht_perm : PermIntact inst l t)
    (ht : tLvl ≤ inst.game.r) (ht0 : tLvl ≠ 0)
    (hq_prev : AttrQueueInv inst (permOfList ht_perm.1) (tLvl - 1) qh qh t)
    (hcomp_prev : ∀ u : Fin inst.game.n,
      inst.game.r + 1 - (tLvl - 1) ≤ inst.game.permRank (permOfList ht_perm.1) u ↔
        0 < t.mem (rankBase (pInst inst) + u.val)) :
    AttrLevelSafe w (pInst inst, (tLvl, qh, qh)) t ∧
      Memory.FramedTriple w t (attrLevelStep (pInst inst, (tLvl, qh, qh)))
        (7 * inst.game.n + 9 * inst.game.m + 5)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        (AttrLevelInv inst (permOfList ht_perm.1) (tLvl + 1)) := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  let π := permOfList ht_perm.1
  have ⟨hw, _, hrn, _, hfr_t⟩ := ht_base
  let kIdx : Fin inst.game.r := ⟨p.r - tLvl, by omega⟩
  let piVal : ℕ := (π kIdx).val
  let aVert : Fin inst.game.n := inst.game.randomVertex (π kIdx)
  have hpi_eq : t.mem (permBase p + (p.r - tLvl)) = piVal := by
    rw [ht_perm.2 (p.r - tLvl) (by omega)]
    rfl
  have ha_eq : t.mem (randBase p + piVal) = aVert.val := ht_rand (π kIdx)
  have ha_rk_val : inst.game.permRank π aVert = p.r + 1 - tLvl := by
    have := inst.game.permRank_randomVertex π kIdx
    dsimp only [aVert, kIdx, p] at this ⊢
    omega
  have ha_rk0 : t.mem (rankBase p + aVert.val) = 0 := by
    have hnot : ¬(p.r + 1 - (tLvl - 1) ≤ inst.game.permRank π aVert) := by omega
    have := (hcomp_prev aVert).not.mp hnot
    dsimp only [p] at *
    omega
  have hqh_lt_n : qh < inst.game.n :=
    queue_len_lt_of_unranked hq_prev.qt_le hq_prev.q_lt hq_prev.q_inj fun i hi heq => by
      have := (hq_prev.rk_pos_iff aVert).mpr ⟨i, hi, heq⟩
      dsimp only [p] at ha_rk0
      omega
  let lvl := p.r + 1 - tLvl
  let s_sd := writeMem (writeMem t (rankBase p + aVert.val) lvl) (queueBase p + qh) aVert.val
  have hsd_mod : Memory.Modifies (Set.Ico (rankBase p) (reachBase p)) t s_sd := by
    refine ⟨le_rfl, fun x hx hnot => ?_⟩
    dsimp only [s_sd, writeMem]
    have h1 : x ≠ queueBase p + qh := fun h =>
      hnot (h ▸ Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩)
    have h2 : x ≠ rankBase p + aVert.val := fun h =>
      hnot (h ▸ Set.mem_Ico.mpr ⟨by ssg_omega, by have := aVert.isLt; ssg_omega⟩)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  have hsd_base : ssgBaseSafe w p s_sd := ht_base
  have hsd_in := ht_in.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
  have hsd_rev := ht_rev.of_modifies_Ico hfr_t hsd_mod (by ssg_omega)
  have hsd_inv := seedRand_attrQueueInv ht ht0 hq_prev hcomp_prev hqh_lt_n
  have hDr := attrDrainQueue_spec ht hsd_base hsd_in hsd_rev hsd_inv
  refine ⟨⟨ht_base, by dsimp only; omega, hq_prev.qt_le, hq_prev.qt_le, by
    dsimp only
    rw [ite_eq_right ht0, hpi_eq, ha_eq]
    exact ⟨(π kIdx).isLt, aVert.isLt, hqh_lt_n, hDr.1⟩⟩, ?_⟩
  unfold attrLevelStep
  refine (Memory.FramedTriple.call (c₂ := 1 + (1 + (1 + (1 + (3 * p.n + 9 * p.m)))))
    (ssg_read0_ft hfr_t) Set.Subset.rfl fun _ t' ht' _ => ?_).mono (by dsimp only [p]; omega)
    fun _ _ h => h
  subst t'
  rw [ite_eq_right ht0]
  refine Memory.FramedTriple.call (ssg_read_ft hfr_t (by ssg_omega) hpi_eq) Set.Subset.rfl
    fun piv t' ⟨hpiv, ht'⟩ _ => ?_
  subst piv
  subst t'
  refine Memory.FramedTriple.call
    (ssg_read_ft hfr_t (by have := (π kIdx).isLt; ssg_omega) ha_eq) Set.Subset.rfl
    fun av t' ⟨hav, ht'⟩ _ => ?_
  subst av
  subst t'
  refine Memory.FramedTriple.call
    (ssg_write_ft hw hfr_t (by have := aVert.isLt; ssg_omega) (by ssg_omega)
      (Set.mem_Ico.mpr ⟨by ssg_omega, by have := aVert.isLt; ssg_omega⟩))
    Set.Subset.rfl fun _ t' ht' _ => ?_
  subst t'
  refine Memory.FramedTriple.call
    (ssg_write_ft hw hfr_t (by ssg_omega) (by have := aVert.isLt; ssg_omega)
      (Set.mem_Ico.mpr ⟨by ssg_omega, by ssg_omega⟩))
    Set.Subset.rfl fun _ t' ht' _ => ?_
  subst t'
  refine (Memory.FramedTriple.call (c₂ := 0) hDr.2 Set.Subset.rfl
    fun drained t'' ⟨hd_eq, hq_fin, hkeep_dr⟩ _ => ?_).mono (by ssg_omega) fun _ _ h => h
  rcases drained with ⟨d1, d2⟩
  dsimp only at hd_eq hq_fin ⊢
  subst d2
  have ha_still : 0 < t''.mem (rankBase p + aVert.val) := by
    have ha_pos : 0 < s_sd.mem (rankBase p + aVert.val) := by
      dsimp only [s_sd, writeMem]
      rw [Function.update_of_ne (by have := aVert.isLt; ssg_omega), Function.update_self]
      omega
    rw [hkeep_dr aVert ha_pos]
    exact ha_pos
  exact Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
    ⟨rfl, rfl, by
      rw [ite_eq_right (by omega : ¬(tLvl + 1 = 0))]
      have hsub : tLvl + 1 - 1 = tLvl := by omega
      rw [hsub]
      exact ⟨hq_fin, attrDrained_complete ht hq_fin (by rw [dite_eq_right ht0]; exact ha_still)⟩⟩

private theorem attrResultIntact_of_final_queue {inst : SSGInstance}
    {π : Equiv.Perm (Fin inst.game.r)} {qh : ℕ} {t : Memory.State}
    (hq : AttrQueueInv inst π inst.game.r qh qh t)
    (hcomp : ∀ u : Fin inst.game.n,
      1 ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase (pInst inst) + u.val)) :
    AttrResultIntact inst π t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hrk_all : ∀ u : Fin inst.game.n, t.mem (rankBase p + u.val) = inst.game.permRank π u := by
    intro u
    by_cases hpos : 0 < t.mem (rankBase p + u.val)
    · exact hq.rk_sound u hpos
    · have hnot1 : ¬(1 ≤ inst.game.permRank π u) := fun h => hpos ((hcomp u).mp h)
      omega
  let ord : Fin inst.game.n → ℕ := fun u =>
    if h : ∃ i < qh, t.mem (queueBase p + i) = u.val then Nat.find h else inst.game.n
  have hord_eq : ∀ i (hi : i < qh) (u : Fin inst.game.n),
      t.mem (queueBase p + i) = u.val → ord u = i := fun i hi u hqi => by
    have hex : ∃ j < qh, t.mem (queueBase p + j) = u.val := ⟨i, hi, hqi⟩
    dsimp only [ord]
    rw [dite_eq_left hex]
    have hspec := Nat.find_spec hex
    exact hq.q_inj _ hspec.1 i hi (hspec.2.trans hqi.symm)
  let σ : Fin inst.game.n → Fin inst.game.n := fun u =>
    if h : inst.game.vtype u = .max ∧ 0 < inst.game.permRank π u then
      have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact h.2
      have hex := (hq.rk_pos_iff u).mp hpos
      ⟨t.mem (stratBase p + u.val), by
        obtain ⟨w, hsw, _, _, _, _, _⟩ :=
          hq.max_witness (Nat.find hex) (Nat.find_spec hex).1 u (Nat.find_spec hex).2 h.1
        rw [hsw]
        exact w.isLt⟩
    else
      (inst.game.adj u).head (inst.game.adj_ne_nil u)
  refine ⟨hrk_all, σ, ord, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u _
    dsimp only [σ]
    split_ifs with h
    · have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact h.2
      have hex := (hq.rk_pos_iff u).mp hpos
      obtain ⟨w, hsw, hwa, _, _, _, _⟩ :=
        hq.max_witness (Nat.find hex) (Nat.find_spec hex).1 u (Nat.find_spec hex).2 h.1
      convert hwa using 1
      exact Fin.ext hsw
    · exact List.head_mem (inst.game.adj_ne_nil u)
  · intro u hmax hrk
    have hc : inst.game.vtype u = .max ∧ 0 < inst.game.permRank π u := ⟨hmax, hrk⟩
    have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact hrk
    have hex := (hq.rk_pos_iff u).mp hpos
    let i := Nat.find hex
    have hi := Nat.find_spec hex
    obtain ⟨w, hsw, _, hrw, j, hj, hqj⟩ := hq.max_witness i hi.1 u hi.2 hmax
    have hσ_eq : σ u = w := by
      dsimp only [σ]
      rw [dite_eq_left hc]
      exact Fin.ext hsw
    rw [hσ_eq]
    refine ⟨by rw [← hrk_all w, ← hrk_all u, hrw], ?_⟩
    rw [hord_eq j (lt_trans hj hi.1) w hqj, hord_eq i hi.1 u hi.2]
    exact hj
  · intro u hmin hrk w hw_adj _
    have hpos : 0 < t.mem (rankBase p + u.val) := by rw [hrk_all u]; exact hrk
    have hex := (hq.rk_pos_iff u).mp hpos
    let i := Nat.find hex
    have hi := Nat.find_spec hex
    obtain ⟨j, hj, hqj⟩ := hq.min_witness i hi.1 u hi.2 hmin w hw_adj
    rw [hord_eq j (lt_trans hj hi.1) w hqj, hord_eq i hi.1 u hi.2]
    exact hj
  · intro u hmax hrk
    dsimp only [σ]
    rw [dite_eq_left ⟨hmax, hrk⟩]

/-- Functional specification and `O((r + 1) * (n + m + 1))` cost bound for `runNestedAttrBFS`. -/
theorem runNestedAttrBFS_spec {inst : SSGInstance} {w : ℕ} {l : List ℕ}
    {s₀ : Memory.State} (hbase : ssgBaseSafe w (pInst inst) s₀) (hin : InputIntact inst s₀)
    (hrand : RandListIntact inst s₀) (hrev : RevCSRIntact inst s₀) (hperm : PermIntact inst l s₀) :
    RunAttrBFSSafe w (pInst inst) s₀ ∧
      Memory.FramedTriple w s₀ (runNestedAttrBFS (pInst inst))
        ((inst.game.r + 1) * (7 * inst.game.n + 9 * inst.game.m + 5) + 5 * inst.game.n)
        (Set.Ico (rankBase (pInst inst)) (reachBase (pInst inst)))
        fun _ t => AttrResultIntact inst (permOfList hperm.1) t := by
  set p := pInst inst
  have ⟨_, _, _⟩ : p.n = inst.game.n ∧ p.m = inst.game.m ∧ p.r = inst.game.r := ⟨rfl, rfl, rfl⟩
  have hfr := hbase.2.2.2.2
  let π := permOfList hperm.1
  have hReset := attrResetLoop_spec hbase hin
  obtain ⟨hs1_mod, hs1_post⟩ := framedTriple_runState_modifies_post hReset.2
  let s1 := runState s₀ (iterate attrResetStep p p.n 0)
  have hs1_base : ssgBaseSafe w p s1 := ssgBaseSafe_of_modifies hbase hs1_mod
  have hfr1 : memEnd p ≤ s1.frontier := hs1_base.2.2.2.2
  have hs1_in : InputIntact inst s1 := hin.of_modifies_Ico hfr hs1_mod (by ssg_omega)
  have hs1_rand : RandListIntact inst s1 := hrand.of_modifies_Ico hfr hs1_mod (by ssg_omega)
  have hs1_rev : RevCSRIntact inst s1 := hrev.of_modifies_Ico hfr hs1_mod (by ssg_omega)
  have hs1_perm : PermIntact inst l s1 := hperm.of_modifies_Ico hfr hs1_mod le_rfl
  have hLvls := Memory.FramedTriple.iterate (w := w) (s := s1) (d := p) (n := p.r + 1)
    (a₀ := (0, 0, 0)) (body := attrLevelStep) (safe := AttrLevelSafe)
    (c := 7 * inst.game.n + 9 * inst.game.m + 5)
    (S := Set.Ico (rankBase p) (reachBase p))
    (Q := fun st t => AttrQueueInv inst π p.r st.2.1 st.2.2 t ∧ st.2.1 = st.2.2 ∧
      ∀ u : Fin inst.game.n, 1 ≤ inst.game.permRank π u ↔ 0 < t.mem (rankBase p + u.val))
    (AttrLevelInv inst π)
    ⟨rfl, rfl, by rw [ite_eq_left rfl]; exact ⟨rfl, hs1_post.1, hs1_post.2⟩⟩
    (fun tLvl ht st t ⟨hst1, hq_eq, hbody⟩ hmod => by
      have ht_base := ssgBaseSafe_of_modifies hs1_base hmod
      have ht_in := hs1_in.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_rand := hs1_rand.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_rev := hs1_rev.of_modifies_Ico hfr1 hmod (by ssg_omega)
      have ht_perm := hs1_perm.of_modifies_Ico hfr1 hmod le_rfl
      rcases st with ⟨t0, qh, qt⟩
      dsimp only at hst1 hq_eq hbody
      subst t0
      subst hq_eq
      by_cases ht0 : tLvl = 0
      · subst ht0
        simp only [ite_true] at hbody
        obtain ⟨hqh0, hrk0, hdg0⟩ := hbody
        subst hqh0
        exact attrLevelStep_zero_spec ht_base ht_in ht_rev hrk0 hdg0
      · simp only [ite_eq_right ht0] at hbody
        exact attrLevelStep_pos_spec ht_base ht_in ht_rand ht_rev ht_perm (by omega) ht0
          hbody.1 hbody.2)
    (fun st t ⟨_, hq_eq, hbody⟩ _ => by
      rw [ite_eq_right (by omega : ¬(p.r + 1 = 0))] at hbody
      have hsub : p.r + 1 - 1 = p.r := by omega
      have hsub1 : p.r + 1 - p.r = 1 := by omega
      rw [hsub, hsub1] at hbody
      exact ⟨hbody.1, hq_eq, hbody.2⟩)
  refine ⟨⟨hbase, hReset.1, hLvls.1⟩, ?_⟩
  unfold runNestedAttrBFS
  have hLvls_post := (framedTriple_runState_modifies_post hLvls.2).2
  have hseq2 := Memory.FramedTriple.seq (c₂ := 0) (k := fun _ => pure ()) hLvls.2 Set.Subset.rfl
    (Memory.FramedTriple.pure (S := Set.Ico (rankBase p) (reachBase p))
      (Q := fun _ t => AttrResultIntact inst π t)
      (attrResultIntact_of_final_queue (hLvls_post.2.1 ▸ hLvls_post.1) hLvls_post.2.2))
  have hseq1 := Memory.FramedTriple.seq (k := fun _ => do
    let _ ← iterate attrLevelStep p (p.r + 1) (0, 0, 0)
    pure ()) hReset.2 Set.Subset.rfl hseq2
  exact hseq1.mono (by dsimp only [p]; ring_nf; omega) fun _ _ h => h

end Cslib.Algorithms.WordRAM.StochasticGame
