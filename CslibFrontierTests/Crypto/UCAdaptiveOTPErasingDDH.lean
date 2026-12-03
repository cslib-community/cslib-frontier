/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingDDH
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingFlags
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingMid
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAdaptiveOTPChannel.ErasingPre
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete tests for `UCAdaptiveOTPChannel` DDH hybrid hop (`p = 23, q = 11`)

Reachable trace regressions and API checks for `ErasingMid`, `ErasingFlags`, `ErasingPre`, and
`ErasingDDH` on the concrete prime-order Schnorr group `(p = 23, q = 11, g = 2)` via
`schnorrDecodableGroups`:

* Ghost-flag initialization (`bhMidInit`), fresh pre-emission corruption (`bhMidHandle`), and
  early-corruption delegation (`bhPreHandle`).
* Reachable post-emission corruption views produced by `bhMidFinishSender` from `bhHonestStateBDel`,
  checking sender erasure (`sender none none true`), live receiver key before `deliverC`, and
  receiver key erasure after `deliverC` (all preserving `earlyCorrupt = false`).
* Concrete zero-pad distinguishing trace (`zeroPadEnv`) on the order-11 group: proves exact real
  acceptance `21 / 121` (`bhOTPChannel`), exact random-hybrid acceptance `11 / 121` (`bhMidMachine
  ... true`), exact advantage `10 / 121`, and concrete lower bound `10 / 121` on the DDH advantage
  of `bhDDHDistinguisher` via `advantage_bhReal_bhMid_true_le_ddh`.
* API satisfiability checks on `eval_map_unifFinVal`, `eval_bhReal_eq_bhMid_false`,
  `bhMid_nonempty_eq`, `bhMid_early_true_eq`, and `advantage_bhMid_false_true_le_ddh`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability
open scoped ENNReal NNReal

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by decide, by decide, by norm_num, by norm_num, by norm_num⟩⟩

private abbrev constD23 : ℕ → schnorrDecodableGroups.Desc := fun _ => d23

/-! ### Ghost-flag initialization and pre-emission corruption boundaries -/

example : (bhMidInit ∅).earlyCorrupt = false ∧ (bhMidInit ∅).bothHonestAtSend = false :=
  ⟨rfl, rfl⟩

example : (bhMidInit {0}).earlyCorrupt = true ∧ (bhMidInit {0}).inner.corrupted = {0} :=
  ⟨rfl, rfl⟩

example :
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 0)) (bhMidInit ∅) =
      pure (.corrupt (some { current := bhViewOf 0 { corrupted := {0} }, history := none }),
        { inner := { corrupted := {0} }, earlyCorrupt := true, bothHonestAtSend := false }) := by
  simp only [bhMidHandle, bhMidInit, Finset.notMem_empty, ↓reduceIte, Finset.insert_empty,
    Bool.not_false, Bool.or_true]

example (a b z : ZMod (schnorrDecodableGroups.order d23)) :
    let ps : BHPreState (schnorrDecodableGroups.order d23) := ⟨a, b, z, bhMidInit {0}⟩
    bhPreHandle schnorrDecodableGroups d23 false (.inl .status) ps =
      pure (({0} : Finset (Fin 2)), ps) := by
  simp only [bhPreHandle, bhMidHandle, bhMidInit, ne_eq, pure_bind, ite_self]; rfl

/-! ### Reachable post-emission corruption views (before and after `deliverC`) -/

private theorem reachable_postEmission_views (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (a b : ℕ) :
    let q := F.order desc; let g := F.generator desc
    let stBDel : BHMidState :=
      { inner := bhHonestStateBDel F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := false }
    let stC : BHMidState :=
      { inner := bhHonestStateC F desc 0 a b, earlyCorrupt := false, bothHonestAtSend := true }
    let wK := F.encode desc ((b : ZMod q) • ((a : ZMod q) • g))
    let wC := F.encode desc (0 + (a : ZMod q) • ((b : ZMod q) • g))
    let stDel : BHMidState :=
      { stC with inner := { stC.inner with recvKey := none, delivered := some (F.encode desc 0) } }
    bhMidFinishSender F desc false stBDel = pure stC ∧
    bhMidHandle F desc false (.inr (.corrupt 0)) stC =
      pure (.corrupt (some { current := .sender none none true, history := none }),
        { stC with inner := { stC.inner with corrupted := {0} } }) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stC =
      pure (.corrupt (some { current := .receiver (some wK) none, history := none }),
        { stC with inner := { stC.inner with corrupted := {1} } }) ∧
    bhMidHandle F desc false (.inr (.net (.deliverC wC))) stC = pure (.net .ack, stDel) ∧
    bhMidHandle F desc false (.inr (.corrupt 1)) stDel =
      pure (.corrupt (some { current := .receiver none (some (F.encode desc 0)), history := none }),
        { stDel with inner := { stDel.inner with corrupted := {1} } }) := by
  intro q g stBDel stC wK wC stDel
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [bhMidFinishSender, stBDel, stC, bhHonestStateBDel, bhHonestStateC,
      F.decode_encode, Finset.notMem_empty, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte,
      Bool.false_eq_true]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, ↓reduceIte]
  · simp only [bhMidHandle, stC, bhHonestStateC, bhViewOf, wK, g, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]
  · simp only [bhMidHandle, bhNetStep, bhDeliverC, stC, stDel, bhHonestStateC, wC, g,
      F.decode_encode, Option.isNone_none, Option.bind_some, decide_true, Bool.true_or,
      Bool.true_and, ↓reduceIte, smul_smul, mul_comm, add_sub_cancel_right, pure_bind]
  · simp only [bhMidHandle, stDel, stC, bhHonestStateC, bhViewOf, Finset.notMem_empty,
      Finset.insert_empty, Bool.not_true, Bool.false_or, h10, ↓reduceIte]

example :
    let q := schnorrDecodableGroups.order d23; let g := schnorrDecodableGroups.generator d23
    let stBDel : BHMidState :=
      { inner := bhHonestStateBDel schnorrDecodableGroups d23 0 2 3,
        earlyCorrupt := false, bothHonestAtSend := false }
    let stC : BHMidState :=
      { inner := bhHonestStateC schnorrDecodableGroups d23 0 2 3,
        earlyCorrupt := false, bothHonestAtSend := true }
    let wK := schnorrDecodableGroups.encode d23 ((3 : ZMod q) • ((2 : ZMod q) • g))
    let wC := schnorrDecodableGroups.encode d23 (0 + (2 : ZMod q) • ((3 : ZMod q) • g))
    let stDel : BHMidState :=
      { stC with inner := { stC.inner with
        recvKey := none, delivered := some (schnorrDecodableGroups.encode d23 0) } }
    bhMidFinishSender schnorrDecodableGroups d23 false stBDel = pure stC ∧
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 0)) stC =
      pure (.corrupt (some { current := .sender none none true, history := none }),
        { stC with inner := { stC.inner with corrupted := {0} } }) ∧
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 1)) stC =
      pure (.corrupt (some { current := .receiver (some wK) none, history := none }),
        { stC with inner := { stC.inner with corrupted := {1} } }) ∧
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.net (.deliverC wC))) stC =
      pure (.net .ack, stDel) ∧
    bhMidHandle schnorrDecodableGroups d23 false (.inr (.corrupt 1)) stDel =
      pure (.corrupt (some { current := .receiver none (some (schnorrDecodableGroups.encode d23 0)),
                               history := none }),
        { stDel with inner := { stDel.inner with corrupted := {1} } }) :=
  reachable_postEmission_views schnorrDecodableGroups d23 2 3

/-! ### Exact `21 / 121` vs `11 / 121` (advantage `10 / 121`) trace on `d23` -/

private def zeroPadPrefix (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Unit := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 (.send (F.encode desc 0))))
  let rA ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakA))
  let wA := match rA with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverA wA)))
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 1 .recv))
  let rB ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakB))
  let wB := match rB with | .net (.leak (some w)) => w | _ => []
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net (.deliverB wB)))
  pure ()

private def zeroPadTail (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ProbOracleComp BHDummySpec Bool := do
  let _ ← ProbOracleComp.query (spec := BHDummySpec) (.inl (.party 0 .recv))
  let rC ← ProbOracleComp.query (spec := BHDummySpec) (.inr (.net .leakC))
  return match rC with | .net (.leak (some wC)) => decide (wC = F.encode desc 0) | _ => false

private def zeroPadEnv (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) :
    AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView) :=
  fun κ _ => zeroPadPrefix F (d κ) >>= fun _ => zeroPadTail F (d κ)

private theorem mid_step_map {α : Type} (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (q : AdaptivePartyQ 2 SmtInput ⊕ AdaptiveNetQ 2 SmtInput BHNetQ)
    (k : BHDummySpec q → ProbOracleComp BHDummySpec α) (st : BHMidState) :
    let M := bhMidMachine F desc ∅ useRand
    (Machine.closeEval (M.runFrom (ProbOracleComp.query q >>= k) st)).map Prod.fst =
      (Machine.closeEval (bhMidHandle F desc useRand q st)).bind fun x =>
        (Machine.closeEval (M.runFrom (k x.1) x.2)).map Prod.fst := by
  intro M
  refine (congrArg (PMF.map Prod.fst)
    ((congrArg Machine.closeEval ((Machine.runFrom_bind M (ProbOracleComp.query q) k st).trans
      (congrArg (· >>= _) (Machine.runFrom_query M q st)))).trans
      (Machine.closeEval_bind _ _))).trans (PMF.map_bind _ _ _)

private theorem encode_smul_eq_encode_zero (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (x : ZMod (F.order desc)) :
    decide (F.encode desc (0 + x • F.generator desc) = F.encode desc 0) = decide (x = 0) := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hne : x • F.generator desc ≠ (0 : ZMod (F.order desc)) • F.generator desc :=
      fun h => hx ((F.smul_generator_injective desc) h)
    rw [zero_smul] at hne
    simp [hx, (F.encode_injective desc).ne hne]

private theorem zeroPadPrefix_mid_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (useRand : Bool) (k : Unit → ProbOracleComp BHDummySpec Bool) :
    let M := bhMidMachine F desc ∅ useRand
    (Machine.closeEval (M.runFrom (zeroPadPrefix F desc >>= k) (bhMidInit ∅))).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          (Machine.closeEval (M.runFrom (k ())
            { inner := bhHonestStateBDel F desc 0 a.val b.val,
              earlyCorrupt := false, bothHonestAtSend := false })).map Prod.fst := by
  intro M
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [zeroPadPrefix]; simp only [bind_assoc]
  refine (mid_step_map F desc useRand (.inl (.party 0 (.send (F.encode desc 0)))) _ _).trans ?_
  simp only [bhMidHandle, bhMidInit, ne_self_iff_false, decide_false, Finset.notMem_empty,
    ↓reduceIte, Option.isNone_none, Bool.not_false, Bool.and_self, F.isElem_encode,
    Machine.closeEval_bind, Machine.closeEval_sample, eval_map_unifFinVal, PMF.bind_map,
    PMF.bind_bind, Function.comp_apply]
  refine PMF.bind_congr_on_support _ _ _ fun a _ => ?_
  simp only [bhMidFinishSender, Bool.not_false, ↓reduceIte, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net .leakA)) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net (.deliverA _))) _ _).trans ?_
  have hdelA : bhDeliverA F desc
      (F.encode desc ((a.val : ZMod (F.order desc)) • F.generator desc))
      (bhHonestStateA F desc 0 a.val) = pure (.ack, bhHonestStateADel F desc 0 a.val) :=
    bhDeliverA_honest_fresh F desc 0 a.val
  simp only [bhMidHandle, bhNetStep, show ({ pubA := some _, senderExp := some a.val,
                                             pendingMsg := some (F.encode desc 0),
                                             honestSubmitted := true } : BHState) =
    bhHonestStateA F desc 0 a.val from rfl, hdelA, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inl (.party 1 .recv)) _ _).trans ?_
  simp only [bhMidHandle, show (bhHonestStateADel F desc 0 a.val).corrupted = ∅ from rfl,
    Finset.notMem_empty, h10, ↓reduceIte, bhRecvStep_honest_afterA, Machine.closeEval_bind,
    Machine.closeEval_sample, eval_map_unifFinVal, PMF.bind_map, PMF.bind_bind,
    Function.comp_apply]
  refine PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  simp only [Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net .leakB)) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, show (bhHonestStateB F desc 0 a.val b.val).pubB =
    some (F.encode desc ((b.val : ZMod (F.order desc)) • F.generator desc)) from rfl,
    Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc useRand (.inr (.net (.deliverB _))) _ _).trans ?_
  simp only [bhMidHandle, bhNetStep, bhDeliverB_honest_afterB, Machine.closeEval_pure,
    PMF.pure_bind, pure_bind]
  rfl

private theorem zeroPadEnv_mid_false_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ((bhMidMachine F desc ∅ false).run (zeroPadEnv F (fun _ => desc) 0 [])).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun b =>
          PMF.pure (decide (a * b = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ false).link (zeroPadEnv F (fun _ => desc) 0 []))
    = _
  simp only [Machine.link, bhMidMachine, Machine.closeEval_bind, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, zeroPadEnv]
  refine (zeroPadPrefix_mid_eval F desc false (fun _ => zeroPadTail F desc)).trans ?_
  refine PMF.bind_congr_on_support _ _ _ fun a _ => PMF.bind_congr_on_support _ _ _ fun b _ => ?_
  dsimp only [zeroPadTail]
  refine (mid_step_map F desc false (.inl (.party 0 .recv)) _ _).trans ?_
  simp only [bhMidHandle, bhMidFinishSender, bhHonestStateBDel, Finset.notMem_empty,
    F.decode_encode, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte, Bool.false_eq_true,
    Machine.closeEval_bind, Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc false (.inr (.net .leakC)) _ _).trans ?_
  simp only [bhMidMachine, bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind, ZMod.natCast_zmod_val, smul_smul, encode_smul_eq_encode_zero,
    Machine.runFrom_pure, PMF.pure_map]

private theorem zeroPadEnv_mid_true_eval (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc) :
    ((bhMidMachine F desc ∅ true).run (zeroPadEnv F (fun _ => desc) 0 [])).eval =
      (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun z => PMF.pure (decide (z = 0)) := by
  change Machine.closeEval ((bhMidMachine F desc ∅ true).link (zeroPadEnv F (fun _ => desc) 0 []))
    = _
  simp only [Machine.link, bhMidMachine, Machine.closeEval_bind, Machine.closeEval_sample,
    ProbComp.eval_pure, PMF.pure_bind, Machine.closeEval_map, zeroPadEnv]
  refine (zeroPadPrefix_mid_eval F desc true (fun _ => zeroPadTail F desc)).trans ?_
  refine (PMF.bind_congr_on_support _ _ _ fun a _ =>
    (PMF.bind_congr_on_support _ _ _ fun b _ => ?_).trans (PMF.bind_const _ _)).trans
    (PMF.bind_const _ _)
  dsimp only [zeroPadTail]
  refine (mid_step_map F desc true (.inl (.party 0 .recv)) _ _).trans ?_
  simp only [bhMidHandle, bhMidFinishSender, bhHonestStateBDel, Finset.notMem_empty,
    F.decode_encode, Bool.not_false, and_self, not_false_eq_true, ↓reduceIte,
    Machine.closeEval_bind, Machine.closeEval_sample, eval_map_unifFinVal, PMF.bind_map,
    PMF.bind_bind, Function.comp_apply]
  refine PMF.bind_congr_on_support _ _ _ fun z _ => ?_
  simp only [Machine.closeEval_pure, PMF.pure_bind]
  refine (mid_step_map F desc true (.inr (.net .leakC)) _ _).trans ?_
  simp only [bhMidMachine, bhMidHandle, bhNetStep, Machine.closeEval_bind, Machine.closeEval_pure,
    PMF.pure_bind, ZMod.natCast_zmod_val, encode_smul_eq_encode_zero, Machine.runFrom_pure,
    PMF.pure_map]

private theorem prob_unif_eq_zero (q : ℕ) [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun z => PMF.pure (decide (z = 0))) true =
      (q : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (0 : ZMod q)]
  · simp [PMF.uniformOfFintype_apply, ZMod.card]
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem prob_unif_mul_eq_zero (q : ℕ) [Fact q.Prime] :
    ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
      (PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ + ((q - 1 : ℕ) : ℝ≥0∞) * ((q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹) := by
  rw [PMF.bind_apply, tsum_fintype, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have h0 : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
      PMF.pure (decide ((0 : ZMod q) * b = 0))) true = 1 := by
    simp [PMF.bind_const]
  have hne : ∀ a ∈ Finset.univ.erase (0 : ZMod q),
      PMF.uniformOfFintype (ZMod q) a *
        ((PMF.uniformOfFintype (ZMod q)).bind fun b => PMF.pure (decide (a * b = 0))) true =
      (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ := by
    intro a ha
    have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
    have hinner : ((PMF.uniformOfFintype (ZMod q)).bind fun b =>
        PMF.pure (decide (a * b = 0))) true = (q : ℝ≥0∞)⁻¹ := by
      have heq : (fun b : ZMod q => PMF.pure (decide (a * b = 0))) =
          fun b => PMF.pure (decide (b = 0)) :=
        funext fun b => by simp [mul_eq_zero, ha0]
      rw [heq]; exact prob_unif_eq_zero q
    rw [hinner, PMF.uniformOfFintype_apply, ZMod.card]
  rw [h0, PMF.uniformOfFintype_apply, ZMod.card, mul_one, Finset.sum_congr rfl hne,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    ZMod.card, nsmul_eq_mul]

-- Independently known numerical regression on the order-11 Schnorr group (`p = 23, q = 11, g = 2`):
-- real acceptance is `21 / 121`, random-hybrid acceptance is `11 / 121`, their exact advantage is
-- `10 / 121`, and `advantage_bhReal_bhMid_true_le_ddh` yields `10 / 121 ≤ DDH advantage`.
example :
    let realG := (adaptiveExec .adaptive (bhOTPChannel schnorrDecodableGroups constD23)
      (adaptiveDummyAdversary (fun _ => ∅) BHNetQ BHNetR)
      (zeroPadEnv schnorrDecodableGroups constD23) 0 []).eval
    let randG := ((bhMidMachine schnorrDecodableGroups d23 ∅ true).run
      (zeroPadEnv schnorrDecodableGroups constD23 0 [])).eval
    (realG true).toReal = 21 / 121 ∧
    (randG true).toReal = 11 / 121 ∧
    Game.advantage realG randG = (10 / 121 : ℝ≥0) ∧
    (10 / 121 : ℝ≥0) ≤ Game.advantage
      (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (zeroPadEnv schnorrDecodableGroups constD23) []) 0)
      (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
        (bhDDHDistinguisher schnorrDecodableGroups (fun _ => ∅)
          (zeroPadEnv schnorrDecodableGroups constD23) []) 0) := by
  intro realG randG
  have hrealE : realG true =
      (11 : ℝ≥0∞)⁻¹ + ((11 - 1 : ℕ) : ℝ≥0∞) * ((11 : ℝ≥0∞)⁻¹ * (11 : ℝ≥0∞)⁻¹) := by
    dsimp only [realG]
    rw [eval_bhReal_eq_bhMid_false schnorrDecodableGroups constD23 (fun _ => ∅)
      (zeroPadEnv schnorrDecodableGroups constD23) 0 [],
      zeroPadEnv_mid_false_eval schnorrDecodableGroups d23]
    exact prob_unif_mul_eq_zero (schnorrDecodableGroups.order d23)
  have hrandE : randG true = (11 : ℝ≥0∞)⁻¹ := by
    dsimp only [randG]
    rw [zeroPadEnv_mid_true_eval schnorrDecodableGroups d23]
    exact prob_unif_eq_zero (schnorrDecodableGroups.order d23)
  have hrealR : (realG true).toReal = 21 / 121 := by
    rw [hrealE, ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (by norm_num))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by norm_num))
          (ENNReal.inv_ne_top.mpr (by norm_num)))),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat]
    norm_num
  have hrandR : (randG true).toReal = 11 / 121 := by
    rw [hrandE, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hadv : Game.advantage realG randG = (10 / 121 : ℝ≥0) := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, hrealR, hrandR]
    norm_num
  refine ⟨hrealR, hrandR, hadv, hadv ▸ ?_⟩
  exact advantage_bhReal_bhMid_true_le_ddh schnorrDecodableGroups constD23 (fun _ => ∅)
    (zeroPadEnv schnorrDecodableGroups constD23) 0 []

/-! ### API satisfiability checks on `d23` -/

example :
    ((Fin.val <$> ProbComp.unifFin (schnorrDecodableGroups.order d23 - 1)) : ProbComp ℕ).eval =
      (PMF.uniformOfFintype (ZMod (schnorrDecodableGroups.order d23))).map ZMod.val :=
  eval_map_unifFinVal (schnorrDecodableGroups.order d23)

example (prog : ProbOracleComp BHDummySpec Bool) :
    ((bhMidMachine schnorrDecodableGroups d23 {0} false).run prog).eval =
      ((bhMidMachine schnorrDecodableGroups d23 {0} true).run prog).eval :=
  bhMid_nonempty_eq schnorrDecodableGroups d23 {0} (Finset.singleton_nonempty 0).ne_empty prog

example (prog : ProbOracleComp BHDummySpec Bool) :
    ((Machine.closeEval ((bhMidMachine schnorrDecodableGroups d23 ∅ false).runFrom prog
      (bhMidInit ∅))).map fun x => (x.1, x.2.earlyCorrupt)) (true, true) =
    ((Machine.closeEval ((bhMidMachine schnorrDecodableGroups d23 ∅ true).runFrom prog
      (bhMidInit ∅))).map fun x => (x.1, x.2.earlyCorrupt)) (true, true) :=
  bhMid_early_true_eq schnorrDecodableGroups d23 prog

example (C₀ : ℕ → Finset (Fin 2))
    (Z : AdaptiveEnvironment 2 SmtInput (List Bool)
      (AdaptiveNetQ 2 SmtInput BHNetQ) (AdaptiveNetR (List Bool) BHNetR BHView))
    (κ : ℕ) (z : List Bool) :
    Game.advantage
      ((bhMidMachine schnorrDecodableGroups (constD23 κ) (C₀ κ) false).run (Z κ z)).eval
      ((bhMidMachine schnorrDecodableGroups (constD23 κ) (C₀ κ) true).run (Z κ z)).eval ≤
      Game.advantage
        (schnorrDecodableGroups.ddhRealGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups C₀ Z z) κ)
        (schnorrDecodableGroups.ddhRandomGame (fun n => PMF.pure (constD23 n))
          (bhDDHDistinguisher schnorrDecodableGroups C₀ Z z) κ) :=
  advantage_bhMid_false_true_le_ddh schnorrDecodableGroups constD23 C₀ Z κ z

end CslibFrontierTests.Crypto.UCAdaptiveOTPErasingDDH
