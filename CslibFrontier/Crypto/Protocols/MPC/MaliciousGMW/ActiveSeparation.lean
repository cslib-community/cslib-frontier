/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.MaliciousGMW.HybridModel
public import CslibFrontier.Crypto.Protocols.MPC.SharedMul

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Active Separation for Uncompiled 2PC AND and Mandatory `F_CT` Counterexample

This module establishes two concrete negative security theorems motivating the full
`(F_CT, F_Com, F_ZK, Ω)`-hybrid Goldreich–Micali–Wigderson compiler:

1. **Concrete 2-party AND protocol built on `twoPartyMulProtocol`** (`twoPartyAndProtocol`):
   wraps `twoPartyMulProtocol`'s `ot14Spec` shared-multiplication step with two share-opening
   message rounds to compute `x 0 && x 1`. We prove `perfectSemiHonestPrivate_twoPartyAnd`
   (exact semi-honest privacy against every coalition `I : Finset (Fin 2)`).
2. **Active OT-input-flipping attack on uncompiled `twoPartyAndProtocol`** (`otFlipAdversary`,
   `uncompiled_twoPartyAnd_advantage_eq_one`): without the GMW compiler, a corrupted sender
   `C = {0}` flipping its `ot14Spec` table forces honest party `1` to output `true` on input
   `(false, false)` with probability `1`, achieving **exact distinguishing advantage `1`**
   against every ideal `AbortSimulator`.
3. **Necessity of `F_CT` (omitting coin-tossing breaks security)** (`biasedCoinAdversary`,
   `noCT_breaks_twoPartyMul`): even with `F_Com` and `F_ZK` active, omitting `F_CT` allows a
   corrupted party `0` in `twoPartyMulProtocol` to fix its coin tape to `false` while passing
   every `F_ZK` proof with probability `1`, forcing honest party `1` to output `some false` with
   probability `1` versus at most `1/2` in the ideal world (distinguishing advantage `≥ 1/2`
   against every `AbortSimulator`).

## References

- O. Goldreich, S. Micali, and A. Wigderson, *How to play ANY mental game*, Proceedings of the
  19th Annual ACM Symposium on Theory of Computing (STOC '87), pp. 218–229, ACM (1987),
  doi:10.1145/28395.28420 [GoldreichMicaliWigderson1987].
- O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press (2004), Section 7.3.3 (Construction 7.3.7, pp. 643–644, cited via
  CslibFrontier.Crypto.Protocols.MPC.SharedMul),
  doi:10.1017/CBO9780511721656 [Goldreich2004].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.MaliciousGMW

open Cslib Cslib.ProbComp Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.Malicious Cslib.Probability
open scoped ENNReal NNReal

/-! ### Concrete 2-Party AND-Gate Protocol Built on `twoPartyMulProtocol` -/

/-- Ideal 2-party Boolean conjunction functionality delivering `x 0 && x 1` to both parties. -/
@[expose] def twoPartyAndFunctionality :
    Functionality 2 (fun _ => Bool) (fun _ => Bool) :=
  Functionality.ofDeterministic (fun x _ => x 0 && x 1)

/-- Lifted `OptFunctionality` for 2-party AND with default refusal input `false`. -/
@[expose] noncomputable def twoPartyAndOptFunctionality :
    OptFunctionality (Fin 2) (fun _ => Bool) (fun _ => Bool) :=
  OptFunctionality.ofTotalFunctionality (fun _ => false) twoPartyAndFunctionality

/-- Schedule for `twoPartyAndProtocol`: one `ot14Spec` multiplication round followed by
share-opening messages `0 → 1` and `1 → 0`. -/
abbrev twoPartyAndSchedule : Schedule 2 ot14Spec :=
  [.oracle () (Function.Embedding.refl (Fin 2)),
   .message 0 1 Bool,
   .message 1 0 Bool]

/-- Embed single-bit AND inputs into `twoPartyMulProtocol` pairs: party `0` holds `(a, false)`
and party `1` holds `(false, b)` so `(a + false) * (false + b) = a && b`. -/
@[expose] def andToMulPair (i : Fin 2) (b : Bool) : Bool × Bool :=
  Fin.cases (b, false) (fun _ => (false, b)) i

/-- Round-0 `ot14Spec` query for `twoPartyAndProtocol`, delegating directly to
`twoPartyMulQuery` from `CslibFrontier.Crypto.Protocols.MPC.SharedMul`. -/
@[expose] def twoPartyAndQuery (s : Fin (ot14Spec.arity ()))
    (st : Bool × Fin.cases Bool (fun _ => Unit) (Function.Embedding.refl (Fin 2) s)) :
    ot14Spec.Query () s :=
  let (x, c) := st
  twoPartyMulQuery s (andToMulPair s x, c)

/-- Round-1 message `0 → 1`: party `0` sends its additive share `c₀`. -/
@[expose] def twoPartyAndSend0
    (st : (Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) (0 : Fin 2)) ×
      (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received 0) : Bool :=
  let ((_, c₀), _) := st
  c₀

/-- Round-2 message `1 → 0`: party `1` sends its additive share `c₁` received from `ot14Spec`. -/
@[expose] def twoPartyAndSend1
    (st : ((Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) (1 : Fin 2)) ×
        (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received 1) ×
      (Round.message (spec := ot14Spec) (0 : Fin 2) (1 : Fin 2) Bool).Received 1) : Bool :=
  let ((_, otRecv), _) := st
  otRecv (1 : Fin 2) rfl

/-- Final output reconstruction for `twoPartyAndProtocol`: each party XORs `c₀` and `c₁`. -/
@[expose] def twoPartyAndOutput (i : Fin 2)
    (st : (((Bool × Fin.cases Bool (fun _ : Fin 1 => Unit) i) ×
        (Round.oracle (spec := ot14Spec) () (Function.Embedding.refl (Fin 2))).Received i) ×
      (Round.message (spec := ot14Spec) (0 : Fin 2) (1 : Fin 2) Bool).Received i) ×
      (Round.message (spec := ot14Spec) (1 : Fin 2) (0 : Fin 2) Bool).Received i) : Bool :=
  match i, st with
  | ⟨0, _⟩, ((((_, c₀), _), _), msg10) => xor c₀ (msg10 rfl)
  | ⟨1, _⟩, (((_, otRecv), msg01), _) => xor (msg01 rfl) (otRecv (1 : Fin 2) rfl)

/-- Concrete 2-party AND-gate protocol in the `ot14Spec`-hybrid model built directly on
`twoPartyMulProtocol`'s coin sampler and OT multiplication step plus share reconstruction. -/
@[expose] noncomputable def twoPartyAndProtocol :
    Protocol 2 ot14Spec twoPartyAndSchedule
      (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) (fun _ => Bool) where
  sampleCoins := twoPartyMulSampleCoins
  steps :=
    .oracle twoPartyAndQuery
      (.message twoPartyAndSend0
        (.message twoPartyAndSend1
          (.done twoPartyAndOutput)))

/-- Reconstruct party `i`'s complete `PartyView` in `twoPartyAndProtocol` from its input `xi`,
the common AND output `y`, and party `0`'s share `c₀`. -/
@[expose] def twoPartyAndView (i : Fin 2) (xi y c₀ : Bool) :
    PartyView (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) twoPartyAndSchedule i where
  input := xi
  coins := twoPartyMulCoins c₀ i
  received :=
    (twoPartyMulReceived i (xor c₀ y),
     Round.deliverMessage c₀ i,
     Round.deliverMessage (xor c₀ y) i,
     ())

/-- Semi-honest coalition simulator for `twoPartyAndProtocol`: samples one uniform share `c₀` and
reconstructs each corrupted party's view from its input and the common output `y`. -/
@[expose] noncomputable def twoPartyAndSim (I : Finset (Fin 2)) :
    CoalitionSimulator twoPartyAndSchedule
      (fun _ => Bool) (Fin.cases Bool (fun _ => Unit)) (fun _ => Bool) I :=
  fun xI yI => do
    let c₀ ← ProbComp.uniform Bool
    return fun i => twoPartyAndView i.val (xI i) (yI i) c₀

private theorem twoPartyAnd_residual_eq (a b c₀ : Bool) :
    twoPartyMulResidual (fin4ToBoolPair (boolPairToFin4 (false, b))) (a, false) c₀ =
      xor c₀ (a && b) := by
  rw [fin4ToBoolPair_boolPairToFin4]
  cases a <;> cases b <;> cases c₀ <;> rfl

private theorem evalWith_twoPartyAndProtocol (x : Fin 2 → Bool) :
    twoPartyAndProtocol.evalWith ot14World x =
      (PMF.uniformOfFintype Bool).map fun c₀ =>
        (fun i => twoPartyAndView i (x i) (x 0 && x 1) c₀, fun _ => x 0 && x 1) := by
  rw [Protocol.evalWith_eq]
  have hcoins : ProbComp.eval (OracleComp.pi twoPartyAndProtocol.sampleCoins) =
      (PMF.uniformOfFintype Bool).map twoPartyMulCoins := eval_pi_twoPartyMulCoins
  rw [hcoins]
  simp only [pmf_norm, twoPartyAndProtocol, ot14World, Steps.evalWith_oracle,
    Steps.evalWith_message, Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt]
  refine congrArg (PMF.map · (PMF.uniformOfFintype Bool)) (funext fun c₀ => ?_)
  have hres : ot14Answer (fun s => twoPartyAndQuery s
      (x ((Function.Embedding.refl (Fin 2)) s),
        twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s))) 1 =
      xor c₀ (x 0 && x 1) := by
    change twoPartyMulResidual (fin4ToBoolPair (boolPairToFin4 (false, x 1))) (x 0, false) c₀ = _
    exact twoPartyAnd_residual_eq (x 0) (x 1) c₀
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · rfl
        · contradiction
      · exact Round.received_message_eq_of_ne (by decide) _ _
      · exact Round.received_message_ext fun _ => hres
    · refine PartyView.ext rfl rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
      · refine Round.received_oracle_ext fun s hs => ?_
        fin_cases s
        · contradiction
        · exact hres
      · exact Round.received_message_ext fun _ => rfl
      · exact Round.received_message_eq_of_ne (by decide) _ _
  · fin_cases i
    · change xor c₀ (ot14Answer (fun s => twoPartyAndQuery s
        (x ((Function.Embedding.refl (Fin 2)) s),
          twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s))) 1) = (x 0 && x 1)
      rw [hres]; cases c₀ <;> cases (x 0 && x 1) <;> rfl
    · change xor c₀ (ot14Answer (fun s => twoPartyAndQuery s
        (x ((Function.Embedding.refl (Fin 2)) s),
          twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s))) 1) = (x 0 && x 1)
      rw [hres]; cases c₀ <;> cases (x 0 && x 1) <;> rfl

/-- **Perfect semi-honest privacy of `twoPartyAndProtocol`**: exact equality of ideal and real
joint distributions against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_twoPartyAnd :
    PerfectSemiHonestPrivate twoPartyAndProtocol ot14World
      twoPartyAndFunctionality twoPartyAndSim := by
  intro I x
  simp only [idealJoint, twoPartyAndFunctionality, Functionality.ofDeterministic, twoPartyAndSim,
    pure_bind, bind_pure_comp, ProbComp.eval_map, ProbComp.eval_uniform, Protocol.realJoint,
    evalWith_twoPartyAndProtocol, PMF.map_comp]
  rfl

/-! ### Active OT-Input-Flipping Attack Against Uncompiled `twoPartyAndProtocol` -/

/-- Flipped OT query submitted by corrupted party `0` in `otFlipAdversary`. -/
@[expose] def otFlipQuery (c₀ : Bool) (s : Fin (ot14Spec.arity ()))
    (hs : Function.Embedding.refl (Fin 2) s ∈ ({0} : Finset (Fin 2))) :
    Option (ot14Spec.Query () s) :=
  Fin.cases
    (fun _ => some (fun idx => !(twoPartyAndQuery 0 (false, c₀) idx)))
    (fun j hj => absurd hj (by fin_cases j; decide)) s hs

/-- Active OT-input-flipping adversary at `C = {0}` against **uncompiled** `twoPartyAndProtocol`:
flips every entry of its `ot14Spec` sender table (`!twoPartyAndQuery ...`), then opens `c₀`
honestly in Round 1, forcing honest party `1` to reconstruct `xor c₀ (!c₀) = true`. -/
@[expose] noncomputable def otFlipAdversary :
    UncompiledAdversary twoPartyAndProtocol ({0} : Finset (Fin 2)) Unit where
  State := Bool
  init _ rC := PMF.pure (rC ⟨0, by decide⟩)
  strategy :=
    .oracle
      (fun c₀ => PMF.pure (fun _ => true, otFlipQuery c₀, c₀))
      (fun _ => PMF.pure ())
      (fun c₀ _ => PMF.pure c₀)
      (.message
        (fun c₀ => PMF.pure (fun _ => true, fun _ => some c₀, c₀))
        (fun _ => PMF.pure ())
        (fun c₀ _ => PMF.pure c₀)
        (.message
          (fun c₀ => PMF.pure (fun _ => true, fun hs => absurd hs (by decide), c₀))
          (fun _ => PMF.pure ())
          (fun c₀ _ => PMF.pure c₀)
          (.done fun _ => PMF.pure (fun _ => true, ()))))

/-- Concrete attack input `(false, false)` for the active 2PC AND separation. -/
@[expose] def andAttackInput : Fin 2 → Bool := fun _ => false

/-- Distinguisher checking whether honest party `1` outputs `some true`. -/
@[expose] noncomputable def andAttackDistinguisher :
    ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit → Game :=
  fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some true))

private theorem uncompiled_otFlip_eval :
    (uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipAdversary andAttackInput).bind andAttackDistinguisher = PMF.pure true := by
  dsimp only [uncompiledRealExec]
  have hcoins : ProbComp.eval (OracleComp.pi twoPartyAndProtocol.sampleCoins) =
      (PMF.uniformOfFintype Bool).map twoPartyMulCoins := eval_pi_twoPartyMulCoins
  rw [hcoins, PMF.bind_map, PMF.bind_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun c₀ _ => ?_).trans
    (PMF.bind_const _ _)
  have hall : allCorruptTrue ({0} : Finset (Fin 2)) (fun _ => true) = true := by decide
  have hm0 : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
  have hm1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hslot : ∀ s : Fin 2,
      (if hs : (Function.Embedding.refl (Fin 2)) s ∈ ({0} : Finset (Fin 2)) then
        otFlipQuery c₀ s hs
      else some (twoPartyAndQuery s
        (andAttackInput ((Function.Embedding.refl (Fin 2)) s),
          twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s)))).isSome := by
    intro s; fin_cases s <;> rfl
  have hq : (fun s : Fin 2 =>
      (if hs : (Function.Embedding.refl (Fin 2)) s ∈ ({0} : Finset (Fin 2)) then
        otFlipQuery c₀ s hs
      else some (twoPartyAndQuery s
        (andAttackInput ((Function.Embedding.refl (Fin 2)) s),
          twoPartyMulCoins c₀ ((Function.Embedding.refl (Fin 2)) s)))).get
        (hslot s)) =
      Fin.cases (fun idx => !(twoPartyAndQuery 0 (false, c₀) idx))
        (fun _ => twoPartyAndQuery 1 (false, ())) := by
    funext s; fin_cases s <;> rfl
  change ((PMF.pure c₀).bind fun stA =>
    uncompiledSteps twoPartyAndProtocol.steps ot14World
      (fun i => (andAttackInput i, twoPartyMulCoins c₀ i))
      otFlipAdversary.strategy stA).bind andAttackDistinguisher = PMF.pure true
  rw [PMF.pure_bind]
  dsimp only [otFlipAdversary, twoPartyAndProtocol]
  rw [uncompiledSteps_oracle, PMF.pure_bind]
  dsimp only
  rw [dite_eq_left ⟨hall, hslot⟩, hq]
  simp only [ot14World, ProbComp.eval_pure, PMF.pure_bind, uncompiledSteps_message,
    uncompiledSteps_done, PMF.pure_map, hall, hm0, hm1, ↓reduceDIte, ↓reduceIte,
    andAttackDistinguisher, twoPartyAndOutput, twoPartyAndSend1]
  cases c₀ <;> rfl

private theorem ideal_twoPartyAnd_never_true
    (S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit) :
    (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S
        andAttackInput).bind andAttackDistinguisher = PMF.pure false := by
  dsimp only [idealWithAbort, twoPartyAndOptFunctionality, OptFunctionality.ofTotalFunctionality,
    twoPartyAndFunctionality, Functionality.ofDeterministic]
  rw [PMF.bind_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_).trans
    (PMF.bind_const _ _)
  rcases p with ⟨t'C, st⟩
  simp only [ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map, Function.comp_def]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun q _ => ?_).trans
    (PMF.bind_const _ _)
  rcases q with ⟨deliv, a⟩
  dsimp only [andAttackDistinguisher]
  have h1 : (patchOptInput ({0} : Finset (Fin 2)) andAttackInput t'C 1).getD false = false := by
    rw [patchOptInput_notMem _ _ _ (by decide)]
    rfl
  have hand : ((patchOptInput ({0} : Finset (Fin 2)) andAttackInput t'C 0).getD false &&
      (patchOptInput ({0} : Finset (Fin 2)) andAttackInput t'C 1).getD false) = false := by
    rw [h1, Bool.and_false]
  have hne : ({0} : Finset (Fin 2)).Nonempty := ⟨0, by decide⟩
  simp only [hne, ↓reduceIte, hand]
  cases deliv 1 (by decide) <;> rfl

/-- **Active OT-Input-Flipping Separation (`advantage = 1`)**: against uncompiled
`twoPartyAndProtocol`, the OT-table-flipping adversary `otFlipAdversary` achieves exact
distinguishing advantage `1` against every ideal `AbortSimulator`. -/
theorem uncompiled_twoPartyAnd_advantage_eq_one
    (S : AbortSimulator (Fin 2) (fun _ => Bool) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit) :
    maliciousAdvantage
      (uncompiledRealExec twoPartyAndProtocol ot14World ({0} : Finset (Fin 2))
        otFlipAdversary andAttackInput)
      (idealWithAbort twoPartyAndOptFunctionality ({0} : Finset (Fin 2)) S andAttackInput)
      andAttackDistinguisher = 1 := by
  rw [maliciousAdvantage, uncompiled_otFlip_eval, ideal_twoPartyAnd_never_true]
  apply NNReal.eq
  rw [Game.coe_advantage]
  simp [Game.succProbability]

/-! ### Mandatory `F_CT` Counterexample: Omitting Coin-Tossing Breaks `twoPartyMulProtocol` -/

/-- Lifted `OptFunctionality` for 2-party shared multiplication with default refusal
`(false, false)`. -/
@[expose] noncomputable def twoPartyMulOptFunctionality :
    OptFunctionality (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool) :=
  OptFunctionality.ofTotalFunctionality (fun _ => (false, false)) (sharedMulFunctionality 2)

/-- Concrete input `((false, false), (false, false))` for the `F_CT`-omission counterexample. -/
@[expose] def mulNoCTInput : Fin 2 → Bool × Bool := fun _ => (false, false)

/-- Active adversary against `twoPartyMulProtocol` in the **flawed `(F_Com, F_ZK, Ω)`-hybrid
compiler without `F_CT`**: commits true input `(false, false)` AND fixes its coin tape to
`c₀ := false` (instead of uniform `Bool`), then runs `honestRoundStrategy` so every `F_ZK` proof
passes with probability `1`. -/
@[expose] noncomputable def biasedCoinAdversary :
    ActiveAdversaryNoCT twoPartyMulProtocol ({0} : Finset (Fin 2)) Unit where
  State := (i : ({0} : Finset (Fin 2))) →
    (Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val ×
      ((Bool × Bool) × Fin.cases Bool (fun _ => Unit) i.val)
  phase12Commit xC :=
    let rC : (i : ({0} : Finset (Fin 2))) → Fin.cases Bool (fun _ => Unit) i.val :=
      fun i => twoPartyMulCoins false i.val
    PMF.pure (fun i => some (xC i), rC, fun i => (xC i, rC i, (xC i, rC i)))
  onAbort _ := PMF.pure ()
  phase3 := honestRoundStrategy twoPartyMulProtocol.steps ({0} : Finset (Fin 2))

/-- Distinguisher checking whether honest party `1` outputs `some false`. -/
@[expose] noncomputable def mulNoCTDistinguisher :
    ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit → Game :=
  fun o => PMF.pure (decide (o.honestOut 1 (by decide) = some false))

private theorem realSteps_honest_twoPartyMul
    (rHon : (i : Fin 2) → Fin.cases Bool (fun _ => Unit) i) :
    let x' := patchInput ({0} : Finset (Fin 2)) mulNoCTInput (fun j => mulNoCTInput j.val)
    let rEff := patchInput ({0} : Finset (Fin 2)) rHon (fun j => twoPartyMulCoins false j.val)
    (realSteps twoPartyMulProtocol.steps ot14World x' rEff (fun _ xi ri => (xi, ri))
        (honestRoundStrategy twoPartyMulProtocol.steps ({0} : Finset (Fin 2)))
        (fun i => (mulNoCTInput i.val, twoPartyMulCoins false i.val,
          (mulNoCTInput i.val, twoPartyMulCoins false i.val)))).bind mulNoCTDistinguisher =
      PMF.pure true := by
  intro x' rEff
  have hx' : x' = mulNoCTInput := patchInput_restrict ({0} : Finset (Fin 2)) mulNoCTInput
  have hrEff : rEff = twoPartyMulCoins false := by
    funext i; fin_cases i
    · exact patchInput_mem _ _ _ (by decide)
    · rfl
  have hst : (fun i : ({0} : Finset (Fin 2)) =>
      (mulNoCTInput i.val, twoPartyMulCoins false i.val,
        (mulNoCTInput i.val, twoPartyMulCoins false i.val))) =
      fun i : ({0} : Finset (Fin 2)) => (x' i.val, rEff i.val, (x' i.val, rEff i.val)) := by
    funext i; rw [hx', hrEff]
  rw [hst, realSteps_honestRoundStrategy, hx', hrEff]
  simp only [twoPartyMulProtocol, ot14World, Steps.evalWith_oracle, Steps.evalWith_done,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, mulNoCTDistinguisher, Steps.outputAt]
  rfl

private theorem realHybridExecNoCT_biasedCoin_eval :
    (realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        biasedCoinAdversary mulNoCTInput).bind mulNoCTDistinguisher = PMF.pure true := by
  dsimp only [realHybridExecNoCT, biasedCoinAdversary]
  rw [PMF.pure_bind]
  have hcom : ∀ i : ({0} : Finset (Fin 2)), (some (Finset.restrict _ mulNoCTInput i)).isSome :=
    fun _ => rfl
  rw [dite_eq_left hcom, PMF.bind_bind]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun rHon _ => ?_).trans
    (PMF.bind_const _ _)
  exact realSteps_honest_twoPartyMul rHon

private theorem sharedMulFunctionality2_y1_false_le (x : Fin 2 → Bool × Bool) :
    (ProbComp.eval (sharedMulFunctionality 2 x)).toOuterMeasure {y | y 1 = false} ≤
      (2 : ℝ≥0∞)⁻¹ := by
  classical
  have hunif : ProbComp.eval (sharedMulFunctionality 2 x) =
      (PMF.uniformOfFintype Bool).map fun c₀ =>
        completeShares 2 ((∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2)) (fun _ => c₀) := by
    rw [sharedMulFunctionality, sampleAdditiveShares, ProbComp.eval_map, ProbComp.eval_uniform,
      ← PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool).symm, PMF.map_comp]
    rfl
  rw [hunif, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_bool]
  set t : Bool := (∑ i : Fin 2, (x i).1) * (∑ i : Fin 2, (x i).2)
  have heval (c₀ : Bool) : completeShares 2 t (fun _ => c₀) 1 = t + c₀ := by
    change completeShares 2 t (fun _ => c₀) (⊤ : Fin 2) = t + c₀
    rw [completeShares_top]
    simp [BooleanRing.sub_eq_add]
  have hpre : (fun c₀ : Bool => completeShares 2 t (fun _ => c₀)) ⁻¹' {y | y 1 = false} =
      {c₀ : Bool | t + c₀ = false} := by
    ext c₀; exact Iff.of_eq (congrArg (· = false) (heval c₀))
  rw [hpre]
  cases t
  · have h0 : false ∈ {c₀ : Bool | false + c₀ = false} := rfl
    have h1 : true ∉ {c₀ : Bool | false + c₀ = false} := by decide
    rw [Set.indicator_of_mem h0, Set.indicator_of_notMem h1, add_zero, PMF.uniformOfFintype_apply]
    simp
  · have h0 : false ∉ {c₀ : Bool | true + c₀ = false} := by decide
    have h1 : true ∈ {c₀ : Bool | true + c₀ = false} := rfl
    rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1, zero_add, PMF.uniformOfFintype_apply]
    simp

private theorem ideal_twoPartyMul_honest1_false_le
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S
        mulNoCTInput).bind mulNoCTDistinguisher) true ≤ (2 : ℝ≥0∞)⁻¹ := by
  dsimp only [idealWithAbort, twoPartyMulOptFunctionality, OptFunctionality.ofTotalFunctionality]
  rw [PMF.bind_bind]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun p _ => ?_
  rcases p with ⟨t'C, st⟩
  let xEff : Fin 2 → Bool × Bool :=
    fun i => (patchOptInput ({0} : Finset (Fin 2)) mulNoCTInput t'C i).getD (false, false)
  rw [PMF.bind_bind]
  calc
    ((ProbComp.eval (sharedMulFunctionality 2 xEff)).bind fun y =>
        ((S.decideDelivery st fun i => y i.val).map fun ⟨deliv, a⟩ =>
          (⟨fun i hi => if ({0} : Finset (Fin 2)).Nonempty then
              if deliv i hi then some (y i) else none
            else some (y i), a⟩ :
            ExecutionOutcome (Fin 2) (fun _ => Bool) ({0} : Finset (Fin 2)) Unit)).bind
          mulNoCTDistinguisher) true
      ≤ (ProbComp.eval (sharedMulFunctionality 2 xEff)).toOuterMeasure {y | y 1 = false} := by
        rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
        refine tsum_le_tsum fun y => ?_
        by_cases hy : y 1 = false
        · have hy' : y ∈ {y : Fin 2 → Bool | y 1 = false} := hy
          rw [Set.indicator_of_mem hy']
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
        · have hy' : y ∉ {y : Fin 2 → Bool | y 1 = false} := hy
          rw [Set.indicator_of_notMem hy', nonpos_iff_eq_zero]
          refine mul_eq_zero_of_right _ ?_
          rw [PMF.bind_map, PMF.bind_apply, tsum_eq_zero_iff]
          intro q
          refine mul_eq_zero_of_right _ ?_
          rcases q with ⟨deliv, a⟩
          have hne : ({0} : Finset (Fin 2)).Nonempty := ⟨0, by decide⟩
          dsimp only [mulNoCTDistinguisher, Function.comp_def]
          simp only [hne, ↓reduceIte]
          by_cases hd : deliv 1 (by decide) = true
          · simp [hd, hy]
          · simp [hd]
    _ ≤ (2 : ℝ≥0∞)⁻¹ := sharedMulFunctionality2_y1_false_le xEff

/-- **Mandatory `F_CT` Counterexample**: omitting `F_CT` from the GMW compiler breaks malicious
security of the perfectly semi-honest private protocol `twoPartyMulProtocol`, giving
distinguishing advantage at least `1 / 2` against every ideal `AbortSimulator`. -/
theorem noCT_breaks_twoPartyMul
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) :
    (1 / 2 : ℝ≥0) ≤
      maliciousAdvantage
        (realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
          biasedCoinAdversary mulNoCTInput)
        (idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S mulNoCTInput)
        mulNoCTDistinguisher := by
  rw [maliciousAdvantage, realHybridExecNoCT_biasedCoin_eval, ← NNReal.coe_le_coe,
    Game.coe_advantage]
  have htrue : (Game.succProbability (PMF.pure true) : ℝ) = 1 := by simp [Game.succProbability]
  have hle_enn := ideal_twoPartyMul_honest1_false_le S
  have hle : (Game.succProbability
      ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S
        mulNoCTInput).bind mulNoCTDistinguisher) : ℝ) ≤ 1 / 2 := by
    rw [Game.coe_succProbability]
    have hto := ENNReal.toReal_mono (by simp : (2 : ℝ≥0∞)⁻¹ ≠ ⊤) hle_enn
    simpa [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using hto
  rw [htrue]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]
  have hsub : (1 : ℝ) / 2 ≤ 1 - (Game.succProbability
      ((idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S
        mulNoCTInput).bind mulNoCTDistinguisher) : ℝ) := by linarith
  exact hsub.trans (le_abs_self _)

/-- Corollary: omitting `F_CT` violates `ε`-statistical malicious security of
`twoPartyMulProtocol` for every `ε < 1 / 2`. -/
theorem noCT_not_closeTo_twoPartyMul
    (S : AbortSimulator (Fin 2) (fun _ => Bool × Bool) (fun _ => Bool)
      ({0} : Finset (Fin 2)) Unit) {ε : ℝ≥0} (hε : ε < 1 / 2) :
    ¬ CloseTo
      (realHybridExecNoCT twoPartyMulProtocol ot14World ({0} : Finset (Fin 2))
        biasedCoinAdversary mulNoCTInput)
      (idealWithAbort twoPartyMulOptFunctionality ({0} : Finset (Fin 2)) S mulNoCTInput) ε := by
  intro hclose
  have hadv := Game.advantage_bind_le_of_closeTo hclose mulNoCTDistinguisher
  have hlow := noCT_breaks_twoPartyMul S
  exact not_lt_of_ge (hlow.trans hadv) hε

end Cslib.Crypto.Protocols.MPC.MaliciousGMW
