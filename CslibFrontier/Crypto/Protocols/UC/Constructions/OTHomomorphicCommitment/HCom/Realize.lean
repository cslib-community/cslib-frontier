/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.CorruptCommitter
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.HonestCommitter
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SetupCheck
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Probability.PMF.Support

/-!
# Unconditional UC Realization of `fHCom 0 cap` from Fixed-Length String OT

This module assembles the static-corruption simulation theorems for `hComProtocol0 cap`
(`eval_exec_bothCorrupt`, `eval_exec_honestCommitter`, `closeTo_exec_corruptCommitter`) into the
unconditional statistical UC realization of `fHCom 0 cap` in the dynamic-SID
`fotFixedLen (hComOTLen cap)` hybrid model, together with honest-run completeness
(`eval_exec_hCom0HonestEnv`) and checked boundary witnesses.

## Security guarantees and model scope

* **Exact `0`-error simulation** whenever committer `0` is honest or verifier `1` is corrupted
  (`0 ∉ C ∨ 1 ∈ C`, covering `C = ∅`, `C = {1}`, and `C = {0, 1}`):
  `eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`.
* **Statistical `(κ + 1) · 2⁻ᵏ` simulation** for an adaptive corrupted committer (`C = {0}`),
  yielding concrete realization `realizesWithin_hCom0_of_fotFixedLen` with black-box simulator
  overhead `compSimPoly (4 * X + 3)` and error `((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ`, and
  unconditional asymptotic realization `realizes_hCom0_of_fotFixedLen` for every capacity schedule
  `cap : ℕ → ℕ` (no polynomial bound on `cap` is required at the `fotFixedLen`-hybrid layer).
* **Call-bounded statistical UC model:** `RealizesWithin` and `Realizes` quantify over call-bounded
  adversaries and environments (`PolyBounded`) in this library's static-corruption, pull-based UC
  execution model (`Execution.lean`, `DummyAdversary.lean`), using the straight-line simulator
  `hComSim0 cap` (call budget `4 * X + 3`); no PPT ITM claim is made.
* **Completeness:** `eval_exec_hCom0HonestEnv` proves that an honest execution commits two distinct
  slots `(id₀, b₀)` and `(id₁, b₁)` and opens their XOR `[id₀, id₁]` to `b₀ ^^ b₁` with probability
  `1`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.hCom0HonestEnv`: honest-execution completeness environment committing
  two slots and opening their XOR linear combination.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_hCom0_dummy_eq_of_not_corruptCommitter`: exact `0`-error
  equality for `0 ∉ C ∨ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.advantage_hCom0_dummy_le`: concrete dummy-adversary advantage bound
  `≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` for every `C`, `Z`, `κ`, `z`.
* `Cslib.Crypto.Protocols.UC.realizesWithin_hCom0_of_fotFixedLen`: concrete UC realization within
  `(compSimPoly (4 * X + 3), fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ)`.
* `Cslib.Crypto.Protocols.UC.realizes_hCom0_of_fotFixedLen`: unconditional asymptotic UC
  realization `Realizes (hComProtocol0 cap) (fHCom 0 cap)` for every `cap : ℕ → ℕ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_hCom0HonestEnv`: honest-run completeness (`= PMF.pure true`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC realization and dummy adversary
  in this library's call-bounded static-corruption port model.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: UC
  commitment security; the `4κ`-session string-OT linear-MAC protocol and greedy-pairing setup
  check formalized here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open Cslib.Crypto.Protocols.UC.HCom
open scoped NNReal ENNReal

/-! ### Exact and statistical dummy-adversary bounds and UC realization -/

/-- Exact `0`-error simulation against `dummyAdversary` whenever `C ≠ {0}` (that is, `0 ∉ C` or
`1 ∈ C`, covering `C = ∅`, `C = {1}`, and `C = Finset.univ`). -/
theorem eval_exec_hCom0_dummy_eq_of_not_corruptCommitter (cap : ℕ → ℕ)
    {C : Finset (Fin 2)} (hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · have h1 : (1 : Fin 2) ∈ C := hC.resolve_left (not_not.mpr h0)
    exact eval_exec_bothCorrupt cap h0 h1 Z κ z
  · exact eval_exec_honestCommitter cap h0 Z κ z

/-- Concrete dummy-adversary distinguishing advantage bound
`≤ ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ` across all static corruption sets `C : Finset (Fin 2)`
and arbitrary environments `Z`. -/
theorem advantage_hCom0_dummy_le (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    advantage (hComProtocol0 cap) (fHCom 0 cap).toProtocol
      (dummyAdversary 2 _ _) (hComSim0 cap) C Z κ z ≤
      ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ := by
  by_cases hC : (0 : Fin 2) ∉ C ∨ (1 : Fin 2) ∈ C
  · unfold advantage
    rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap hC Z κ z, Game.advantage_self]
    exact zero_le
  · push Not at hC
    have hclose := closeTo_exec_corruptCommitter cap hC.1 hC.2 Z κ z
    have hcoe : ((((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ : ℝ≥0) : ℝ≥0∞) =
        ((κ + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ κ := by
      rw [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
        ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat]
    rw [← hcoe] at hclose
    exact ENNReal.coe_le_coe.mp (Game.closeTo_iff_coe_advantage_le.mp hclose)

/-- Concrete unconditional UC realization of `fHCom 0 cap` by `hComProtocol0 cap` in the
dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid model, with straight-line black-box simulator
call overhead `compSimPoly (4 * X + 3)` and statistical error `(κ + 1) · 2⁻ᵏ`. -/
theorem realizesWithin_hCom0_of_fotFixedLen (cap : ℕ → ℕ) :
    RealizesWithin (hComProtocol0 cap) (fHCom 0 cap)
      (compSimPoly (4 * Polynomial.X + 3))
      (fun _ _ κ => ((κ + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ κ) :=
  EmulatesDummyWithin.emulatesWithin
    ⟨hComSim0 cap, hComSim0_polyBounded cap, fun C Z _ _ κ z =>
      advantage_hCom0_dummy_le cap C Z κ z⟩

/-- Unconditional asymptotic UC realization of `fHCom 0 cap` by `hComProtocol0 cap` in the
dynamic-SID `fotFixedLen (hComOTLen cap)` hybrid model, for every slot capacity schedule
`cap : ℕ → ℕ` (no polynomial bound on `cap` needed). -/
theorem realizes_hCom0_of_fotFixedLen (cap : ℕ → ℕ) :
    Realizes (hComProtocol0 cap) (fHCom 0 cap) := by
  refine EmulatesWithin.emulates (realizesWithin_hCom0_of_fotFixedLen cap) fun _ _ => ?_
  have hpb : PolynomiallyBounded (fun κ : ℕ => κ + 1) := by fun_prop
  simpa only [inv_pow] using hpb.negligible_mul_inv_two_pow

/-! ### Honest-run completeness witness -/

private def hCom0DeliverSubLoop : ℕ → ProbOracleComp HComExecSpec Unit
  | 0 => pure ()
  | k + 1 => do
    hCom0DeliverSubLoop k
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR)
      (.inr (.sub k (.inr .deliver)))
    return ()

/-- Honest-execution completeness environment for `hComProtocol0 cap`: committer `0` commits two
slots `(id₀, b₀)` and `(id₁, b₁)`, the adversary schedules honest OT setup, setup check, commit
deliveries, and a linear opening of `[id₀, id₁]`, and verifier `1` checks that both commitments
and the opened XOR `b₀ ^^ b₁` are delivered. -/
def hCom0HonestEnv (id₀ id₁ : ℕ) (b₀ b₁ : Bool) :
    Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR) :=
  fun κ _ => do
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.commit id₀ b₀)
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.commit id₁ b₁)
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .startCommitterSetup))
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .startVerifierSetup))
    hCom0DeliverSubLoop (4 * κ)
    let rChal ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer .sendSetupChallenge))
    let es := match rChal with
      | .inr (.inl (.challenge (some es))) => es
      | _ => []
    let rResp ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendSetupResponse es)))
    let resp := match rResp with
      | .inr (.inl (.setupResp (some resp))) => resp
      | _ => { ys := [], tags := [] }
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.verifySetup resp)))
    let rD0 ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendCommit id₀)))
    let d0 := match rD0 with
      | .inr (.inl (.commitBit (some d))) => d
      | _ => false
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvCommit id₀ d0)))
    let rD1 ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendCommit id₁)))
    let d1 := match rD1 with
      | .inr (.inl (.commitBit (some d))) => d
      | _ => false
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvCommit id₁ d1)))
    let out0 ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryCommit id₀)
    let out1 ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryCommit id₁)
    let _ ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 0 (.openLin [id₀, id₁])
    let rOpen ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.sendOpen [id₀, id₁])))
    let (y, tag) := match rOpen with
      | .inr (.inl (.openMsg (some p))) => p
      | _ => (false, [])
    let _ ← queryAdv (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) (.inr (.outer (.recvOpen [id₀, id₁] y tag)))
    let outOpen ← queryParty (n := 2) (In := HComInput) (Out := HComOutput)
      (AdvQ := RoutedNetQ 2 HComInput HComCompNetQ)
      (AdvR := RoutedNetR HComOutput HComCompNetR) 1 (.queryOpen [id₀, id₁])
    return decide (out0 = some (.committed id₀) ∧ out1 = some (.committed id₁) ∧
      outOpen = some (.openedLin [id₀, id₁] (b₀ ^^ b₁)))

private theorem closeEval_ideal_bind {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (q : HComExecQ) (cont : HComExecSpec q → ProbOracleComp HComExecSpec α)
    (s : HComSimState (cap κ) κ × HComState) :
    Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query q >>= cont) s) =
    (idealStep cap κ ∅ q s).bind fun y =>
      Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (cont y.1) y.2) := by
  erw [Machine.runFrom_bind, Machine.runFrom_query, Machine.closeEval_bind]
  rfl

private theorem closeEval_ideal_bind_pure {cap : ℕ → ℕ} {κ : ℕ} {α : Type}
    (q : HComExecQ) {cont : HComExecSpec q → ProbOracleComp HComExecSpec α}
    (s s' : HComSimState (cap κ) κ × HComState) (r : HComExecSpec q)
    (hq : idealStep cap κ ∅ q s = PMF.pure (r, s')) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query q >>= cont) s)).map Prod.fst =
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (cont r) s')).map Prod.fst := by
  rw [closeEval_ideal_bind, hq, PMF.pure_bind]

private theorem closeEval_ideal_bind_map_eq_pure {cap : ℕ → ℕ} {κ : ℕ} {α β : Type}
    (q : HComExecQ) {cont : HComExecSpec q → ProbOracleComp HComExecSpec α}
    (s : HComSimState (cap κ) κ × HComState) {μ : PMF β}
    {f : β → HComExecSpec q × (HComSimState (cap κ) κ × HComState)} {a : α}
    (hq : idealStep cap κ ∅ q s = μ.map f)
    (hcont : ∀ b ∈ μ.support,
      (Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (cont (f b).1) (f b).2)).map Prod.fst = PMF.pure a) :
    (Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (ProbOracleComp.query q >>= cont) s)).map Prod.fst = PMF.pure a := by
  rw [closeEval_ideal_bind, hq, PMF.bind_map, PMF.map_bind]
  exact Probability.PMF.bind_eq_pure_of_forall_mem_support hcont

private def honestSimSub (c κ k : ℕ) (sid : ℕ) : FixedLenOTState :=
  let dummy := List.replicate (c + κ) false
  if sid < 4 * κ then
    { msgLen := c + κ
      ot :=
        { senderMsgs := some ⟨dummy, dummy⟩
          receiverChoice := some false
          delivered := decide (sid < k) } }
  else { msgLen := c + κ }

private theorem closeEval_ideal_deliverSubLoop (cap : ℕ → ℕ) (κ : ℕ) (sF : HComState) :
    ∀ k ≤ 4 * κ,
      let mkS (m : ℕ) : HComSimState (cap κ) κ :=
        { sub := honestSimSub (cap κ) κ m, committerSetup := true, verifierSetup := true }
      Machine.closeEval
        ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
          (hCom0DeliverSubLoop k) (mkS 0, sF)) =
        PMF.pure ((), (mkS k, sF))
  | 0, _ => by
    dsimp only [hCom0DeliverSubLoop]
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl
  | k + 1, hk => by
    dsimp only
    let mkS (m : ℕ) : HComSimState (cap κ) κ :=
      { sub := honestSimSub (cap κ) κ m, committerSetup := true, verifierSetup := true }
    have hlt : k < 4 * κ := by omega
    have hsubEq : Function.update (honestSimSub (cap κ) κ k) k
        (routedPure (∅ : Finset (Fin 2)) fotFixedLenInput fotFixedLenBackdoor (.inr .deliver)
          (honestSimSub (cap κ) κ k k)).2 =
        honestSimSub (cap κ) κ (k + 1) := by
      funext sid
      by_cases hsk : sid = k
      · subst hsk
        simp [honestSimSub, hlt, routedPure_inr, fotFixedLenBackdoor]
      · simp only [Function.update_of_ne hsk, honestSimSub]
        split_ifs with hlt'
        · congr 2
          by_cases hlk : sid < k
          · simp [hlk, show sid < k + 1 by omega]
          · simp [hlk, show ¬ (sid < k + 1) by omega]
        · rfl
    have hq : idealStep cap κ ∅ (.inr (.inr (.sub k (.inr .deliver)))) (mkS k, sF) =
        PMF.pure (.inr (.inr (.inr .ack)), (mkS (k + 1), sF)) := by
      rw [idealStep_inr]
      simp only [hComSim0, Finset.notMem_empty, decide_false, mkS, hsubEq]
      simp [routedPure_inr, fotFixedLenBackdoor, honestSimSub, hlt]
    change Machine.closeEval
      ((execMachine (fHCom 0 cap).toProtocol (hComSim0 cap) κ ∅).runFrom
        (hCom0DeliverSubLoop k >>= fun _ =>
          queryAdv (.inr (.sub k (.inr .deliver))) >>= fun _ => pure ()) (mkS 0, sF)) = _
    erw [Machine.runFrom_bind, Machine.closeEval_bind,
      closeEval_ideal_deliverSubLoop cap κ sF k (by omega), PMF.pure_bind]
    dsimp only
    rw [closeEval_ideal_bind, hq, PMF.pure_bind]
    dsimp only
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    rfl

private theorem pollFixedLenSubState_honestSimSub (c κ : ℕ) :
    pollFixedLenSubState (honestSimSub c κ (4 * κ)) (4 * κ) =
      .ready (List.ofFn fun _ : Fin (4 * κ) => List.replicate (c + κ) false) := by
  refine (pollFixedLenSubState_eq_ready (qs := fun _ => List.replicate (c + κ) false)
    fun i hi => ?_).trans ?_
  · simp [OTState.receiverOutput, honestSimSub, hi, OTMessages.select]
  · rfl

/-- Honest-run completeness of `hComProtocol0 cap`: when committer `0` commits two distinct slots
`id₀ ≠ id₁` within capacity `cap κ`, both commitments are delivered and opening `[id₀, id₁]`
delivers `b₀ ^^ b₁` to verifier `1` with probability `1`. -/
theorem eval_exec_hCom0HonestEnv (cap : ℕ → ℕ) {id₀ id₁ : ℕ} (b₀ b₁ : Bool) (κ : ℕ) (z : List Bool)
    (h0 : id₀ < cap κ) (h1 : id₁ < cap κ) (hne : id₀ ≠ id₁) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) ∅ (hCom0HonestEnv id₀ id₁ b₀ b₁) κ z).eval =
      PMF.pure true := by
  rw [eval_exec_hCom0_dummy_eq_of_not_corruptCommitter cap (Or.inl (Finset.notMem_empty _))]
  dsimp only [exec, hCom0HonestEnv, queryParty, queryAdv]
  rw [Machine.eval_run_eq_bind_closeEval, eval_init_hComIdeal]
  erw [PMF.pure_bind]
  -- Steps 1–2: commit `id₀`, commit `id₁`, `startCommitterSetup`, `startVerifierSetup`, deliver OTs
  let sF1 : HComState := { cap := cap κ, bits := Function.update (fun _ => none) id₀ (some b₀) }
  let sF2 : HComState := { sF1 with bits := Function.update sF1.bits id₁ (some b₁) }
  let sS_cs : HComSimState (cap κ) κ :=
    { committerSetup := true
      sub := fun sid => if sid < 4 * κ then
        { msgLen := cap κ + κ
          ot := { senderMsgs := some ⟨List.replicate (cap κ + κ) false,
            List.replicate (cap κ + κ) false⟩ } }
        else { msgLen := cap κ + κ } }
  let sS_vs : HComSimState (cap κ) κ :=
    { sub := honestSimSub (cap κ) κ 0, committerSetup := true, verifierSetup := true }
  erw [closeEval_ideal_bind_pure (.inl (0, .commit id₀ b₀)) ({}, { cap := cap κ }) ({}, sF1) none
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        simp [HComState.stepInput, HComState.stepSender, h0, sF1]),
    closeEval_ideal_bind_pure (.inl (0, .commit id₁ b₁)) ({}, sF1) ({}, sF2) none
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        simp [HComState.stepInput, HComState.stepSender, sF1, sF2, h1,
          Function.update_of_ne hne.symm]),
    closeEval_ideal_bind_pure (.inr (.inr (.outer .startCommitterSetup)))
      ({}, sF2) (sS_cs, sF2) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        simp [simOuter, sS_cs, ProbOracleComp.runWith_pure]),
    closeEval_ideal_bind_pure (.inr (.inr (.outer .startVerifierSetup)))
      (sS_cs, sF2) (sS_vs, sF2) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        have hsub : (fun sid =>
            if (decide (sid < 4 * κ) && (sS_cs.sub sid).ot.receiverChoice.isNone) = true then
              { sS_cs.sub sid with ot := { (sS_cs.sub sid).ot with receiverChoice := some false } }
            else sS_cs.sub sid) = honestSimSub (cap κ) κ 0 := funext fun sid => by
          by_cases hlt : sid < 4 * κ <;> simp [sS_cs, honestSimSub, hlt]
        simp only [simOuter, Finset.notMem_empty, decide_false, Bool.false_or,
          show sS_cs.verifierSetup = false from rfl, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map]
        rw [hsub])]
  erw [Machine.runFrom_bind, Machine.closeEval_bind,
    closeEval_ideal_deliverSubLoop cap κ sF2 (4 * κ) le_rfl, PMF.pure_bind]
  dsimp only
  -- Steps 3–5: `sendSetupChallenge`, `sendSetupResponse`, `verifySetup`
  let sS_del : HComSimState (cap κ) κ :=
    { sub := honestSimSub (cap κ) κ (4 * κ), committerSetup := true, verifierSetup := true }
  refine closeEval_ideal_bind_map_eq_pure (.inr (.inr (.outer .sendSetupChallenge))) (sS_del, sF2)
    (μ := (sampleBitList κ (cap κ)).eval)
    (f := fun es => (.inr (.inl (.challenge (some es))), ({ sS_del with chalEs := some es }, sF2)))
    (by
      rw [idealStep_outer]
      simp [simOuter, Finset.notMem_empty, sS_del, pollFixedLenSubState_honestSimSub,
        ProbOracleComp.runWith_sample, PMF.map_comp, Function.comp_def])
    fun es hes => ?_
  have hesLen : es.length = κ := by
    rw [eval_sampleBitList, PMF.mem_support_map_iff] at hes
    obtain ⟨_, _, rfl⟩ := hes
    exact List.length_ofFn
  let sS_ch : HComSimState (cap κ) κ := { sS_del with chalEs := some es }
  have hrespStep : idealStep cap κ ∅ (.inr (.inr (.outer (.sendSetupResponse es)))) (sS_ch, sF2) =
      ((BitString.uniformList κ).bind fun ys =>
        (simSetupTagsLoop es ys sS_ch.delQ (4 * κ) le_rfl).eval.map fun cols =>
          let resp : SetupResp :=
            { ys := ys
              tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
          (.inr (.inl (.setupResp (some resp))),
            ({ sS_ch with setupResp := some (es, resp) }, sF2))) := by
    rw [idealStep_outer]
    simp [simOuter, Finset.notMem_empty, sS_ch, sS_del, hesLen, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  erw [closeEval_ideal_bind, hrespStep, PMF.bind_bind, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ys _ => ?_
  rw [PMF.bind_map, PMF.map_bind]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun cols _ => ?_
  dsimp only [Function.comp_def]
  let resp : SetupResp :=
    { ys := ys, tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
  let sS_sr : HComSimState (cap κ) κ := { sS_ch with setupResp := some (es, resp) }
  let sS_sp : HComSimState (cap κ) κ := { sS_sr with setupPassed := true }
  erw [closeEval_ideal_bind_pure (.inr (.inr (.outer (.verifySetup resp))))
      (sS_sr, sF2) (sS_sp, sF2) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        simp [simOuter, Finset.notMem_empty, sS_sr, sS_ch, sS_del, sS_sp,
          ProbOracleComp.runWith_pure])]
  -- Steps 6–7: `sendCommit` / `recvCommit` for `id₀` and `id₁`
  have hbits0 : sF2.bits id₀ = some b₀ := by simp [sF2, sF1, Function.update_of_ne hne]
  have hbits1 : sF2.bits id₁ = some b₁ := by simp [sF2]
  refine closeEval_ideal_bind_map_eq_pure (.inr (.inr (.outer (.sendCommit id₀)))) (sS_sp, sF2)
    (μ := unifBool.eval)
    (f := fun d0 => (.inr (.inl (.commitBit (some d0))),
      ({ sS_sp with sentD := Function.update sS_sp.sentD id₀ (some d0) }, sF2)))
    (by
      rw [idealStep_outer]
      simp [simOuter, Finset.notMem_empty, sS_sp, sS_sr, sS_ch, sS_del, ProbOracleComp.runWith_bind,
        runWith_qIdeal_backdoor, HComState.stepBackdoor, hbits0, ProbOracleComp.runWith_sample,
        PMF.map_comp, Function.comp_def])
    fun d0 _ => ?_
  let sS_d0 : HComSimState (cap κ) κ :=
    { sS_sp with sentD := Function.update sS_sp.sentD id₀ (some d0) }
  let sS_r0 : HComSimState (cap κ) κ :=
    { sS_d0 with recvD := Function.update sS_d0.recvD id₀ (some d0) }
  let sF3 : HComState := { sF2 with comDelivered := Function.update sF2.comDelivered id₀ true }
  erw [closeEval_ideal_bind_pure (.inr (.inr (.outer (.recvCommit id₀ d0))))
      (sS_d0, sF2) (sS_r0, sF3) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        simp [simOuter, Finset.notMem_empty, sS_d0, sS_r0, sS_sp, sS_sr, sS_ch, sS_del, h0,
          Function.update_of_ne hne, runWith_qIdeal_backdoor, HComState.stepBackdoor,
          sF3, sF2, sF1])]
  refine closeEval_ideal_bind_map_eq_pure (.inr (.inr (.outer (.sendCommit id₁)))) (sS_r0, sF3)
    (μ := unifBool.eval)
    (f := fun d1 => (.inr (.inl (.commitBit (some d1))),
      ({ sS_r0 with sentD := Function.update sS_r0.sentD id₁ (some d1) }, sF3)))
    (by
      rw [idealStep_outer]
      simp [simOuter, Finset.notMem_empty, sS_r0, sS_d0, sS_sp, sS_sr, sS_ch, sS_del, sF3,
        Function.update_of_ne hne.symm, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
        HComState.stepBackdoor, hbits1, ProbOracleComp.runWith_sample, PMF.map_comp,
        Function.comp_def])
    fun d1 _ => ?_
  let sS_d1 : HComSimState (cap κ) κ :=
    { sS_r0 with sentD := Function.update sS_r0.sentD id₁ (some d1) }
  let sS_r1 : HComSimState (cap κ) κ :=
    { sS_d1 with recvD := Function.update sS_d1.recvD id₁ (some d1) }
  let sF4 : HComState := { sF3 with comDelivered := Function.update sF3.comDelivered id₁ true }
  let sF5 : HComState :=
    { sF4 with opened := Function.update sF4.opened [id₀, id₁] (some (b₀ ^^ b₁)) }
  erw [closeEval_ideal_bind_pure (.inr (.inr (.outer (.recvCommit id₁ d1))))
      (sS_d1, sF3) (sS_r1, sF4) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        simp [simOuter, Finset.notMem_empty, sS_d1, sS_r1, sS_r0, sS_d0, sS_sp, sS_sr, sS_ch,
          sS_del, h1, Function.update_of_ne hne.symm, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, sF4, sF3, sF2, sF1]),
    closeEval_ideal_bind_pure (.inl (1, .queryCommit id₀))
      (sS_r1, sF4) (sS_r1, sF4) (some (.committed id₀))
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide, sF4, sF3,
          sF2, sF1, Function.update_of_ne hne]),
    closeEval_ideal_bind_pure (.inl (1, .queryCommit id₁))
      (sS_r1, sF4) (sS_r1, sF4) (some (.committed id₁))
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide,
          sF4, sF3, sF2, sF1]),
    closeEval_ideal_bind_pure (.inl (0, .openLin [id₀, id₁]))
      (sS_r1, sF4) (sS_r1, sF5) none
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        have hxor : xorBits sF4.bits [id₀, id₁] = (b₀ ^^ b₁) := by
          simp [xorBits, sF4, sF3, hbits0, hbits1]
        simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted, sF5, sF4, sF3,
          hbits0, hbits1, hxor])]
  -- Step 8: `sendOpen [id₀, id₁]`, `recvOpen`, `queryOpen`
  refine closeEval_ideal_bind_map_eq_pure (.inr (.inr (.outer (.sendOpen [id₀, id₁])))) (sS_r1, sF5)
    (μ := (simOpenTagLoop [id₀, id₁] (b₀ ^^ b₁) sS_r1.sentD sS_r1.delQ sS_r1.openEqs (4 * κ)
      le_rfl).eval)
    (f := fun p => (.inr (.inl (.openMsg (some (b₀ ^^ b₁, List.ofFn p.1)))),
      ({ sS_r1 with
          sentOpen := Function.update sS_r1.sentOpen [id₀, id₁] (some (b₀ ^^ b₁, List.ofFn p.1))
          openEqs := p.2 }, sF5)))
    (by
      rw [idealStep_outer]
      simp [simOuter, Finset.notMem_empty, sS_r1, sS_d1, sS_r0, sS_d0, sS_sp, sS_sr, sS_ch, sS_del,
        Function.update_of_ne hne, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
        HComState.stepBackdoor, sF5, sF4, sF3, sF2, sF1, ProbOracleComp.runWith_sample,
        PMF.map_comp, Function.comp_def])
    fun p _ => ?_
  let sS_so : HComSimState (cap κ) κ :=
    { sS_r1 with
      sentOpen := Function.update sS_r1.sentOpen [id₀, id₁] (some (b₀ ^^ b₁, List.ofFn p.1))
      openEqs := p.2 }
  let sS_ro : HComSimState (cap κ) κ :=
    { sS_so with recvOpen := Function.update sS_so.recvOpen [id₀, id₁] (some (b₀ ^^ b₁)) }
  let sF6 : HComState :=
    { sF5 with openDelivered := Function.update sF5.openDelivered [id₀, id₁] true }
  erw [closeEval_ideal_bind_pure
      (.inr (.inr (.outer (.recvOpen [id₀, id₁] (b₀ ^^ b₁) (List.ofFn p.1)))))
      (sS_so, sF5) (sS_ro, sF6) (.inr (.inl .ack))
      (by
        rw [idealStep_outer]
        simp [simOuter, Finset.notMem_empty, sS_so, sS_ro, sS_r1, sS_d1, sS_r0, sS_d0, sS_sp,
          sS_sr, sS_ch, sS_del, Function.update_of_ne hne, runWith_qIdeal_backdoor,
          HComState.stepBackdoor, sF6, sF5, sF4, sF3, sF2, sF1]),
    closeEval_ideal_bind_pure (.inl (1, .queryOpen [id₀, id₁]))
      (sS_ro, sF6) (sS_ro, sF6) (some (.openedLin [id₀, id₁] (b₀ ^^ b₁)))
      (by
        rw [idealStep_inl_of_notMem cap κ (Finset.notMem_empty _)]
        simp [HComState.stepInput, HComState.stepReceiver, show (1 : Fin 2) ≠ 0 by decide, sF6,
          sF5, sF4, sF3, sF2, sF1])]
  erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
  simp

/-! ### Checked boundary and non-vacuity witnesses -/

/-- Concrete honest completeness at capacity `4`, security parameter `2`, slots `0` and `2`, and
bits `true, false` (opening XOR `true`). -/
private example :
    (exec (hComProtocol0 fun _ => 4) (dummyAdversary 2 _ _) ∅
      (hCom0HonestEnv 0 2 true false) 2 []).eval = PMF.pure true :=
  eval_exec_hCom0HonestEnv (fun _ => 4) true false 2 [] (by omega) (by omega) (by omega)

/-- Non-vacuity of the concrete statistical error bound: strictly below `1` at `κ = 2` and below
`1 / 64` at `κ = 10`. -/
private example :
    (((2 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 2 < 1) ∧
    (((10 + 1 : ℕ) : ℝ≥0) * (2 : ℝ≥0)⁻¹ ^ 10 < (64 : ℝ≥0)⁻¹) := by
  norm_num

/-- Cheating-committer setup-check and opening-check rejection witnesses at `c = 1, κ = 1`. -/
private example :
    -- Setup check rejects when `y_0 = true` disagrees with `Q_0 = [false, false]` at `Δ_0 = true`.
    (checkSetupResp 1 1 [true, false, false, false]
      [[false, false], [false, false], [false, false], [false, false]]
      [[false]] { ys := [true], tags := [[false, false, false, false]] } = false) ∧
    -- Opening check rejects when `y = true` disagrees with `d_0 = false`, `Q_0 = [false]`.
    (checkOpenMsg 1 [true, false, false, false]
      [[false], [false], [false], [false]]
      (Function.update (fun _ => none) 0 (some false)) [0] true
      [false, false, false, false] = false) := by
  decide

/-- Duplicate-commit and abort boundary on `fHCom 0`: a second commit to slot `0` is ignored, and
after `abort` a query on an undelivered slot returns `some .aborted`. -/
private example :
    let s1 := (HComState.stepInput 0 0 (.commit 0 true) { cap := 2 }).2
    let s2 := (HComState.stepInput 0 0 (.commit 0 false) s1).2
    let s3 := (HComState.stepBackdoor .abort s2).2
    s2.bits 0 = some true ∧
      (HComState.stepInput 0 1 (.queryCommit 0) s3).1 = some .aborted := by
  simp [HComState.stepInput, HComState.stepSender, HComState.stepReceiver, HComState.stepBackdoor]

end Cslib.Crypto.Protocols.UC
