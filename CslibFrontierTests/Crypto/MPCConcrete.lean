/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Protocols.MPC.DDHOT.Concrete
import CslibFrontier.Crypto.Protocols.MPC.IKNP.Concrete
import CslibFrontierTests.Crypto.MPCAsymptotic
import Mathlib.Tactic.NormNum.Prime

/-!
# Nonvacuity and boundary tests for concrete semi-honest MPC security

Exercises all non-duplicative concrete declarations in
`CslibFrontier/Crypto/Protocols/MPC/Asymptotic.lean` (`ProtocolFamily.SemiHonestWithin`),
`DDHOT/Concrete.lean`, and `IKNP/Concrete.lean` with discharged hypotheses (zero `False` or
uninstantiated computational assumptions):

1. Positive, close-simulator, resource-monotone, threshold `Filter.eventually_ge_atTop`, and
   refuted `ProtocolFamily.SemiHonestWithin` witnesses reusing
   `CslibFrontierTests.Crypto.MPCAsymptotic`'s `sendFamily`, `sendSimulator`, and
   `compareEnvironment`.
2. Explicit finite-group (`ZMod 7`) and Schnorr-group (`schnorrDecodableGroups`, `d23`) checks for
   `ddhOT_sender_indistinguishableWithin`, `ddhOT_receiver_indistinguishableWithin_of_reduction`,
   `ddhOTUnchecked_malicious_not_indistinguishableWithin` (at `5 / 6 < 1 - 1 / 7`), and all four
   static coalitions (`∅`, `{0}`, `{1}`, `Finset.univ`) of `ddhOTProbFamily` (showing concrete
   `≤ 1 / 4` at `n = 3` for `{0}` and `≤ 7 / 8` at `n = 4` for `{1}` against environments that
   ignore DDH `candidateShared`).
3. Discharged concrete `IKNP` security for `headHash xs = xs.headD false` with `m _ = 1` at
   `1 ≤ k` (proving `CorrelationRobust.advantage = 0` for all distinguishers when `1 ≤ k`,
   contrast at `k = 0` with advantage `1 / 2`, and recovering `SemiHonestSecure` via
   `SemiHonestWithin.semiHonestSecure_of_schedule` using `Filter.eventually_ge_atTop 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MPCConcrete

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.MPC
  Cslib.Crypto.PrimeOrderGroupFamily Turing.MultiTapeTM
open CslibFrontierTests.Crypto.MPCAsymptotic
open scoped NNReal

/-! ### 1. `ProtocolFamily.SemiHonestWithin` witnesses reusing `MPCAsymptotic` -/

private noncomputable def trueConstEnv : Environment (sendFamily true) {1} where
  choose _ _ := pure ⟨fun _ => true, []⟩
  guess _ _ _ _ := pure true

/-- Positive `0`-error concrete `SemiHonestWithin` witness on `sendFamily true`. -/
private theorem semiHonestWithin_send_true :
    (sendFamily true).SemiHonestWithin (Resource := Unit) noSetup {1} (sendEncoding true)
      (fun _ _ _ => True) (fun _ _ => 0) :=
  ProtocolFamily.SemiHonestWithin.of_perfect isPPT_sendSimulator _ idealJoint_sendSimulator

/-- `SemiHonestWithin.mono` and `.of_within` specialize cleanly on `sendFamily true`. -/
private theorem semiHonestWithin_send_true_mono_of_within :
    (sendFamily true).SemiHonestWithin (Resource := Unit) noSetup {1} (sendEncoding true)
      (fun _ _ Z => Z = trueConstEnv) (fun _ _ => 1 / 8) :=
  (semiHonestWithin_send_true.mono (fun _ _ => by norm_num)).of_within
    (fun _ r => r) (fun _ _ _ _ => trivial)

/-- `SemiHonestWithin.of_close_sim` adds the simulator distance `δ n` cleanly. -/
private theorem semiHonestWithin_send_true_close_sim :
    (sendFamily true).SemiHonestWithin (Resource := Unit) noSetup {1} (sendEncoding true)
      (fun _ _ _ => True) (fun n _ => 1 / 2 ^ (n + 1)) := by
  have hid :
      Game.IndistinguishableWithin ((sendFamily true).realGame noSetup {1})
        ((sendFamily true).idealGame noSetup {1} sendSimulator)
        (fun _ (_ : Unit) _ => True) (fun _ _ => 0) := by
    intro _ _ Z _
    rw [ProtocolFamily.realGame_eq_idealGame idealJoint_sendSimulator, Game.advantage_self]
  exact (ProtocolFamily.SemiHonestWithin.of_close_sim (E := sendEncoding true)
    (δ := fun n => 1 / 2 ^ (n + 1)) hid isPPT_sendSimulator
    fun _ _ _ _ _ => by simp only [Game.advantage_self, zero_le]).mono
    fun n _ => by simp

/-- Recover `(sendFamily true).SemiHonestSecure` via `semiHonestSecure_of_schedule` when
admissibility holds eventually (`1 ≤ n` via `Filter.eventually_ge_atTop 1`). -/
private theorem semiHonestSecure_send_true_of_schedule :
    (sendFamily true).SemiHonestSecure noSetup {1} (sendEncoding true) := by
  have hconc :
      (sendFamily true).SemiHonestWithin (Resource := Unit) noSetup {1} (sendEncoding true)
        (fun n _ _ => 1 ≤ n) (fun _ _ => 0) :=
    ProtocolFamily.SemiHonestWithin.of_perfect isPPT_sendSimulator _ idealJoint_sendSimulator
  exact hconc.semiHonestSecure_of_schedule
    (fun r => r = fun _ => ())
    (fun _ _ => ⟨fun _ => (), rfl, Filter.eventually_ge_atTop 1⟩)
    fun _ _ => negligible_zero

/-- Negative concrete `SemiHonestWithin` witness: `sendFamily false` fails at error `1 / 4` against
`compareEnvironment` (real and ideal advantage equals `1 / 2`). -/
private theorem not_semiHonestWithin_send_false :
    ¬ (sendFamily false).SemiHonestWithin (Resource := Unit) noSetup {1} (sendEncoding false)
      (fun _ _ Z => Z = compareEnvironment) (fun _ _ => 1 / 4) := by
  rintro ⟨S, -, hind⟩
  have h := hind 0 () compareEnvironment rfl
  simp only [realGame_compareEnvironment, idealGame_compareEnvironment] at h
  have hle :
      (Game.advantage (PMF.pure true) (PMF.uniformOfFintype Bool) : ℝ) ≤ (1 / 4 : ℝ) :=
    NNReal.coe_le_coe.mpr h
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  rw [Game.coe_advantage, hs1, hs2] at hle
  norm_num [Real.dist_eq] at hle

/-! ### 2. Discharged concrete `DDHOT` bounds & malicious separation -/

/-- `0`-error sender privacy of `ddhOTProtocol` on `(ZMod 7, 1, 7)` against a concrete
non-constant distinguisher inspecting the sender's second input message. -/
private theorem ddhOT_zmod7_sender_concrete :
    let x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i :=
      fun _ => Fin.cases ((1, 2) : ZMod 7 × ZMod 7) (fun _ => false)
    let D : ∀ _ : ℕ,
        ((i : ({0} : Finset (Fin 2))) →
          PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
        ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool :=
      fun _ r => pure (decide ((r.1 ⟨0, Finset.mem_singleton_self 0⟩).input.2 = 2))
    Game.advantage
      (composeOuterIdealGame (fun _ => otFunctionality (ZMod 7)) (fun _ => {0})
        (fun _ => ddhOTSenderSim (1 : ZMod 7) 7) x D 3)
      (composeOuterRealGame (fun _ => ddhOTProtocol (1 : ZMod 7) 7) (fun _ => noOracleWorld)
        (fun _ => {0}) x D 3) ≤ 0 := by
  intro x D
  exact ddhOT_sender_indistinguishableWithin (fun _ => ZMod 7) (fun _ => 1) (fun _ => 7) x
    (fun _ (_ : Unit) D' => D' = D) 3 () D rfl

/-- Distinguisher predicate ignoring the unchosen OT ciphertext coordinate on `(ZMod 7, x)`:
satisfied by any non-constant distinguisher that only inspects the public element `u` or chosen
branch. -/
private def ignoresUnchosenOTBranch
    (x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i) (_n : ℕ) (_r : Unit)
    (D : ℕ →
      ((i : ({1} : Finset (Fin 2))) →
        PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
      ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool) : Prop :=
  ∀ k (b : ZMod 7) (u : ZMod 7) (p₀ p₁ : ZMod 7 × ZMod 7) (c' : ZMod 7),
    let σ : Bool := x k 1
    let modReply :=
      if σ then ((p₀.1, c'), p₁) else (p₀, (p₁.1, c'))
    D k (singletonView (ddhOTReceiverViewWith (x k 1) b u (p₀, p₁)), otOutputs (x k)) =
      D k (singletonView (ddhOTReceiverViewWith (x k 1) b u modReply), otOutputs (x k))

/-- Discharged `ddhOT_receiver_indistinguishableWithin_of_reduction` on `(ZMod 7, 1, 7)` for every
distinguisher satisfying `ignoresUnchosenOTBranch`, together with a non-constant witness reading the
receiver's received public element `u`. -/
private theorem ddhOT_zmod7_receiver_discharged :
    let x : ∀ _ : ℕ, (i : Fin 2) → OTIn (ZMod 7) i :=
      fun _ => Fin.cases ((3, 5) : ZMod 7 × ZMod 7) (fun _ => true)
    let D₀ : ∀ _ : ℕ,
        ((i : ({1} : Finset (Fin 2))) →
          PartyView (OTIn (ZMod 7)) (DDHOTCoins 7) (ddhOTSchedule (ZMod 7)) i) ×
        ((i : Fin 2) → OTOut (ZMod 7) i) → ProbComp Bool :=
      fun _ r => pure (decide ((r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl = 0))
    ignoresUnchosenOTBranch x 0 () D₀ ∧
      Game.IndistinguishableWithin
        (composeOuterIdealGame (fun _ => otFunctionality (ZMod 7)) (fun _ => {1})
          (fun _ => ddhOTReceiverSim (1 : ZMod 7) 7) x)
        (composeOuterRealGame (fun _ => ddhOTProtocol (1 : ZMod 7) 7) (fun _ => noOracleWorld)
          (fun _ => {1}) x)
        (ignoresUnchosenOTBranch x) (fun _ _ => 0) := by
  intro x D₀
  refine ⟨fun k b u p₀ p₁ c' => by dsimp only [D₀, singletonView, ddhOTReceiverViewWith]; rfl, ?_⟩
  let WithinDDH : ℕ → Unit → (∀ _ : ℕ, ZMod 7 → ZMod 7 → ZMod 7 → ProbComp Bool) → Prop :=
    fun _ _ A => ∀ k a₁ a₂ w₁ w₂, A k a₁ a₂ w₁ = A k a₁ a₂ w₂
  have hDDH :
      Game.IndistinguishableWithin
        (fun A k => ProbComp.eval (ddhRealExperiment 7 (1 : ZMod 7) (A k)))
        (fun A k => ProbComp.eval (ddhRandomExperiment 7 (1 : ZMod 7) (A k)))
        WithinDDH (fun _ _ => 0) := by
    intro n _ A hA
    have heq :
        ProbComp.eval (ddhRealExperiment 7 (1 : ZMod 7) (A n)) =
          ProbComp.eval (ddhRandomExperiment 7 (1 : ZMod 7) (A n)) := by
      simp only [ddhRealExperiment, ddhRandomExperiment, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun b => ?_))
      have hinner :
          (fun c : ZMod 7 => ProbComp.eval (A n (a • 1) (b • 1) (c • 1))) =
            fun _ => ProbComp.eval (A n (a • 1) (b • 1) 0) :=
        funext fun c => congrArg ProbComp.eval (hA n (a • 1) (b • 1) (c • 1) 0)
      rw [hinner, PMF.bind_const, hA n (a • 1) (b • 1) ((a * b) • 1) 0]
    change Game.advantage (ProbComp.eval (ddhRealExperiment 7 1 (A n)))
      (ProbComp.eval (ddhRandomExperiment 7 1 (A n))) ≤ 0
    rw [heq, Game.advantage_self]
  refine ddhOT_receiver_indistinguishableWithin_of_reduction (fun _ => ZMod 7) (fun _ => 1)
    (fun _ => 7) (fun _ y => ⟨y, by simp⟩) x (ignoresUnchosenOTBranch x) WithinDDH
    (fun _ r => r) (fun _ _ => 0) hDDH fun n _ D hD k a₁ a₂ w₁ w₂ => ?_
  simp only [ddhOTReduction, ddhOTReductionOf, ddhOTReductionWithCoinsOf]
  refine congrArg (Bind.bind _) (funext fun b => congrArg (Bind.bind _) (funext fun r =>
    congrArg (Bind.bind _) (funext fun s => ?_)))
  cases hσ : x k 1
  · let e : ZMod 7 := r • 1 + s • a₁
    simpa [hσ, e] using hD k b a₁ (e, b • e + (x k 0).1) (a₂, w₁ - b • a₂ + (x k 0).2)
      (w₂ - b • a₂ + (x k 0).2)
  · let e : ZMod 7 := r • 1 + s • a₁
    simpa [hσ, e] using hD k b a₁ (a₂, w₁ - b • a₂ + (x k 0).1) (e, b • e + (x k 0).2)
      (w₂ - b • a₂ + (x k 0).1)

/-- `ddhOTUncheckedProtocol` over `ZMod 7` separates every malicious simulator below
`5 / 6 < 1 - (7 : ℝ)⁻¹` (concrete instance `(b₀, b₁) = (1, 2)` and fixed dummy simulator). -/
private theorem ddhOTUnchecked_zmod7_malicious_separation :
    let S : ∀ _ : ℕ, ProbComp (Bool × (ZMod 7 → ProbComp (ZMod 7 × ZMod 7))) :=
      fun _ => pure (false, fun _ => pure (0, 0))
    ¬ Game.IndistinguishableWithin (Adversary := Unit) (Resource := Unit)
      (fun _ _ => ProbComp.eval (ddhOTUncheckedRealGame (1 : ZMod 7) 7 1 2))
      (fun _ k => ProbComp.eval (ddhOTUncheckedIdealGame (S k)))
      (fun _ _ _ => True) (fun _ _ => (5 / 6 : ℝ≥0)) := by
  intro S
  refine ddhOTUnchecked_malicious_not_indistinguishableWithin (fun _ => ZMod 7)
    (fun _ => 1) (fun _ => 7) (fun _ => 1) (fun _ => 2) S
    (fun _ (_ : Unit) _ => True) 0 () trivial ?_
  rw [ZMod.card]
  norm_num

private abbrev sg : PrimeOrderGroupFamily := schnorrDecodableGroups.toPrimeOrderGroupFamily

private def d23 : schnorrDecodableGroups.Desc :=
  ⟨(23, 11, 2), ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete sender-corrupting environment over `(sg, d23)` picking messages `(0, g)` and bit
`false`, and returning `true`. -/
private noncomputable def constSenderEnv : Environment sg.ddhOTProbFamily {0} where
  choose _ d := pure ⟨Fin.cases (0, sg.generator d) (fun _ => false), []⟩
  guess _ _ _ _ := pure true

/-- Concrete receiver-corrupting environment over `(sg, d23)` picking messages `(0, g)` and bit
`false`, and returning `true`. -/
private noncomputable def constRecvEnv : Environment sg.ddhOTProbFamily {1} where
  choose _ d := pure ⟨Fin.cases (0, sg.generator d) (fun _ => false), []⟩
  guess _ _ _ _ := pure true

/-- Concrete instantiation of all four coalition security bounds (`∅`, `{0}`, `{1}`, `Finset.univ`)
for `sg.ddhOTProbFamily` with `setup _ = PMF.pure d23`, evaluating `≤ 1 / 4` at `n = 3` for `{0}`
and `≤ 7 / 8` at `n = 4` for `{1}` against environments ignoring DDH `candidateShared`. -/
private theorem ddhOTProbFamily_d23_all_coalitions :
    let setup : ℕ → PMF sg.Desc := fun _ => PMF.pure d23
    (sg.ddhOTProbFamily.SemiHonestWithin setup ∅ sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (sg.ddhOTProbFamily.SemiHonestWithin setup {0} sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun n _ => 2 / 2 ^ n)) ∧
    (∃ S₀, Game.advantage (sg.ddhOTProbFamily.realGame setup {0} constSenderEnv 3)
      (sg.ddhOTProbFamily.idealGame setup {0} S₀ constSenderEnv 3) ≤ 1 / 4) ∧
    (sg.ddhOTProbFamily.SemiHonestWithin setup Finset.univ sg.ddhOTEncoding
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    (∃ S₁, Game.advantage (sg.ddhOTProbFamily.realGame setup {1} constRecvEnv 4)
      (sg.ddhOTProbFamily.idealGame setup {1} S₁ constRecvEnv 4) ≤ 7 / 8) := by
  intro setup
  refine ⟨sg.ddhOTProbFamily_empty_semiHonestWithin setup (fun _ _ _ => True),
    sg.ddhOTProbFamily_sender_semiHonestWithin setup (fun _ _ _ => True),
    ⟨sg.ddhOTSenderSimProb, (sg.ddhOTProbFamily_sender_indistinguishableWithin setup
      (fun _ (_ : Unit) _ => True) 3 () constSenderEnv trivial).trans (by norm_num)⟩,
    sg.ddhOTProbFamily_univ_semiHonestWithin setup (fun _ _ _ => True), ?_⟩
  let WithinDDH : ℕ → Unit → sg.DDHDistinguisher → Prop :=
    fun _ _ D => ∀ n d a₁ a₂ w₁ w₂, D n d a₁ a₂ w₁ = D n d a₁ a₂ w₂
  have hDDH : Game.IndistinguishableWithin (sg.ddhRealGame setup) (sg.ddhRandomGame setup)
      WithinDDH (fun _ _ => 0) := by
    intro n _ D hD
    have heq : sg.ddhRealGame setup D n = sg.ddhRandomGame setup D n := by
      simp only [ddhRealGame, ddhRandomGame, Game.withSetup, eval_ddhRealExperiment,
        eval_ddhRandomExperiment]
      refine congrArg (PMF.bind _) (funext fun d =>
        congrArg (PMF.bind _) (funext fun a =>
          congrArg (PMF.bind _) (funext fun b => ?_)))
      have hinner :
          (fun c : ZMod (sg.order d) =>
            ProbComp.eval (D n d (a • sg.generator d) (b • sg.generator d) (c • sg.generator d))) =
          fun _ => ProbComp.eval (D n d (a • sg.generator d) (b • sg.generator d) 0) :=
        funext fun c => congrArg ProbComp.eval (hD n d _ _ _ 0)
      rw [hinner, PMF.bind_const, hD n d _ _ _ 0]
    rw [heq, Game.advantage_self]
  have hrecv := sg.ddhOTProbFamily_receiver_indistinguishableWithin_of_reduction setup
    (WithinOT := fun _ (_ : Unit) Z => Z = constRecvEnv) (WithinDDH := WithinDDH)
    (fun _ r => r) hDDH fun _ _ Z hZ k d a₁ a₂ w₁ w₂ => by
      subst hZ
      simp [ddhOTReceiverToDDHDistinguisher, ddhOTReductionWithCoinsOf, constRecvEnv]
  exact ⟨sg.ddhOTReceiverSimProb, (hrecv 4 () constRecvEnv rfl).trans (by norm_num)⟩

/-! ### 3. Discharged concrete `IKNP` bounds and `k = 0` vs `1 ≤ k` threshold -/

/-- Simple word hash returning the first bit (`false` on empty input). -/
private def headHash : List Bool → Bool := fun xs => xs.headD false

private theorem headHash_polyTime : ComputableInPolyTime headHash encBits encBool :=
  ComputableInPolyTime.headD false

/-- For `1 ≤ k`, `atLevel headHash k 1` reads `s 0` on a single query, which masks the output bit
independently of `t`, giving `CorrelationRobust.advantage = 0` for every adversary. -/
private theorem correlationRobust_headHash_one_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (A : CorrelationRobust.Adversary 1 (BitString k) Bool) :
    CorrelationRobust.advantage (CorrelationRobust.atLevel headHash k 1) A = 0 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbit (t : Fin 1 → BitString (k' + 1)) :
      ((PMF.uniformOfFintype (BitString (k' + 1))).map
        fun s : BitString (k' + 1) => t 0 0 ^^ s 0) = PMF.uniformOfFintype Bool := by
    have h0 : ((PMF.uniformOfFintype (BitString (k' + 1))).map fun s : BitString (k' + 1) => s 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hxor : (PMF.uniformOfFintype Bool).map (fun b => t 0 0 ^^ b) =
        PMF.uniformOfFintype Bool := by
      ext b
      cases t 0 0 <;> cases b <;>
        simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    rw [← hxor, ← h0, PMF.map_comp]
    rfl
  have hreal :
      CorrelationRobust.realGame (CorrelationRobust.atLevel headHash (k' + 1) 1) A =
        (PMF.uniformOfFintype (Fin 1 → BitString (k' + 1))).bind fun t =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            ProbComp.eval (A (t, fun _ => b)) := by
    simp only [CorrelationRobust.realGame, CorrelationRobust.atLevel, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    have hhead : (fun s : BitString (k' + 1) =>
        ProbComp.eval (A (t, fun j => headHash (List.ofFn (t j + s))))) =
        fun s : BitString (k' + 1) =>
          (fun b => ProbComp.eval (A (t, fun _ => b))) (t 0 0 ^^ s 0) := by
      funext s
      refine congrArg (fun v : Fin 1 → Bool => ProbComp.eval (A (t, v))) (funext fun j => ?_)
      rw [Fin.fin_one_eq_zero j, List.ofFn_succ]
      simp only [headHash, List.headD_cons, Pi.add_apply]
      cases t 0 0 <;> cases s 0 <;> decide
    have hbind :
        ((PMF.uniformOfFintype (BitString (k' + 1))).bind fun s =>
          (fun b => ProbComp.eval (A (t, fun _ => b))) (t 0 0 ^^ s 0)) =
        (PMF.uniformOfFintype Bool).bind fun b => ProbComp.eval (A (t, fun _ => b)) := by
      rw [← hbit t, PMF.bind_map]
      rfl
    exact (congrArg (PMF.bind _) hhead).trans hbind
  have hideal :
      CorrelationRobust.idealGame A =
        (PMF.uniformOfFintype (Fin 1 → BitString (k' + 1))).bind fun t =>
          (PMF.uniformOfFintype Bool).bind fun b =>
            ProbComp.eval (A (t, fun _ => b)) := by
    simp only [CorrelationRobust.idealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    have h1 : ((PMF.uniformOfFintype (Fin 1 → Bool)).map fun u : Fin 1 → Bool => u 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hfun : (fun u : Fin 1 → Bool => ProbComp.eval (A (t, u))) =
        fun u => (fun b => ProbComp.eval (A (t, fun _ => b))) (u 0) := by
      funext u
      have hu : u = fun _ => u 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
      exact congrArg (fun u' => ProbComp.eval (A (t, u'))) hu
    have hbind :
        ((PMF.uniformOfFintype (Fin 1 → Bool)).bind fun u =>
          (fun b => ProbComp.eval (A (t, fun _ => b))) (u 0)) =
        (PMF.uniformOfFintype Bool).bind fun b => ProbComp.eval (A (t, fun _ => b)) := by
      rw [← h1, PMF.bind_map]
      rfl
    exact (congrArg (PMF.bind _) hfun).trans hbind
  rw [CorrelationRobust.advantage, hreal, hideal, Game.advantage_self]

/-- Negative threshold boundary at `k = 0`: `atLevel headHash 0 1` returns constant `false`, so an
environment inspecting the first bit achieves advantage `1 / 2`. -/
private theorem correlationRobust_headHash_zero_advantage :
    CorrelationRobust.advantage (CorrelationRobust.atLevel headHash 0 1)
      (fun p => pure !(p.2 0)) = 1 / 2 := by
  have hr : CorrelationRobust.realGame (CorrelationRobust.atLevel headHash 0 1)
      (fun p => pure !(p.2 0)) = PMF.pure true := by
    simp only [CorrelationRobust.realGame, CorrelationRobust.atLevel, headHash, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, List.ofFn_zero, List.headD_nil, Bool.not_false,
      PMF.bind_const]
  have hi : CorrelationRobust.idealGame (fun p : (Fin 1 → BitString 0) × (Fin 1 → Bool) =>
      pure !(p.2 0)) = PMF.uniformOfFintype Bool := by
    have hbit : ((PMF.uniformOfFintype (BitString 1)).map fun u : BitString 1 => u 0) =
        PMF.uniformOfFintype Bool := by
      rw [← Cslib.Probability.PMF.pi_uniformOfFintype, Cslib.Probability.PMF.pi_map_eval]
    have hnot : (PMF.uniformOfFintype Bool).map Bool.not = PMF.uniformOfFintype Bool := by
      ext b
      cases b <;> simp [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
    simp only [CorrelationRobust.idealGame, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.bind_const]
    rw [← hnot, ← hbit, PMF.map_comp, ← PMF.bind_pure_comp]
    rfl
  rw [CorrelationRobust.advantage, hr, hi]
  have hs1 : Game.succProbability (PMF.pure true) = 1 := by
    simp [Game.succProbability]
  have hs2 : Game.succProbability (PMF.uniformOfFintype Bool) = 1 / 2 := by
    simp only [Game.succProbability, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hs1, hs2]
  norm_num [Real.dist_eq]

/-- Completely discharged concrete `iknpProtocol` (`{0}` and `{1}`) and `iknpFamily`
(`SemiHonestWithin` + asymptotic `SemiHonestSecure` via `Filter.eventually_ge_atTop 1`) checks
with zero uninstantiated assumptions. -/
private theorem iknp_headHash_discharged_concrete :
    let κ : ℕ → ℕ := id
    let m : ℕ → ℕ := fun _ => 1
    let x : ∀ _ : ℕ, (i : Fin 2) → (batchOTSpec 1 Bool).Query () i :=
      fun _ => Fin.cases (fun _ b => b) (fun _ _ => false)
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 Bool) (fun _ => {0})
        (fun k => iknpSenderSim (κ k) 1 Bool) x)
      (composeOuterRealGame (fun k => iknpProtocol (CorrelationRobust.atLevel headHash k 1))
        (fun k => batchOTWorld (κ k) (BitString 1)) (fun _ => {0}) x)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (composeOuterIdealGame (fun _ => batchOTFunctionality 1 Bool) (fun _ => {1})
        (fun k => iknpReceiverSim (CorrelationRobust.atLevel headHash k 1)) x)
      (composeOuterRealGame (fun k => iknpProtocol (CorrelationRobust.atLevel headHash k 1))
        (fun k => batchOTWorld (κ k) (BitString 1)) (fun _ => {1}) x)
      (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) ∧
    ((iknpFamily headHash m).SemiHonestWithin (fun _ => PMF.pure ()) {0} (iknpEncoding headHash m)
      (fun _ (_ : Unit) _ => True) (fun _ _ => 0)) ∧
    ((iknpFamily headHash m).SemiHonestWithin (fun _ => PMF.pure ()) {1} (iknpEncoding headHash m)
      (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0)) ∧
    ((iknpFamily headHash m).SemiHonestSecure (fun _ => PMF.pure ()) {1}
      (iknpEncoding headHash m)) := by
  intro κ m x
  have hinstCR :
      Game.IndistinguishableWithin
        (fun (A : ∀ k, CorrelationRobust.Adversary 1 (BitString (κ k)) Bool) k =>
          CorrelationRobust.realGame (CorrelationRobust.atLevel headHash k 1) (A k))
        (fun A k => CorrelationRobust.idealGame (A k))
        (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    fun k _ A hk => (correlationRobust_headHash_one_eq_zero hk (A k)).le
  have hfamCR :
      Game.IndistinguishableWithin
        (fun (D : CorrelationRobust.Distinguisher m) k =>
          CorrelationRobust.realGame (CorrelationRobust.atLevel headHash k 1) (D k))
        (fun D k => CorrelationRobust.idealGame (D k))
        (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    fun k _ D hk => (correlationRobust_headHash_one_eq_zero hk (D k)).le
  have hrecv :
      (iknpFamily headHash m).SemiHonestWithin (fun _ => PMF.pure ()) {1} (iknpEncoding headHash m)
        (fun k (_ : Unit) _ => 1 ≤ k) (fun _ _ => 0) :=
    iknpFamily_receiver_semiHonestWithin_of_reduction headHash m headHash_polyTime (fun _ r => r)
      hfamCR fun _ _ _ hk => hk
  exact ⟨iknp_sender_indistinguishableWithin κ m (fun _ => Bool)
      (fun k => CorrelationRobust.atLevel headHash k 1) x _,
    iknp_receiver_indistinguishableWithin_of_reduction κ m (fun _ => Bool)
      (fun k => CorrelationRobust.atLevel headHash k 1) x (fun k _ _ => 1 ≤ k)
      (fun k _ _ => 1 ≤ k) (fun _ r => r) (fun _ _ => 0) hinstCR fun _ _ _ hk => hk,
    iknpFamily_sender_semiHonestWithin headHash m _,
    hrecv,
    hrecv.semiHonestSecure_of_schedule (fun r => r = fun _ => ())
      (fun _ _ => ⟨fun _ => (), rfl, Filter.eventually_ge_atTop 1⟩)
      fun _ _ => negligible_zero⟩

end CslibFrontierTests.Crypto.MPCConcrete
