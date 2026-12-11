/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-OT Composition for GMW

Concrete setup-averaged fair-coin reduction step toward #1212 (and #5293 for efficiency
certification): composes the group-OT-hybrid GMW protocols
(`gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`) with the fair-coin bit-string DDH oblivious
transfer protocol `F.ddhOTProbProtocol nSec d` of a `PrimeOrderGroupFamily` `F`
(`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`,
`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`) in `noOracleWorld`:

1. **Static sender-round indexing (`senderOracleRounds`)**: indexes oracle rounds with corrupted
   sender sub-coalition `{0}`, complementing `receiverOracleRounds`
   (`CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH`) and the all-coalition fair-coin DDH-OT
   simulator dispatcher `F.ddhOTProbSimAll` (`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`).
2. **Setup-averaged composition bound (`advantage_bind_compose_ddhOTProb_le`)**: for any family of
   `otSpec (F.Carrier d)`-hybrid protocols over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _)
   sc₀` (for arbitrary base OT message type `M`) composed with `F.ddhOTProbProtocol nSec d`, bounds
   `setupSemiHonestAdvantage` (`CslibFrontier.Crypto.Protocols.MPC.Advantage`) by the sum over
   `receiverOracleRounds I sc₀` of the `F.ddhRealGame` vs `F.ddhRandomGame` advantages of
   `F.roundEnvToDDHDistinguisher` plus `|senderOracleRounds I sc₀| * (2 / 2 ^ nSec) +
   |receiverOracleRounds I sc₀| * (14 / 2 ^ nSec)`.
3. **Plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`, `gmwDDHOTProbRandomizedProtocol`)**:
   instantiates the bound for deterministic Boolean circuits (all static coalitions `I`) and
   randomized Boolean circuits (all proper static coalitions `I ≠ Finset.univ`), together with the
   unconditional statistical bound and `Negligible` corollary when `receiverOracleRounds = ∅`
   (`advantage_gmwDDHOTProb_of_receiverRounds_empty`,
   `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`, `advantage_gmwDDHOTProb_empty`).

## Scope and modeling boundaries

The concrete setup-averaged black-box reduction steps (`advantage_bind_compose_ddhOTProb_le`,
`advantage_gmwDDHOTProb_le`, `advantage_gmwDDHOTProbRandomized_le`) hold unconditionally for
arbitrary unbounded distinguishers `D` with unrestricted `ProbComp` simulators. In addition, for
any fixed-schedule `otSpec Bool`-hybrid protocol `Q` composed with `bitOTOfGroupOT (F.generator d)`
whose coin samplers and steps are polynomial time, `isPPT_ddhOTProbRoundEnvProg` certifies that
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F ... j)` is uniform strict PPT
(`DDHDistinguisher.IsPPT`) on `encDDHOTComposedGuessInput`, yielding asymptotic `Negligible`
security corollaries under `F.DDH setup` for general `bitOTOfGroupOT` compositions and for
fixed-circuit deterministic and randomized plain-model fair-coin DDH-GMW
(`DDH.negligible_advantage_gmwDDHOTProb`, `DDH.negligible_advantage_gmwDDHOTProbRandomized`).
These are fixed-circuit `setupSemiHonestAdvantage` steps toward #1212 and #5293 (not uniform
circuit-family `ProtocolFamily.SemiHonestSecure` with PPT simulator certification).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.senderOracleRounds`: oracle round indices with sub-coalition `{0}`.
* `Cslib.Crypto.Protocols.MPC.AllReflOracleRounds`: predicate for schedules whose oracle rounds
  preserve party slot indices.
* `Cslib.Crypto.Protocols.MPC.ddhOTProbRoundEnvProg`: programmatic `j`-th hybrid round environment
  for composing an `otSpec (F.Carrier d)`-hybrid protocol family with `F.ddhOTProbProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbSim`: deterministic plain-model fair-coin DDH-GMW
  protocol and simulator.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedSim`: randomized plain-model fair-coin DDH-GMW
  protocol and simulator.
* `Cslib.Crypto.Protocols.MPC.Schedule.OuterMessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.DDHOTComposedViewWords`,
  `Cslib.Crypto.Protocols.MPC.DDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.encDDHOTComposedGuessInput`,
  `Cslib.Crypto.Protocols.MPC.StepsPolyTime`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12MessageEncodings`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12CoinsEnc`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedCoinsEnc`: word encodings and polynomial-time step
  predicate for certifying `ddhOTProbRoundEnvProg` and plain-model fair-coin DDH-GMW.

## Main results

* `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_replicate_refl`,
  `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_compose`,
  `Cslib.Crypto.Protocols.MPC.nthOracleSubCoalition_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_of_allReflOracleRounds`:
  reflexive-oracle schedule tracking for 2-party protocols.
* `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le_add`,
  `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_refl_le`: general setup-averaged
  fair-coin DDH-OT composition bounds for `seqBatchOTSchedule 1` and `AllReflOracleRounds`
  protocols.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProbRandomized_le`: concrete setup-averaged
  reduction bounds for deterministic and randomized fair-coin DDH-GMW.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_empty`: unconditional statistical sender-only
  and empty-coalition bounds.
* `Cslib.Crypto.Protocols.MPC.isPPT_ddhOTProbRoundEnvProg`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb`:
  uniform strict-PPT certificate for `ddhOTProbRoundEnvProg` and asymptotic `DDH` corollary for
  `bitOTOfGroupOT`-composed protocols.
* `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProb`,
  `Cslib.Crypto.Protocols.MPC.DDH.negligible_advantage_gmwDDHOTProbRandomized`: asymptotic `DDH`
  security corollaries for fixed-circuit deterministic and randomized plain-model fair-coin
  DDH-GMW.

## References

Background references motivating the semi-honest GMW framework and fair-coin DDH oblivious
transfer (no primary-source theorem/section locators are claimed for this original composition
step):

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 23.5.7 (for the fair-coin DDH oblivious transfer in
  `CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### Static Sender/Receiver Round Indexing under `seqBatchOTSchedule 1` -/

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{0}` (corrupted sender). -/
@[expose] def senderOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {0}

private theorem nthOracleSubCoalition_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) (j : ℕ) :
    nthOracleSubCoalition I (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc) j =
      nthOracleSubCoalition I sc j := by
  induction sc generalizing j with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message s r T => exact ih j
    | oracle op parties =>
      cases j with
      | zero =>
        change some (subCoalition ((Function.Embedding.refl (Fin 2)).trans parties) I) =
          some (subCoalition parties I)
        rfl
      | succ j' => exact ih j'

private theorem nthOracleSubCoalition_empty_ne_singleton {m : ℕ} {G : Type}
    (sc : Schedule m (otSpec G)) (j : ℕ) (p : Fin 2) :
    nthOracleSubCoalition (∅ : Finset (Fin m)) sc j ≠ some {p} := by
  induction sc generalizing j with
  | nil => rintro ⟨⟩
  | cons step rest ih =>
    cases step with
    | message _ _ _ => exact ih j
    | oracle _ parties =>
      cases j with
      | zero =>
        intro h
        have hp : p ∈ subCoalition parties (∅ : Finset (Fin m)) := by
          rw [Option.some.inj h]
          exact Finset.mem_singleton_self p
        simp [subCoalition] at hp
      | succ j' => exact ih j'

/-- When `I = ∅`, no oracle round has corrupted receiver `{1}`. -/
@[simp] theorem receiverOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    receiverOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [receiverOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- When `I = ∅`, no oracle round has corrupted sender `{0}`. -/
@[simp] theorem senderOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    senderOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [senderOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- A schedule whose oracle rounds all preserve slot indices (`(parties s).val = s.val`). -/
@[expose] def AllReflOracleRounds {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) : Prop :=
  ∀ r ∈ sc, ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    r = .oracle op parties → ∀ s : Fin (spec.arity op), (parties s).val = s.val

/-- `AllReflOracleRounds` holds for `List.replicate k (.oracle op parties)` when `parties`
preserves slot indices. -/
theorem allReflOracleRounds_replicate_refl {m : ℕ} {spec : MultiOracleSpec} (k : ℕ) (op : spec.Op)
    (parties : Fin (spec.arity op) ↪ Fin m) (hp : ∀ s, (parties s).val = s.val) :
    AllReflOracleRounds (List.replicate k (Round.oracle op parties)) := by
  intro r hr op' parties' heq s
  rw [List.eq_of_mem_replicate hr] at heq
  cases heq
  exact hp s

/-- `AllReflOracleRounds` is preserved by `Schedule.compose`. -/
theorem allReflOracleRounds_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : AllReflOracleRounds sc₁) (h₂ : ∀ op, AllReflOracleRounds (sc₂ op)) :
    AllReflOracleRounds (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => h₁ r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      intro r' hr' op' parties heq
      rcases List.mem_cons.mp hr' with rfl | hmem
      · cases heq
      · exact ih hrest r' hmem op' parties heq
    | oracle op parties =>
      have hp := h₁ (.oracle op parties) List.mem_cons_self op parties rfl
      intro r' hr' op' parties' heq s
      rcases List.mem_append.mp hr' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨r₀, hr₀, rfl⟩
        cases r₀ with
        | message _ _ _ => cases heq
        | oracle op₀ parties₀ =>
          cases heq
          change (parties (parties₀ s)).val = s.val
          rw [hp (parties₀ s)]
          exact h₂ op _ hr₀ _ _ rfl s
      · exact ih hrest r' hmem op' parties' heq s

/-- Under `AllReflOracleRounds`, every `otSpec G` oracle round `j < sc.oracleRounds` has static
sub-coalition `some I`. -/
theorem nthOracleSubCoalition_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) (j : ℕ) :
    nthOracleSubCoalition I sc j = if j < sc.oracleRounds then some I else none := by
  induction sc generalizing j with
  | nil => simp [Schedule.oracleRounds]; rfl
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => hrefl r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg => exact ih hrest j
    | oracle op parties =>
      have hp : parties = Function.Embedding.refl (Fin 2) :=
        Function.Embedding.ext fun s => Fin.ext
          (hrefl (.oracle op parties) List.mem_cons_self op parties rfl s)
      subst hp
      cases j with
      | zero =>
        change some (subCoalition (Function.Embedding.refl (Fin 2)) I) =
          if 0 < Schedule.oracleRounds rs + 1 then some I else none
        rw [ite_eq_left (Nat.zero_lt_succ _)]
        congr 1
        ext s
        simp [subCoalition]
      | succ j =>
        change nthOracleSubCoalition I rs j =
          if j + 1 < Schedule.oracleRounds rs + 1 then some I else none
        simpa only [Nat.succ_lt_succ_iff] using ih hrest j

/-- Under `AllReflOracleRounds`, `receiverOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {1}` and `∅` otherwise. -/
theorem receiverOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    receiverOracleRounds I sc = if I = {1} then Finset.range sc.oracleRounds else ∅ := by
  ext j
  simp only [receiverOracleRounds, Finset.mem_filter, Finset.mem_range]
  by_cases hI : I = {1}
  · simp [hI, nthOracleSubCoalition_of_allReflOracleRounds hrefl]
  · simp only [hI, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
    intro hj
    rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl, ite_eq_left hj]
    exact fun h => hI (Option.some.inj h)

/-! ### Setup-Averaged Fair-Coin DDH-OT Composition -/

private theorem sum_receiver_sender_eq_range_static (R : ℕ)
    (sub : ℕ → Option (Finset (Fin 2))) (ddh : ℕ → ℝ≥0) (cS cR : ℝ≥0) :
    (∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}), ddh j) +
        (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * cS +
        (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) * cR =
      ∑ j ∈ Finset.range R,
        (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) := by
  have hdisj : ∀ j ∈ Finset.range R,
      (if sub j = some {1} then ddh j + cR else if sub j = some {0} then cS else 0) =
      (if sub j = some {1} then ddh j else 0) +
      (if sub j = some {0} then cS else 0) +
      (if sub j = some {1} then cR else 0) := fun j _ => by
    by_cases h1 : sub j = some {1} <;> by_cases h0 : sub j = some {0} <;> simp [h1, h0]
  rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Programmatic `j`-th hybrid round environment for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (I : Finset (Fin m)) (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool)
    (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (P d) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
    (fun _ => F.ddhOTProbSimAll n d) I (x n d) (D n d) j

private theorem setupSemiHonestAdvantage_eq_zero_of_support (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (d : F.Desc) → (i : Fin m) → In d i)
    (hP : ∀ d ∈ setup.support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x d))
    (D : (d : F.Desc) → ((i : I) → PartyView (In d) (Coins₁ d) (sc₁ d) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage setup P (fun d => otWorld (F.Carrier d)) f I S₁ x D = 0 := by
  unfold setupSemiHonestAdvantage
  rw [PMF.bind_congr_on_support setup _ _ fun d hd => by rw [hP d hd], Game.advantage_self]

private theorem advantage_ddhOTProb_roundGame_ne_receiver_le (F : PrimeOrderGroupFamily)
    (setup : PMF F.Desc) (nSec : ℕ) (subJ : Option (Finset (Fin 2))) (hrecv : subJ ≠ some {1})
    (env : (d : F.Desc) → PMF (Bool ⊕ RoundChallenge
      (spec₁ := otSpec (F.Carrier d)) (spec₂ := noOracleSpec)
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))))
    (hcoal : ∀ d c, Sum.inr c ∈ (env d).support → subJ = some c.coalition) :
    Game.advantage
      (setup.bind fun d => (env d).bind (roundGame fun op J q =>
        ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)))
      (setup.bind fun d => (env d).bind (roundGame fun _ J q =>
        (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q)) ≤
      if subJ = some {0} then (2 / 2 ^ nSec : ℝ≥0) else 0 := by
  peel_binds d r
  cases r with
  | inl b => simp [roundGame]
  | inr c =>
    by_cases hsend : subJ = some {0}
    · rcases c with ⟨op, J, query, guess⟩
      obtain rfl : J = {0} := Option.some.inj ((hcoal d _ r_mem).symm.trans hsend)
      simpa only [hsend, ↓reduceIte, roundGame, Sum.elim_inr, otWorld, semiHonestAdvantage,
        ProbComp.eval_bind, F.ddhOTProbSimAll_sender] using
        F.semiHonestAdvantage_ddhOTProb_sender_le nSec d query guess
    · simpa only [hsend, ↓reduceIte, roundGame, Sum.elim_inr, otWorld,
        F.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne nSec d
          (fun h1 => hrecv ((hcoal d c r_mem).trans (congrArg some h1)))
          (fun h0 => hsend ((hcoal d c r_mem).trans (congrArg some h0))) c.query] using
        (Game.advantage_self _).le

private theorem advantage_bind_compose_ddhOTProb_static_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R)
    (sub : ℕ → Option (Finset (Fin 2)))
    (hsub : ∀ d j J, nthOracleSubCoalition I (sc₁ d) j = some J → sub j = some J)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        ((∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}),
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * (2 / 2 ^ nSec) +
          (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) *
            (14 / 2 ^ nSec)) := by
  let E := ddhOTProbRoundEnvProg F P I x D
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
    I (x nSec d) (D nSec d) j
  let idealG (d : F.Desc) := roundGame fun op J q =>
    ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)
  let H (j : ℕ) : Game := (setup nSec).bind fun d => (env j d).bind (idealG d)
  have houter : Game.advantage ((setup nSec).bind fun d => (ProbComp.eval (idealJoint (f d) I
        (composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec d))).bind
        fun r => ProbComp.eval (D nSec d r)) (H 0) =
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
        (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
          (D nSec d)) := by
    unfold setupSemiHonestAdvantage H env idealG
    exact congrArg₂ Game.advantage
      (congrArg _ (funext fun d => by
        rw [← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind]))
      (congrArg _ (funext fun d => composeRoundEnv_zero_bind_roundGame _ _ _ _ _ _ _ _))
  have hreal : ((setup nSec).bind fun d =>
        (((P d).compose fun _ => F.ddhOTProbProtocol nSec d).realJoint
          noOracleWorld I (x nSec d)).bind fun r => ProbComp.eval (D nSec d r)) = H R :=
    congrArg _ (funext fun d =>
      (composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ (hR d)).symm)
  rw [setupSemiHonestAdvantage, hreal]
  refine (Game.advantage_triangle _ (H 0) _).trans (add_le_add houter.le ?_)
  refine (Game.advantage_hybrid_le_sum H R).trans ?_
  rw [sum_receiver_sender_eq_range_static]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show H (j + 1) = (setup nSec).bind fun d => (env j d).bind (roundGame fun _ J q =>
      (F.ddhOTProbProtocol nSec d).realJoint noOracleWorld J q) from
    congrArg (setup nSec).bind (funext fun d =>
      composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ _)]
  have heval (d : F.Desc) : ProbComp.eval (E j nSec d) = env j d :=
    eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _
  have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (env j d).support) : sub j = some c.coalition :=
    hsub d j c.coalition (mem_support_composeRoundEnv_coalition_eq _ _ _ _ _ _ _ _ _ hc)
  by_cases hrecv : sub j = some {1}
  · simp only [hrecv, ↓reduceIte]
    simpa only [H, idealG, heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d) (E j)
      fun d c hc => Option.some.inj ((hcoal d c (heval d ▸ hc)).symm.trans hrecv)
  · rw [ite_eq_right hrecv]
    exact advantage_ddhOTProb_roundGame_ne_receiver_le F (setup nSec) nSec (sub j) hrecv (env j)
      hcoal

/-- General setup-averaged concrete bound for composing any family of `otSpec (F.Carrier d)`-hybrid
protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _) sc₀` with
`F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    {m : ℕ} {M : Type} {sc₀ : Schedule m (otSpec M)}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out I)
    (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld)
        (fun _ => f) I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  have h := advantage_bind_compose_ddhOTProb_static_le F setup nSec sc₀.oracleRounds P
    (fun _ => f) I S₁ x
    (fun d => le_of_eq <| by
      simpa [one_mul] using Schedule.oracleRounds_compose_const sc₀ _ 1
        fun _ => oracleRounds_seqBatchOTSchedule 1 (F.Carrier d))
    (nthOracleSubCoalition I sc₀)
    (fun _ j _ h => (nthOracleSubCoalition_compose_one I sc₀ j).symm.trans h) D
  rw [setupSemiHonestAdvantage_eq_zero_of_support F (setup nSec) P (fun _ => f) I S₁ (x nSec)
    (fun d _ => hP d), zero_add] at h
  exact h

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds` and at most `R` oracle rounds with fair-coin
`F.ddhOTProbProtocol nSec d`, retaining the outer `setupSemiHonestAdvantage` term (unrestricted
`ProbComp` simulators, no `IsPPTOn` certificate; tracked under #1212 and #5293). -/
theorem advantage_bind_compose_ddhOTProb_refl_le_add (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc₁ : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d)) (I : Finset (Fin 2))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin 2) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      setupSemiHonestAdvantage (setup nSec) P (fun d => otWorld (F.Carrier d)) f I S₁ (x nSec)
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d) I (x nSec d)
            (D nSec d)) +
        if I = {1} then
          (∑ j ∈ Finset.range R,
            Game.advantage
              (F.ddhRealGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
              (F.ddhRandomGame setup
                (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
            (R : ℝ≥0) * (14 / 2 ^ nSec)
        else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_static_le F setup nSec R P f I S₁ x hR
    (fun _ => some I) (fun d j J hJ => by
      rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at hJ
      split_ifs at hJ with hj
      exact hJ) D
  refine h.trans_eq (congrArg _ ?_)
  by_cases h1 : I = {1}
  · subst h1
    simp [show ({1} : Finset (Fin 2)) ≠ {0} by decide]
  · by_cases h0 : I = {0}
    · subst h0
      simp [show ({0} : Finset (Fin 2)) ≠ {1} by decide]
    · simp [h1, h0]

/-- General setup-averaged concrete bound for composing any 2-party `otSpec (F.Carrier d)`-hybrid
protocol family `P d` with `AllReflOracleRounds`, at most `R` oracle rounds, and exact outer
privacy on `(setup nSec).support` with `F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_refl_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc₁ : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d)) (I : Finset (Fin 2))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → In d i)
    (hP : ∀ d ∈ (setup nSec).support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (hR : ∀ d, (sc₁ d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc₁ d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin 2) → Out d i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec)
        (D nSec) ≤
      if I = {1} then
        (∑ j ∈ Finset.range R,
          Game.advantage
            (F.ddhRealGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
            (F.ddhRandomGame setup
              (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
          (R : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have h := advantage_bind_compose_ddhOTProb_refl_le_add F setup nSec R P f I S₁ x hR hrefl D
  rw [setupSemiHonestAdvantage_eq_zero_of_support F (setup nSec) P f I S₁ (x nSec) hP,
    zero_add] at h
  exact h

/-! ### Plain-Model Fair-Coin DDH-GMW Instantiations -/

section ProbDDH

variable (F : PrimeOrderGroupFamily)

/-- Deterministic plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol (F.generator d) m n k C).compose (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbProtocol` (unrestricted `ProbComp` simulator). -/
@[expose] noncomputable def gmwDDHOTProbSim (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol (F.generator d) m n k C)
    (gmwGroupOTSim (F.generator d) m n k C I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for deterministic plain-model GMW
(`noOracleWorld`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`, no `IsPPTOn` claim;
step toward #1212 and #5293). -/
theorem advantage_gmwDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m n k C
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTProtocol (F.generator d) m n k C) _ I
    (fun d => gmwGroupOTSim (F.generator d) m n k C I) x
    (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d)) D

/-- Unconditional statistical bound when no OT round has corrupted receiver `{1}`: with no DDH
assumption and against arbitrary unbounded distinguishers (unrestricted `ProbComp` simulator
`gmwDDHOTProbSim`, no `IsPPTOn` claim; step toward #1212 and #5293), the setup-averaged advantage
is at most `|senderOracleRounds I sc₀| * (2 / 2 ^ nSec)`. -/
theorem advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : PMF F.Desc) (nSec m n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) x D ≤
      ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec) :=
  fun D => by
    simpa only [hno, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add,
      add_zero] using
      advantage_gmwDDHOTProb_le F (fun _ => setup) nSec m n k C I (fun _ => x) (fun _ => D)

/-- Unconditional statistical negligibility in `nSec` whenever `receiverOracleRounds = ∅`
(`noOracleWorld`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`, no `IsPPTOn` claim, no DDH
assumption, unbounded distinguishers, fixed circuit `C`; step toward #1212 and #5293). -/
theorem negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    ∀ D : ℕ → _, Negligible fun nSec =>
        setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
          (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
          (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  intro D
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d m n k C) (fun _ => noOracleWorld)
        (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 : ℕ) : ℝ≥0) / 2 ^ nSec :=
    fun nSec => by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        advantage_gmwDDHOTProb_of_receiverRounds_empty F (setup nSec) nSec m n k C I hno (x nSec)
          (D nSec)
  negligible using hle

/-- Exact zero setup-averaged advantage for the empty coalition `I = ∅`. -/
theorem advantage_gmwDDHOTProb_empty (setup : PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage setup (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) ∅
        (fun d => gmwDDHOTProbSim F nSec d m n k C ∅) x D = 0 := by
  intro D
  have h := advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C ∅
    (receiverOracleRounds_empty _) x D
  rw [senderOracleRounds_empty] at h
  exact nonpos_iff_eq_zero.mp (by simpa only [Finset.card_empty, Nat.cast_zero, zero_mul] using h)

/-- Randomized plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedProtocol (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbRandomizedProtocol` (unrestricted `ProbComp`
simulator). -/
@[expose] noncomputable def gmwDDHOTProbRandomizedSim (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
    (gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for randomized plain-model GMW and every
proper static coalition `I ≠ Finset.univ` (`noOracleWorld`, unrestricted `ProbComp` simulator
`gmwDDHOTProbRandomizedSim`, no `IsPPTOn` claim; step toward #1212 and #5293). -/
theorem advantage_gmwDDHOTProbRandomized_le (setup : ℕ → PMF F.Desc) (nSec m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C) _ I
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) x
    (fun d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d)) D

end ProbDDH

/-! ### Uniform Strict-PPT Certification of `ddhOTProbRoundEnvProg` and Asymptotic DDH Security -/

section PPTCertification

open Turing.MultiTapeTM

/-- Word encodings of the point-to-point message rounds of an outer schedule `sc` with oracle
rounds: an embedding into words for each `.message` round, in round order. -/
@[expose, reducible] def Schedule.OuterMessageEncodings {m : ℕ} {spec : MultiOracleSpec} :
    Schedule m spec → Type
  | [] => Unit
  | .message _ _ Msg :: rest => (Msg ↪ List Bool) × Schedule.OuterMessageEncodings rest
  | .oracle _ _ :: rest => Schedule.OuterMessageEncodings rest

private def Schedule.OuterMessageEncodings.append {m : ℕ} {spec : MultiOracleSpec}
    {sc₂ : Schedule m spec} :
    (sc₁ : Schedule m spec) → sc₁.OuterMessageEncodings → sc₂.OuterMessageEncodings →
      (sc₁ ++ sc₂).OuterMessageEncodings
  | [], _, e₂ => e₂
  | .message _ _ _ :: rest, (em, er), e₂ => (em, append rest er e₂)
  | .oracle _ _ :: rest, er, e₂ => append rest er e₂

private def Schedule.OuterMessageEncodings.embed {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) :
    (sc : Schedule k spec) → sc.OuterMessageEncodings →
      Schedule.OuterMessageEncodings (sc.map (Round.embed parties))
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, embed parties rest er)
  | .oracle _ _ :: rest, er => embed parties rest er

private def Schedule.OuterMessageEncodings.compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).OuterMessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).OuterMessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    append _ (embed parties (sc₂ op) (e₂ op)) (compose e₂ rest er)

/-- Lift outer message encodings across `Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc₀`. -/
@[expose] def Schedule.OuterMessageEncodings.liftSeqOne {m : ℕ} {M G : Type} :
    (sc₀ : Schedule m (otSpec M)) → sc₀.OuterMessageEncodings →
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc₀).OuterMessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, liftSeqOne rest er)
  | .oracle _ _ :: rest, er => liftSeqOne rest er

/-- Combine outer point-to-point message encodings `e₁` with plain-model inner message encodings
`e₂` along `Schedule.compose sc₂ sc₁`. -/
@[expose] def Schedule.MessageEncodings.compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (e₂ : (op : spec₁.Op) → (sc₂ op).MessageEncodings) :
    (sc₁ : Schedule m spec₁) → sc₁.OuterMessageEncodings →
      (Schedule.compose sc₂ sc₁).MessageEncodings
  | [], _ => ()
  | .message _ _ _ :: rest, (em, er) => (em, Schedule.MessageEncodings.compose e₂ rest er)
  | .oracle op parties :: rest, er =>
    Schedule.MessageEncodings.append _
      (Schedule.MessageEncodings.embed parties (sc₂ op) (e₂ op))
      (Schedule.MessageEncodings.compose e₂ rest er)

/-- Plain-model message encodings for `ddhOTSchedule (F.Carrier d)` using `F.encode d`. -/
@[expose] noncomputable def ddhOTMessageEncodings (F : PrimeOrderGroupFamily) (d : F.Desc) :
    (ddhOTSchedule (F.Carrier d)).MessageEncodings :=
  let g : F.Carrier d ↪ List Bool := ⟨F.encode d, F.encode_injective d⟩
  (g, encProd g g, encProd (encProd g g) (encProd g g), ())

/-- Per-slot coin encodings for `F.ddhOTProbProtocol`: `encDDHOTSenderBitCoins` for slot `0`
(sender) and `encBits` for slot `1` (receiver). -/
@[expose] def ddhOTSlotCoinsEnc :
    (s : Fin 2) → DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s ↪ List Bool :=
  Fin.cases
    (motive := fun s => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool) s ↪ List Bool)
    encDDHOTSenderBitCoins (fun _ => encBits)

/-- The words of a party's view in an outer protocol composed with `F.ddhOTProbProtocol`: its
encoded input word, its composed coins word (`Schedule.encComposedCoins`), and the list of words
of the messages it receives (`Schedule.receivedWords`). -/
structure DDHOTComposedViewWords where
  /-- The party's encoded input word. -/
  input : List Bool
  /-- The word of the party's outer and subprotocol coins. -/
  coins : List Bool
  /-- The words of the messages received by the party, in round order. -/
  received : List (List Bool)

/-- Encoding of `DDHOTComposedViewWords`: `input` and `coins` framed, then the list of received
message words. -/
enc_structure encDDHOTComposedViewWords : DDHOTComposedViewWords where
  input : encBits, coins : encBits, received : (encList encBits)

/-- Extract `DDHOTComposedViewWords` from party `i`'s view in an outer protocol composed with
`F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTComposedViewWords (F : PrimeOrderGroupFamily) {m : ℕ} {d : F.Desc}
    {sc₁ : Schedule m (otSpec (F.Carrier d))} {In Coins₁ : Fin m → Type}
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₁ : (i : Fin m) → Coins₁ i ↪ List Bool)
    (encMsg : sc₁.OuterMessageEncodings) (i : Fin m)
    (v : PartyView In
      (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) Coins₁ sc₁)
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) sc₁) i) :
    DDHOTComposedViewWords where
  input := encIn i v.input
  coins := Schedule.encComposedCoins (encCoins₁ i) (fun _ => ddhOTSlotCoinsEnc) v.coins
  received := Schedule.receivedWords _
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) sc₁ encMsg) v.received

/-- Encoding of a coalition's composed views as a table (`encPi`) of `encDDHOTComposedViewWords`. -/
@[expose] noncomputable def encDDHOTComposedViews (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ : F.Desc → Fin m → Type}
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings)
    (I : Finset (Fin m)) (d : F.Desc) :
    ((i : I) → PartyView (In d)
      (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Coins₁ d) (sc₁ d))
      (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ↪ List Bool where
  toFun vs := encPi encDDHOTComposedViewWords fun i =>
    ddhOTComposedViewWords F (encIn d) (encCoins₁ d) (encMsg d) i.val (vs i)
  inj' _ _ h := funext fun i => by
    rcases DDHOTComposedViewWords.mk.inj
        (congrFun ((encPi encDDHOTComposedViewWords).injective h) i) with ⟨hin, hco, hrec⟩
    exact PartyView.ext ((encIn d i.val).injective hin)
      ((Schedule.encComposedCoins (encCoins₁ d i.val) (fun _ => ddhOTSlotCoinsEnc)).injective hco)
      (Schedule.receivedWords_injective _ _ hrec)

/-- The input passed to a distinguisher of an outer protocol composed with `F.ddhOTProbProtocol`:
unary security parameter `secParam`, group parameters `desc`, coalition views `views`, and all
parties' outputs `outputs`. -/
structure DDHOTComposedGuessInput (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type} (I : Finset (Fin m)) where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- The public group parameters. -/
  desc : F.Desc
  /-- The corrupted coalition's composed views. -/
  views : (i : I) → PartyView (In desc)
    (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (Coins₁ desc) (sc₁ desc))
    (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier desc)) (sc₁ desc)) i
  /-- All parties' outputs. -/
  outputs : (i : Fin m) → Out desc i

section EncDDHOTComposedGuessInput

variable {m : ℕ} {F : PrimeOrderGroupFamily}
  {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
  {In Coins₁ Out : F.Desc → Fin m → Type}

noncomputable section

/-- Encoding of `DDHOTComposedGuessInput`: unary `secParam`, `F.encDesc`, `encDDHOTComposedViews`,
and `encDPi (encOut desc)`, all but the last framed. -/
enc_structure encDDHOTComposedGuessInput
    (encIn : (d : F.Desc) → (i : Fin m) → In d i ↪ List Bool)
    (encCoins₁ : (d : F.Desc) → (i : Fin m) → Coins₁ d i ↪ List Bool)
    (encOut : (d : F.Desc) → (i : Fin m) → Out d i ↪ List Bool)
    (encMsg : (d : F.Desc) → (sc₁ d).OuterMessageEncodings)
    (I : Finset (Fin m)) :
    DDHOTComposedGuessInput F (sc₁ := sc₁) (In := In) (Coins₁ := Coins₁) (Out := Out) I where
  secParam : encUnary, desc : F.encDesc,
  views : (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc)
    using (encDDHOTComposedViews F encIn encCoins₁ encMsg I desc).injective,
  outputs : (encDPi (encOut desc)) using (encDPi (encOut desc)).injective

end

end EncDDHOTComposedGuessInput

/-- Canonical value of the subsingleton subcoin type `Schedule.SubCoins (fun _ _ => Unit) sc i`. -/
private def unitSubCoins {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (i : Fin m) → Schedule.SubCoins (fun _ _ => Unit) sc i
  | [], _ => ()
  | .message _ _ _ :: rest, i => unitSubCoins rest i
  | .oracle _ _ :: rest, i => (fun _ _ => (), unitSubCoins rest i)

private theorem subsingleton_unitSubCoins {m : ℕ} {spec : MultiOracleSpec} :
    (sc : Schedule m spec) → (i : Fin m) →
      Subsingleton (Schedule.SubCoins (fun _ _ => Unit) sc i)
  | [], _ => inferInstance
  | .message _ _ _ :: rest, i => subsingleton_unitSubCoins rest i
  | .oracle _ _ :: rest, i =>
    letI := subsingleton_unitSubCoins rest i
    ⟨fun ⟨_, a₂⟩ ⟨_, b₂⟩ =>
      Prod.ext (funext fun _ => funext fun _ => rfl) (Subsingleton.elim a₂ b₂)⟩

/-- Encoding of `Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i` by projecting to the outer
coins `Coins₀ i` (the unit subcoins are a subsingleton). -/
@[expose] def encUnitComposedCoins {m : ℕ} {spec : MultiOracleSpec} {sc₀ : Schedule m spec}
    {Coins₀ : Fin m → Type} (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool) (i : Fin m) :
    Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀ i ↪ List Bool where
  toFun c := encCoins₀ i c.1
  inj' c c' h := by
    have hsub : ∀ (sc : Schedule m spec) (a b : Schedule.SubCoins (fun _ _ => Unit) sc i),
        a = b := fun sc => by
      induction sc with
      | nil => exact fun _ _ => rfl
      | cons r rest ih =>
        cases r with
        | message _ _ _ => exact ih
        | oracle _ _ =>
          exact fun ⟨_, a₂⟩ ⟨_, b₂⟩ => Prod.ext (funext fun _ => funext fun _ => rfl) (ih a₂ b₂)
    exact Prod.ext ((encCoins₀ i).injective h) (hsub sc₀ c.2 c'.2)

/-- Per-slot encoding of `OTIn Bool`: pair of Booleans for slot `0`, Boolean for slot `1`. -/
@[expose] def encOTInBool : (s : Fin 2) → OTIn Bool s ↪ List Bool :=
  Fin.cases (motive := fun s => OTIn Bool s ↪ List Bool) (encProd encBool encBool)
    (fun _ => encBool)

/-- Encoding of a party's received record for a point-to-point message round. -/
@[expose] def encRoundMessageReceived {m : ℕ} {spec : MultiOracleSpec} {s r : Fin m} {Msg : Type}
    (em : Msg ↪ List Bool) (i : Fin m) :
    (Round.message (spec := spec) s r Msg).Received i ↪ List Bool where
  toFun recv := if h : i = r then em (recv h) else []
  inj' f g h := by
    by_cases hi : i = r
    · simp only [dite_eq_left hi] at h
      exact Round.received_message_ext fun _ => em.injective h
    · exact Round.received_message_eq_of_ne hi f g

/-- Encoding of a party's received record for an `otSpec Bool` oracle round. -/
@[expose] def encRoundOracleBoolReceived {m : ℕ} (parties : Fin 2 ↪ Fin m) (i : Fin m) :
    (Round.oracle (spec := otSpec Bool) () parties).Received i ↪ List Bool where
  toFun recv := if h : parties 1 = i then encBool (recv 1 h) else []
  inj' f g h := Round.received_oracle_ext fun s hs => by
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
    · rfl
    · obtain rfl := Fin.fin_one_eq_zero s
      have hs' : parties 1 = i := hs
      simp only [dite_eq_left hs'] at h
      exact encBool.injective h

/-- Structural polynomial-time computability of `Steps State Out sc₀` over `otSpec Bool` relative
to state, output, and outer message encodings. -/
@[expose, reducible] def StepsPolyTime {m : ℕ} :
    {sc₀ : Schedule m (otSpec Bool)} → {State Out : Fin m → Type} →
    ((i : Fin m) → State i ↪ List Bool) → ((i : Fin m) → Out i ↪ List Bool) →
    sc₀.OuterMessageEncodings → Steps State Out sc₀ → Prop
  | [], _, _, encState, encOut, _, .done output =>
    ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i)
  | .message s₀ _ _ :: rest, _, _, encState, encOut, (em, er), .message send next =>
    ComputableInPolyTime send (encState s₀) em ∧
      StepsPolyTime (sc₀ := rest) (fun i => encProd (encState i) (encRoundMessageReceived em i))
        encOut er next
  | .oracle () parties :: rest, _, _, encState, encOut, er, .oracle query next =>
    (∀ s, ComputableInPolyTime (query s) (encState (parties s)) (encOTInBool s)) ∧
      StepsPolyTime (sc₀ := rest)
        (fun i => encProd (encState i) (encRoundOracleBoolReceived parties i))
        encOut er next

/-- Every point-to-point message type in `sc` is finite. -/
private def Schedule.FiniteMessages {m : ℕ} {spec : MultiOracleSpec} : Schedule m spec → Prop
  | [] => True
  | .message _ _ Msg :: rest => Finite Msg ∧ Schedule.FiniteMessages rest
  | .oracle _ _ :: rest => Schedule.FiniteMessages rest

private theorem finite_roundMessageReceived {m : ℕ} {spec : MultiOracleSpec} {s r : Fin m}
    {Msg : Type} [Finite Msg] (i : Fin m) :
    Finite ((Round.message (spec := spec) s r Msg).Received i) := by
  dsimp only [Round.Received]
  infer_instance

private theorem finite_roundOracleBoolReceived {m : ℕ} (parties : Fin 2 ↪ Fin m) (i : Fin m) :
    Finite ((Round.oracle (spec := otSpec Bool) () parties).Received i) := by
  have : ∀ s : Fin 2, Finite (OTOut Bool s) := fun s => by
    fin_cases s
    · change Finite Unit; infer_instance
    · change Finite Bool; infer_instance
  exact Pi.finite

private theorem stepsPolyTime_of_finite {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {State Out : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool) (encMsg : sc₀.OuterMessageEncodings)
    (steps : Steps State Out sc₀) (hSt : ∀ i, Finite (State i)) (hMsg : sc₀.FiniteMessages) :
    StepsPolyTime encState encOut encMsg steps := by
  induction steps with
  | done output =>
    intro i
    have := hSt i
    exact ComputableInPolyTime.of_finite (output i)
  | @message _ _ s₀ r₀ Msg _ send next ih =>
    have := hSt s₀
    have := hMsg.1
    refine ⟨ComputableInPolyTime.of_finite send,
      ih _ encOut encMsg.2 (fun i => by
        have := hSt i
        have := finite_roundMessageReceived (spec := otSpec Bool) (s := s₀) (r := r₀) (Msg := Msg) i
        infer_instance)
        hMsg.2⟩
  | @oracle _ _ op parties _ query next ih =>
    refine ⟨fun s => by
      have := hSt (parties s)
      exact ComputableInPolyTime.of_finite (query s),
      ih _ encOut encMsg (fun i => by
        have := hSt i
        have := finite_roundOracleBoolReceived parties i
        infer_instance) hMsg⟩

/-! #### Fair-coin DDH-OT subprotocol word kernels -/

/-- Extract a DDH-OT slot's coin word from its `DDHOTViewWords`. -/
private def ddhOTViewCoinWord : (s : Fin 2) → DDHOTViewWords s → List Bool :=
  Fin.cases (motive := fun s => DDHOTViewWords s → List Bool)
    (fun sv => encDDHOTSenderBitCoins
      ⟨sv.exponentBits, sv.coinR₀Bits, sv.coinS₀Bits, sv.coinR₁Bits, sv.coinS₁Bits⟩)
    (fun _ rv => rv.coinBits)

/-- Extract a DDH-OT slot's received message words from its `DDHOTViewWords`. -/
private def ddhOTViewRecvWords : (s : Fin 2) → DDHOTViewWords s → List (List Bool) :=
  Fin.cases (motive := fun s => DDHOTViewWords s → List (List Bool))
    (fun sv => [encProd encBits encBits (sv.branchKey₀, sv.branchKey₁)])
    (fun _ rv => [rv.firstMessage,
      encProd (encProd encBits encBits) (encProd encBits encBits)
        ((rv.ephemeral₀, rv.body₀), (rv.ephemeral₁, rv.body₁))])

private theorem ddhOTViewCoinWord_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) :
    ddhOTViewCoinWord s (F.ddhOTEncoding.view.rep n d s v) = ddhOTSlotCoinsEnc s v.coins := by
  fin_cases s <;> rfl

private theorem ddhOTViewRecvWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (s : Fin 2)
    (v : PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier d)) s) :
    ddhOTViewRecvWords s (F.ddhOTEncoding.view.rep n d s v) =
      Schedule.receivedWords (ddhOTSchedule (F.Carrier d))
        (ddhOTMessageEncodings F d) v.received := by
  fin_cases s <;> rfl

private theorem ddhOTViewCoinWord_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (s : Fin 2) {f : γ → DDHOTViewWords s}
    (hf : ComputableInPolyTime f enc (F.ddhOTEncoding.view.enc s)) :
    ComputableInPolyTime (fun a => ddhOTViewCoinWord s (f a)) enc encBits := by
  fin_cases s
  · change ComputableInPolyTime
      (fun a => encDDHOTSenderBitCoins
        ⟨(f a).exponentBits, (f a).coinR₀Bits, (f a).coinS₀Bits,
          (f a).coinR₁Bits, (f a).coinS₁Bits⟩)
      enc encBits
    have _ : ComputableInPolyTime f enc encDDHOTSenderViewWords := hf
    realize_ppt
  · change ComputableInPolyTime (fun a => (f a).coinBits) enc encBits
    have _ : ComputableInPolyTime f enc encDDHOTReceiverViewWords := hf
    realize_ppt

private theorem ddhOTViewRecvWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (s : Fin 2) {f : γ → DDHOTViewWords s}
    (hf : ComputableInPolyTime f enc (F.ddhOTEncoding.view.enc s)) :
    ComputableInPolyTime (fun a => ddhOTViewRecvWords s (f a)) enc (encList encBits) := by
  fin_cases s
  · change ComputableInPolyTime
      (fun a => [encProd encBits encBits ((f a).branchKey₀, (f a).branchKey₁)])
      enc (encList encBits)
    have _ : ComputableInPolyTime f enc encDDHOTSenderViewWords := hf
    realize_ppt
  · change ComputableInPolyTime
      (fun a => [(f a).firstMessage,
        encProd (encProd encBits encBits) (encProd encBits encBits)
          (((f a).ephemeral₀, (f a).body₀), ((f a).ephemeral₁, (f a).body₁))])
      enc (encList encBits)
    have _ : ComputableInPolyTime f enc encDDHOTReceiverViewWords := hf
    realize_ppt

/-- Coin words appended to each party `i : I` by one DDH-OT oracle round along `parties`. -/
private def ddhOTSlotCoinWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (vw : (s : subCoalition parties I) → DDHOTViewWords s.val) (i : I) : List (List Bool) :=
  (if h0 : parties 0 = i.val then
    [ddhOTViewCoinWord 0 (vw ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩)] else []) ++
  (if h1 : parties 1 = i.val then
    [ddhOTViewCoinWord 1 (vw ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩)] else [])

/-- Received message words appended to each party `i : I` by one DDH-OT oracle round along
`parties`. -/
private def ddhOTSlotRecvWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (vw : (s : subCoalition parties I) → DDHOTViewWords s.val) (i : I) : List (List Bool) :=
  if h0 : parties 0 = i.val then
    ddhOTViewRecvWords 0 (vw ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩)
  else if h1 : parties 1 = i.val then
    ddhOTViewRecvWords 1 (vw ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩)
  else []

private theorem ddhOTSlotCoinWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {vw : (a : γ) → (s : subCoalition parties I) → DDHOTViewWords s.val}
    (hvw : ComputableInPolyTime vw enc
      (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)) :
    ComputableInPolyTime (fun a => ddhOTSlotCoinWords I parties (vw a)) enc
      (encPi (encList encBits)) := by
  refine ComputableInPolyTime.pi fun i => ?_
  unfold ddhOTSlotCoinWords
  have hslot : ∀ s : Fin 2, ComputableInPolyTime
      (fun a => if h : parties s = i.val then
        [ddhOTViewCoinWord s (vw a ⟨s, mem_subCoalition.2 (h.symm ▸ i.property)⟩)] else [])
      enc (encList encBits) := fun s => by
    by_cases h : parties s = i.val
    · simp only [dite_eq_left h]
      have hs := (ComputableInPolyTime.dpi_apply
        (fun t : subCoalition parties I => F.ddhOTEncoding.view.enc t.val)
        ⟨s, mem_subCoalition.2 (h.symm ▸ i.property)⟩).comp hvw
      exact (ComputableInPolyTime.cons encBits).comp
        ((ddhOTViewCoinWord_polyTime F s hs).prod (.const []))
    · simp only [dite_eq_right h]
      exact .const []
  exact (ComputableInPolyTime.listAppend encBits).comp ((hslot 0).prod (hslot 1))

private theorem ddhOTSlotRecvWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {vw : (a : γ) → (s : subCoalition parties I) → DDHOTViewWords s.val}
    (hvw : ComputableInPolyTime vw enc
      (encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)) :
    ComputableInPolyTime (fun a => ddhOTSlotRecvWords I parties (vw a)) enc
      (encPi (encList encBits)) := by
  refine ComputableInPolyTime.pi fun i => ?_
  unfold ddhOTSlotRecvWords
  by_cases h0 : parties 0 = i.val
  · simp only [dite_eq_left h0]
    have hs := (ComputableInPolyTime.dpi_apply
      (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
      ⟨0, mem_subCoalition.2 (h0.symm ▸ i.property)⟩).comp hvw
    exact ddhOTViewRecvWords_polyTime F 0 hs
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simp only [dite_eq_left h1]
      have hs := (ComputableInPolyTime.dpi_apply
        (fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val)
        ⟨1, mem_subCoalition.2 (h1.symm ▸ i.property)⟩).comp hvw
      exact ddhOTViewRecvWords_polyTime F 1 hs
    · simp only [dite_eq_right h1]
      exact .const []

private theorem ddhOTSlotCoinWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (i : I) :
    ddhOTSlotCoinWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s)) i =
      (List.finRange 2).filterMap (fun s =>
        if h : parties s = i.val then
          some (ddhOTSlotCoinsEnc s
            (pushTupleRestrict parties I (fun t => (v t).coins) i s h))
        else none) := by
  have hfr : List.finRange 2 = [0, 1] := by decide
  rw [hfr]
  unfold ddhOTSlotCoinWords
  simp only [List.filterMap_cons, List.filterMap_nil, pushTupleRestrict]
  by_cases h0 : parties 0 = i.val <;> by_cases h1 : parties 1 = i.val
  · simp only [h0, h1, ↓reduceDIte, List.cons_append, List.nil_append]
    exact congrArg₂ (fun a b => [a, b])
      (ddhOTViewCoinWord_eq F n d 0 _) (ddhOTViewCoinWord_eq F n d 1 _)
  · simp only [h0, h1, ↓reduceDIte, List.append_nil]
    exact congrArg (· :: []) (ddhOTViewCoinWord_eq F n d 0 _)
  · simp only [h0, h1, ↓reduceDIte, List.nil_append]
    exact congrArg (· :: []) (ddhOTViewCoinWord_eq F n d 1 _)
  · simp only [h0, h1, ↓reduceDIte, List.nil_append]

private theorem ddhOTSlotRecvWords_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (i : I) :
    ddhOTSlotRecvWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s)) i =
      Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
          (ddhOTMessageEncodings F d))
        (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
          (fun s => (v s).received) i) := by
  classical
  let fullRecv : (s : Fin 2) → (ddhOTSchedule (F.Carrier d)).Received s := fun s =>
    if hs : s ∈ subCoalition parties I then (v ⟨s, hs⟩).received
    else (fun _ => 0, fun _ => (0, 0), fun _ => ((0, 0), (0, 0)), ())
  have hpush : pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
      (fun s => (v s).received) i =
      pushScheduleReceived parties (ddhOTSchedule (F.Carrier d)) fullRecv i.val := by
    refine Prod.ext (Round.received_message_ext fun h => ?_)
      (Prod.ext (Round.received_message_ext fun h => ?_)
        (Prod.ext (Round.received_message_ext fun h => ?_) rfl)) <;>
      simp only [pushScheduleReceivedRestrict, pushScheduleReceived, pushRoundReceivedRestrict,
        pushRoundReceived, fullRecv, dite_eq_left (mem_subCoalition.2 (h ▸ i.property))]
  rw [hpush]
  unfold ddhOTSlotRecvWords
  have hslot : ∀ (s : Fin 2) (hs : parties s = i.val),
      ddhOTViewRecvWords s
        (F.ddhOTEncoding.view.rep n d s (v ⟨s, mem_subCoalition.2 (hs.symm ▸ i.property)⟩)) =
      Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
        (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
          (ddhOTMessageEncodings F d))
        (pushScheduleReceived parties (ddhOTSchedule (F.Carrier d)) fullRecv i.val) :=
      fun s hs => by
    have hmem : s ∈ subCoalition parties I := mem_subCoalition.2 (hs.symm ▸ i.property)
    rw [ddhOTViewRecvWords_eq]
    have hrec : ∀ k, parties s = k →
        Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
          (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
            (ddhOTMessageEncodings F d))
          (pushScheduleReceived parties (ddhOTSchedule (F.Carrier d)) fullRecv k) =
        Schedule.receivedWords (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d)
          (fullRecv s) := by
      rintro k rfl
      exact Schedule.receivedWords_embed parties s _ _ fullRecv
    rw [hrec i.val hs]
    simp only [fullRecv, dite_eq_left hmem]
  by_cases h0 : parties 0 = i.val
  · simpa only [dite_eq_left h0] using hslot 0 h0
  · simp only [dite_eq_right h0]
    by_cases h1 : parties 1 = i.val
    · simpa only [dite_eq_left h1] using hslot 1 h1
    · simp only [dite_eq_right h1]
      symm
      exact Schedule.receivedWords_embed_of_forall_ne parties
        (fun s => by fin_cases s <;> assumption) _ _ _

private theorem ddhOT_receivedWords_oracle (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (encMsg : rest.OuterMessageEncodings) (i : Fin m)
    (rHead : Schedule.Received ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) i)
    (rTail : Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i) :
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d))
        (.oracle () parties :: rest)))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.liftSeqOne (.oracle () parties :: rest) encMsg))
      (Schedule.Received.append
        (sc₁ := (ddhOTSchedule (F.Carrier d)).map (Round.embed parties)) rHead rTail) =
    Schedule.receivedWords ((ddhOTSchedule (F.Carrier d)).map (Round.embed parties))
      (Schedule.MessageEncodings.embed parties (ddhOTSchedule (F.Carrier d))
        (ddhOTMessageEncodings F d)) rHead ++
    Schedule.receivedWords (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest))
      (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
        (Schedule.OuterMessageEncodings.liftSeqOne rest encMsg)) rTail := by
  have h := Schedule.receivedWords_append
    ((ddhOTSchedule (F.Carrier d)).map
      (Round.embed ((Function.Embedding.refl (Fin 2)).trans parties)))
    (Schedule.MessageEncodings.embed ((Function.Embedding.refl (Fin 2)).trans parties)
      (ddhOTSchedule (F.Carrier d)) (ddhOTMessageEncodings F d))
    (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d)
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)
      (Schedule.OuterMessageEncodings.liftSeqOne rest encMsg))
    rHead rTail
  exact h.trans (congrArg (· ++ _) rfl)

/-- Group-element OT query induced by a Boolean OT query via `bitToGroup (F.generator d)`. -/
private def bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) : (s : Fin 2) → OTIn (F.Carrier d) s :=
  Fin.cases (motive := fun s => OTIn (F.Carrier d) s)
    (bitToGroup (F.generator d) (q 0).1, bitToGroup (F.generator d) (q 0).2) (fun _ => q 1)

private theorem otOutputs_bitOTGroupQuery (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) (s : Fin 2) :
    otOutputs (bitOTGroupQuery F d q) s =
      Fin.cases (motive := fun s => OTOut (F.Carrier d) s) ()
        (fun _ => (bitToGroup (F.generator d) (otOutputs q 1 : Bool) : F.Carrier d)) s := by
  fin_cases s
  · rfl
  · let b : Bool := q 1
    change (if b then bitToGroup (F.generator d) (q 0).2
      else bitToGroup (F.generator d) (q 0).1) =
      bitToGroup (F.generator d) (if b then (q 0).2 else (q 0).1)
    cases b <;> rfl

private theorem encode_bitToGroup_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {d : γ → F.Desc} {b : γ → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => F.encode (d a) (bitToGroup (F.generator (d a)) (b a)))
      enc encBits :=
  (hb.ite' (F.computableInPolyTime_encode_generator hd)
    (F.computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by cases b a <;> rfl

private theorem simInput_bitOTGroupQuery_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a =>
        ({ secParam := n a
           desc := d a
           inputs := J.restrict (bitOTGroupQuery F (d a) (q a))
           outputs := J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))) } :
          SimInput F.ddhOTProbFamily J))
      enc (encSimInput F.ddhOTEncoding) := by
  have hq0 := (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have hq1 : ComputableInPolyTime (fun a => (q a 1 : Bool)) enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  have hin : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.input.encCoalition (n a) (d a) J
        (J.restrict (bitOTGroupQuery F (d a) (q a)))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.input.rep (n a) (d a) s.val (bitOTGroupQuery F (d a) (q a) s.val))
      (enc := fun s : J => F.ddhOTEncoding.input.enc s.val)
      fun ⟨s, _⟩ => by
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
        · exact (encode_bitToGroup_polyTime F hd hq0.fst').prod
            (encode_bitToGroup_polyTime F hd hq0.snd')
        · obtain rfl := Fin.fin_one_eq_zero s
          exact hq1).encoding_comp
  have hout : ComputableInPolyTime
      (fun a => F.ddhOTEncoding.output.encCoalition (n a) (d a) J
        (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a))))) enc encBits :=
    (ComputableInPolyTime.dpi
      (values := fun a (s : J) =>
        F.ddhOTEncoding.output.rep (n a) (d a) s.val
          (otOutputs (bitOTGroupQuery F (d a) (q a)) s.val))
      (enc := fun s : J => F.ddhOTEncoding.output.enc s.val)
      fun ⟨s, _⟩ => by
        rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
        · exact .const ()
        · obtain rfl := Fin.fin_one_eq_zero s
          exact (encode_bitToGroup_polyTime F hd (hq1.ite' hq0.snd' hq0.fst')).of_enc_eq fun a => by
            change F.encode (d a) (otOutputs (bitOTGroupQuery F (d a) (q a)) 1) = _
            rw [otOutputs_bitOTGroupQuery]
            rfl).encoding_comp
  exact encSimInput_mk_polyTime F.ddhOTEncoding hn hd hin hout

/-- Uniform strict-PPT witness for `F.ddhOTProbSimAll` on a Boolean OT query lifted by
`bitToGroup`. -/
private theorem isPPTOn_ddhOTProbSimAll_bitOT {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (v s)) <$>
        F.ddhOTProbSimAll (n a) (d a) J
          (J.restrict (bitOTGroupQuery F (d a) (q a)))
          (J.restrict (otOutputs (bitOTGroupQuery F (d a) (q a)))) := by
  have hsimIn := simInput_bitOTGroupQuery_polyTime F J hn hd hq
  have hcases : ∀ K : Finset (Fin 2), K = ∅ ∨ K = {0} ∨ K = {1} ∨ K = Finset.univ := by decide
  rcases hcases J with rfl | rfl | rfl | rfl
  · exact ((SimulatorFamily.isPPT_empty F.ddhOTEncoding).preprocess hsimIn).congr fun a => by
      simp [PrimeOrderGroupFamily.ddhOTProbSimAll_empty]
  · exact (F.isPPT_ddhOTSenderSimProb.preprocess hsimIn).congr fun a => by
      simp [PrimeOrderGroupFamily.ddhOTProbSimAll_sender]
  · exact (F.isPPT_ddhOTReceiverSimProb.preprocess hsimIn).congr fun a => by
      simp [PrimeOrderGroupFamily.ddhOTProbSimAll_receiver]
  · exact (F.isPPT_ddhOTFullSimProb.preprocess hsimIn).congr fun a => by
      simp [PrimeOrderGroupFamily.ddhOTProbSimAll_univ]

/-- Uniform strict-PPT witness for `(F.ddhOTProbProtocol n d).realJointProg noOracleWorld J` on a
Boolean OT query lifted by `bitToGroup`, returning the encoded view words of `J`. -/
private theorem isPPTOn_ddhOTRealJoint_bitOT {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2))
    {n : γ → ℕ} {d : γ → F.Desc} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun r s => F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 s)) <$>
        (F.ddhOTProbProtocol (n a) (d a)).realJointProg noOracleWorld J
          (bitOTGroupQuery F (d a) (q a)) := by
  have hfull := F.isPPT_ddhOTFullSimProb.preprocess
    (simInput_bitOTGroupQuery_polyTime F Finset.univ hn hd hq)
  refine (hfull.map (ComputableInPolyTime.dpi fun s =>
    ComputableInPolyTime.dpi_apply (fun t : (Finset.univ : Finset (Fin 2)) =>
      F.ddhOTEncoding.view.enc t.val) ⟨s.val, Finset.mem_univ _⟩)).congr fun a => ?_
  have huniv := congrArg (PMF.map fun r (s : J) =>
      F.ddhOTEncoding.view.rep (n a) (d a) s.val (r.1 ⟨s.val, Finset.mem_univ _⟩))
    (F.idealJoint_ddhOTProb_univ (n a) (d a) (bitOTGroupQuery F (d a) (q a)))
  simpa only [Protocol.eval_realJointProg, Protocol.realJoint, idealJoint, otFunctionality,
    Functionality.ofDeterministic, PMF.map, Prod.map, Finset.restrict, pmf_norm, Function.comp_def]
    using huniv

/-- Uniform strict-PPT witness for the DDH challenge kernel (`ddhOTProbReduction` without the
continuation) at a corrupted-receiver round `J = {1}` on a Boolean OT query lifted by
`bitToGroup`. -/
private noncomputable def ddhOTChallengeViewProg (F : PrimeOrderGroupFamily)
    (x : F.DDHInput) (q : (s : Fin 2) → OTIn Bool s) :
    ProbComp ((s : ({1} : Finset (Fin 2))) → PartyView (OTIn (F.Carrier x.groupParameters))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
      (ddhOTSchedule (F.Carrier x.groupParameters)) s.val) := do
  let bBits ← F.sampleExpBits x.secParam x.groupParameters
  let rBits ← F.sampleExpBits x.secParam x.groupParameters
  let sBits ← F.sampleExpBits x.secParam x.groupParameters
  let d := x.groupParameters
  let qord := F.order d
  let b : ZMod qord := (BitString.binaryValue bBits : ZMod qord)
  let r : ZMod qord := (BitString.binaryValue rBits : ZMod qord)
  let s : ZMod qord := (BitString.binaryValue sBits : ZMod qord)
  let qg := bitOTGroupQuery F d q
  let σ : Bool := q 1
  let e := r • F.generator d + s • x.leftPublic
  let c_σ := b • e + if σ then (qg 0).2 else (qg 0).1
  let c_other := x.candidateShared - b • x.rightPublic + if σ then (qg 0).1 else (qg 0).2
  let reply := if σ then ((x.rightPublic, c_other), (e, c_σ))
    else ((e, c_σ), (x.rightPublic, c_other))
  return singletonView
    (ddhOTReceiverViewWith (C₀ := DDHOTSenderBitCoins) σ bBits x.leftPublic reply)

private theorem isPPTOn_ddhOTChallengeViewProg {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) (J : Finset (Fin 2)) (hJ : J = {1})
    {x : γ → F.DDHInput} {q : γ → (s : Fin 2) → OTIn Bool s}
    (hx : ComputableInPolyTime x enc F.encDDHInput)
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    IsPPTOn enc (encDPi fun s : J => F.ddhOTEncoding.view.enc s.val) fun a =>
      (fun v s => F.ddhOTEncoding.view.rep (x a).secParam (x a).groupParameters s.val
        (v ⟨s.val, hJ ▸ s.property⟩)) <$> ddhOTChallengeViewProg F (x a) (q a) := by
  subst hJ
  let encT := encProd encBits (encProd encBits encBits)
  have _ := F.isPPTOn_sampleExpBits (F.encDDHInput_secParam_polyTime hx)
    (F.encDDHInput_groupParameters_polyTime hx)
  have htriple : IsPPTOn enc encT (fun a => do
      pure (← F.sampleExpBits (x a).secParam (x a).groupParameters,
        ← F.sampleExpBits (x a).secParam (x a).groupParameters,
        ← F.sampleExpBits (x a).secParam (x a).groupParameters)) := by
    realize_ppt
  have hfst := ComputableInPolyTime.fst enc encT
  have hsnd := ComputableInPolyTime.snd enc encT
  have hd := F.encDDHInput_groupParameters_polyTime (hx.comp hfst)
  have hq0 := (ComputableInPolyTime.dpi_apply encOTInBool 0).comp (hq.comp hfst)
  have hrv := F.ddhOTReceiverViewWordsOf_polyTime (hx.comp hfst)
    (encode_bitToGroup_polyTime F hd hq0.fst') (encode_bitToGroup_polyTime F hd hq0.snd')
    ((ComputableInPolyTime.dpi_apply encOTInBool 1).comp (hq.comp hfst))
    hsnd.fst' hsnd.snd'.fst' hsnd.snd'.snd'
  refine (htriple.map_pair (ComputableInPolyTime.dpi
    (values := fun ⟨a, b, r, s⟩ (i : ({1} : Finset (Fin 2))) =>
      (Finset.mem_singleton.mp i.property).symm ▸ F.ddhOTReceiverViewWordsOf (x a)
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).1))
        (F.encode _ (bitToGroup (F.generator (x a).groupParameters) (q a 0).2)) (q a 1) b r s)
    (enc := fun s : ({1} : Finset (Fin 2)) => F.ddhOTEncoding.view.enc s.val) fun ⟨s, hs⟩ => by
      obtain rfl := Finset.mem_singleton.mp hs
      exact hrv)).congr fun a => ?_
  simp only [ddhOTChallengeViewProg, PMF.map, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun r =>
    congrArg (PMF.bind _) (funext fun s => congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_))))
  obtain rfl := Finset.mem_singleton.mp hi
  exact F.ddhOTReceiverViewWordsOf_eq (x a) _ _ (q a 1) b r s

/-! #### Structural PPT inductions for `bitOTOfGroupOT`-composed `Steps` -/

/-- Word-level output of running `Steps.compose (fun _ => bitOTOfGroupOT (F.generator d)) steps`
under a DDH-OT kernel: each corrupted party's subcoin words and received message words, plus all
parties' outputs. -/
private abbrev KernelWords {m : ℕ} (I : Finset (Fin m)) (Out : Fin m → Type) : Type :=
  ((i : I) → List (List Bool)) × ((i : I) → List (List Bool)) × ((i : Fin m) → Out i)

private noncomputable abbrev encKernelWords {m : ℕ} (I : Finset (Fin m)) {Out : Fin m → Type}
    (encOut : (i : Fin m) → Out i ↪ List Bool) : KernelWords I Out ↪ List Bool :=
  encProd (encPi (encList encBits)) (encProd (encPi (encList encBits)) (encDPi encOut))

/-- Project the typed result of `kernelProg` along `Steps.compose (fun _ => bitOTOfGroupOT _)` to
`KernelWords`. -/
private noncomputable def kernelResWords (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (sc₀ : Schedule m (otSpec Bool)) (encMsg : sc₀.OuterMessageEncodings)
    {Out : Fin m → Type}
    (res : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i.val) ×
      ((i : Fin m) → Out i)) : KernelWords I Out :=
  (fun i => Schedule.subCoinsWords (fun _ => ddhOTSlotCoinsEnc) _ (res.1 i).1,
   fun i => Schedule.receivedWords _
     (Schedule.MessageEncodings.compose (fun _ => ddhOTMessageEncodings F d) _
       (encMsg.liftSeqOne sc₀)) (res.1 i).2,
   res.2)

private theorem kernelProg_mapState {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      ProbComp (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State State' Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (f : (i : Fin m) → State' i → State i)
    (st : (i : Fin m) → State' i) :
    kernelProg κ I (steps.mapState f) st = kernelProg κ I steps (fun i => f i (st i)) := by
  induction steps generalizing State' st with
  | done _ => rfl
  | message _ _ ih =>
    simp only [Steps.mapState, kernelProg]
    rw [ih]
  | oracle _ _ ih =>
    simp only [Steps.mapState, kernelProg]
    refine congrArg (· >>= _) rfl |>.trans (congrArg _ (funext fun r => ?_))
    rw [ih]

private theorem roundEnvProg_mapState {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      ProbComp (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State State' Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (f : (i : Fin m) → State' i → State i) (j : ℕ)
    (st : (i : Fin m) → State' i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) →
        ProbComp Bool) :
    roundEnvProg W₁ S₂ ν I (steps.mapState f) j st D =
      roundEnvProg W₁ S₂ ν I steps j (fun i => f i (st i)) D := by
  induction steps generalizing State' j st with
  | done _ => rfl
  | message _ _ ih =>
    simp only [Steps.mapState, roundEnvProg]
    exact ih _ j _ _
  | oracle _ _ ih =>
    cases j with
    | zero =>
      simp only [Steps.mapState, roundEnvProg]
      refine congrArg (pure ∘ Sum.inr) ?_
      congr 1
      funext r
      simp only [roundDistinguisher, kernelProg_mapState]
    | succ j =>
      simp only [Steps.mapState, roundEnvProg]
      exact congrArg _ (funext fun r => ih _ j _ _)

private theorem stateAfterMessage_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    {st : (a : γ) → (i : Fin m) → State i} {msg : γ → Msg}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hmsg : ComputableInPolyTime msg enc em) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
        (receiver := r₀) (msg a) i))
      enc (encDPi fun i => encProd (encState i) (encRoundMessageReceived em i)) := by
  refine ComputableInPolyTime.dpi fun i =>
    ((ComputableInPolyTime.dpi_apply encState i).comp hst).prod ?_
  by_cases hi : i = r₀
  · exact hmsg.of_enc_eq fun a => by simp [encRoundMessageReceived, hi]
  · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun a => by
      simp [encRoundMessageReceived, hi]

private theorem stateAfterOracleBool_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    {State : Fin m → Type} (encState : (i : Fin m) → State i ↪ List Bool)
    (parties : Fin 2 ↪ Fin m) {st : (a : γ) → (i : Fin m) → State i}
    {q : (a : γ) → (s : Fin 2) → OTIn Bool s}
    (hst : ComputableInPolyTime st enc (encDPi encState))
    (hq : ComputableInPolyTime q enc (encDPi encOTInBool)) :
    ComputableInPolyTime
      (fun a i => (st a i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs (q a)) i))
      enc (encDPi fun i => encProd (encState i) (encRoundOracleBoolReceived parties i)) := by
  have hq0 := (ComputableInPolyTime.dpi_apply encOTInBool 0).comp hq
  have hq1 : ComputableInPolyTime (fun a => (q a 1 : Bool)) enc encBool :=
    (ComputableInPolyTime.dpi_apply encOTInBool 1).comp hq
  have hans := hq1.ite' hq0.snd' hq0.fst'
  refine ComputableInPolyTime.dpi fun i =>
    ((ComputableInPolyTime.dpi_apply encState i).comp hst).prod ?_
  by_cases hi : parties 1 = i
  · exact hans.of_enc_eq fun a => by
      simp only [encRoundOracleBoolReceived, Function.Embedding.coeFn_mk, dite_eq_left hi,
        Round.deliverOracle_apply]
      rfl
  · exact (ComputableInPolyTime.const (encOut := encBits) ([] : List Bool)).of_enc_eq fun a => by
      simp [encRoundOracleBoolReceived, hi]

private theorem bitOTGroupQuery_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (q : (s : Fin 2) → OTIn Bool s) :
    (fun s : Fin 2 =>
      Fin.cases (motive := fun s => OTIn Bool s × Unit → OTIn (F.Carrier d) s)
        (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (F.generator d) m₀, bitToGroup (F.generator d) m₁))
        (fun _ ⟨b, _⟩ => b) s (q s, ())) = bitOTGroupQuery F d q := by
  funext s; fin_cases s <;> rfl

private theorem bitOTNextState_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    {State : Fin m → Type} (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (query : (s : Fin 2) → State (parties s) → OTIn Bool s) (st : (i : Fin m) → State i)
    (i : Fin m) :
    ((st i,
        fun (s : Fin 2) (hs : parties s = i) =>
          Fin.cases (motive := fun s =>
              OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
            (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator d) (ans 0)) s
            (query s (hs.symm ▸ st i), ())
            (Fin.cons
              (otOutputs (bitOTGroupQuery F d (fun s => query s (st (parties s)))) s) Fin.elim0)),
      unitSubCoins rest i) =
    ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i), unitSubCoins rest i) := by
  refine Prod.ext (Prod.ext rfl (funext fun s => funext fun hs => ?_)) rfl
  fin_cases s
  · rfl
  · change groupToBit (F.generator d)
        (otOutputs (bitOTGroupQuery F d (fun s => query s (st (parties s)))) 1) =
      otOutputs (fun s => query s (st (parties s))) 1
    rw [otOutputs_bitOTGroupQuery]
    exact groupToBit_leftInverse (F.generator_ne_zero d) _

private theorem bitOTNextState_raw_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    {State : Fin m → Type} (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    (query : (s : Fin 2) → State (parties s) → OTIn Bool s) (st : (i : Fin m) → State i) :
    (fun i : Fin m => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
        (otOutputs fun s => query s (st (parties s))) i), unitSubCoins rest i)) =
    fun i : Fin m => ((st i, fun (s : Fin 2) (hs : parties s = i) =>
        Fin.cases (motive := fun s =>
            OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
          (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator d) (ans 0)) s
          (query s (hs.symm ▸ st i), ())
          (Fin.cons (otOutputs (fun s => Fin.cases
            (motive := fun s => OTIn Bool s × Unit → OTIn (F.Carrier d) s)
            (fun ⟨(m₀, m₁), _⟩ => (bitToGroup (F.generator d) m₀, bitToGroup (F.generator d) m₁))
            (fun _ ⟨b, _⟩ => b) s (query s (st (parties s)), ())) s) Fin.elim0)),
      unitSubCoins rest i) := by
  have hqeq := bitOTGroupQuery_eq F d (fun s => query s (st (parties s)))
  funext i
  refine (bitOTNextState_eq F d parties rest query st i).symm.trans
    (Prod.ext (Prod.ext rfl (funext fun s => funext fun hs => ?_)) rfl)
  exact congrArg (fun q' =>
    Fin.cases (motive := fun s =>
        OTIn Bool s × Unit → (Fin 1 → OTOut (F.Carrier d) s) → OTOut Bool s)
      (fun _ _ => ()) (fun _ _ ans => groupToBit (F.generator d) (ans 0)) s
      (query s (hs.symm ▸ st i), ()) (Fin.cons (otOutputs q' s) Fin.elim0)) hqeq.symm

private abbrev prependMsgWord {m : ℕ} {I : Finset (Fin m)} {Out : Fin m → Type}
    (r₀ : Fin m) (msgWord : List Bool) (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (c, (fun i : I => if i.val = r₀ then msgWord :: r i else r i), o)

private abbrev prependDDHOTSlotWords {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {Out : Fin m → Type} (vw : (s : subCoalition parties I) → DDHOTViewWords s.val)
    (w : KernelWords I Out) : KernelWords I Out :=
  let (c, r, o) := w
  (fun i => ddhOTSlotCoinWords I parties vw i ++ c i,
   fun i => ddhOTSlotRecvWords I parties vw i ++ r i, o)

private abbrev prependOracleRes (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type}
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :=
  (fun i : I =>
    ((pushTupleRestrict parties I (fun s => (v s).coins) i, (res.1 i).1),
      Schedule.Received.append
        (pushScheduleReceivedRestrict parties I (ddhOTSchedule (F.Carrier d))
          (fun s => (v s).received) i) (res.1 i).2), res.2)

private abbrev prependMsgRes (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) {s₀ r₀ : Fin m} {Msg : Type} (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type} (msg : Msg)
    (res : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :=
  (fun i : I => ((res.1 i).1, (Round.deliverMessage (spec := noOracleSpec)
    (sender := s₀) (receiver := r₀) msg i.val, (res.1 i).2)), res.2)

private theorem kernelResWords_message_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) {s₀ r₀ : Fin m} {Msg : Type} (em : Msg ↪ List Bool)
    (rest : Schedule m (otSpec Bool)) (er : rest.OuterMessageEncodings) {Out : Fin m → Type}
    (msg : Msg)
    (res : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :
    prependMsgWord r₀ (em msg) (kernelResWords F d I rest er res) =
    kernelResWords F d I (.message s₀ r₀ Msg :: rest) (em, er)
      (prependMsgRes F d I rest (s₀ := s₀) (r₀ := r₀) msg res) :=
  Prod.ext rfl (Prod.ext (funext fun i => by
    by_cases hi : i.val = r₀ <;>
      simp [kernelResWords, Schedule.OuterMessageEncodings.liftSeqOne,
        Schedule.MessageEncodings.compose, Schedule.receivedWords, hi]) rfl)

private theorem kernelResWords_oracle_eq (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) {m : ℕ}
    (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m) (rest : Schedule m (otSpec Bool))
    {Out : Fin m → Type} (encMsg : rest.OuterMessageEncodings)
    (v : (s : subCoalition parties I) → PartyView (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s.val)
    (res : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) rest)) i.val) ×
      ((i : Fin m) → Out i)) :
    prependDDHOTSlotWords I parties (fun s => F.ddhOTEncoding.view.rep n d s.val (v s))
        (kernelResWords F d I rest encMsg res) =
    kernelResWords F d I (.oracle () parties :: rest) encMsg
      (prependOracleRes F d I parties rest v res) :=
  Prod.ext (funext fun i => by simp only [kernelResWords, ddhOTSlotCoinWords_eq]; rfl)
    (Prod.ext (funext fun i =>
      (congrArg (· ++ _) (ddhOTSlotRecvWords_eq F n d I parties v i)).trans
        (ddhOT_receivedWords_oracle F d parties rest encMsg i.val _ _).symm) rfl)

private theorem prependMsgWord_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool)
    {Msg : Type} (em : Msg ↪ List Bool) (r₀ : Fin m) {msg : γ → Msg}
    (hmsg : ComputableInPolyTime msg enc em) :
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun ⟨a, c, r, o⟩ =>
        (c, (fun i : I => if i.val = r₀ then em (msg a) :: r i else r i), o))
      (encProd enc encW) encW := by
  intro encW
  have hsnd := ComputableInPolyTime.snd enc encW
  refine hsnd.fst'.prod ((ComputableInPolyTime.pi fun i : I => ?_).prod hsnd.snd'.snd')
  have hri := (ComputableInPolyTime.pi_apply (encList encBits) i).comp hsnd.snd'.fst'
  by_cases hi : i.val = r₀
  · simp only [hi, ↓reduceIte]
    exact (ComputableInPolyTime.cons encBits).comp
      (((hmsg.comp (ComputableInPolyTime.fst enc encW)).encoding_comp).prod hri)
  · simp only [hi, ↓reduceIte]
    exact hri

private theorem sumMapInr_polyTime {α β δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {ed : δ ↪ List Bool} {f : α × β → δ}
    (hf : ComputableInPolyTime f (encProd ea eb) ed) :
    ComputableInPolyTime (fun p : α × (Unit ⊕ β) => Sum.map id (fun b => f (p.1, b)) p.2)
      (encProd ea (encSum encUnit eb)) (encSum encUnit ed) :=
  (ComputableInPolyTime.sumElimSnd
    (left := fun (_ : α) (u : Unit) => (Sum.inl u : Unit ⊕ δ))
    (right := fun a b => Sum.inr (f (a, b)))
    ((ComputableInPolyTime.sumInl encUnit ed).comp (ComputableInPolyTime.snd ea encUnit))
    ((ComputableInPolyTime.sumInr encUnit ed).comp hf)).of_enc_eq fun ⟨_, r⟩ => by
    cases r <;> rfl

private theorem prependDDHOTSlotWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    (F : PrimeOrderGroupFamily) {m : ℕ} (I : Finset (Fin m)) (parties : Fin 2 ↪ Fin m)
    {Out : Fin m → Type} (encOut : (i : Fin m) → Out i ↪ List Bool) :
    let encV := encDPi fun s : subCoalition parties I => F.ddhOTEncoding.view.enc s.val
    let encW := encKernelWords I encOut
    ComputableInPolyTime
      (fun ⟨⟨_, v⟩, c, r, o⟩ =>
        ((fun i : I => ddhOTSlotCoinWords I parties v i ++ c i),
         (fun i : I => ddhOTSlotRecvWords I parties v i ++ r i), o))
      (encProd (encProd enc encV) encW) encW := by
  intro encV encW
  have hfst := ComputableInPolyTime.fst (encProd enc encV) encW
  have hsnd := ComputableInPolyTime.snd (encProd enc encV) encW
  have hheadC := ddhOTSlotCoinWords_polyTime F I parties hfst.snd'
  have hheadR := ddhOTSlotRecvWords_polyTime F I parties hfst.snd'
  exact (ComputableInPolyTime.pi fun i =>
      (ComputableInPolyTime.listAppend encBits).comp
        (((ComputableInPolyTime.pi_apply (encList encBits) i).comp hheadC).prod
          ((ComputableInPolyTime.pi_apply (encList encBits) i).comp hsnd.fst'))).prod
    ((ComputableInPolyTime.pi fun i =>
      (ComputableInPolyTime.listAppend encBits).comp
        (((ComputableInPolyTime.pi_apply (encList encBits) i).comp hheadR).prod
          ((ComputableInPolyTime.pi_apply (encList encBits) i).comp hsnd.snd'.fst'))).prod
      hsnd.snd'.snd')

private theorem kernelWords_done_polyTime {γ : Type} {enc : γ ↪ List Bool} {m : ℕ}
    (I : Finset (Fin m)) {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    {output : (i : Fin m) → State i → Out i} {st : γ → (i : Fin m) → State i}
    (hout : ∀ i, ComputableInPolyTime (output i) (encState i) (encOut i))
    (hst : ComputableInPolyTime st enc (encDPi encState)) :
    ComputableInPolyTime
      (fun a : γ => ((fun _ : I => []), (fun _ : I => []), fun i => output i (st a i)))
      enc (encKernelWords I encOut) :=
  (ComputableInPolyTime.const (fun _ : I => [])).prod
    ((ComputableInPolyTime.const (fun _ : I => [])).prod
      (ComputableInPolyTime.dpi fun i =>
        (hout i).comp ((ComputableInPolyTime.dpi_apply encState i).comp hst)))

private theorem isPPTOn_bitOTIdealKernelProg {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : StepsPolyTime encState encOut encMsg steps) :
    ∀ {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {d : γ → F.Desc}
      {st : (a : γ) → (i : Fin m) → State i},
      ComputableInPolyTime n enc encUnary →
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn enc (encKernelWords I encOut) fun a =>
        kernelResWords F (d a) I sc₀ encMsg <$>
          kernelProg (fun _ J q => idealJoint (otWorld (F.Carrier (d a)) ()) J
              (F.ddhOTProbSimAll (n a) (d a) J) q)
            I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator (d a))) steps)
            (fun i => (st a i, unitSubCoins sc₀ i)) := by
  induction steps with
  | done output =>
    intro γ enc n d st _ _ hst
    exact (kernelWords_done_polyTime I encState encOut hsteps hst).isPPTOn.congr fun a => by
      simp [kernelProg, Steps.compose, kernelResWords, Schedule.compose, Schedule.subCoinsWords,
        Schedule.receivedWords]
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    intro γ enc n d st hn hd hst
    rcases encMsg with ⟨em, er⟩
    rcases hsteps with ⟨hsend, hnext⟩
    have hmsg := hsend.comp ((ComputableInPolyTime.dpi_apply encState s₀).comp hst)
    refine ((ih _ encOut er hnext hn hd
        (stateAfterMessage_polyTime encState (s₀ := s₀) (r₀ := r₀) em hst hmsg)).map_pair
      (prependMsgWord_polyTime I encOut em r₀ hmsg)).congr fun a => ?_
    simp only [Steps.compose, kernelProg, kernelProg_mapState, pmf_norm]
    exact congrArg (PMF.map · _) (funext fun res =>
      kernelResWords_message_eq F (d a) I em rest er (send (st a s₀)) res)
  | @oracle _ _ op parties rest query next ih =>
    intro γ enc n d st hn hd hst
    rcases op with ⟨⟩
    rcases hsteps with ⟨hquery, hnext⟩
    have hq := ComputableInPolyTime.dpi fun s =>
      (hquery s).comp ((ComputableInPolyTime.dpi_apply encState (parties s)).comp hst)
    refine ((isPPTOn_ddhOTProbSimAll_bitOT F (subCoalition parties I) hn hd hq).bind_pair
      ((ih _ encOut encMsg hnext (hn.comp (.fst _ _)) (hd.comp (.fst _ _))
          ((stateAfterOracleBool_polyTime encState parties hst hq).comp (.fst _ _))).map_pair
        (prependDDHOTSlotWords_polyTime (enc := enc) F I parties encOut))).congr fun a => ?_
    simp only [Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps, Steps.embed, Steps.mapState,
      Steps.append, kernelProg, kernelProg_mapState, idealJoint, otWorld, otFunctionality,
      Functionality.ofDeterministic, unitSubCoins, pullRoundReceived, pmf_norm,
      ← bitOTGroupQuery_eq]
    refine congrArg (PMF.bind _) (funext fun v_sub => ?_)
    rw [bitOTNextState_raw_eq F (d a) parties rest query (st a)]
    exact congrArg (PMF.bind _) (funext fun res => congrArg PMF.pure
      (kernelResWords_oracle_eq F (n a) (d a) I parties rest encMsg v_sub res))

/-- Fused hybrid-DDH kernel execution on `steps : Steps State Out sc₀` composed with
`bitOTOfGroupOT`: runs oracle rounds `< j` with real `ddhOTProbProtocol`, round `j` with the DDH
triple `x` (returning `Sum.inl ()` if `subCoalition parties I ≠ {1}`), and rounds `> j` with
`ddhOTProbSimAll`, returning `Unit ⊕ KernelWords I Out`. -/
private noncomputable def bitOTHybridWordRun (F : PrimeOrderGroupFamily) {m : ℕ}
    (I : Finset (Fin m)) :
    {sc₀ : Schedule m (otSpec Bool)} → {State Out : Fin m → Type} →
    sc₀.OuterMessageEncodings → Steps State Out sc₀ → ℕ →
    F.DDHInput → ((i : Fin m) → State i) → ProbComp (Unit ⊕ KernelWords I Out)
  | [], _, _, _, .done output, _, _, st =>
    pure (.inr (fun _ => [], fun _ => [], fun i => output i (st i)))
  | .message s₀ r₀ _ :: rest, _, _, (em, er), .message send next, j, x, st =>
    let msg := send (st s₀)
    (Sum.map id (prependMsgWord r₀ (em msg))) <$>
      bitOTHybridWordRun F I (sc₀ := rest) er next j x
        (fun i => (st i, Round.deliverMessage (spec := otSpec Bool) (sender := s₀)
          (receiver := r₀) msg i))
  | .oracle () parties :: rest, _, _, er, .oracle query next, 0, x, st =>
    let q : (s : Fin 2) → OTIn Bool s := fun s => query s (st (parties s))
    if h : subCoalition parties I = ({1} : Finset (Fin 2)) then do
      let v_sub ← ddhOTChallengeViewProg F x q
      let tail ← kernelResWords F x.groupParameters I rest er <$>
        kernelProg (fun _ J qg => idealJoint (otWorld (F.Carrier x.groupParameters) ()) J
            (F.ddhOTProbSimAll x.secParam x.groupParameters J) qg)
          I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) next)
          (fun i => ((st i, Round.deliverOracle (spec := otSpec Bool) (op := ()) parties
            (otOutputs q) i), unitSubCoins rest i))
      return .inr (prependDDHOTSlotWords I parties (fun s =>
        F.ddhOTEncoding.view.rep x.secParam x.groupParameters s.val (v_sub ⟨s.val, h ▸ s.property⟩))
        tail)
    else pure (.inl ())
  | .oracle () parties :: rest, _, _, er, .oracle query next, j + 1, x, st => do
    let q : (s : Fin 2) → OTIn Bool s := fun s => query s (st (parties s))
    let r ← (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg noOracleWorld
      (subCoalition parties I) (bitOTGroupQuery F x.groupParameters q)
    let res ← bitOTHybridWordRun F I (sc₀ := rest) er next j x
      (fun i => (st i,
        Round.deliverOracle (spec := otSpec Bool) (op := ()) parties (otOutputs q) i))
    return Sum.map id (prependDDHOTSlotWords I parties fun s =>
      F.ddhOTEncoding.view.rep x.secParam x.groupParameters s.val (r.1 s)) res

private theorem isPPTOn_bitOTHybridWordRun {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encState : (i : Fin m) → State i ↪ List Bool) (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀)
    (hsteps : StepsPolyTime encState encOut encMsg steps) :
    ∀ (j : ℕ) {γ : Type} {enc : γ ↪ List Bool} {x : γ → F.DDHInput}
      {st : (a : γ) → (i : Fin m) → State i},
      ComputableInPolyTime x enc F.encDDHInput →
      ComputableInPolyTime st enc (encDPi encState) →
      IsPPTOn enc (encSum encUnit (encKernelWords I encOut)) fun a =>
        bitOTHybridWordRun F I encMsg steps j (x a) (st a) := by
  induction steps with
  | done output =>
    intro j γ enc x st _ hst
    exact ((ComputableInPolyTime.sumInr encUnit (encKernelWords I encOut)).comp
      (kernelWords_done_polyTime I encState encOut hsteps hst)).isPPTOn
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    intro j γ enc x st hx hst
    rcases encMsg with ⟨em, er⟩
    rcases hsteps with ⟨hsend, hnext⟩
    have hmsg := hsend.comp ((ComputableInPolyTime.dpi_apply encState s₀).comp hst)
    exact ((ih _ encOut er hnext j hx
        (stateAfterMessage_polyTime encState (s₀ := s₀) (r₀ := r₀) em hst hmsg)).map_pair
      (sumMapInr_polyTime (prependMsgWord_polyTime I encOut em r₀ hmsg))).congr fun a => by
      simp [bitOTHybridWordRun, PMF.map, pmf_norm]
  | @oracle _ Out' op parties rest query next ih =>
    intro j γ enc x st hx hst
    rcases op with ⟨⟩
    rcases hsteps with ⟨hquery, hnext⟩
    have hn := F.encDDHInput_secParam_polyTime hx
    have hd := F.encDDHInput_groupParameters_polyTime hx
    have hq := ComputableInPolyTime.dpi fun s =>
      (hquery s).comp ((ComputableInPolyTime.dpi_apply encState (parties s)).comp hst)
    have hst' := stateAfterOracleBool_polyTime encState parties hst hq
    have hprep := prependDDHOTSlotWords_polyTime (enc := enc) F I parties encOut
    cases j with
    | zero =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · simp only [bitOTHybridWordRun, dite_eq_left hc]
        exact ((isPPTOn_ddhOTChallengeViewProg F (subCoalition parties I) hc hx hq).bind_pair
          (((isPPTOn_bitOTIdealKernelProg F I (sc₀ := rest) _ encOut encMsg next hnext
              (hn.comp (.fst _ _)) (hd.comp (.fst _ _)) (hst'.comp (.fst _ _))).map_pair hprep).map
            (ComputableInPolyTime.sumInr encUnit (encKernelWords I encOut)))).congr fun a => by
          simp [pmf_norm]
      · simp only [bitOTHybridWordRun, dite_eq_right hc]
        exact (ComputableInPolyTime.const (Sum.inl ())).isPPTOn
    | succ j =>
      exact ((isPPTOn_ddhOTRealJoint_bitOT F (subCoalition parties I) hn hd hq).bind_pair
        ((ih _ encOut encMsg hnext j (hx.comp (.fst _ _)) (hst'.comp (.fst _ _))).map_pair
          (sumMapInr_polyTime hprep))).congr fun a => by
        simp [bitOTHybridWordRun, pmf_norm]

/-- Exact distributional equivalence between `bitOTHybridWordRun` followed by a word-level test
`W` and `roundEnvProg` followed by the `roundEnvToDDHDistinguisher` post-processing. -/
private theorem eval_bitOTHybridWordRun_eq {m : ℕ} (F : PrimeOrderGroupFamily)
    (I : Finset (Fin m)) {sc₀ : Schedule m (otSpec Bool)} {State Out : Fin m → Type}
    (encMsg : sc₀.OuterMessageEncodings) (steps : Steps State Out sc₀) (j : ℕ) (x : F.DDHInput)
    (st : (i : Fin m) → State i) (W : KernelWords I Out → ProbComp Bool)
    (D : ((i : I) → Schedule.SubCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀) i.val ×
      Schedule.Received (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier x.groupParameters))
        (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier x.groupParameters)) sc₀))
        i.val) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    (hWD : ∀ res, ProbComp.eval (W (kernelResWords F x.groupParameters I sc₀ encMsg res)) =
      ProbComp.eval (D res)) :
    (ProbComp.eval (bitOTHybridWordRun F I encMsg steps j x st)).bind
        (Sum.elim (fun _ => PMF.pure false) fun w => ProbComp.eval (W w)) =
      (ProbComp.eval (roundEnvProg (otWorld (F.Carrier x.groupParameters))
          (fun _ => F.ddhOTProbSimAll x.secParam x.groupParameters)
          (fun _ J q => (F.ddhOTProbProtocol x.secParam x.groupParameters).realJointProg
            noOracleWorld J q)
          I (Steps.compose (fun _ => bitOTOfGroupOT (F.generator x.groupParameters)) steps) j
          (fun i => (st i, unitSubCoins sc₀ i)) D)).bind fun e =>
        ProbComp.eval (match e with
        | .inl b => pure b
        | .inr c =>
          if h : c.coalition = {1} then
            F.ddhOTProbReduction x.secParam x.groupParameters c.query
              (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2))
              x.leftPublic x.rightPublic x.candidateShared
          else pure false) := by
  induction steps generalizing j with
  | done output =>
    simp only [bitOTHybridWordRun, Steps.compose, roundEnvProg, Sum.elim_inr, pmf_norm]
    simpa only [kernelResWords, Schedule.compose, Schedule.subCoinsWords, Schedule.receivedWords]
      using hWD (fun _ => ((), ()), fun i => output i (st i))
  | @message _ Out' s₀ r₀ Msg rest send next ih =>
    rcases encMsg with ⟨em, er⟩
    simp only [bitOTHybridWordRun, Steps.compose, roundEnvProg, roundEnvProg_mapState, pmf_norm]
    exact (congrArg (PMF.bind _) (funext fun r => by cases r <;> rfl)).trans <|
      ih er j _ (W ∘ prependMsgWord r₀ (em (send (st s₀))))
        (D ∘ prependMsgRes F x.groupParameters I rest (s₀ := s₀) (r₀ := r₀) (send (st s₀)))
        fun res => (congrArg (ProbComp.eval ∘ W)
          (kernelResWords_message_eq F x.groupParameters I em rest er (send (st s₀)) res)).trans
          (hWD _)
  | @oracle _ _ op parties rest query next ih =>
    rcases op with ⟨⟩
    let d := x.groupParameters
    let q : (s : Fin 2) → OTIn Bool s := fun s => query s (st (parties s))
    simp only [Steps.compose, bitOTOfGroupOT, mappedOT, seqOTSteps, Steps.embed, Steps.mapState,
      Steps.append, unitSubCoins, pullRoundReceived, Function.Embedding.refl_trans]
    cases j with
    | zero =>
      by_cases hc : subCoalition parties I = ({1} : Finset (Fin 2))
      · simp only [bitOTHybridWordRun, dite_eq_left hc, roundEnvProg,
          PrimeOrderGroupFamily.ddhOTProbReduction, ddhOTReductionWithCoinsOf,
          ddhOTChallengeViewProg, roundDistinguisher, kernelProg_mapState, pmf_norm, Sum.elim_inr]
        refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun _ => ?_)))
        rw [bitOTNextState_raw_eq F d parties rest query st]
        exact congrArg (PMF.bind _) (funext fun res => (congrArg (ProbComp.eval ∘ W)
          (kernelResWords_oracle_eq F x.secParam d I parties rest encMsg _ res)).trans (hWD _))
      · simp only [bitOTHybridWordRun, dite_eq_right hc, roundEnvProg, pmf_norm, Sum.elim_inl]
    | succ j =>
      simp only [bitOTHybridWordRun, roundEnvProg, roundEnvProg_mapState, pmf_norm,
        ← bitOTGroupQuery_eq]
      refine PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hr2 : r.2 = otOutputs (bitOTGroupQuery F d q) := by
        supp_cases hr [Protocol.eval_realJointProg, Protocol.realJoint,
          PrimeOrderGroupFamily.ddhOTProbProtocol, evalWith_ddhOTProtocolWith] with
            ⟨⟨_, _⟩, ⟨_, -, _, -, hpair⟩, rfl⟩
        exact congrArg Prod.snd hpair
      exact ((congrArg (PMF.bind _) (funext fun z => by cases z <;> rfl)).trans <|
        ih encMsg j _ (W ∘ prependDDHOTSlotWords I parties fun s =>
          F.ddhOTEncoding.view.rep x.secParam d s.val (r.1 s))
          (D ∘ prependOracleRes F d I parties rest r.1) fun res =>
          (congrArg (ProbComp.eval ∘ W)
            (kernelResWords_oracle_eq F x.secParam d I parties rest encMsg r.1 res)).trans
            (hWD _)).trans
        (congrArg (fun st' => ((roundEnvProg _ _ _ I _ j st' _).eval).bind _) (by
          rw [hr2]
          exact (funext (bitOTNextState_eq F d parties rest query st)).symm))

/-- Independent sampling of `OracleComp.pi f` is uniform strict PPT when each component `f i` is. -/
private theorem isPPTOn_pi_unit {m : ℕ} {α : Fin m → Type} {enc : (i : Fin m) → α i ↪ List Bool}
    (f : (i : Fin m) → ProbComp (α i))
    (hf : ∀ i, IsPPTOn encUnit (enc i) (fun _ : Unit => f i)) :
    IsPPTOn encUnit (encDPi enc) (fun _ : Unit => OracleComp.pi f) := by
  induction m with
  | zero =>
    exact (ComputableInPolyTime.const (fun i : Fin 0 => i.elim0)).isPPTOn.congr fun _ => by
      simp only [OracleComp.pi_zero, ProbComp.eval_pure]
  | succ m ih =>
    have h0 := hf 0
    have htail := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hcons : ComputableInPolyTime
        (fun p : (Unit × α 0) × ((i : Fin m) → α i.succ) =>
          let ((_, a₀), tail) := p
          Fin.cons (α := α) a₀ tail)
        (encProd (encProd encUnit (enc 0)) (encDPi fun i => enc i.succ)) (encDPi enc) :=
      ComputableInPolyTime.dpi fun i =>
        Fin.cases (motive := fun i => ComputableInPolyTime
            (fun p : (Unit × α 0) × ((j : Fin m) → α j.succ) =>
              let ((_, a₀), tail) := p
              Fin.cons (α := α) a₀ tail i)
            (encProd (encProd encUnit (enc 0)) (encDPi fun j => enc j.succ)) (enc i))
          (ComputableInPolyTime.fst _ _).snd'
          (fun j => (ComputableInPolyTime.dpi_apply (fun k => enc k.succ) j).comp
            (ComputableInPolyTime.snd _ _)) i
    refine (h0.bind_pair ((htail.preprocess (ComputableInPolyTime.fst encUnit (enc 0))).map_pair
        hcons)).congr fun _ => by
      simp [OracleComp.pi_succ, pmf_norm]

/-- **Uniform strict-PPT certificate for `ddhOTProbRoundEnvProg`:** for any fixed-schedule
`otSpec Bool`-hybrid protocol `Q` composed with `bitOTOfGroupOT (F.generator d)` whose coin
samplers (`hcoins`) and steps (`hsteps`) are polynomial time, any polynomial-time input family `x`,
and any uniform strict-PPT distinguisher `D` on `encDDHOTComposedGuessInput`, the DDH distinguisher
`F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F ... I x D j)` is uniform strict PPT
(`DDHDistinguisher.IsPPT`). -/
theorem isPPT_ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily) {m : ℕ}
    {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : StepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (I : Finset (Fin m))
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins encCoins₀)
        (fun _ => encOut) (fun _ => encMsg.liftSeqOne sc₀) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs))
    (j : ℕ) :
    (F.roundEnvToDDHDistinguisher
      (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
        I x D j)).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ :=
    hD.exists_bool_factor (encDDHOTComposedGuessInput_apply (F := F) _ _ _ _ I)
  let encC := encDPi encCoins₀
  let encW := encKernelWords I encOut
  have hx' := hx.comp ((F.encDDHInput_secParam_polyTime .id').prod
    (F.encDDHInput_groupParameters_polyTime .id'))
  have hfst := ComputableInPolyTime.fst (encProd F.encDDHInput encC) encW
  have hsnd := ComputableInPolyTime.snd (encProd F.encDDHInput encC) encW
  have hrun := isPPTOn_bitOTHybridWordRun F I _ encOut encMsg Q.steps hsteps j
    (ComputableInPolyTime.fst F.encDDHInput encC) (ComputableInPolyTime.dpi fun i =>
      ((ComputableInPolyTime.dpi_apply encIn i).comp (hx'.comp (.fst _ _))).prod
      ((ComputableInPolyTime.dpi_apply encCoins₀ i).comp (.snd _ _)))
  have hviews := (ComputableInPolyTime.pi fun i : I =>
    encDDHOTComposedViewWords_mk_polyTime
      (((ComputableInPolyTime.dpi_apply encIn i.val).comp (hx'.comp hfst.fst')).encoding_comp)
      ((((ComputableInPolyTime.dpi_apply encCoins₀ i.val).comp hfst.snd').encoding_comp).prod
        ((ComputableInPolyTime.pi_apply (encList encBits) i).comp hsnd.fst')).encoding_comp
      ((ComputableInPolyTime.pi_apply (encList encBits) i).comp hsnd.snd'.fst')).encoding_comp
  refine (((isPPTOn_pi_unit Q.sampleCoins hcoins).preprocess (input := F.encDDHInput)
    (.const ())).bind_pair (hrun.bind_pair
      (IsPPTOn.sumElimSnd (ComputableInPolyTime.const false).isPPTOn
        (hW.preprocess <| (F.encDDHInput_secParam_polyTime hfst.fst').prod <|
          (F.encDDHInput_groupParameters_polyTime hfst.fst').prod <|
          hviews.prod hsnd.snd'.snd'.encoding_comp)))).congr fun a => ?_
  simp only [PrimeOrderGroupFamily.roundEnvToDDHDistinguisher, ddhOTProbRoundEnvProg,
    composeRoundEnvProg, Protocol.compose, pmf_norm]
  rw [ProbComp.eval_pi_congr (q := fun i => (fun c₁ => (c₁, unitSubCoins sc₀ i)) <$>
      Q.sampleCoins i) (fun i => by
        have := subsingleton_unitSubCoins sc₀ i
        simp only [ProbComp.eval_bind, Probability.PMF.eq_of_subsingleton _
          (PMF.pure (unitSubCoins sc₀ i)), pmf_norm]
        rfl),
    ProbComp.eval_pi_map, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c₀ => ?_)
  simp only [Function.comp_apply, roundEnvProg_mapState]
  refine (congrArg (PMF.bind _) (funext fun r => by cases r <;> rfl)).trans <|
    (eval_bitOTHybridWordRun_eq F I encMsg Q.steps j a
        (fun i => (x a.secParam a.groupParameters i, c₀ i)) _ _ fun res =>
        congrArg ProbComp.eval (hWeq ⟨a.secParam, a.groupParameters,
          fun i : I => ⟨x a.secParam a.groupParameters i.val,
            ((c₀ i.val, unitSubCoins sc₀ i.val), (res.1 i).1), (res.1 i).2⟩, res.2⟩).symm).trans
      (congrArg (PMF.bind _) (funext fun e => by cases e <;> rfl))

/-- Asymptotic `DDH` security corollary for composing any fixed-schedule perfectly private
`otSpec Bool`-hybrid protocol `Q` (with PPT coin samplers and polynomial-time steps) with
`bitOTOfGroupOT (F.generator d)` and `F.ddhOTProbProtocol`. Step toward #1212 and #5293. -/
theorem DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)} {In Coins₀ Out : Fin m → Type}
    (Q : Protocol m (otSpec Bool) sc₀ In Coins₀ Out)
    (encIn : (i : Fin m) → In i ↪ List Bool)
    (encCoins₀ : (i : Fin m) → Coins₀ i ↪ List Bool)
    (encOut : (i : Fin m) → Out i ↪ List Bool)
    (encMsg : sc₀.OuterMessageEncodings)
    (hcoins : ∀ i, IsPPTOn encUnit (encCoins₀ i) (fun _ : Unit => Q.sampleCoins i))
    (hsteps : StepsPolyTime (fun i => encProd (encIn i) (encCoins₀ i)) encOut encMsg Q.steps)
    (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In
      (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀) Out I)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In i}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi encIn))
    (hP : ∀ nSec d, ProbComp.eval (idealJoint f I (S₁ d) (x nSec d)) =
      (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).realJoint (otWorld (F.Carrier d)) I
        (x nSec d))
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit) Coins₀ sc₀)
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F) (fun _ => encIn)
        (fun _ => encUnitComposedCoins encCoins₀)
        (fun _ => encOut) (fun _ => encMsg.liftSeqOne sc₀) I) encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
          fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ => noOracleWorld) (fun _ => f) I
        (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
          (fun _ => F.ddhOTProbSimAll nSec d))
        (x nSec) (D nSec) := by
  let term (j nSec : ℕ) : ℝ≥0 :=
    Game.advantage
      (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)) nSec)
      (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher
        (ddhOTProbRoundEnvProg F (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d))
          I x D j)) nSec)
  have hterm : ∀ j : ℕ, Negligible (term j) := fun j =>
    hDDH _ (isPPT_ddhOTProbRoundEnvProg F Q encIn encCoins₀ encOut encMsg hcoins hsteps I hx hD j)
  have hsum : Negligible fun nSec => ∑ j ∈ receiverOracleRounds I sc₀, term j nSec := by
    generalize receiverOracleRounds I sc₀ = S
    induction S using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty] using (by negligible : Negligible fun _ : ℕ => (0 : ℝ≥0))
    | cons a s _ ih =>
      exact ((hterm a).add ih).congr fun nSec => by simp only [Pi.add_apply, Finset.sum_cons]
  have hle : ∀ nSec,
      setupSemiHonestAdvantage (setup nSec)
          (fun d => (Q.compose fun _ => bitOTOfGroupOT (F.generator d)).compose
            fun _ => F.ddhOTProbProtocol nSec d)
          (fun _ => noOracleWorld) (fun _ => f) I
          (fun d => composeSim (Q.compose fun _ => bitOTOfGroupOT (F.generator d)) (S₁ d)
            (fun _ => F.ddhOTProbSimAll nSec d))
          (x nSec) (D nSec) ≤
        (∑ j ∈ receiverOracleRounds I sc₀, term j nSec) +
          (((senderOracleRounds I sc₀).card * 2 +
              (receiverOracleRounds I sc₀).card * 14 : ℕ) : ℝ≥0) /
            2 ^ nSec := fun nSec => by
    refine (advantage_bind_compose_ddhOTProb_le F setup nSec
      (fun d => Q.compose fun _ => bitOTOfGroupOT (F.generator d)) f I S₁ x (hP nSec) D).trans_eq ?_
    push_cast
    ring
  negligible using hle

/-! #### Instantiation for Fixed-Circuit Plain-Model Fair-Coin DDH-GMW -/

private def outerMessageEncodings_mapMsg {m : ℕ} {spec : MultiOracleSpec} {α Msg : Type}
    (s r : α → Fin m) (em : Msg ↪ List Bool) :
    (L : List α) →
      Schedule.OuterMessageEncodings (L.map fun a => Round.message (spec := spec) (s a) (r a) Msg)
  | [] => ()
  | _ :: L => (em, outerMessageEncodings_mapMsg s r em L)

private def outerMessageEncodings_progSchedule (m : ℕ) {inputCount g : ℕ} :
    (prog : Program Boolean.signature inputCount g) →
      (GMWCircuit.progSchedule m prog).OuterMessageEncodings
  | .empty => ()
  | .gate p line =>
    Schedule.OuterMessageEncodings.append _ (outerMessageEncodings_progSchedule m p) <|
      match line with
      | ⟨.const _, _⟩ => ()
      | ⟨.not, _⟩ => ()
      | ⟨.and, _⟩ => ()
      | ⟨.or, _⟩ => ()

private def outerMessageEncodings_outCoordsSchedule (m : ℕ) {k : ℕ} :
    (L : List (Fin m × Fin k)) → (GMWCircuit.outCoordsSchedule m L).OuterMessageEncodings
  | [] => ()
  | coord :: L =>
    Schedule.OuterMessageEncodings.append _
      (outerMessageEncodings_mapMsg (spec := sharedMulSpec m) id (fun _ => coord.1) encBool
        (List.finRange m))
      (outerMessageEncodings_outCoordsSchedule m L)

private def outerMessageEncodings_pairsSchedule {m : ℕ} :
    (L : List (OrderedPair m)) → (pairsSchedule L).OuterMessageEncodings
  | [] => ()
  | _ :: L => outerMessageEncodings_pairsSchedule L

private def outerMessageEncodings_seqBatchOTSchedule {M : Type} :
    (k : ℕ) → (seqBatchOTSchedule k M).OuterMessageEncodings
  | 0 => ()
  | k + 1 => outerMessageEncodings_seqBatchOTSchedule k

/-- Outer message encodings for `gmwOT12Schedule m n k C`: `encBitString n` on Step 1 input-share
messages and `encBool` on Step 3 output-reconstruction messages. -/
noncomputable def gmwOT12MessageEncodings (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).OuterMessageEncodings :=
  Schedule.OuterMessageEncodings.compose (fun _ => outerMessageEncodings_seqBatchOTSchedule 3) _ <|
    Schedule.OuterMessageEncodings.compose (fun _ => ()) _ <|
      Schedule.OuterMessageEncodings.compose
        (fun _ => outerMessageEncodings_pairsSchedule (orderedPairs m)) _ <|
        Schedule.OuterMessageEncodings.append _
          (outerMessageEncodings_mapMsg (spec := sharedMulSpec m) Prod.fst Prod.snd
            (encBitString n) (allPairs m)) <|
          Schedule.OuterMessageEncodings.append _
            (outerMessageEncodings_progSchedule m C.program)
            (outerMessageEncodings_outCoordsSchedule m (GMWCircuit.outCoords m k))

/-- Coin encoding for party `i` in `gmwOT12Protocol m n k C` via nested
`Schedule.encComposedCoins`. -/
@[expose] noncomputable def gmwOT12CoinsEnc (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
      (Schedule.ComposedCoins
        (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
          (gmwCircuitSchedule m n k C))
        (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))) i ↪
      List Bool :=
  Schedule.encComposedCoins
    (Schedule.encComposedCoins
      (Schedule.encComposedCoins
        (encPi (encPi encBool))
        (fun _ _ => encUnit))
      (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)

/-- Coin encoding for party `i` in `gmwOT12RandomizedProtocol m coins n k C`. -/
@[expose] noncomputable def gmwOT12RandomizedCoinsEnc (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
      (fun i => BitString coins ×
        Schedule.ComposedCoins
          (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (fun _ => Fin (n + coins) → Fin (m - 1) → Bool)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (Schedule.compose (fun _ => multiPartyMulSchedule m)
            (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) i)
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m)
          (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))) i ↪
      List Bool :=
  Schedule.encComposedCoins
    (encProd (encBitString coins)
      (Schedule.encComposedCoins
        (Schedule.encComposedCoins
          (encPi (encPi encBool))
          (fun _ _ => encUnit))
        (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)

private theorem isPPTOn_uniform_fin_bool (k : ℕ) :
    IsPPTOn encUnit (encBitString k)
      (fun _ : Unit => ProbComp.uniform (BitString k)) := by
  refine isPPTOn_iff_encoded.mpr <|
    (isPPTOn_sampleList.preprocess (ComputableInPolyTime.const k)).congr fun _ => ?_
  rw [ProbComp.eval_map, BitString.eval_sampleList, ProbComp.eval_uniform]
  rfl

private theorem isPPTOn_uniform_of_equiv_fin_bool {α : Type} [Fintype α] [Nonempty α] {k : ℕ}
    (e : α ≃ (Fin k → Bool)) (enc : α ↪ List Bool) :
    IsPPTOn encUnit enc (fun _ : Unit => ProbComp.uniform α) := by
  refine ((isPPTOn_uniform_fin_bool k).map
    (ComputableInPolyTime.of_finite e.symm)).congr fun _ => ?_
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_uniform]
  ext a
  rw [PMF.map_apply, tsum_eq_single (e a)]
  · simp [Fintype.card_congr e]
  · intro b hb
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, e.apply_symm_apply]) hb.symm

private theorem isPPTOn_sampleSubCoins {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (enc₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool)
    (hSub : ∀ op s, IsPPTOn encUnit (enc₂ op s) (fun _ : Unit => (Sub op).sampleCoins s))
    (sc₁ : Schedule m spec₁) (i : Fin m) :
    IsPPTOn encUnit (encList encBits)
      (fun _ : Unit =>
        Schedule.subCoinsWords enc₂ sc₁ <$> Composition.sampleSubCoins Sub sc₁ i) := by
  induction sc₁ with
  | nil => exact (ComputableInPolyTime.const []).isPPTOn
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ih
    | oracle op parties =>
      let encSlot (s : Fin (spec₁.arity op)) : ((parties s = i) → Coins₂ op s) ↪ List Bool :=
        { toFun f := if h : parties s = i then enc₂ op s (f h) else []
          inj' f g hfg := funext fun h => by
            simp only [dite_eq_left h] at hfg
            exact (enc₂ op s).injective hfg }
      have hslotPi : IsPPTOn encUnit (encDPi encSlot)
          (fun _ : Unit => Composition.sampleSlotCoins parties (Sub op).sampleCoins i) := by
        refine isPPTOn_pi_unit _ fun s => ?_
        by_cases h : parties s = i
        · simp only [dite_eq_left h]
          have hwrap : ComputableInPolyTime (fun c (_ : parties s = i) => c) (enc₂ op s)
              (encSlot s) :=
            (ComputableInPolyTime.id' (encIn := enc₂ op s)).of_enc_eq fun c => by simp [encSlot, h]
          exact ((hSub op s).map hwrap).congr fun _ => by simp [pmf_norm]
        · simp only [dite_eq_right h]
          exact (ComputableInPolyTime.const (fun h' : parties s = i => (h h').elim)).isPPTOn
      have hfm : ∀ L : List (Fin (spec₁.arity op)),
          ComputableInPolyTime
            (fun c : (s : Fin (spec₁.arity op)) → (parties s = i) → Coins₂ op s =>
              L.filterMap fun s => if h : parties s = i then some (enc₂ op s (c s h)) else none)
            (encDPi encSlot) (encList encBits) := by
        intro L
        induction L with
        | nil => exact .const []
        | cons s L ihL =>
          by_cases h : parties s = i
          · simp only [List.filterMap_cons, dite_eq_left h]
            exact (ComputableInPolyTime.cons encBits).comp
              ((((ComputableInPolyTime.dpi_apply encSlot s).encoding_comp).of_enc_eq fun c => by
                simp [encSlot, h]).prod ihL)
          · simp only [List.filterMap_cons, dite_eq_right h]
            exact ihL
      refine ((hslotPi.map (hfm (List.finRange (spec₁.arity op)))).bind_pair
        ((ih.preprocess (ComputableInPolyTime.fst encUnit (encList encBits))).map_pair
          ((ComputableInPolyTime.listAppend encBits).comp
            (((ComputableInPolyTime.fst _ _).snd').prod (ComputableInPolyTime.snd _ _))))).congr
          fun _ => by
        simp [Composition.sampleSubCoins, Schedule.subCoinsWords, pmf_norm]

private theorem isPPTOn_sampleCoins_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (enc₁ : (i : Fin m) → Coins₁ i ↪ List Bool)
    (enc₂ : (op : spec₁.Op) → (s : Fin (spec₁.arity op)) → Coins₂ op s ↪ List Bool)
    (hP : ∀ i, IsPPTOn encUnit (enc₁ i) (fun _ : Unit => P.sampleCoins i))
    (hSub : ∀ op s, IsPPTOn encUnit (enc₂ op s) (fun _ : Unit => (Sub op).sampleCoins s))
    (i : Fin m) :
    IsPPTOn encUnit (Schedule.encComposedCoins (enc₁ i) enc₂)
      (fun _ : Unit => (P.compose Sub).sampleCoins i) := by
  have h1 := (hP i).map (ComputableInPolyTime.id' (encIn := enc₁ i)).encoding_comp
  have h2 := isPPTOn_sampleSubCoins Sub enc₂ hSub sc₁ i
  refine isPPTOn_iff_encoded.mpr <|
    (h1.bind_pair ((h2.preprocess (ComputableInPolyTime.fst encUnit encBits)).map_pair
      (((ComputableInPolyTime.fst _ _).snd'.prod
        (ComputableInPolyTime.snd _ _)).encoding_comp))).congr
      fun _ => by
    simp [Protocol.compose, Schedule.encComposedCoins, pmf_norm]

private theorem isPPTOn_sampleCoins_randomizedWrapper {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type} (coins : ℕ)
    (P : Protocol m spec sc (fun i => In i × BitString coins) Coins Out)
    (encCoins : (i : Fin m) → Coins i ↪ List Bool)
    (hP : ∀ i, IsPPTOn encUnit (encCoins i) (fun _ : Unit => P.sampleCoins i)) (i : Fin m) :
    IsPPTOn encUnit (encProd (encBitString coins) (encCoins i))
      (fun _ : Unit => (P.randomizedWrapper coins).sampleCoins i) := by
  have h1 := isPPTOn_uniform_fin_bool coins
  have h2 := (hP i).preprocess (ComputableInPolyTime.fst encUnit (encBitString coins))
  refine (h1.bind_pair (h2.map_pair
    ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))).congr fun _ => by
    simp [Protocol.randomizedWrapper, pmf_norm]

private theorem finite_subCoins {m : ℕ} {spec₁ : MultiOracleSpec}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    [∀ op s, Finite (Coins₂ op s)] :
    (sc₁ : Schedule m spec₁) → (i : Fin m) → Finite (Schedule.SubCoins Coins₂ sc₁ i)
  | [], _ => inferInstance
  | .message _ _ _ :: rest, i => finite_subCoins rest i
  | .oracle op parties :: rest, i => by
    have := finite_subCoins (Coins₂ := Coins₂) rest i
    have : Finite ((s : Fin (spec₁.arity op)) → parties s = i → Coins₂ op s) := Pi.finite
    infer_instance

private theorem finiteMessages_append {m : ℕ} {spec : MultiOracleSpec} {sc₁ sc₂ : Schedule m spec}
    (h₁ : sc₁.FiniteMessages) (h₂ : sc₂.FiniteMessages) : (sc₁ ++ sc₂).FiniteMessages := by
  induction sc₁ with
  | nil => exact h₂
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h₁.1, ih h₁.2⟩
    | oracle _ _ => exact ih h₁

private theorem finiteMessages_embed {k m : ℕ} {spec : MultiOracleSpec} (parties : Fin k ↪ Fin m)
    {sc : Schedule k spec} (h : sc.FiniteMessages) :
    Schedule.FiniteMessages (sc.map (Round.embed parties)) := by
  induction sc with
  | nil => trivial
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h.1, ih h.2⟩
    | oracle _ _ => exact ih h

private theorem finiteMessages_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : sc₁.FiniteMessages) (h₂ : ∀ op, (sc₂ op).FiniteMessages) :
    (Schedule.compose sc₂ sc₁).FiniteMessages := by
  induction sc₁ with
  | nil => trivial
  | cons r rest ih =>
    cases r with
    | message _ _ _ => exact ⟨h₁.1, ih h₁.2⟩
    | oracle op parties =>
      exact finiteMessages_append (finiteMessages_embed parties (h₂ op)) (ih h₁)

private theorem finiteMessages_mapMsg {m : ℕ} {spec : MultiOracleSpec} {α Msg : Type} [Finite Msg]
    (s r : α → Fin m) (L : List α) :
    Schedule.FiniteMessages (L.map fun a => Round.message (spec := spec) (s a) (r a) Msg) := by
  induction L with
  | nil => trivial
  | cons _ _ ih => exact ⟨inferInstance, ih⟩

private theorem finiteMessages_gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).FiniteMessages := by
  have hprog : ∀ {ic g : ℕ} (prog : Program Boolean.signature ic g),
      (GMWCircuit.progSchedule m prog).FiniteMessages := by
    intro ic g prog
    induction prog with
    | empty => trivial
    | gate p line ih =>
      refine finiteMessages_append ih ?_
      rcases line with ⟨op, _⟩
      cases op <;> trivial
  have hout : ∀ L : List (Fin m × Fin k), (GMWCircuit.outCoordsSchedule m L).FiniteMessages := by
    intro L
    induction L with
    | nil => trivial
    | cons coord L ih =>
      exact finiteMessages_append (finiteMessages_mapMsg id (fun _ => coord.1) (List.finRange m)) ih
  have hpairs : ∀ L : List (OrderedPair m), (pairsSchedule L).FiniteMessages := by
    intro L; induction L with | nil => trivial | cons _ _ ih => exact ih
  have hseq : ∀ t, (seqBatchOTSchedule t Bool).FiniteMessages := by
    intro t; induction t with | zero => trivial | succ _ ih => exact ih
  exact finiteMessages_compose
    (finiteMessages_compose
      (finiteMessages_compose
        (finiteMessages_append
          (finiteMessages_mapMsg (Msg := BitString n) Prod.fst Prod.snd (allPairs m))
          (finiteMessages_append (hprog C.program) (hout (GMWCircuit.outCoords m k))))
        (fun _ => hpairs (orderedPairs m)))
      (fun _ => trivial))
    (fun _ => hseq 3)

private noncomputable abbrev gmwOT14CoinsEnc (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    Schedule.ComposedCoins
      (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
      (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
        (gmwCircuitSchedule m n k C))
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)) i ↪
      List Bool :=
  Schedule.encComposedCoins
    (Schedule.encComposedCoins
      (encPi (encPi encBool))
      (fun _ _ => encUnit))
    (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)

private theorem isPPTOn_gmwOT14SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT14CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT14Protocol m n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose
    ((gmwCircuitProtocol m n k C).compose (fun _ => multiPartyMulProtocol m))
    (fun _ => twoPartyMulProtocol)
    (fun _ => Schedule.encComposedCoins (encPi (encPi encBool)) (fun _ _ => encUnit))
    (fun _ s => match s with | ⟨0, _⟩ => encBool | ⟨_ + 1, _⟩ => encUnit)
    (fun j => ?_) (fun _ s => ?_) i
  · refine isPPTOn_sampleCoins_compose (gmwCircuitProtocol m n k C)
      (fun _ => multiPartyMulProtocol m) (fun _ => encPi (encPi encBool)) (fun _ _ => encUnit)
      (fun l => ?_) (fun _ _ => (ComputableInPolyTime.const ()).isPPTOn) j
    exact isPPTOn_uniform_of_equiv_fin_bool
      ((Equiv.curry (Fin n) (Fin (m - 1)) Bool).symm.trans
        (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))) _
  · fin_cases s
    · exact isPPTOn_uniform_bool encUnit
    · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem isPPTOn_gmwOT12SampleCoins (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12CoinsEnc m n k C i)
      (fun _ : Unit => (gmwOT12Protocol m n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose (gmwOT14Protocol m n k C)
    (fun _ => bcrOT1NProtocol 2 Bool) (gmwOT14CoinsEnc m n k C)
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)
    (isPPTOn_gmwOT14SampleCoins m n k C) (fun _ s => ?_) i
  fin_cases s
  · exact isPPTOn_uniform_fin_bool 2
  · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem isPPTOn_gmwOT12RandomizedSampleCoins (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (i : Fin m) :
    IsPPTOn encUnit (gmwOT12RandomizedCoinsEnc m coins n k C i)
      (fun _ : Unit => (gmwOT12RandomizedProtocol m coins n k C).sampleCoins i) := by
  refine isPPTOn_sampleCoins_compose (gmwOT14RandomizedProtocol m coins n k C)
    (fun _ => bcrOT1NProtocol 2 Bool)
    (fun j => encProd (encBitString coins)
      (gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)) j))
    (fun _ s => Fin.cases (motive := fun s => BCRCoins 2 Bool s ↪ List Bool)
      (encBitString 2) (fun _ => encUnit) s)
    (fun j => ?_) (fun _ s => ?_) i
  · exact isPPTOn_sampleCoins_randomizedWrapper coins
      ((gmwOT14Protocol m (n + coins) k (C.comp (xorPreludeCircuit m n coins))).mapInput
        (fun _ (xr : BitString n × BitString coins) => Fin.append xr.1 xr.2))
      (gmwOT14CoinsEnc m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
      (isPPTOn_gmwOT14SampleCoins m (n + coins) k (C.comp (xorPreludeCircuit m n coins))) j
  · fin_cases s
    · exact isPPTOn_uniform_fin_bool 2
    · exact (ComputableInPolyTime.const ()).isPPTOn

private theorem finite_gmwOT12CoinsWith (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) (Extra : Fin m → Type) [∀ i, Finite (Extra i)]
    (i : Fin m) :
    Finite (Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
      (fun j => Extra j × Schedule.ComposedCoins
        (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
        (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
          (gmwCircuitSchedule m n k C))
        (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)) j)
      (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))) i) := by
  have : ∀ (op : (sharedMulSpec 2).Op) (s : Fin ((sharedMulSpec 2).arity op)),
      Finite (Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s) := fun _ s => by
    fin_cases s
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Unit)
  have : ∀ (op : ot14Spec.Op) (s : Fin (ot14Spec.arity op)), Finite (BCRCoins 2 Bool s) :=
    fun _ s => by
      fin_cases s
      · exact inferInstanceAs (Finite (Fin 2 → Bool))
      · exact inferInstanceAs (Finite Unit)
  have := finite_subCoins (Coins₂ := fun _ _ => Unit) (gmwCircuitSchedule m n k C) i
  have := finite_subCoins
    (Coins₂ := fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
    (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)) i
  have := finite_subCoins (Coins₂ := fun _ => BCRCoins 2 Bool)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))) i
  infer_instance

/-- Asymptotic `DDH` security corollary for fixed-circuit deterministic plain-model fair-coin
DDH-GMW (`gmwDDHOTProbProtocol`), for every static coalition `I : Finset (Fin m)`, every
polynomial-time input family `x`, and every uniform strict-PPT distinguisher `D` on
`encDDHOTComposedGuessInput`. Step toward #1212 and #5293 (fixed circuit `C`, deterministic input
family `x`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`). -/
theorem DDH.negligible_advantage_gmwDDHOTProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
              (Schedule.ComposedCoins (fun _ s => Fin.cases Bool (fun _ => Unit) s)
                (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => Fin n → Fin (m - 1) → Bool)
                  (gmwCircuitSchedule m n k C))
                (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))
              (Schedule.compose (fun _ => twoPartyMulSchedule)
                (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C))))
            (gmwOT12Schedule m n k C))
          (gmwGroupOTSchedule (F.Carrier d) m n k C))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m n k C)) i) ×
      ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F)
        (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins (gmwOT12CoinsEnc m n k C))
        (fun _ _ => encBitString k)
        (fun _ => (gmwOT12MessageEncodings m n k C).liftSeqOne (gmwOT12Schedule m n k C)) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (fun _ => .ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) :=
  DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb hDDH
    (gmwOT12Protocol m n k C) (fun _ => encBitString n) (gmwOT12CoinsEnc m n k C)
    (fun _ => encBitString k) (gmwOT12MessageEncodings m n k C)
    (isPPTOn_gmwOT12SampleCoins m n k C)
    (stepsPolyTime_of_finite _ _ _ _
      (fun i => by
        have := finite_gmwOT12CoinsWith m n k C (fun _ => Unit) i
        refine Finite.of_injective (fun ⟨a, b, c⟩ => (a, (((), b), c))) ?_
        rintro ⟨a₁, a₂₁, a₂₂⟩ ⟨b₁, b₂₁, b₂₂⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, ⟨_, rfl⟩, rfl⟩
        rfl)
      (finiteMessages_gmwOT12Schedule m n k C))
    (.ofDeterministic (circuitFunctionality m n k C)) I
    (fun d => gmwGroupOTSim (F.generator d) m n k C I) hx
    (fun nSec d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I
      (x nSec d))
    hD

/-- Asymptotic `DDH` security corollary for fixed-circuit randomized plain-model fair-coin
DDH-GMW (`gmwDDHOTProbRandomizedProtocol`), for every proper static coalition `I ≠ Finset.univ`,
every polynomial-time input family `x`, and every uniform strict-PPT distinguisher `D` on
`encDDHOTComposedGuessInput`. Step toward #1212 and #5293 (fixed circuit `C`, deterministic input
family `x`, unrestricted `ProbComp` simulator `gmwDDHOTProbRandomizedSim`). -/
theorem DDH.negligible_advantage_gmwDDHOTProbRandomized {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) {I : Finset (Fin m)}
    (hI : I ≠ Finset.univ)
    {x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n}
    (hx : ComputableInPolyTime (fun p : ℕ × F.Desc => x p.1 p.2)
      (encProd encUnary F.encDesc) (encDPi fun _ : Fin m => encBitString n))
    {D : (nSec : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView (fun _ => BitString n)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (Schedule.ComposedCoins (fun _ => BCRCoins 2 Bool)
              (fun i => BitString coins ×
                Schedule.ComposedCoins
                  (fun _ s => Fin.cases (motive := fun _ => Type) Bool (fun _ => Unit) s)
                  (Schedule.ComposedCoins (fun _ _ => Unit)
                    (fun _ => Fin (n + coins) → Fin (m - 1) → Bool)
                    (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
                  (Schedule.compose (fun _ => multiPartyMulSchedule m)
                    (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) i)
              (Schedule.compose (fun _ => twoPartyMulSchedule)
                (Schedule.compose (fun _ => multiPartyMulSchedule m)
                  (gmwCircuitSchedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))))
            (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (gmwGroupOTSchedule (F.Carrier d) m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
        i) ×
      ((i : Fin m) → BitString k) → ProbComp Bool}
    (hD : IsPPTOn
      (encDDHOTComposedGuessInput (F := F)
        (fun _ _ => encBitString n)
        (fun _ => encUnitComposedCoins (gmwOT12RandomizedCoinsEnc m coins n k C))
        (fun _ _ => encBitString k)
        (fun _ => (gmwOT12MessageEncodings m (n + coins) k
          (C.comp (xorPreludeCircuit m n coins))).liftSeqOne
            (gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))) I)
      encBool fun y => D y.secParam y.desc (y.views, y.outputs)) :
    Negligible fun nSec =>
      setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (fun _ => randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) :=
  DDH.negligible_setupSemiHonestAdvantage_compose_bitOT_ddhOTProb hDDH
    (gmwOT12RandomizedProtocol m coins n k C) (fun _ => encBitString n)
    (gmwOT12RandomizedCoinsEnc m coins n k C) (fun _ => encBitString k)
    (gmwOT12MessageEncodings m (n + coins) k (C.comp (xorPreludeCircuit m n coins)))
    (isPPTOn_gmwOT12RandomizedSampleCoins m coins n k C)
    (stepsPolyTime_of_finite _ _ _ _
      (fun i => by
        have := finite_gmwOT12CoinsWith m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
          (fun _ => BitString coins) i
        infer_instance)
      (finiteMessages_gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))))
    (randomizedCircuitFunctionality m coins n k C) I
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) hx
    (fun nSec d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d))
    hD

end PPTCertification

end Cslib.Crypto.Protocols.MPC
