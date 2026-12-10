/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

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

This module proves concrete setup-averaged black-box reduction steps (`noOracleWorld`) holding
unconditionally for arbitrary unbounded distinguishers `D` with unrestricted `ProbComp` simulators
and no `IsPPTOn` efficiency certificate for `composeRoundEnvProg` (tracked under #1212, #5293,
and #6045; not computational PPT completeness or `ProtocolFamily.SemiHonestSecure`). The only
asymptotic `Negligible` theorem here (`negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`)
covers the unconditional statistical `receiverOracleRounds = ∅` case where no DDH assumption or PPT
certificate is needed.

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

## Main results

* `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_replicate_refl`,
  `Cslib.Crypto.Protocols.MPC.allReflOracleRounds_compose`,
  `Cslib.Crypto.Protocols.MPC.nthOracleSubCoalition_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.receiverOracleRounds_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty`:
  reflexive-oracle schedule tracking and generator-surjectivity-free exact zero non-receiver
  privacy for fixed-group `ddhOTProtocol`.
* `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le`,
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

/-- Exact zero-error plain-model privacy for fixed-group `ddhOTProtocol g q` when
`receiverOracleRounds I sc₁ = ∅`, without requiring `g` to generate `G`
(`idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver` needs no surjectivity). -/
theorem semiHonestAdvantage_compose_ddhOT_eq_zero_of_receiverRounds_empty {G : Type}
    [AddCommGroup G] [DecidableEq G] (g : G) (q : ℕ) [NeZero q] [Module (ZMod q) G]
    {m : ℕ} {sc₁ : Schedule m (otSpec G)} {In Coins₁ Out : Fin m → Type}
    (P : Protocol m (otSpec G) sc₁ In Coins₁ Out) (f : Functionality m In Out)
    (S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (hP : ProbComp.eval (idealJoint f I (S₁ I) x) = P.realJoint (otWorld G) I x)
    (hno : receiverOracleRounds I sc₁ = ∅)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins (fun _ => DDHOTCoins q) Coins₁ sc₁)
        (Schedule.compose (fun _ => ddhOTSchedule G) sc₁) i) × ((i : Fin m) → Out i) →
      ProbComp Bool) :
    semiHonestAdvantage (P.compose fun _ => ddhOTProtocol g q) noOracleWorld f I
        (composeSim P (S₁ I) (fun _ => ddhOTSimAll g q)) x D = 0 := by
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame P (otWorld G) noOracleWorld
    (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D f S₁
  rw [(semiHonestAdvantage_eq_zero_iff P (otWorld G) f I (S₁ I) x).mpr hP, zero_add] at hcomp
  refine le_antisymm (hcomp.trans ((Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0)) fun j hj =>
    ?_).trans_eq (by simp))) zero_le
  peel_binds r
  cases r with
  | inl b => simp [roundGame]
  | inr c =>
    have hne : c.coalition ≠ {1} := fun h1 => by
      have hmem : j ∈ receiverOracleRounds I sc₁ :=
        Finset.mem_filter.mpr ⟨hj, (mem_support_composeRoundEnv_coalition_eq P (otWorld G)
          noOracleWorld (fun _ => ddhOTProtocol g q) (fun _ => ddhOTSimAll g q) I x D j r_mem).trans
          (congrArg some h1)⟩
      simp [hno] at hmem
    simpa only [roundGame, Sum.elim_inr, otWorld,
      idealJoint_ddhOTSimAll_eq_realJoint_of_ne_receiver g q hne c.query] using
      (Game.advantage_self _).le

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

private theorem advantage_bind_compose_ddhOTProb_static_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S₁ : (d : F.Desc) → CoalitionSimulator (sc₁ d) (In d) (Coins₁ d) (Out d) I)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin m) → In d i)
    (hP : ∀ d ∈ (setup nSec).support, ProbComp.eval (idealJoint (f d) I (S₁ d) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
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
      (∑ j ∈ (Finset.range R).filter (fun j => sub j = some {1}),
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        (((Finset.range R).filter (fun j => sub j = some {0})).card : ℝ≥0) * (2 / 2 ^ nSec) +
        (((Finset.range R).filter (fun j => sub j = some {1})).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  unfold setupSemiHonestAdvantage
  let E := ddhOTProbRoundEnvProg F P I x D
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
    I (x nSec d) (D nSec d) j
  let idealG (d : F.Desc) := roundGame fun op J q =>
    ProbComp.eval (idealJoint (otWorld (F.Carrier d) op) J (F.ddhOTProbSimAll nSec d J) q)
  have hideal : ((setup nSec).bind fun d =>
      (ProbComp.eval (idealJoint (f d) I
        (composeSim (P d) (S₁ d) (fun _ => F.ddhOTProbSimAll nSec d)) (x nSec d))).bind
        fun r => ProbComp.eval (D nSec d r)) =
      (setup nSec).bind fun d => (env 0 d).bind (idealG d) :=
    PMF.bind_congr_on_support (setup nSec) _ _ fun d hd => by
      rw [← ProbComp.eval_bind, eval_idealJoint_composeSim_bind, ProbComp.eval_bind, hP d hd,
        ← composeRoundEnv_zero_bind_roundGame]
  have hreal (d : F.Desc) : (((P d).compose fun _ => F.ddhOTProbProtocol nSec d).realJoint
      noOracleWorld I (x nSec d)).bind (fun r => ProbComp.eval (D nSec d r)) =
      (env R d).bind (idealG d) :=
    (composeRoundEnv_bind_roundGame_of_oracleRounds_le _ _ _ _ _ _ _ _ _ (hR d)).symm
  simp only [hideal, hreal]
  refine (Game.advantage_hybrid_le_sum
    (fun j => (setup nSec).bind fun d => (env j d).bind (idealG d)) R).trans ?_
  rw [sum_receiver_sender_eq_range_static]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [show ∀ d, (env (j + 1) d).bind (idealG d) = _ from fun d =>
    composeRoundEnv_succ_bind_roundGame _ _ _ _ _ _ _ _ _]
  have heval (d : F.Desc) : ProbComp.eval (E j nSec d) = env j d :=
    eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _
  have hcoal (d : F.Desc) (c) (hc : Sum.inr c ∈ (env j d).support) :
      sub j = some c.coalition :=
    hsub d j c.coalition (mem_support_composeRoundEnv_coalition_eq _ _ _ _ _ _ _ _ _ hc)
  by_cases hrecv : sub j = some {1}
  · simp only [hrecv, ↓reduceIte]
    simpa only [heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d) (E j)
      fun d c hc => Option.some.inj ((hcoal d c (heval d ▸ hc)).symm.trans hrecv)
  · by_cases hsend : sub j = some {0}
    · rw [ite_eq_right hrecv, ite_eq_left hsend]
      peel_binds d r
      cases r with
      | inl b => simp [idealG, roundGame]
      | inr c =>
        rcases c with ⟨op, J, query, guess⟩
        obtain rfl : J = {0} := Option.some.inj ((hcoal d _ r_mem).symm.trans hsend)
        simpa only [idealG, roundGame, Sum.elim_inr, otWorld, semiHonestAdvantage,
          ProbComp.eval_bind, F.ddhOTProbSimAll_sender] using
          F.semiHonestAdvantage_ddhOTProb_sender_le nSec d query guess
    · rw [ite_eq_right hrecv, ite_eq_right hsend]
      peel_binds d r
      cases r with
      | inl b => simp [idealG, roundGame]
      | inr c =>
        simpa only [idealG, roundGame, Sum.elim_inr, otWorld,
          F.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne nSec d
            (fun h1 => hrecv ((hcoal d c r_mem).trans (congrArg some h1)))
            (fun h0 => hsend ((hcoal d c r_mem).trans (congrArg some h0))) c.query] using
          (Game.advantage_self _).le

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
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  advantage_bind_compose_ddhOTProb_static_le F setup nSec sc₀.oracleRounds P (fun _ => f) I S₁ x
    (fun d _ => hP d)
    (fun d => le_of_eq <| by
      simpa [one_mul] using Schedule.oracleRounds_compose_const sc₀ _ 1
        fun _ => oracleRounds_seqBatchOTSchedule 1 (F.Carrier d))
    (nthOracleSubCoalition I sc₀)
    (fun _ j _ h => (nthOracleSubCoalition_compose_one I sc₀ j).symm.trans h) D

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
  have h := advantage_bind_compose_ddhOTProb_static_le F setup nSec R P f I S₁ x hP hR
    (fun _ => some I) (fun d j J hJ => by
      rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at hJ
      split_ifs at hJ with hj
      exact hJ) D
  refine h.trans_eq ?_
  by_cases h1 : I = {1}
  · subst h1
    simp [show ({1} : Finset (Fin 2)) ≠ {0} by decide]
  · by_cases h0 : I = {0}
    · subst h0
      simp [show ({0} : Finset (Fin 2)) ≠ {1} by decide]
    · simp [h1, h0]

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

end Cslib.Crypto.Protocols.MPC
