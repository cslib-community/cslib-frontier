/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Composition.Cost
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridIndex
import CslibFrontier.Crypto.Game.Order
import Mathlib.Tactic.NormNum

/-!
# Concrete composition bounds and tightness for `Cslib.Crypto.Protocols.MPC.Composition`

This module lifts the per-instance semi-honest MPC composition results of
`CslibFrontier/Crypto/Protocols/MPC/Composition/Advantage.lean`,
`CslibFrontier/Crypto/Protocols/MPC/Composition/Cost.lean`,
`CslibFrontier/Crypto/Protocols/MPC/Composition/Hybrid.lean`,
`CslibFrontier/Crypto/Protocols/MPC/Composition/HybridGame.lean`, and
`CslibFrontier/Crypto/Protocols/MPC/Composition/HybridIndex.lean` to resource-indexed
`Cslib.Crypto.Game.IndistinguishableWithin`, proves a uniform per-oracle-round `replacementCost`
bound, and gives an explicit `2 ^ L - 1`-round tightness construction:

1. **Perfect-subprotocol transfer (`compose_indistinguishableWithin_of_perfectSub`)**:
   Whenever every subprotocol `Sub n op` satisfies `PerfectSemiHonestPrivate`, an outer
   `(OuterWithin, εOuter)` bound transfers with zero loss through `composeDistinguisher`.
2. **`replacementCost`-bounded and uniform `oracleRounds * εSub` composition
   (`semiHonestAdvantage_compose_le_add_replacementCost`,
   `replacementCost_const_le_oracleRounds_mul`, `semiHonestAdvantage_compose_le_add_mul`,
   `compose_indistinguishableWithin_of_outer_and_sub_le`)**:
   Chains `semiHonestAdvantage_compose_le_replacementBound` with
   `replacementBound_le_replacementCost`, lifts `εOuter + oracleRounds * εSub` to
   `Game.IndistinguishableWithin`, and proves uniform bounds.
3. **Round-hybrid sum and uniform coin-sampled hop transfers
   (`compose_indistinguishableWithin_of_roundGame_sum_le`,
   `compose_indistinguishableWithin_of_uniformHop_le`)**:
   Transfers outer security plus either per-round `composeRoundEnv` hybrid bounds or a single
   `2 ^ L`-scaled coin-sampled uniform-hop environment bound.
4. **Sharpness of additive and round-hybrid composition (`tightCompose_equality`)**:
   For every `L ≥ 1`, constructs an `r = 2 ^ L - 1` oracle-round protocol `tightOuter L` using
   `ProbComp.sampleBinaryNat L` coins together with a `1`-party leaky subprotocol `tightSub` and
   output distinguisher `tightDist` such that the composed advantage equals `1`, the outer advantage
   equals `1 / 2 ^ L`, and every one of the `2 ^ L - 1` round hybrids equals `1 / 2 ^ L` — attaining
   exact equality in `semiHonestAdvantage_compose_le_sum_roundGame`.

**Scope note:** All conditional composition theorems (`*_of_*`) are finite reduction step helpers
transferring caller-supplied `(Within, ε)` bounds through `composeDistinguisher` and
`composeRoundEnv`. Meaningful computational bounds require `Within` to charge adversary
descriptions and runtime rather than transition bounds alone (#5285, #11120).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib.Probability Cslib.ProbComp
open _root_.Cslib.Crypto.Protocols.MPC.Composition
open scoped ENNReal NNReal

/-! ### 1. Composed semi-honest games and perfect-subprotocol zero-loss transfer -/

/-- Ideal joint view-and-output distinguishing game of outer protocol `P n` with simulator
`S₁ n (I n)`. -/
@[expose] noncomputable def composeOuterIdealGame {m : ℕ → ℕ} {spec₁ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)} {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n))
    (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (D : (n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n) (sc₁ n) i) ×
      ((i : Fin (m n)) → Out n i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval (idealJoint (f n) (I n) (S₁ n (I n)) (x n) >>= D n)

/-- Real joint view-and-output distinguishing game of outer protocol `P n` in world `W₁ n`. -/
@[expose] noncomputable def composeOuterRealGame {m : ℕ → ℕ} {spec₁ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)} {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (I : (n : ℕ) → Finset (Fin (m n))) (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (D : (n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n) (sc₁ n) i) ×
      ((i : Fin (m n)) → Out n i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ((P n).realJoint (W₁ n) (I n) (x n)).bind fun r => ProbComp.eval (D n r)

/-- Ideal joint view-and-output distinguishing game of composed protocol `(P n).compose (Sub n)`
with `composeSim`. -/
@[expose] noncomputable def composeIdealGame {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n)) (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (D : (n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool)
    (n : ℕ) : Game :=
  ProbComp.eval
    (idealJoint (f n) (I n) (composeSim (P n) (S₁ n (I n)) (S₂ n)) (x n) >>= D n)

/-- Real joint view-and-output distinguishing game of `(P n).compose (Sub n)` in `W₂ n`. -/
@[expose] noncomputable def composeRealGame {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (I : (n : ℕ) → Finset (Fin (m n))) (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (D : (n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool)
    (n : ℕ) : Game :=
  (((P n).compose (Sub n)).realJoint (W₂ n) (I n) (x n)).bind fun r => ProbComp.eval (D n r)

/-- Conditional reduction step helper: transfers an `(OuterWithin, εOuter)` bound on outer
protocol `P` with zero loss to `(P n).compose (Sub n)` via `composeDistinguisher` whenever every
subprotocol `(Sub n op)` is `PerfectSemiHonestPrivate`. -/
theorem compose_indistinguishableWithin_of_perfectSub {OuterResource TargetResource : Type*}
    {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n))
    (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (hSub : ∀ n op, PerfectSemiHonestPrivate (Sub n op) (W₂ n) (W₁ n op) (S₂ n op))
    (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n)
      (sc₁ n) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) →
      Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin (composeOuterIdealGame f I S₁ x)
      (composeOuterRealGame P W₁ I x) OuterWithin εOuter)
    (mapRes : ℕ → TargetResource → OuterResource)
    (hwithin : ∀ n r D, TargetWithin n r D → OuterWithin n (mapRes n r) fun k =>
      composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) :
    Game.IndistinguishableWithin (composeIdealGame P f I S₁ S₂ x)
      (composeRealGame P W₂ Sub I x) TargetWithin (fun n r => εOuter n (mapRes n r)) := by
  intro n r D hD
  have heq := semiHonestAdvantage_compose (P := P n) (Sub := Sub n) (hSub n) (f n) (I n)
    (S₁ n (I n)) (x n) (D n)
  have hle := hOuter n (mapRes n r)
    (fun k => composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) (hwithin n r D hD)
  change semiHonestAdvantage ((P n).compose (Sub n)) (W₂ n) (f n) (I n)
    (composeSim (P n) (S₁ n (I n)) (S₂ n)) (x n) (D n) ≤ εOuter n (mapRes n r)
  exact heq ▸ hle

/-! ### 2. `replacementCost`-bounded and uniform `oracleRounds * εSub` composition -/

/-- Chains `semiHonestAdvantage_compose_le_replacementBound` with
`Composition.replacementBound_le_replacementCost` for any pointwise subprotocol cost bound. -/
theorem semiHonestAdvantage_compose_le_add_replacementCost {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (cost : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      ((((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)) → ProbComp Bool) → ℝ≥0∞)
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (hcost : ∀ op J q D',
      (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ≥0∞) ≤ cost op J q D')
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (semiHonestAdvantage (P.compose Sub) W₂ f I (composeSim P S₁ S₂) x D : ℝ≥0∞) ≤
      semiHonestAdvantage P W₁ f I S₁ x (composeDistinguisher P S₂ I x D) +
        ∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ *
          replacementCost cost W₁ W₂ Sub S₂ I P.steps (fun i => (x i, c₁ i))
            (fun res => D (fun i : I =>
              ⟨x i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2)) := by
  refine (semiHonestAdvantage_compose_le_replacementBound P W₁ W₂ f I S₁ Sub S₂ x D).trans ?_
  refine add_le_add le_rfl (tsum_le_tsum fun c₁ => mul_le_mul' le_rfl ?_)
  exact replacementBound_le_replacementCost hcost I P.steps _ _

/-- A uniform per-round bound `cost op J q D' ≤ ε` bounds `Composition.replacementCost` by
`sc₁.oracleRounds * ε`. -/
theorem replacementCost_const_le_oracleRounds_mul {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (cost : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      ((((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)) → ProbComp Bool) → ℝ≥0∞)
    (ε : ℝ≥0∞) (hε : ∀ op J q D', cost op J q D' ≤ ε)
    (W₁ : MultiOracleWorld spec₁) (W₂ : MultiOracleWorld spec₂)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) →
        ProbComp Bool) :
    replacementCost cost W₁ W₂ Sub S₂ I steps st D ≤ (sc₁.oracleRounds : ℝ≥0∞) * ε := by
  induction steps with
  | done _ => simp [replacementCost, Schedule.oracleRounds]
  | @message _ _ _ _ _ _ _ next ih =>
    simpa [replacementCost, Schedule.oracleRounds] using ih _ _
  | @oracle _ _ op parties sc query next ih =>
    rw [replacementCost, Schedule.oracleRounds]
    have htail :
        (∑' r, ((Sub op).realJoint W₂ (subCoalition parties I)
            (fun s => query s (st (parties s)))) r *
          replacementCost cost W₁ W₂ Sub S₂ I next
            (fun i => (st i, Round.deliverOracle parties r.2 i))
            (fun res => D (fun i : I =>
              ((pushTupleRestrict parties I (fun s => (r.1 s).coins) i, (res.1 i).1),
                Schedule.Received.append
                  (pushScheduleReceivedRestrict parties I (sc₂ op)
                    (fun s => (r.1 s).received) i)
                  (res.1 i).2),
              res.2))) ≤
        (Schedule.oracleRounds sc : ℝ≥0∞) * ε := by
      calc
        _ ≤ ∑' r, ((Sub op).realJoint W₂ (subCoalition parties I)
              (fun s => query s (st (parties s)))) r * ((Schedule.oracleRounds sc : ℝ≥0∞) * ε) := by
          refine tsum_le_tsum fun r => ?_
          refine mul_le_mul' le_rfl ?_
          exact ih _ _
        _ = (Schedule.oracleRounds sc : ℝ≥0∞) * ε := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    calc
      cost op (subCoalition parties I) (fun s => query s (st (parties s)))
          (roundDistinguisher W₁ S₂ I next st D) +
        ∑' r, ((Sub op).realJoint W₂ (subCoalition parties I)
            (fun s => query s (st (parties s)))) r *
          replacementCost cost W₁ W₂ Sub S₂ I next
            (fun i => (st i, Round.deliverOracle parties r.2 i))
            (fun res => D (fun i : I =>
              ((pushTupleRestrict parties I (fun s => (r.1 s).coins) i, (res.1 i).1),
                Schedule.Received.append
                  (pushScheduleReceivedRestrict parties I (sc₂ op)
                    (fun s => (r.1 s).received) i)
                  (res.1 i).2),
              res.2))
          ≤ ε + (Schedule.oracleRounds sc : ℝ≥0∞) * ε := add_le_add (hε _ _ _ _) htail
      _ = ((Schedule.oracleRounds sc + 1 : ℕ) : ℝ≥0∞) * ε := by
        push_cast
        ring

/-- Uniform subprotocol advantage bound `≤ ε` across all operations/inputs yields
`semiHonestAdvantage (P.compose Sub) ≤ semiHonestAdvantage P + sc₁.oracleRounds * ε`. -/
theorem semiHonestAdvantage_compose_le_add_mul {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂) (f : Functionality m In Out) (I : Finset (Fin m))
    (S₁ : CoalitionSimulator sc₁ In Coins₁ Out I)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ε : ℝ≥0)
    (hε : ∀ op J q D', semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' ≤ ε)
    (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool) :
    semiHonestAdvantage (P.compose Sub) W₂ f I (composeSim P S₁ S₂) x D ≤
      semiHonestAdvantage P W₁ f I S₁ x (composeDistinguisher P S₂ I x D) +
        (sc₁.oracleRounds : ℝ≥0) * ε := by
  have hmain := semiHonestAdvantage_compose_le_add_replacementCost
    (fun op J q D' => (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ≥0∞))
    P W₁ W₂ f I S₁ Sub S₂ (fun _ _ _ _ => le_rfl) x D
  have hsum :
      (∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ *
        replacementCost
          (fun op J q D' => (semiHonestAdvantage (Sub op) W₂ (W₁ op) J (S₂ op J) q D' : ℝ≥0∞))
          W₁ W₂ Sub S₂ I P.steps (fun i => (x i, c₁ i))
          (fun res => D (fun i : I =>
            ⟨x i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))) ≤
      (sc₁.oracleRounds : ℝ≥0∞) * ε := by
    calc
      _ ≤ ∑' c₁, ProbComp.eval (OracleComp.pi P.sampleCoins) c₁ *
          ((sc₁.oracleRounds : ℝ≥0∞) * ε) := by
        refine tsum_le_tsum fun c₁ => mul_le_mul' le_rfl ?_
        exact replacementCost_const_le_oracleRounds_mul _ ε
          (fun op J q D' => ENNReal.coe_le_coe.mpr (hε op J q D')) W₁ W₂ Sub S₂ I P.steps _ _
      _ = (sc₁.oracleRounds : ℝ≥0∞) * ε := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hle := hmain.trans (add_le_add le_rfl hsum)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add, ENNReal.coe_le_coe] at hle
  exact hle

/-- Conditional reduction step helper: transfers an `(OuterWithin, εOuter)` bound on outer
protocol `P` plus a uniform per-oracle-round subprotocol bound `εSub` to
`Game.IndistinguishableWithin (composeIdealGame ...) (composeRealGame ...)` with loss
`εOuter n (mapRes n r) + (sc₁ n).oracleRounds * εSub n`. -/
theorem compose_indistinguishableWithin_of_outer_and_sub_le {OuterResource TargetResource : Type*}
    {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n))
    (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n)
      (sc₁ n) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) →
      Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εSub : ℕ → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin (composeOuterIdealGame f I S₁ x)
      (composeOuterRealGame P W₁ I x) OuterWithin εOuter)
    (hSub : ∀ n op J q d,
      semiHonestAdvantage (Sub n op) (W₂ n) (W₁ n op) J (S₂ n op J) q d ≤ εSub n)
    (mapRes : ℕ → TargetResource → OuterResource)
    (hwithin : ∀ n r D, TargetWithin n r D → OuterWithin n (mapRes n r) fun k =>
      composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) :
    Game.IndistinguishableWithin (composeIdealGame P f I S₁ S₂ x)
      (composeRealGame P W₂ Sub I x) TargetWithin
      (fun n r => εOuter n (mapRes n r) + ((sc₁ n).oracleRounds : ℝ≥0) * εSub n) := by
  intro n r D hD
  have hcomp := semiHonestAdvantage_compose_le_add_mul (P n) (W₁ n) (W₂ n) (f n) (I n)
    (S₁ n (I n)) (Sub n) (S₂ n) (εSub n) (hSub n) (x n) (D n)
  have hout := hOuter n (mapRes n r)
    (fun k => composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) (hwithin n r D hD)
  change semiHonestAdvantage ((P n).compose (Sub n)) (W₂ n) (f n) (I n)
    (composeSim (P n) (S₁ n (I n)) (S₂ n)) (x n) (D n) ≤ _
  exact hcomp.trans (add_le_add hout le_rfl)

/-! ### 3. Round-hybrid sum and uniform coin-sampled hop transfers -/

/-- Ideal-world round game driven by environment `env n`. -/
@[expose] noncomputable def composeRoundIdealGame {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (env : (n : ℕ) → PMF (Bool ⊕ RoundChallenge (sc₂ n) (Coins₂ n))) (n : ℕ) : Game :=
  (env n).bind
    (roundGame fun op J q => ProbComp.eval (idealJoint (W₁ n op) J (S₂ n op J) q))

/-- Real-world round game driven by environment `env n`. -/
@[expose] noncomputable def composeRoundRealGame {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (env : (n : ℕ) → PMF (Bool ⊕ RoundChallenge (sc₂ n) (Coins₂ n))) (n : ℕ) : Game :=
  (env n).bind (roundGame fun op J q => (Sub n op).realJoint (W₂ n) J q)

/-- Conditional reduction step helper: transfers an `(OuterWithin, εOuter)` bound on outer
protocol `P` and per-round `(RoundWithin, εRound)` bounds over `composeRoundEnv ... j` to
`Game.IndistinguishableWithin (composeIdealGame ...) (composeRealGame ...)`. -/
theorem compose_indistinguishableWithin_of_roundGame_sum_le
    {OuterResource RoundResource TargetResource : Type*}
    {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n))
    (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (x : (n : ℕ) → (i : Fin (m n)) → In n i)
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n)
      (sc₁ n) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) → Prop)
    (RoundWithin : ℕ → RoundResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (sc₂ n) (Coins₂ n))) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) →
      Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εRound : ℕ → RoundResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin (composeOuterIdealGame f I S₁ x)
      (composeOuterRealGame P W₁ I x) OuterWithin εOuter)
    (hRound : Game.IndistinguishableWithin (composeRoundIdealGame W₁ S₂)
      (composeRoundRealGame W₂ Sub) RoundWithin εRound)
    (mapOuter : ℕ → TargetResource → OuterResource)
    (mapRound : ℕ → TargetResource → ℕ → RoundResource)
    (hwithinOuter : ∀ n r D, TargetWithin n r D → OuterWithin n (mapOuter n r) fun k =>
      composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k))
    (hwithinRound : ∀ n r D, TargetWithin n r D → ∀ j ∈ Finset.range (sc₁ n).oracleRounds,
      RoundWithin n (mapRound n r j) fun k =>
        composeRoundEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) j) :
    Game.IndistinguishableWithin (composeIdealGame P f I S₁ S₂ x)
      (composeRealGame P W₂ Sub I x) TargetWithin
      (fun n r => εOuter n (mapOuter n r) +
        ∑ j ∈ Finset.range (sc₁ n).oracleRounds, εRound n (mapRound n r j)) := by
  intro n r D hD
  have hcomp := semiHonestAdvantage_compose_le_sum_roundGame (P n) (W₁ n) (W₂ n) (Sub n) (S₂ n)
    (I n) (x n) (D n) (f n) (S₁ n)
  have hout := hOuter n (mapOuter n r)
    (fun k => composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) (hwithinOuter n r D hD)
  have hsum : (∑ j ∈ Finset.range (sc₁ n).oracleRounds, Game.advantage _ _) ≤
      ∑ j ∈ Finset.range (sc₁ n).oracleRounds, εRound n (mapRound n r j) :=
    Finset.sum_le_sum fun j hj =>
      hRound n (mapRound n r j)
        (fun k => composeRoundEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) j)
        (hwithinRound n r D hD j hj)
  change semiHonestAdvantage ((P n).compose (Sub n)) (W₂ n) (f n) (I n)
    (composeSim (P n) (S₁ n (I n)) (S₂ n)) (x n) (D n) ≤ _
  exact hcomp.trans (add_le_add hout hsum)

/-- Coin-sampled uniform-hop environment picking `j ← sampleBinaryNat L` and running
`composeRoundEnv ... j`. -/
@[expose] noncomputable def composeUniformHopEnv {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (P : Protocol m spec₁ sc₁ In Coins₁ Out) (W₁ : MultiOracleWorld spec₁)
    (W₂ : MultiOracleWorld spec₂)
    (Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op))
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (I : Finset (Fin m)) (x : (i : Fin m) → In i)
    (D : ((i : I) → PartyView In (Schedule.ComposedCoins Coins₂ Coins₁ sc₁)
      (Schedule.compose sc₂ sc₁) i) × ((i : Fin m) → Out i) → ProbComp Bool)
    (L : ℕ) : PMF (Bool ⊕ RoundChallenge sc₂ Coins₂) :=
  (ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun j =>
    composeRoundEnv P W₁ W₂ Sub S₂ I x D j

/-- Conditional reduction step helper: transfers an `(OuterWithin, εOuter)` bound on outer
protocol `P` and a single `(HopWithin, εHop)` bound on `composeUniformHopEnv` (drawing `L n` fair
coins with `(sc₁ n).oracleRounds ≤ 2 ^ L n`) to `Game.IndistinguishableWithin` security of
`(P n).compose (Sub n)` with `2 ^ L n * εHop`. -/
theorem compose_indistinguishableWithin_of_uniformHop_le
    {OuterResource HopResource TargetResource : Type*}
    {m : ℕ → ℕ} {spec₁ spec₂ : ℕ → MultiOracleSpec}
    {sc₁ : (n : ℕ) → Schedule (m n) (spec₁ n)}
    {sc₂ : (n : ℕ) → (op : (spec₁ n).Op) → Schedule ((spec₁ n).arity op) (spec₂ n)}
    {In Coins₁ Out : (n : ℕ) → Fin (m n) → Type}
    {Coins₂ : (n : ℕ) → (op : (spec₁ n).Op) → Fin ((spec₁ n).arity op) → Type}
    (P : (n : ℕ) → Protocol (m n) (spec₁ n) (sc₁ n) (In n) (Coins₁ n) (Out n))
    (W₁ : (n : ℕ) → MultiOracleWorld (spec₁ n))
    (W₂ : (n : ℕ) → MultiOracleWorld (spec₂ n))
    (f : (n : ℕ) → Functionality (m n) (In n) (Out n))
    (I : (n : ℕ) → Finset (Fin (m n)))
    (S₁ : (n : ℕ) → (J : Finset (Fin (m n))) →
      CoalitionSimulator (sc₁ n) (In n) (Coins₁ n) (Out n) J)
    (Sub : (n : ℕ) → (op : (spec₁ n).Op) →
      Protocol ((spec₁ n).arity op) (spec₂ n) (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op)
        ((spec₁ n).Answer op))
    (S₂ : (n : ℕ) → (op : (spec₁ n).Op) → (J : Finset (Fin ((spec₁ n).arity op))) →
      CoalitionSimulator (sc₂ n op) ((spec₁ n).Query op) (Coins₂ n op) ((spec₁ n).Answer op) J)
    (x : (n : ℕ) → (i : Fin (m n)) → In n i) (L : ℕ → ℕ)
    (hL : ∀ n, (sc₁ n).oracleRounds ≤ 2 ^ L n)
    (OuterWithin : ℕ → OuterResource → ((n : ℕ) → ((i : I n) → PartyView (In n) (Coins₁ n)
      (sc₁ n) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) → Prop)
    (HopWithin : ℕ → HopResource →
      ((n : ℕ) → PMF (Bool ⊕ RoundChallenge (sc₂ n) (Coins₂ n))) → Prop)
    (TargetWithin : ℕ → TargetResource → ((n : ℕ) → ((i : I n) → PartyView (In n)
        (Schedule.ComposedCoins (Coins₂ n) (Coins₁ n) (sc₁ n))
        (Schedule.compose (sc₂ n) (sc₁ n)) i) × ((i : Fin (m n)) → Out n i) → ProbComp Bool) →
      Prop)
    (εOuter : ℕ → OuterResource → ℝ≥0) (εHop : ℕ → HopResource → ℝ≥0)
    (hOuter : Game.IndistinguishableWithin (composeOuterIdealGame f I S₁ x)
      (composeOuterRealGame P W₁ I x) OuterWithin εOuter)
    (hHop : Game.IndistinguishableWithin (composeRoundIdealGame W₁ S₂)
      (composeRoundRealGame W₂ Sub) HopWithin εHop)
    (mapOuter : ℕ → TargetResource → OuterResource) (mapHop : ℕ → TargetResource → HopResource)
    (hwithinOuter : ∀ n r D, TargetWithin n r D → OuterWithin n (mapOuter n r) fun k =>
      composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k))
    (hwithinHop : ∀ n r D, TargetWithin n r D → HopWithin n (mapHop n r) fun k =>
      composeUniformHopEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) (L k)) :
    Game.IndistinguishableWithin (composeIdealGame P f I S₁ S₂ x)
      (composeRealGame P W₂ Sub I x) TargetWithin
      (fun n r => εOuter n (mapOuter n r) + (2 : ℝ≥0) ^ L n * εHop n (mapHop n r)) := by
  intro n r D hD
  have hmul := advantage_bind_compose_le_add_mul_roundGame (PMF.pure (Sum.inr ()))
    (fun (_ : Unit) => P n) (fun _ => W₁ n) (fun _ => W₂ n) (fun _ => f n) (fun _ => S₁ n)
    (fun _ => Sub n) (fun _ => S₂ n) (fun _ => I n) (fun _ => x n) (fun _ => D n)
    (sc₁ n).oracleRounds (L n) (fun _ => le_rfl) (hL n)
  simp only [PMF.pure_bind, Sum.elim_inr] at hmul
  have hout := hOuter n (mapOuter n r)
    (fun k => composeDistinguisher (P k) (S₂ k) (I k) (x k) (D k)) (hwithinOuter n r D hD)
  have hhop := hHop n (mapHop n r)
    (fun k => composeUniformHopEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) (L k))
    (hwithinHop n r D hD)
  have hhop_eq :
      ((ProbComp.eval (ProbComp.sampleBinaryNat (L n))).bind fun j =>
        (composeRoundEnv (P n) (W₁ n) (W₂ n) (Sub n) (S₂ n) (I n) (x n) (D n) j).bind
          (roundGame fun op J q => ProbComp.eval (idealJoint (W₁ n op) J (S₂ n op J) q))) =
      composeRoundIdealGame W₁ S₂
        (fun k => composeUniformHopEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) (L k))
        n := by
    simp [composeRoundIdealGame, composeUniformHopEnv, PMF.bind_bind]
  have hhop_eq2 :
      ((ProbComp.eval (ProbComp.sampleBinaryNat (L n))).bind fun j =>
        (composeRoundEnv (P n) (W₁ n) (W₂ n) (Sub n) (S₂ n) (I n) (x n) (D n) j).bind
          (roundGame fun op J q => (Sub n op).realJoint (W₂ n) J q)) =
      composeRoundRealGame W₂ Sub
        (fun k => composeUniformHopEnv (P k) (W₁ k) (W₂ k) (Sub k) (S₂ k) (I k) (x k) (D k) (L k))
        n := by
    simp [composeRoundRealGame, composeUniformHopEnv, PMF.bind_bind]
  rw [hhop_eq, hhop_eq2] at hmul
  change Game.advantage
    (ProbComp.eval (idealJoint (f n) (I n) (composeSim (P n) (S₁ n (I n)) (S₂ n)) (x n) >>=
      D n))
    (((P n).compose (Sub n)).realJoint (W₂ n) (I n) (x n) |>.bind fun r =>
      ProbComp.eval (D n r)) ≤ _
  rw [← ProbComp.eval_bind, ← ProbComp.eval_bind] at hmul
  exact hmul.trans (add_le_add hout (mul_le_mul' le_rfl hhop))

/-! ### 4. Tightness of `semiHonestAdvantage_compose_le_sum_roundGame` (`1 / 2 ^ L` per term) -/

/-- Single-party `Bool`-query / `Bool`-answer oracle spec for `tightOuter`. -/
@[expose, reducible] def tightSpec : MultiOracleSpec where
  Op := Unit
  arity _ := 1
  Query _ _ := Bool
  Answer _ _ := Bool

/-- Ideal world returning `false` on every `tightSpec` query. -/
@[expose] def tightWorld : MultiOracleWorld tightSpec :=
  fun _ _ => pure (fun _ => false)

/-- Subprotocol returning party `0`'s query bit in its output (`0` oracle rounds, `Unit` coins). -/
@[expose] def tightSub :
    Protocol 1 noOracleSpec [] (fun _ => Bool) (fun _ => Unit) (fun _ => Bool) where
  sampleCoins _ := pure ()
  steps := Steps.done fun _ st => st.1

/-- Simulator for `tightSub` outputting dummy views `(x 0, (), ())`. -/
@[expose] def tightSubSim (J : Finset (Fin 1)) :
    CoalitionSimulator ([] : Schedule 1 noOracleSpec) (fun _ => Bool) (fun _ => Unit)
      (fun _ => Bool) J :=
  fun q _ => pure fun s => ⟨q s, (), ()⟩

/-- `r`-round schedule calling `tightSpec` sequentially. -/
@[expose, reducible] def tightSchedule : ℕ → Schedule 1 tightSpec
  | 0 => []
  | r + 1 => .oracle () (Function.Embedding.refl (Fin 1)) :: tightSchedule r

/-- `k` sequential `tightSpec` rounds checking whether `coin st = r₀ + j` for `j < k` and OR-ing
oracle answers into `acc st`. -/
@[expose] def tightSteps (r₀ : ℕ) : (k : ℕ) → {State : Fin 1 → Type} →
    (State 0 → ℕ) → (State 0 → Bool) → Steps State (fun _ => Bool) (tightSchedule k)
  | 0, _, _, acc => .done fun i st => acc (Fin.eq_zero i ▸ st)
  | k + 1, _, coin, acc =>
    Steps.oracle (spec := tightSpec) (op := ()) (parties := Function.Embedding.refl (Fin 1))
      (fun s st => decide (coin (Fin.eq_zero s ▸ st) = r₀))
      (tightSteps (r₀ + 1) k (fun p => coin p.1) (fun p => acc p.1 || p.2 0 rfl))

/-- `2 ^ L - 1`-round outer protocol sampling `c ← sampleBinaryNat L`, testing `c = j + 1` in
oracle round `j`, and accumulating `c = 0` with all round answers. -/
@[expose] noncomputable def tightOuter (L : ℕ) :
    Protocol 1 tightSpec (tightSchedule (2 ^ L - 1)) (fun _ => Unit) (fun _ => ℕ)
      (fun _ => Bool) where
  sampleCoins _ := ProbComp.sampleBinaryNat L
  steps := tightSteps 1 (2 ^ L - 1) (fun st => st.2) (fun st => decide (st.2 = 0))

/-- Outer ideal functionality always returning `false`. -/
@[expose] def tightOuterFunc : Functionality 1 (fun _ => Unit) (fun _ => Bool) :=
  fun _ => pure fun _ => false

/-- All-`false` transcript matching `tightSchedule r` under `tightWorld`. -/
@[expose] def tightFalseReceived : (r : ℕ) → (i : Fin 1) → (tightSchedule r).Received i
  | 0, _ => ()
  | r + 1, i => (fun _ _ => false, tightFalseReceived r i)

/-- Outer simulator sampling `c ← sampleBinaryNat L` with all-`false` oracle answers. -/
@[expose] noncomputable def tightOuterSim (L : ℕ) :
    CoalitionSimulator (tightSchedule (2 ^ L - 1)) (fun _ => Unit) (fun _ => ℕ)
      (fun _ => Bool) ({0} : Finset (Fin 1)) :=
  fun _ _ => do
    let c ← ProbComp.sampleBinaryNat L
    return fun i => ⟨(), c, tightFalseReceived (2 ^ L - 1) i.val⟩

/-- Output-inspecting distinguisher returning party `0`'s output bit. -/
@[expose] def tightDist {Coins : Fin 1 → Type} {sc : Schedule 1 noOracleSpec} :
    ((i : ({0} : Finset (Fin 1))) → PartyView (fun _ => Unit) Coins sc i) ×
      ((i : Fin 1) → Bool) → ProbComp Bool :=
  fun res => pure (res.2 0)

private theorem eval_pi_fin1 {α : Type} (comp : ProbComp α) :
    ProbComp.eval (OracleComp.pi fun _ : Fin 1 => comp) =
      (ProbComp.eval comp).map (fun a (_ : Fin 1) => a) := by
  simp only [OracleComp.pi, ProbComp.eval_bind, ProbComp.eval_pure, map_pure]
  change _ = (ProbComp.eval comp).bind fun a => PMF.pure (fun (_ : Fin 1) => a)
  refine congrArg _ (funext fun a => congrArg PMF.pure (funext fun i => ?_))
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rfl

private theorem schedule_oracleRounds_tight (r : ℕ) :
    (tightSchedule r).oracleRounds = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [Schedule.oracleRounds, ih]

private theorem tightSub_realJoint_pure (J : Finset (Fin 1)) (q : (i : Fin 1) → Bool) :
    tightSub.realJoint noOracleWorld J q =
      PMF.pure (fun s : J => ⟨q s.val, (), ()⟩, q) := by
  rw [Protocol.realJoint, Protocol.evalWith_eq]
  have hpi :
      ProbComp.eval (OracleComp.pi tightSub.sampleCoins) = PMF.pure (fun _ : Fin 1 => ()) := by
    rw [show tightSub.sampleCoins = fun _ : Fin 1 => pure () from rfl, eval_pi_fin1,
      ProbComp.eval_pure]
    exact PMF.pure_bind _ _
  rw [hpi, PMF.pure_bind, show tightSub.steps = Steps.done fun i st => st.1 from rfl,
    Steps.evalWith_done, PMF.map_comp, Function.comp_def]
  change (PMF.pure _).bind (fun p => PMF.pure _) = _
  rw [PMF.pure_bind]
  refine congrArg PMF.pure (Prod.ext (funext fun _ => rfl) (funext fun i => ?_))
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rfl

private theorem eval_tightSteps_ideal (r₀ k : ℕ) {State : Fin 1 → Type} (coin : State 0 → ℕ)
    (acc : State 0 → Bool) (st : (i : Fin 1) → State i) :
    ((tightSteps r₀ k coin acc).evalWith tightWorld st).map
        (fun recv => (tightSteps r₀ k coin acc).outputAt 0 (st 0) (recv 0)) =
      PMF.pure (acc (st 0)) := by
  induction k generalizing r₀ State with
  | zero =>
    simp [tightSteps, Steps.outputAt, Steps.evalWith_done]
  | succ k ih =>
    simp only [tightSteps, Steps.evalWith_oracle, tightWorld, ProbComp.eval_pure, PMF.pure_bind,
      PMF.map_comp, Function.comp_def, Steps.outputAt]
    convert ih (r₀ + 1) _ _
      (fun i => (st i, Round.deliverOracle (spec := tightSpec) (op := ())
        (Function.Embedding.refl (Fin 1)) (fun _ => false) i))
      using 2
    simp [Round.deliverOracle]

private theorem tightQuery_eq {State : Fin 1 → Type} (coin : State 0 → ℕ)
    (st : (i : Fin 1) → State i) (r₀ : ℕ) :
    (fun s : Fin 1 =>
      decide (coin (Fin.eq_zero s ▸ st ((Function.Embedding.refl (Fin 1)) s)) = r₀)) =
    fun _ : Fin 1 => decide (coin (st 0) = r₀) := by
  funext s
  have hs : s = 0 := Fin.eq_zero s
  subst hs
  rfl

private theorem eval_tightSteps_composed (r₀ k : ℕ) {State : Fin 1 → Type} (coin : State 0 → ℕ)
    (acc : State 0 → Bool) (st : (i : Fin 1) → State i) :
    (kernelRun (fun _ J q => tightSub.realJoint noOracleWorld J q) {0}
        (tightSteps r₀ k coin acc) st).map (fun res => res.2 0) =
      PMF.pure (acc (st 0) || decide (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + k)) := by
  induction k generalizing r₀ State with
  | zero =>
    simp only [tightSteps, kernelRun, Nat.add_zero]
    have hf : ¬ (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀) := by omega
    simp [hf]
  | succ k ih =>
    rw [tightSteps, kernelRun_oracle, PMF.map_bind, tightSub_realJoint_pure, PMF.pure_bind]
    have hst := ih (r₀ + 1)
      (fun (p : State 0 × (Round.oracle (spec := tightSpec) ()
        (Function.Embedding.refl (Fin 1))).Received 0) => coin p.1)
      (fun (p : State 0 × (Round.oracle (spec := tightSpec) ()
        (Function.Embedding.refl (Fin 1))).Received 0) => acc p.1 || p.2 0 rfl)
      (fun i => (st i, Round.deliverOracle (spec := tightSpec) (op := ())
        (Function.Embedding.refl (Fin 1)) (fun _ => decide (coin (st 0) = r₀)) i))
    rw [tightQuery_eq, PMF.map_comp, Function.comp_def]
    simp only [Round.deliverOracle] at hst ⊢
    rw [hst]
    refine congrArg PMF.pure ?_
    by_cases hc0 : acc (st 0) = true
    · simp [hc0]
    · by_cases h1 : coin (st 0) = r₀
      · have hlt : r₀ < r₀ + (k + 1) := by omega
        simp [hc0, h1, hlt]
      · by_cases h2 : r₀ + 1 ≤ coin (st 0) ∧ coin (st 0) < r₀ + 1 + k
        · have hle : r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + (k + 1) := by omega
          simp [hc0, h2, hle]
        · have hnot : ¬ (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + (k + 1)) := by omega
          rw [decide_eq_false h1, decide_eq_false h2, decide_eq_false hnot]
          simp [hc0]

private theorem idealJoint_tightWorld_pure (J : Finset (Fin 1)) (q : (i : Fin 1) → Bool) :
    ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q) =
      PMF.pure (fun s : J => ⟨q s.val, (), ()⟩, fun _ => false) := by
  simp [idealJoint, tightWorld, tightSubSim, bind_pure_comp]

private theorem eval_tightSteps_kernelRun_ideal (r₀ k : ℕ) {State : Fin 1 → Type}
    (coin : State 0 → ℕ) (acc : State 0 → Bool) (st : (i : Fin 1) → State i) :
    (kernelRun (fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q))
        {0} (tightSteps r₀ k coin acc) st).map (fun res => res.2 0) =
      PMF.pure (acc (st 0)) := by
  induction k generalizing r₀ State with
  | zero => simp [tightSteps, kernelRun]
  | succ k ih =>
    rw [tightSteps, kernelRun_oracle, PMF.map_bind, idealJoint_tightWorld_pure, PMF.pure_bind,
      PMF.map_comp, Function.comp_def]
    convert ih (r₀ + 1)
      (fun p : State 0 × (Round.oracle (spec := tightSpec) ()
        (Function.Embedding.refl (Fin 1))).Received 0 => coin p.1)
      (fun p : State 0 × (Round.oracle (spec := tightSpec) ()
        (Function.Embedding.refl (Fin 1))).Received 0 => acc p.1 || p.2 0 rfl)
      (fun i => (st i, Round.deliverOracle (spec := tightSpec) (op := ())
        (Function.Embedding.refl (Fin 1)) (fun _ => false) i))
      using 2
    simp [Round.deliverOracle]

private theorem roundEnv_tightSteps_eq (r₀ k j : ℕ) {State : Fin 1 → Type}
    (coin : State 0 → ℕ) (acc : State 0 → Bool) (st : (i : Fin 1) → State i)
    (D : ((i : ({0} : Finset (Fin 1))) → Schedule.SubCoins (fun _ _ => Unit) (tightSchedule k)
        i.val × Schedule.Received (Schedule.compose (fun _ => []) (tightSchedule k)) i.val) ×
      ((i : Fin 1) → Bool) → ProbComp Bool)
    (hD : ∀ v y, D (v, y) = pure (y 0)) :
    (roundEnv tightWorld (fun _ => tightSubSim) (fun _ J q => tightSub.realJoint noOracleWorld J q)
        {0} (tightSteps r₀ k coin acc) j st D).bind
      (roundGame fun _ J q =>
        ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)) =
      PMF.pure (acc (st 0) || decide (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + min j k)) := by
  induction k generalizing r₀ j State with
  | zero =>
    simp only [tightSteps, roundEnv, roundGame, PMF.bind_map, Function.comp_def, Sum.elim_inl,
      hD, ProbComp.eval_pure, PMF.bind_pure, Nat.min_zero, Nat.add_zero]
    have hf : ¬ (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀) := by omega
    simp [hf]
  | succ k ih =>
    cases j with
    | zero =>
      rw [roundEnv_zero_bind_roundGame]
      have hbind :
          (kernelRun (fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J
            (tightSubSim J) q)) {0} (tightSteps r₀ (k + 1) coin acc) st).bind
              (fun res => ProbComp.eval (D res)) =
            (kernelRun (fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J
              (tightSubSim J) q)) {0} (tightSteps r₀ (k + 1) coin acc) st).map
                (fun res => res.2 0) := by
        change _ = (kernelRun (fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J
          (tightSubSim J) q)) {0} (tightSteps r₀ (k + 1) coin acc) st).bind
            fun res => PMF.pure (res.2 0)
        refine congrArg _ (funext fun res => ?_)
        rw [hD, ProbComp.eval_pure]
      rw [hbind, eval_tightSteps_kernelRun_ideal]
      have hf : ¬ (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀) := by omega
      simp [hf]
    | succ j =>
      rw [tightSteps, roundEnv, PMF.bind_bind, tightSub_realJoint_pure, PMF.pure_bind,
        tightQuery_eq, ih (r₀ + 1) j _ _ _ _ (fun _ _ => hD _ _)]
      have hmin : min (j + 1) (k + 1) = min j k + 1 := by omega
      simp only [Round.deliverOracle, hmin]
      refine congrArg PMF.pure ?_
      by_cases hc0 : acc (st 0) = true
      · simp [hc0]
      · by_cases h1 : coin (st 0) = r₀
        · have hlt : r₀ < r₀ + (min j k + 1) := by omega
          simp [hc0, h1, hlt]
        · by_cases h2 : r₀ + 1 ≤ coin (st 0) ∧ coin (st 0) < r₀ + 1 + min j k
          · have hle : r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + (min j k + 1) := by omega
            simp [hc0, h2, hle]
          · have hnot : ¬ (r₀ ≤ coin (st 0) ∧ coin (st 0) < r₀ + (min j k + 1)) := by omega
            simp only [hc0, h1, h2, hnot, Bool.false_or, decide_false]

private theorem eval_sampleBinaryNat_point (L c : ℕ) (hc : c < 2 ^ L) :
    (ProbComp.eval (ProbComp.sampleBinaryNat L)) c = (2 ^ L : ℝ≥0∞)⁻¹ := by
  rw [ProbComp.eval_sampleBinaryNat, PMF.map_apply,
    tsum_eq_single ⟨c, hc⟩ (fun x hx => by
      simp only [ite_eq_right_iff]
      intro heq
      exact absurd (Fin.ext heq.symm) hx)]
  simp [Fintype.card_fin]

private theorem bind_decide_le_succ_succProbability (L j : ℕ) (hj : j + 1 < 2 ^ L) :
    Game.succProbability ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
        PMF.pure (decide (c ≤ j + 1))) =
      Game.succProbability ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
        PMF.pure (decide (c ≤ j))) + (2 ^ L : ℝ≥0)⁻¹ := by
  have hmass :
      ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
          PMF.pure (decide (c ≤ j + 1))) true =
        ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
          PMF.pure (decide (c ≤ j))) true +
          (ProbComp.eval (ProbComp.sampleBinaryNat L)) (j + 1) := by
    simp only [PMF.bind_apply, PMF.pure_apply, mul_ite, mul_one, mul_zero]
    have hpt :
        (ProbComp.eval (ProbComp.sampleBinaryNat L)) (j + 1) =
          ∑' c, if c = j + 1 then (ProbComp.eval (ProbComp.sampleBinaryNat L)) c else 0 := by
      rw [tsum_eq_single (j + 1) fun c hc => by simp [hc]]
      simp
    rw [hpt, ← tsum_add]
    refine tsum_congr fun c => ?_
    by_cases h1 : c ≤ j
    · have hle : c ≤ j + 1 := by omega
      have hne : c ≠ j + 1 := by omega
      simp [h1, hle, hne]
    · by_cases h2 : c = j + 1
      · simp [h2]
      · have hnot : ¬ c ≤ j + 1 := by omega
        simp [h1, h2, hnot]
  rw [Game.succProbability, Game.succProbability, hmass, eval_sampleBinaryNat_point L (j + 1) hj,
    ENNReal.toNNReal_add (PMF.apply_ne_top _ true) (by simp)]
  simp only [ENNReal.toNNReal_inv, ENNReal.toNNReal_pow, ENNReal.toNNReal_ofNat]

private theorem tightOuter_composed_realJoint_step (L c : ℕ) (hL : 1 ≤ L) (hc : c < 2 ^ L) :
    ((kernelRun (fun _ J q => tightSub.realJoint noOracleWorld J q) {0}
        (tightOuter L).steps (fun _ => ((), c))).map fun res =>
          (fun i : ({0} : Finset (Fin 1)) =>
            (⟨(), (c, (res.1 i).1), (res.1 i).2⟩ :
              PartyView (fun _ => Unit)
                (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ)
                  (tightSchedule (2 ^ L - 1)))
                (Schedule.compose (fun _ => []) (tightSchedule (2 ^ L - 1))) i.val),
            res.2)).bind (fun r => ProbComp.eval (tightDist r)) = PMF.pure true := by
  have hmap :
      ((kernelRun (fun _ J q => tightSub.realJoint noOracleWorld J q) {0}
          (tightOuter L).steps (fun _ => ((), c))).map fun res =>
            (fun i : ({0} : Finset (Fin 1)) =>
              (⟨(), (c, (res.1 i).1), (res.1 i).2⟩ :
                PartyView (fun _ => Unit)
                  (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ)
                    (tightSchedule (2 ^ L - 1)))
                  (Schedule.compose (fun _ => []) (tightSchedule (2 ^ L - 1))) i.val),
              res.2)).bind (fun r => ProbComp.eval (tightDist r)) =
        (kernelRun (fun _ J q => tightSub.realJoint noOracleWorld J q) {0}
          (tightOuter L).steps (fun _ => ((), c))).map fun res => res.2 0 := by
    rw [PMF.bind_map]
    change (kernelRun _ _ _ _).bind _ = (kernelRun _ _ _ _).bind _
    refine congrArg _ (funext fun res => ?_)
    simp [tightDist]
  rw [hmap, tightOuter, eval_tightSteps_composed]
  have hsub : 1 + (2 ^ L - 1) = 2 ^ L := by
    have hp : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
    omega
  refine congrArg PMF.pure ?_
  dsimp only
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

private theorem tightOuter_composed_realJoint_eq_true (L : ℕ) (hL : 1 ≤ L) :
    (((tightOuter L).compose fun _ => tightSub).realJoint noOracleWorld ({0} : Finset (Fin 1))
        (fun _ => ())).bind (fun r => ProbComp.eval (tightDist r)) = PMF.pure true := by
  rw [Protocol.realJoint_compose_eq_kernelRun,
    show (tightOuter L).sampleCoins = fun _ : Fin 1 => ProbComp.sampleBinaryNat L from rfl,
    eval_pi_fin1, PMF.bind_map, Function.comp_def, PMF.bind_bind]
  have hcoins :
      ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
          ((kernelRun (fun _ J q => tightSub.realJoint noOracleWorld J q) {0}
            (tightOuter L).steps (fun _ => ((), c))).map fun res =>
              (fun i : ({0} : Finset (Fin 1)) =>
                (⟨(), (c, (res.1 i).1), (res.1 i).2⟩ :
                  PartyView (fun _ => Unit)
                    (Schedule.ComposedCoins (fun _ _ => Unit) (fun _ => ℕ)
                      (tightSchedule (2 ^ L - 1)))
                    (Schedule.compose (fun _ => []) (tightSchedule (2 ^ L - 1))) i.val),
                res.2)).bind (fun r => ProbComp.eval (tightDist r))) =
        (ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun _ => PMF.pure true := by
    refine PMF.ext fun b => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun c => ?_
    by_cases hc : c < 2 ^ L
    · rw [← PMF.bind_apply, tightOuter_composed_realJoint_step L c hL hc]
    · have hz : (ProbComp.eval (ProbComp.sampleBinaryNat L)) c = 0 := by
        by_contra hne
        exact hc ((ProbComp.mem_support_sampleBinaryNat_iff L c).mp hne)
      simp [hz]
  rw [hcoins, PMF.bind_const]

/-- Exact composed advantage for `(tightOuter L).compose fun _ => tightSub`: equals `1` for every
`L ≥ 1`. -/
theorem semiHonestAdvantage_tightOuter_compose_eq_one (L : ℕ) (hL : 1 ≤ L) :
    semiHonestAdvantage ((tightOuter L).compose fun _ => tightSub) noOracleWorld tightOuterFunc
      ({0} : Finset (Fin 1)) (composeSim (tightOuter L) (tightOuterSim L) fun _ => tightSubSim)
      (fun _ => ()) tightDist = 1 := by
  have hideal :
      ProbComp.eval (idealJoint tightOuterFunc ({0} : Finset (Fin 1))
        (composeSim (tightOuter L) (tightOuterSim L) fun _ => tightSubSim) (fun _ => ()) >>=
          tightDist) = PMF.pure false := by
    simp only [idealJoint, tightOuterFunc, composeSim, tightDist, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.bind_const]
  rw [semiHonestAdvantage, hideal, tightOuter_composed_realJoint_eq_true L hL,
    Game.advantage_pure_false_left, Game.succProbability, PMF.pure_apply]
  simp

/-- Exact outer advantage of `tightOuter L` in `tightWorld` against `composeDistinguisher`:
equals `(2 ^ L : ℝ≥0)⁻¹`. -/
theorem semiHonestAdvantage_tightOuter_eq (L : ℕ) :
    semiHonestAdvantage (tightOuter L) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
      (tightOuterSim L) (fun _ => ())
      (composeDistinguisher (tightOuter L) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
        (fun _ => ()) tightDist) = (2 ^ L : ℝ≥0)⁻¹ := by
  have hideal :
      ProbComp.eval (idealJoint tightOuterFunc ({0} : Finset (Fin 1)) (tightOuterSim L)
        (fun _ => ()) >>= composeDistinguisher (tightOuter L) (fun _ => tightSubSim)
        ({0} : Finset (Fin 1)) (fun _ => ()) tightDist) = PMF.pure false := by
    simp only [idealJoint, tightOuterFunc, composeDistinguisher, tightDist, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_bind, PMF.bind_const]
  have hreal :
      ((tightOuter L).realJoint tightWorld ({0} : Finset (Fin 1)) (fun _ => ())).bind
          (fun r => ProbComp.eval (composeDistinguisher (tightOuter L) (fun _ => tightSubSim)
            ({0} : Finset (Fin 1)) (fun _ => ()) tightDist r)) =
        (ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c => PMF.pure (decide (c = 0)) := by
    rw [Protocol.realJoint, Protocol.evalWith_eq, PMF.bind_map, Function.comp_def, PMF.bind_bind]
    rw [show (tightOuter L).sampleCoins = fun _ : Fin 1 => ProbComp.sampleBinaryNat L from rfl,
      eval_pi_fin1, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun c => ?_)
    rw [PMF.bind_map, Function.comp_def]
    have hstep := eval_tightSteps_ideal 1 (2 ^ L - 1) (fun st => st.2)
      (fun st => decide (st.2 = 0)) (fun i => ((), c))
    have hmap :
        ((tightOuter L).steps.evalWith tightWorld (fun i => ((), c))).bind
          (fun recv => ProbComp.eval (composeDistinguisher (tightOuter L) (fun _ => tightSubSim)
            ({0} : Finset (Fin 1)) (fun _ => ()) tightDist
            (fun i => ⟨(), c, recv i.val⟩, fun i => (tightOuter L).outputOfView i
              ⟨(), c, recv i⟩))) =
        ((tightOuter L).steps.evalWith tightWorld (fun i => ((), c))).map
          (fun recv => (tightOuter L).steps.outputAt 0 ((), c) (recv 0)) := by
      change _ = ((tightOuter L).steps.evalWith tightWorld (fun i => ((), c))).bind fun recv =>
        PMF.pure ((tightOuter L).steps.outputAt 0 ((), c) (recv 0))
      refine congrArg _ (funext fun recv => ?_)
      simp only [composeDistinguisher, tightDist, Protocol.outputOfView, ProbComp.eval_bind,
        ProbComp.eval_pure]
      exact PMF.bind_const _ _
    exact hmap.trans hstep
  rw [semiHonestAdvantage, hideal, hreal, Game.advantage_pure_false_left, Game.succProbability,
    PMF.bind_apply]
  simp only [PMF.pure_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single 0 (fun c hc => by simp [hc]),
    eval_sampleBinaryNat_point L 0 (Nat.two_pow_pos L)]
  simp only [decide_true, ↓reduceIte, ENNReal.toNNReal_inv, ENNReal.toNNReal_pow,
    ENNReal.toNNReal_ofNat]

/-- Exact round-hybrid advantage at hop `j < 2 ^ L - 1` for `tightOuter L`: equals
`(2 ^ L : ℝ≥0)⁻¹`. -/
theorem tightRoundGame_advantage_eq (L j : ℕ) (hj : j < 2 ^ L - 1) :
    Game.advantage
      ((composeRoundEnv (tightOuter L) tightWorld noOracleWorld (fun _ => tightSub)
          (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
        (roundGame fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
      ((composeRoundEnv (tightOuter L) tightWorld noOracleWorld (fun _ => tightSub)
          (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
        (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) = (2 ^ L : ℝ≥0)⁻¹ := by
  have heq_j (j' : ℕ) (hj' : j' ≤ 2 ^ L - 1) :
      ((composeRoundEnv (tightOuter L) tightWorld noOracleWorld (fun _ => tightSub)
          (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j').bind
        (roundGame fun _ J q => ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q))) =
      (ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
        PMF.pure (decide (c ≤ j')) := by
    rw [composeRoundEnv,
      show (tightOuter L).sampleCoins = fun _ : Fin 1 => ProbComp.sampleBinaryNat L from rfl,
      eval_pi_fin1, PMF.bind_map, Function.comp_def, PMF.bind_bind]
    refine congrArg _ (funext fun c => ?_)
    rw [tightOuter, roundEnv_tightSteps_eq 1 (2 ^ L - 1) j' (fun st => st.2)
      (fun st => decide (st.2 = 0)) (fun i => ((), c)) _ (fun _ _ => by simp [tightDist])]
    refine congrArg PMF.pure ?_
    have hmin : min j' (2 ^ L - 1) = j' := Nat.min_eq_left hj'
    rw [hmin]
    by_cases h0 : c = 0
    · simp [h0]
    · by_cases hle : c ≤ j'
      · have hband : 1 ≤ c ∧ c < 1 + j' := by omega
        simp [h0, hle, hband]
      · have hnot : ¬ (1 ≤ c ∧ c < 1 + j') := by omega
        simp [h0, hle, hnot]
  rw [← composeRoundEnv_succ_bind_roundGame, heq_j j (Nat.le_of_lt hj),
    heq_j (j + 1) (by omega), Game.advantage, NNReal.nndist_eq,
    bind_decide_le_succ_succProbability L j (by omega)]
  have hzero :
      Game.succProbability ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
          PMF.pure (decide (c ≤ j))) -
        (Game.succProbability ((ProbComp.eval (ProbComp.sampleBinaryNat L)).bind fun c =>
            PMF.pure (decide (c ≤ j))) + (2 ^ L : ℝ≥0)⁻¹) = 0 :=
    tsub_eq_zero_of_le (le_self_add)
  rw [hzero, add_tsub_cancel_left, max_eq_right zero_le]

/-- **Tightness of `semiHonestAdvantage_compose_le_sum_roundGame`**: for every `L ≥ 1`, the outer
term `(2 ^ L : ℝ≥0)⁻¹` and all `2 ^ L - 1` round-hybrid terms `(2 ^ L : ℝ≥0)⁻¹` sum to `1`,
matching `semiHonestAdvantage ((tightOuter L).compose fun _ => tightSub)` identically. -/
theorem tightCompose_equality (L : ℕ) (hL : 1 ≤ L) :
    semiHonestAdvantage (tightOuter L) tightWorld tightOuterFunc ({0} : Finset (Fin 1))
        (tightOuterSim L) (fun _ => ())
        (composeDistinguisher (tightOuter L) (fun _ => tightSubSim) ({0} : Finset (Fin 1))
          (fun _ => ()) tightDist) +
      ∑ j ∈ Finset.range (tightSchedule (2 ^ L - 1)).oracleRounds,
        Game.advantage
          ((composeRoundEnv (tightOuter L) tightWorld noOracleWorld (fun _ => tightSub)
              (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
            (roundGame fun _ J q =>
              ProbComp.eval (idealJoint (tightWorld ()) J (tightSubSim J) q)))
          ((composeRoundEnv (tightOuter L) tightWorld noOracleWorld (fun _ => tightSub)
              (fun _ => tightSubSim) ({0} : Finset (Fin 1)) (fun _ => ()) tightDist j).bind
            (roundGame fun _ J q => tightSub.realJoint noOracleWorld J q)) =
      semiHonestAdvantage ((tightOuter L).compose fun _ => tightSub) noOracleWorld tightOuterFunc
        ({0} : Finset (Fin 1))
        (composeSim (tightOuter L) (tightOuterSim L) fun _ => tightSubSim)
        (fun _ => ()) tightDist := by
  rw [semiHonestAdvantage_tightOuter_eq, semiHonestAdvantage_tightOuter_compose_eq_one L hL,
    schedule_oracleRounds_tight,
    Finset.sum_congr rfl fun j hj => tightRoundGame_advantage_eq L j (Finset.mem_range.mp hj)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hp : (1 : ℝ≥0) ≤ 2 ^ L := by exact_mod_cast Nat.one_le_two_pow
  have hne : (2 ^ L : ℝ≥0) ≠ 0 := by positivity
  calc
    (2 ^ L : ℝ≥0)⁻¹ + ((2 ^ L - 1 : ℕ) : ℝ≥0) * (2 ^ L : ℝ≥0)⁻¹
        = (1 + ((2 ^ L - 1 : ℕ) : ℝ≥0)) * (2 ^ L : ℝ≥0)⁻¹ := by ring
    _ = (2 ^ L : ℝ≥0) * (2 ^ L : ℝ≥0)⁻¹ := by
        congr 1
        have hnat : 1 + (2 ^ L - 1) = 2 ^ L := by
          have := Nat.one_le_two_pow (n := L)
          omega
        exact_mod_cast hnat
    _ = 1 := mul_inv_cancel₀ hne

end Cslib.Crypto.Protocols.MPC
