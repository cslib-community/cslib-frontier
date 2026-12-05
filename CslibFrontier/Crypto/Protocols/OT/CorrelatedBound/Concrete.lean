/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.DealClient
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Protocol
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.Fintype.Perm

/-!
# Concrete Semi-Honest Correlated-Source OT Bounds and Sharpness

Resource-indexed concrete `Game.IndistinguishableWithin` security games, impossibility results,
explicit `1`-ROT tightness, and explicit `2`-ROT distinguishing attacks for two-party protocols
over correlated randomness (`Cslib.Crypto.Protocols.OT.CorrelatedBound.Protocol` and
`CslibFrontier/Crypto/Protocols/OT/CorrelatedBound/DealClient.lean`).

Specifically:

1. **Concrete correlated-setup semi-honest games**: `corrSemiHonestRealGame` and
   `corrSemiHonestIdealGame` package real-vs-ideal coalition distinguishing for
   `MPC.PerfectSemiHonestPrivateProperWithSetup` as `Game.IndistinguishableWithin` bounds
   (`corrSemiHonest_indistinguishableWithin_of_perfect`) and refutations
   (`not_corrSemiHonest_indistinguishableWithin_lt`).
2. **Threshold impossibility at `mutualInfo < k`**: point-mass view testers show that whenever
   `mutualInfo source < k`, no correlated-source `k`-ROT or `k`-chosen-OT protocol can be
   zero-error `Game.IndistinguishableWithin` against every proper coalition under resource classes
   `Within` containing equality-testing distinguishers
   (`not_corrROT_zeroIndistinguishable_of_mutualInfo_lt`,
   `not_corrChosenOT_zeroIndistinguishable_of_mutualInfo_lt`, specialized to `deal211` and
   `deal211Batch`).
3. **Explicit `k = 1` tightness on `deal211`**: `deal211ROTProto` is an explicit 1-round
   plain-channel protocol realizing `rotFunctionality 1` with
   `PerfectSemiHonestPrivateProperWithSetup` over `dealSource deal211`, hence zero
   `Game.IndistinguishableWithin` error under arbitrary `Within`.
4. **Explicit `k = 2` concrete attack on `deal211`**: `deal211LeakTwoROTProto` achieves exact
   `2`-ROT output correctness over `dealSource deal211` while leaking the slot-1 unselected bit;
   `leakTwoROTDistinguisher` attains `Game.advantage = 1 / 2` against every setup simulator `S`,
   refuting any `< 1 / 2` `Game.IndistinguishableWithin` bound for `Within` admitting it.
-/


public section

namespace Cslib.Crypto.Protocols.OT

open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.Protocols.MPC
open scoped ENNReal NNReal

/-! ### Concrete correlated-setup semi-honest security games -/

section SemiHonestGames

/-- Real-world distinguishing game for a correlated-setup two-party protocol `proto n` against
static coalition `I n` on functionality inputs `x n` and distinguisher `D n`. -/
@[expose] noncomputable def corrSemiHonestRealGame {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ) : Game :=
  ((setup n (x n)).bind ((proto n).realJoint noOracleWorld (I n))).bind fun v =>
    ProbComp.eval (D n v)

/-- Ideal-world distinguishing game for functionality `f n` and setup simulator `S n (I n)` against
coalition `I n` on functionality inputs `x n` and distinguisher `D n`. -/
@[expose] noncomputable def corrSemiHonestIdealGame {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec}
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ) : Game :=
  ProbComp.eval (do
    let v ← idealJoint (f n) (I n) (S n (I n)) (x n)
    D n v)

/-- Perfect proper-coalition privacy with a setup gives zero distinguishing advantage between
`corrSemiHonestRealGame` and `corrSemiHonestIdealGame` for every distinguisher. -/
theorem advantage_corrSemiHonest_eq_zero_of_perfect {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (hPriv : ∀ n, PerfectSemiHonestPrivateProperWithSetup (proto n) noOracleWorld (setup n)
      (f n) (S n))
    (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ) :
    Game.advantage (corrSemiHonestRealGame proto setup I x D n)
      (corrSemiHonestIdealGame f S I x D n) = 0 := by
  have heq : corrSemiHonestRealGame proto setup I x D n =
      corrSemiHonestIdealGame f S I x D n := by
    simp only [corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind]
    rw [← hPriv n (I n) (hI n) (x n)]
  rw [heq]
  exact Game.advantage_self _

/-- Perfect proper-coalition privacy with a setup yields a zero-error `Game.IndistinguishableWithin`
guarantee uniformly over any adversary resource predicate `Within`. -/
theorem corrSemiHonest_indistinguishableWithin_of_perfect {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec} {Resource : Type*}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (hPriv : ∀ n, PerfectSemiHonestPrivateProperWithSetup (proto n) noOracleWorld (setup n)
      (f n) (S n))
    (x : ∀ n (i : Fin 2), X n i)
    (Within : ℕ → Resource → (∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame proto setup I x)
      (corrSemiHonestIdealGame f S I x)
      Within (fun _ _ => 0) := by
  intro n _ D _
  exact le_of_eq (advantage_corrSemiHonest_eq_zero_of_perfect
    proto setup f S I hI hPriv x D n)

/-- General concrete refutation: any distinguisher `D` admitted at `(n, r)` whose advantage
strictly exceeds `ε n r` rules out `Game.IndistinguishableWithin` with bound `ε`. -/
theorem not_corrSemiHonest_indistinguishableWithin_lt {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec} {Resource : Type*}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (Within : ℕ → Resource → (∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (D : ∀ m, (((i : I m) → PartyView (In m) (Coins m) (sc m) i.val) ×
      ((i : Fin 2) → Out m i)) → ProbComp Bool)
    (hD : Within n r D)
    (hlt : ε n r < Game.advantage
      (corrSemiHonestRealGame proto setup I x D n)
      (corrSemiHonestIdealGame f S I x D n)) :
    ¬ Game.IndistinguishableWithin
      (corrSemiHonestRealGame proto setup I x)
      (corrSemiHonestIdealGame f S I x) Within ε := by
  intro h
  exact (not_le_of_gt hlt) (h n r D hD)

end SemiHonestGames

/-! ### Impossibility of zero-error concrete OT when `mutualInfo < k` -/

section MutualInfoThreshold

/-- Point-equality distinguisher returning `decide (v = v₀)` (using classical equality). -/
noncomputable def eqViewDistinguisher {α : Type} (v₀ : α) : α → ProbComp Bool :=
  open Classical in fun v => pure (decide (v = v₀))

private theorem pmf_eq_of_advantage_eqViewDistinguisher_zero {α : Type}
    (p q : PMF α)
    (hzero : ∀ v₀ : α, Game.advantage
      (p.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v))
      (q.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v)) = 0) :
    p = q := by
  classical
  ext v₀
  have hev : ∀ (r : PMF α), (r.bind fun v => ProbComp.eval (eqViewDistinguisher v₀ v)) true =
      r v₀ := by
    intro r
    rw [PMF.bind_apply, tsum_eq_single v₀ fun v hv => by simp [eqViewDistinguisher, hv]]
    simp [eqViewDistinguisher]
  have hadv := hzero v₀
  rw [Game.advantage, nndist_eq_zero, Game.succProbability, Game.succProbability] at hadv
  have hnn := (ENNReal.toNNReal_eq_toNNReal_iff' (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)).mp hadv
  simpa only [hev] using hnn

private theorem eq_of_indistinguishable_zero_eqView {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec} {Resource : Type*}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (Within : ℕ → Resource → (∀ n, (((i : I) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) → Prop)
    (hWithin : ∀ v₀, ∃ r D, D 0 = eqViewDistinguisher v₀ ∧ Within 0 r D)
    (hGame : Game.IndistinguishableWithin
      (corrSemiHonestRealGame proto setup (fun _ => I) x)
      (corrSemiHonestIdealGame f S (fun _ => I) x) Within (fun _ _ => 0)) :
    ProbComp.eval (idealJoint (f 0) I (S 0 I) (x 0)) =
      (setup 0 (x 0)).bind ((proto 0).realJoint noOracleWorld I) := by
  symm
  refine pmf_eq_of_advantage_eqViewDistinguisher_zero _ _ fun v₀ => ?_
  obtain ⟨r, D, hD0, hr⟩ := hWithin v₀
  have h0 := hGame 0 r D hr
  rw [nonpos_iff_eq_zero, corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind,
    hD0] at h0
  exact h0

/-- No correlated-source `k`-ROT protocol can satisfy `PerfectSemiHonestPrivateProperWithSetup`
over `source` when `mutualInfo source < k`. -/
theorem not_corrROT_perfect_of_mutualInfo_lt
    {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type}
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins
      (fun _ => Fin k → Bool × Bool))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases A (fun _ => B)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (hlt : mutualInfo source < k) :
    ¬ PerfectSemiHonestPrivateProperWithSetup proto noOracleWorld
      (fun _ => dealSource source) (rotFunctionality k) S :=
  fun h => (not_le_of_gt hlt) (rot_le_mutualInfo proto source S h)

/-- Concrete zero-error game impossibility for `k`-ROT over correlated source `source` when
`mutualInfo source < k`: under any resource class `Within` admitting point-equality view tests,
real and ideal `k`-ROT games cannot both be zero-error indistinguishable for all proper
coalitions. -/
theorem not_corrROT_zeroIndistinguishable_of_mutualInfo_lt
    {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins
      (fun _ => Fin k → Bool × Bool))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases A (fun _ => B)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView (Fin.cases A (fun _ => B)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I ≠ Finset.univ → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀)
    (hlt : mutualInfo source < k) :
    ¬ ∀ I, I ≠ Finset.univ → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource source) (fun _ => I)
        (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) := by
  intro hAll
  refine not_corrROT_perfect_of_mutualInfo_lt proto source S hlt fun I hI x => ?_
  have hx : x = fun _ => () := funext fun _ => rfl
  subst hx
  exact eq_of_indistinguishable_zero_eqView (fun _ => proto) (fun _ _ => dealSource source)
    (fun _ => rotFunctionality k) (fun _ => S) I (fun _ _ => ()) (Within I)
    (fun v₀ => by
      obtain ⟨r, hr⟩ := hWithin I hI v₀
      exact ⟨r, fun _ => eqViewDistinguisher v₀, rfl, hr⟩)
    (hAll I hI)

/-- Concrete zero-error game impossibility for chosen-input `k`-OT (`batchOTFunctionality k Bool`)
over correlated source `source` when `mutualInfo source < k`. -/
theorem not_corrChosenOT_zeroIndistinguishable_of_mutualInfo_lt
    {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i)
      Coins ((batchOTSpec k Bool).Answer ()))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc ((batchOTSpec k Bool).Query ())
        (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i)
        Coins ((batchOTSpec k Bool).Answer ()) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView
        (fun j => (batchOTSpec k Bool).Query () j × Fin.cases A (fun _ => B) j) Coins sc i.val) ×
        ((i : Fin 2) → (batchOTSpec k Bool).Answer () i)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I ≠ Finset.univ → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀)
    (hlt : mutualInfo source < k) :
    ¬ ∀ (I : Finset (Fin 2)), I ≠ Finset.univ →
      ∀ (x : (i : Fin 2) → (batchOTSpec k Bool).Query () i),
        Game.IndistinguishableWithin
          (corrSemiHonestRealGame (fun _ => proto) (fun _ => dealSourceWithInput source)
            (fun _ => I) (fun _ => x))
          (corrSemiHonestIdealGame (fun _ => batchOTFunctionality k Bool) (fun _ => S)
            (fun _ => I) (fun _ => x))
          (Within I) (fun _ _ => 0) := by
  intro hAll
  refine (not_le_of_gt hlt) (chosenOT_le_mutualInfo proto source S fun I hI x => ?_)
  exact eq_of_indistinguishable_zero_eqView (fun _ => proto)
    (fun _ => dealSourceWithInput source) (fun _ => batchOTFunctionality k Bool) (fun _ => S) I
    (fun _ => x) (Within I)
    (fun v₀ => by
      obtain ⟨r, hr⟩ := hWithin I hI v₀
      exact ⟨r, fun _ => eqViewDistinguisher v₀, rfl, hr⟩)
    (hAll I hI x)

/-- Specialization to `deal211`: no protocol can realize `k ≥ 2` random OTs with zero concrete
`Game.IndistinguishableWithin` error over `deal211`. -/
theorem not_corrROT_zeroIndistinguishable_of_deal211_two_le
    {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ} (hk : 2 ≤ k)
    (proto : Protocol 2 noOracleSpec sc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins
      (fun _ => Fin k → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) → PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I ≠ Finset.univ → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀) :
    ¬ ∀ I, I ≠ Finset.univ → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource deal211) (fun _ => I)
        (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_mutualInfo_lt proto deal211 S Within hWithin (by
    rw [mutualInfo_deal211]
    exact_mod_cast hk)

/-- Specialization to `deal211Batch m`: no protocol can realize `k > m` random OTs with zero
concrete `Game.IndistinguishableWithin` error over `m` copies of `deal211`. -/
theorem not_corrROT_zeroIndistinguishable_of_deal211Batch_lt
    {m k : ℕ} {sc : Schedule 2 noOracleSpec} {Coins : Fin 2 → Type} {Resource : Type*}
    [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    (hmk : m < k)
    (proto : Protocol 2 noOracleSpec sc
      (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins
      (fun _ => Fin k → Bool × Bool))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit)
        (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (Within : (I : Finset (Fin 2)) → ℕ → Resource →
      (ℕ → (((i : I) →
        PartyView (Fin.cases (Fin m → Fin 4 × Fin 4) (fun _ => Fin m → Fin 4)) Coins sc i.val) ×
        ((i : Fin 2) → Fin k → Bool × Bool)) → ProbComp Bool) → Prop)
    (hWithin : ∀ I, I ≠ Finset.univ → ∀ v₀, ∃ r, Within I 0 r fun _ => eqViewDistinguisher v₀) :
    ¬ ∀ I, I ≠ Finset.univ → Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => proto) (fun _ _ => dealSource (deal211Batch m))
        (fun _ => I) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality k) (fun _ => S) (fun _ => I)
        (fun _ _ => ()))
      (Within I) (fun _ _ => 0) :=
  not_corrROT_zeroIndistinguishable_of_mutualInfo_lt proto (deal211Batch m) S Within hWithin (by
    rw [mutualInfo_deal211Batch]
    exact_mod_cast hmk)

end MutualInfoThreshold

/-! ### Explicit `k = 1` tightness protocol over `deal211` -/

section Deal211ROTTightness

/-- Sort two distinct cards of `Fin 4` into ascending order. -/
def mkSortedPair (x y : Fin 4) : Fin 4 × Fin 4 :=
  if x < y then (x, y) else (y, x)

/-- Sorted pair of cards in `Fin 4` disjoint from `a.1` and `a.2`. -/
def unseenPair (a : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  match ([0, 1, 2, 3] : List (Fin 4)).filter (fun x => decide (x ≠ a.1 ∧ x ≠ a.2)) with
  | [u₀, u₁] => (u₀, u₁)
  | _ => (0, 0)

/-- The `j`-th card of `Fin 4` distinct from `b`. -/
def ithOtherCard (b : Fin 4) (j : Fin 3) : Fin 4 :=
  (([0, 1, 2, 3] : List (Fin 4)).filter (fun x => decide (x ≠ b)))[j.val]?.getD 0

/-- Message sent from Alice (`0`) to Bob (`1`) in `deal211ROTProto`: an unordered pair `P` in
ascending order paired with two one-bit masks. -/
abbrev Deal211ROTMsg := (Fin 4 × Fin 4) × Bool × Bool

/-- 1-round plain-channel schedule for `deal211ROTProto`. -/
abbrev deal211ROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 Deal211ROTMsg]

/-- Private coins for `deal211ROTProto`: Alice flips `(s₀, s₁, cA, cU)` and Bob flips `()`. -/
abbrev Deal211ROTCoins (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => Bool × Bool × Bool × Bool
  | ⟨1, _⟩ => Unit

/-- Alice's round-1 message in `deal211ROTProto`. -/
def deal211ROTSend (a : Fin 4 × Fin 4) (coins : Bool × Bool × Bool × Bool) :
    Deal211ROTMsg :=
  let (s₀, s₁, cA, cU) := coins
  let (u₀, u₁) := unseenPair a
  let aCard := if cA then a.2 else a.1
  let aOther := if cA then a.1 else a.2
  let uCard := if cU then u₁ else u₀
  let uOther := if cU then u₀ else u₁
  (mkSortedPair aCard uCard, Bool.xor s₀ (decide (uOther < aOther)),
    Bool.xor s₁ (decide (uCard < aCard)))

/-- Bob's output bit-pair decoded from his card `b` and Alice's message `msg`. -/
def deal211ROTBobOut (b : Fin 4) (msg : Deal211ROTMsg) : Bool × Bool :=
  let (P, m₀, m₁) := msg
  let Pc := unseenPair P
  if decide (b = P.1 ∨ b = P.2) then
    (true, Bool.xor m₁ (decide (b = P.1)))
  else
    (false, Bool.xor m₀ (decide (b = Pc.1)))

/-- Explicit 1-round protocol realizing `rotFunctionality 1` over `dealSource deal211`. -/
noncomputable def deal211ROTProto :
    Protocol 2 noOracleSpec deal211ROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) where
  sampleCoins := pairVec (ProbComp.uniform (Bool × Bool × Bool × Bool)) (pure ())
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, coins⟩ => deal211ROTSend a coins)
      (.done fun i => match i with
        | ⟨0, _⟩ => fun ⟨⟨_, s₀, s₁, _, _⟩, _⟩ _ => (s₀, s₁)
        | ⟨1, _⟩ => fun ⟨⟨b, _⟩, r0⟩ _ => deal211ROTBobOut b (r0 rfl))

private theorem deal211ROTBobOut_send_core :
    ∀ (a : Fin 4 × Fin 4) (b : Fin 4) (cA cU : Bool),
      a.1 ≠ a.2 → b ≠ a.1 → b ≠ a.2 →
        let u := unseenPair a
        let aCard := if cA then a.2 else a.1
        let aOther := if cA then a.1 else a.2
        let uCard := if cU then u.2 else u.1
        let uOther := if cU then u.1 else u.2
        let P := mkSortedPair aCard uCard
        let Pc := unseenPair P
        P.1 < P.2 ∧
          (if b = uCard then
            decide (b = P.1 ∨ b = P.2) = true ∧ decide (b = P.1) = decide (uCard < aCard)
          else
            decide (b = P.1 ∨ b = P.2) = false ∧ decide (b = Pc.1) = decide (uOther < aOther)) := by
  decide

private theorem deal211ROTBobOut_send {a : Fin 4 × Fin 4} {b : Fin 4}
    (h01 : a.1 ≠ a.2) (hb0 : b ≠ a.1) (hb1 : b ≠ a.2) (s₀ s₁ cA cU : Bool) :
    let msg := deal211ROTSend a (s₀, s₁, cA, cU)
    let c := decide (b = msg.1.1 ∨ b = msg.1.2)
    deal211ROTBobOut b msg = (c, otSelect (s₀, s₁) c) ∧
      (c = decide (b = if cU then (unseenPair a).2 else (unseenPair a).1)) := by
  have hcore := deal211ROTBobOut_send_core a b cA cU h01 hb0 hb1
  dsimp only [deal211ROTSend, deal211ROTBobOut] at hcore ⊢
  by_cases hbu : b = if cU then (unseenPair a).2 else (unseenPair a).1
  · simp only [hbu, ↓reduceIte, decide_true] at hcore ⊢
    rcases hcore with ⟨_, hc, hmask⟩
    simp only [hc, ↓reduceIte, hmask]
    cases s₁ <;> cases decide ((if cU then (unseenPair a).2 else (unseenPair a).1) <
        if cA then a.2 else a.1) <;> simp [otSelect]
  · simp only [hbu, ↓reduceIte, decide_false] at hcore ⊢
    rcases hcore with ⟨_, hc, hmask⟩
    simp only [hc, Bool.false_eq_true, ↓reduceIte, hmask]
    cases s₀ <;> cases decide ((if cU then (unseenPair a).1 else (unseenPair a).2) <
        if cA then a.1 else a.2) <;> simp [otSelect]

private theorem deal211_perm_injective :
    Function.Injective fun ρ : Equiv.Perm (Fin 4) => ((ρ 0, ρ 1), ρ 2) := by
  intro ρ σ h
  have h0 : ρ 0 = σ 0 := congrArg (fun p => p.1.1) h
  have h1 : ρ 1 = σ 1 := congrArg (fun p => p.1.2) h
  have h2 : ρ 2 = σ 2 := congrArg Prod.snd h
  have hsum : ∑ i : Fin 4, (ρ i).val = ∑ i : Fin 4, (σ i).val :=
    (Equiv.sum_comp ρ (fun x : Fin 4 => x.val)).trans
      (Equiv.sum_comp σ (fun x : Fin 4 => x.val)).symm
  simp only [Fin.sum_univ_four, h0, h1, h2] at hsum
  have h3 : ρ 3 = σ 3 := Fin.ext (by omega)
  ext i
  fin_cases i
  · exact congrArg Fin.val h0
  · exact congrArg Fin.val h1
  · exact congrArg Fin.val h2
  · exact congrArg Fin.val h3

private theorem unseenPair_props :
    ∀ a : Fin 4 × Fin 4, a.1 ≠ a.2 →
      (unseenPair a).1 ≠ (unseenPair a).2 ∧
      (unseenPair a).1 ≠ a.1 ∧ (unseenPair a).1 ≠ a.2 ∧
      (unseenPair a).2 ≠ a.1 ∧ (unseenPair a).2 ≠ a.2 := by
  decide

private theorem unseenPair_mem_or :
    ∀ (a : Fin 4 × Fin 4) (x : Fin 4), a.1 ≠ a.2 → x ≠ a.1 → x ≠ a.2 →
      x = (unseenPair a).1 ∨ x = (unseenPair a).2 := by
  decide

private theorem bind_bind_map_uniform_prod {α β γ δ : Type} [Fintype α] [Fintype β]
    [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ] (f : α × β × γ → δ) :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype β).bind fun b =>
      (PMF.uniformOfFintype γ).map fun c => f (a, b, c)) =
    (PMF.uniformOfFintype (α × β × γ)).map f := by
  symm
  rw [← uniformOfFintype_prod (α := α) (β := β × γ), PMF.map_bind]
  congr 1 with a : 1
  rw [PMF.map_comp, ← uniformOfFintype_prod (α := β) (β := γ), PMF.map_bind]
  congr 1 with b : 1
  rw [PMF.map_comp]
  rfl

private theorem eval_pi_fin2 {α : Fin 2 → Type} (f : (i : Fin 2) → ProbComp (α i)) :
    ProbComp.eval (OracleComp.pi f) =
      (ProbComp.eval (f 0)).bind fun r0 =>
        (ProbComp.eval (f 1)).map fun r1 => pairVec r0 r1 := by
  rw [OracleComp.pi_succ, OracleComp.pi_succ, OracleComp.pi_zero]
  simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind,
    PMF.pure_map]
  congr 1 with r0 : 1
  rw [← PMF.bind_pure_comp]
  congr 1 with r1 : 1
  exact congrArg PMF.pure (funext fun i => by fin_cases i <;> rfl)

private theorem deal211_apply_of_mem {a : Fin 4 × Fin 4} {b : Fin 4}
    (hab : (a, b) ∈ deal211.support) :
    deal211 (a, b) = (24 : ℝ≥0∞)⁻¹ := by
  rw [deal211, PMF.mem_support_map_iff] at hab
  rcases hab with ⟨ρ₀, _, hρ₀⟩
  rw [deal211, PMF.map_apply, tsum_eq_single ρ₀]
  · simp only [hρ₀.symm, ↓reduceIte, PMF.uniformOfFintype_apply,
      Fintype.card_perm, Fintype.card_fin]
    norm_num
  · intro ρ hρ
    have hne : ((ρ 0, ρ 1), ρ 2) ≠ (a, b) := fun heq =>
      hρ (deal211_perm_injective (heq.trans hρ₀.symm))
    simp [hne.symm]

private theorem deal211_map_fst_apply (a : Fin 4 × Fin 4) :
    ((PMF.uniformOfFintype (Equiv.Perm (Fin 4))).map fun ρ => (ρ 0, ρ 1)) a =
      if a.1 ≠ a.2 then (12 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  have hcomp : ((PMF.uniformOfFintype (Equiv.Perm (Fin 4))).map fun ρ => (ρ 0, ρ 1)) =
      deal211.map Prod.fst := by
    rw [deal211, PMF.map_comp]
    rfl
  rw [hcomp, PMF.map_apply]
  split_ifs with ha
  · have hu := unseenPair_props a ha
    have hmem : ∀ b : Fin 4, b ≠ (unseenPair a).1 → b ≠ (unseenPair a).2 →
        (a, b) ∉ deal211.support := fun b hb1 hb2 hsupp => by
      obtain ⟨_, ha1, ha2⟩ := mem_support_deal211.mp hsupp
      rcases unseenPair_mem_or a b ha ha1 ha2 with rfl | rfl <;> contradiction
    have hval : ∀ b : Fin 4, deal211 (a, b) =
        if b = (unseenPair a).1 ∨ b = (unseenPair a).2 then (24 : ℝ≥0∞)⁻¹ else 0 := fun b => by
      by_cases hb : b = (unseenPair a).1 ∨ b = (unseenPair a).2
      · simp only [hb, ↓reduceIte]
        apply deal211_apply_of_mem
        rw [mem_support_deal211]
        rcases hb with rfl | rfl
        · exact ⟨ha, hu.2.1, hu.2.2.1⟩
        · exact ⟨ha, hu.2.2.2.1, hu.2.2.2.2⟩
      · simp only [hb, ↓reduceIte]
        push Not at hb
        have hns := hmem b hb.1 hb.2
        by_contra hne
        exact hns ((PMF.mem_support_iff deal211 (a, b)).mpr hne)
    rw [tsum_prod', tsum_eq_single a]
    · refine (tsum_congr (g := fun b => deal211 (a, b)) fun b => ?_).trans ?_
      · split_ifs with h
        · rfl
        · exact absurd rfl h
      · rw [tsum_fintype]
        simp_rw [hval]
        have hpair : (∑ b : Fin 4, if b = (unseenPair a).1 ∨ b = (unseenPair a).2
            then (24 : ℝ≥0∞)⁻¹ else 0) =
            ∑ _ ∈ ({(unseenPair a).1, (unseenPair a).2} : Finset (Fin 4)), (24 : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext b; simp
        rw [hpair, Finset.sum_pair hu.1, ← two_mul, show (24 : ℝ≥0∞) = 2 * 12 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    · intro a' ha'
      exact tsum_eq_zero_iff.mpr fun b => by simp [ha'.symm]
  · rw [tsum_eq_zero_iff]
    rintro ⟨a', b⟩
    by_cases ha' : a = a'
    · subst ha'
      have hns : (a, b) ∉ deal211.support := fun hs => ha (mem_support_deal211.mp hs).1
      have hz : deal211 (a, b) = 0 := by
        by_contra hne
        exact hns ((PMF.mem_support_iff deal211 (a, b)).mpr hne)
      simp [hz]
    · simp [ha']

private def defaultAliceRecv : deal211ROTSc.Received 0 :=
  (fun h => absurd h (by decide), ())

private theorem eq_defaultAliceRecv (r : deal211ROTSc.Received 0) : r = defaultAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl

private def singletonView {In Coins : Fin 2 → Type} {sc : Schedule 2 noOracleSpec}
    {j : Fin 2} (v : PartyView In Coins sc j) (i : ({j} : Finset (Fin 2))) :
    PartyView In Coins sc i.val :=
  cast (congrArg (PartyView In Coins sc) (Finset.mem_singleton.mp i.property).symm) v

private theorem singletonView_self {In Coins : Fin 2 → Type} {sc : Schedule 2 noOracleSpec}
    {j : Fin 2} (v : PartyView In Coins sc j) :
    singletonView v ⟨j, Finset.mem_singleton_self j⟩ = v := rfl

private def mkAliceView (a : Fin 4 × Fin 4) (coins : Bool × Bool × Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc 0 :=
  ⟨a, coins, defaultAliceRecv⟩

private def mkBobView (b : Fin 4) (msg : Deal211ROTMsg) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc 1 :=
  ⟨b, (), (fun _ => msg, ())⟩

private def bobInput
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val) :
    Fin 4 :=
  (v₁ ⟨1, Finset.mem_singleton_self 1⟩).input

/-- Setup simulator for corrupt Alice (`{0}`) in `deal211ROTProto`. -/
noncomputable def deal211ROTSimAlice :
    SetupSimulator deal211ROTSc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) {0} :=
  fun _ yI => do
    let ρ ← ProbComp.uniform (Equiv.Perm (Fin 4))
    let cA ← ProbComp.uniform Bool
    let cU ← ProbComp.uniform Bool
    let s := yI ⟨0, Finset.mem_singleton_self 0⟩ 0
    return singletonView (mkAliceView (ρ 0, ρ 1) (s.1, s.2, cA, cU))

/-- Setup simulator for corrupt Bob (`{1}`) in `deal211ROTProto`. -/
noncomputable def deal211ROTSimBob :
    SetupSimulator deal211ROTSc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) {1} :=
  fun _ yI => do
    let b ← ProbComp.uniform (Fin 4)
    let j ← ProbComp.uniform (Fin 3)
    let mFree ← ProbComp.uniform Bool
    let (c, sc) := yI ⟨1, Finset.mem_singleton_self 1⟩ 0
    let other := ithOtherCard b j
    let P := if c then mkSortedPair b other else unseenPair (b, other)
    let Pc := unseenPair P
    let msg : Deal211ROTMsg :=
      if c then (P, mFree, Bool.xor sc (decide (b = P.1)))
      else (P, Bool.xor sc (decide (b = Pc.1)), mFree)
    return singletonView (mkBobView b msg)

private def mkDealInput (a : Fin 4 × Fin 4) (b : Fin 4) :
    (i : Fin 2) → Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) i
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

private theorem steps_evalWith_one_msg {State Out : Fin 2 → Type} {i j : Fin 2} {α : Type}
    (send : State i → α)
    (next : Steps (fun k => State k × (Round.message (spec := noOracleSpec) i j α).Received k) Out
      [])
    (st : (k : Fin 2) → State k) :
    (Steps.message send next).evalWith noOracleWorld st =
      PMF.pure (fun k => (Round.deliverMessage (send (st i)) k, ())) := by
  cases next with
  | done _ => rw [Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]

private theorem steps_evalWith_two_msg {State Out : Fin 2 → Type} {i₁ j₁ i₂ j₂ : Fin 2}
    {α β : Type} (send1 : State i₁ → α)
    (send2 : State i₂ × (Round.message (spec := noOracleSpec) i₁ j₁ α).Received i₂ → β)
    (next :
      Steps (fun k =>
        (State k × (Round.message (spec := noOracleSpec) i₁ j₁ α).Received k) ×
          (Round.message (spec := noOracleSpec) i₂ j₂ β).Received k) Out [])
    (st : (k : Fin 2) → State k) :
    (Steps.message send1 (Steps.message send2 next)).evalWith noOracleWorld st =
      let r1 := Round.deliverMessage (send1 (st i₁))
      PMF.pure (fun k => (r1 k, (Round.deliverMessage (send2 (st i₂, r1 i₂)) k, ()))) := by
  cases next with
  | done _ =>
      rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done,
        PMF.pure_map, PMF.pure_map]

private theorem realCorrelated_deal211ROTProto_eq :
    realCorrelated deal211ROTProto deal211 =
      deal211.bind fun (a, b) =>
        (PMF.uniformOfFintype (Bool × Bool × Bool × Bool)).map fun coins =>
          let msg := deal211ROTSend a coins
          let views : (i : Fin 2) →
              PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
                Deal211ROTCoins deal211ROTSc i :=
            pairVec (mkAliceView a coins) (mkBobView b msg)
          let out : (i : Fin 2) → Fin 1 → Bool × Bool :=
            pairVec (fun _ => (coins.1, coins.2.1)) (fun _ => deal211ROTBobOut b msg)
          (views, out) := by
  dsimp only [realCorrelated]
  congr 1 with ⟨a, b⟩ : 1
  rw [show (Fin.cases a fun _ => b : (i : Fin 2) → Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) i) =
      mkDealInput a b from funext fun i => by fin_cases i <;> rfl]
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi deal211ROTProto.sampleCoins) =
      (PMF.uniformOfFintype (Bool × Bool × Bool × Bool)).map fun r0 =>
        (pairVec r0 () : (i : Fin 2) → Deal211ROTCoins i) := by
    rw [eval_pi_fin2 deal211ROTProto.sampleCoins]
    dsimp only [deal211ROTProto, pairVec]
    simp only [ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_map]
    rfl
  rw [hpi, PMF.bind_map, ← PMF.bind_pure_comp]
  congr 1 with coins : 1
  dsimp only [Function.comp_def]
  have hsteps :
      deal211ROTProto.steps.evalWith noOracleWorld
        (fun i => (mkDealInput a b i, (pairVec coins () : (k : Fin 2) → Deal211ROTCoins k) i)) =
      PMF.pure (fun k => (Round.deliverMessage (deal211ROTSend a coins) k, ())) :=
    steps_evalWith_one_msg _ _ _
  rw [hsteps, PMF.pure_map]
  dsimp only [deal211ROTProto, Protocol.outputOfView, Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    fin_cases i
  · exact PartyView.ext rfl rfl (eq_defaultAliceRecv _)
  · rfl
  · rfl
  · rfl

private theorem eval_idealJoint_deal211ROT_alice :
    ProbComp.eval (idealJoint (rotFunctionality 1) {0} deal211ROTSimAlice fun _ => ()) =
      (PMF.uniformOfFintype ((Fin 1 → Bool × Bool) × (Fin 1 → Bool))).bind fun (sb, ch) =>
        ((PMF.uniformOfFintype (Equiv.Perm (Fin 4))).map fun ρ => (ρ 0, ρ 1)).bind fun a =>
          (PMF.uniformOfFintype (Bool × Bool)).map fun (cA, cU) =>
            (singletonView (mkAliceView a ((sb 0).1, (sb 0).2, cA, cU)),
              pairVec sb fun j => (ch j, otSelect (sb j) (ch j))) := by
  rw [eval_idealJoint, eval_rotFunctionality, idealROT, PMF.bind_map]
  congr 1 with ⟨sb, ch⟩ : 1
  simp only [deal211ROTSimAlice, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def, Finset.restrict_def,
    Fin.cases_zero]
  symm
  rw [PMF.bind_map]
  congr 1 with ρ : 1
  dsimp only [Function.comp_def]
  rw [← uniformOfFintype_prod, PMF.map_bind]
  congr 1 with cA : 1
  rw [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun cU => Prod.ext rfl
    (funext fun i => by fin_cases i <;> rfl))

private theorem deal211_eq_fst_bind_bool_of_ne {a : Fin 4 × Fin 4} (ha : a.1 ≠ a.2)
    (b : Fin 4) :
    deal211 (a, b) = (if a.1 ≠ a.2 then (12 : ℝ≥0∞)⁻¹ else 0) *
      ((PMF.uniformOfFintype Bool).map fun cb =>
        (a, if cb then (unseenPair a).2 else (unseenPair a).1)) (a, b) := by
  have hu := unseenPair_props a ha
  rw [show (if a.1 ≠ a.2 then (12 : ℝ≥0∞)⁻¹ else 0) = (12 : ℝ≥0∞)⁻¹ by simp [ha],
    PMF.map_apply]
  by_cases hb1 : b = (unseenPair a).1
  · subst hb1
    have hm : (a, (unseenPair a).1) ∈ deal211.support :=
      mem_support_deal211.mpr ⟨ha, hu.2.1, hu.2.2.1⟩
    rw [deal211_apply_of_mem hm, tsum_eq_single false]
    · simp only [Bool.false_eq_true, ↓reduceIte, uniformOfFintype_apply, Fintype.card_bool,
        Nat.cast_ofNat]
      rw [show (24 : ℝ≥0∞) = 12 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
        (Or.inl (by norm_num))]
    · intro cb hcb
      cases cb <;> simp [hcb, hu.1]
  · by_cases hb2 : b = (unseenPair a).2
    · subst hb2
      have hm : (a, (unseenPair a).2) ∈ deal211.support :=
        mem_support_deal211.mpr ⟨ha, hu.2.2.2.1, hu.2.2.2.2⟩
      rw [deal211_apply_of_mem hm, tsum_eq_single true]
      · simp only [↓reduceIte, uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        rw [show (24 : ℝ≥0∞) = 12 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
          (Or.inl (by norm_num))]
      · intro cb hcb
        cases cb
        · simp [hu.1.symm]
        · exact absurd rfl hcb
    · have hns : (a, b) ∉ deal211.support := fun hs => by
        obtain ⟨_, h1, h2⟩ := mem_support_deal211.mp hs
        rcases unseenPair_mem_or a b ha h1 h2 with rfl | rfl <;> contradiction
      have hzero : deal211 (a, b) = 0 := by
        by_contra hne
        exact hns ((PMF.mem_support_iff deal211 (a, b)).mpr hne)
      rw [hzero]
      symm
      rw [mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro cb
      cases cb <;> simp [hb1, hb2]

private theorem deal211_eq_fst_bind_bool :
    deal211 = ((PMF.uniformOfFintype (Equiv.Perm (Fin 4))).map fun ρ => (ρ 0, ρ 1)).bind
      fun a => (PMF.uniformOfFintype Bool).map fun cb =>
        (a, if cb then (unseenPair a).2 else (unseenPair a).1) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply]
  simp_rw [deal211_map_fst_apply]
  by_cases ha : a.1 ≠ a.2
  · rw [tsum_eq_single a (fun a' ha' => by
      by_cases hneq : a'.1 ≠ a'.2
      · simp [hneq, PMF.map_apply, Ne.symm ha']
      · simp [hneq])]
    exact deal211_eq_fst_bind_bool_of_ne ha b
  · have hns : (a, b) ∉ deal211.support := fun hs => ha (mem_support_deal211.mp hs).1
    have hzero : deal211 (a, b) = 0 := by
      by_contra hne
      exact hns ((PMF.mem_support_iff deal211 (a, b)).mpr hne)
    rw [hzero]
    symm
    rw [tsum_eq_zero_iff]
    intro a'
    by_cases ha' : a = a'
    · subst ha'
      simp [ha]
    · simp only [PMF.map_apply]
      rw [mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro cb
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (congrArg Prod.fst h) ha'

private theorem uniformOfFintype_prod_bind_map {α β γ : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → γ) :
    (PMF.uniformOfFintype α).bind (fun a => (PMF.uniformOfFintype β).map (f a)) =
      (PMF.uniformOfFintype (α × β)).map fun p => f p.1 p.2 := by
  symm
  rw [← uniformOfFintype_prod, PMF.map_bind]
  congr 1 with p : 1
  rw [PMF.map_comp]
  rfl

private theorem eval_idealJoint_deal211ROT_alice_lhs (a : Fin 4 × Fin 4) :
    ((PMF.uniformOfFintype ((Fin 1 → Bool × Bool) × (Fin 1 → Bool))).bind fun (sb, ch) =>
      (PMF.uniformOfFintype (Bool × Bool)).map fun (cA, cU) =>
        (singletonView (mkAliceView a ((sb 0).1, (sb 0).2, cA, cU)),
          pairVec (F := fun _ => Fin 1 → Bool × Bool) sb fun j => (ch j, otSelect (sb j) (ch j)))) =
    (PMF.uniformOfFintype (Bool × Bool × Bool × Bool)).bind fun (s₀, s₁, cA, cU) =>
      (PMF.uniformOfFintype Bool).map fun ch =>
        (singletonView (mkAliceView a (s₀, s₁, cA, cU)),
          pairVec (F := fun _ => Fin 1 → Bool × Bool) (fun _ => (s₀, s₁))
            fun _ => (ch, otSelect (s₀, s₁) ch)) := by
  let e : (((Fin 1 → Bool × Bool) × (Fin 1 → Bool)) × (Bool × Bool)) ≃
      ((Bool × Bool × Bool × Bool) × Bool) :=
    { toFun := fun ⟨⟨sb, ch⟩, ⟨cA, cU⟩⟩ => (((sb 0).1, (sb 0).2, cA, cU), ch 0)
      invFun := fun ⟨⟨s₀, s₁, cA, cU⟩, c⟩ => ((fun _ => (s₀, s₁), fun _ => c), (cA, cU))
      left_inv := fun ⟨⟨sb, ch⟩, ⟨cA, cU⟩⟩ => Prod.ext (Prod.ext
        (funext fun j => by
          fin_cases j
          rfl)
        (funext fun j => by
          fin_cases j
          rfl)) rfl
      right_inv := fun _ => rfl }
  rw [uniformOfFintype_prod_bind_map, uniformOfFintype_prod_bind_map,
    ← uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨⟨sb, ch⟩, ⟨cA, cU⟩⟩ => ?_)
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

private theorem eval_idealJoint_deal211ROT_alice_eq :
    ProbComp.eval (idealJoint (rotFunctionality 1) {0} deal211ROTSimAlice fun _ => ()) =
      (dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld {0}) := by
  rw [dealSource_bind_realJoint, realCorrelated_deal211ROTProto_eq, PMF.map_bind,
    deal211_eq_fst_bind_bool, PMF.bind_bind, eval_idealJoint_deal211ROT_alice]
  rw [PMF.bind_comm]
  refine bind_congr_on_support _ _ _ fun a ha => ?_
  have ha_ne : a.1 ≠ a.2 := by
    by_contra heq
    have hz : ((PMF.uniformOfFintype (Equiv.Perm (Fin 4))).map fun ρ => (ρ 0, ρ 1)) a = 0 := by
      rw [deal211_map_fst_apply]
      simp [heq]
    rw [PMF.mem_support_iff] at ha
    exact ha hz
  have hu := unseenPair_props a ha_ne
  rw [eval_idealJoint_deal211ROT_alice_lhs, PMF.bind_map]
  simp_rw [PMF.map_comp, ← PMF.bind_pure_comp]
  dsimp only [Function.comp_def]
  conv_rhs => rw [PMF.bind_comm]
  congr 1 with coins : 1
  rcases coins with ⟨s₀, s₁, cA, cU⟩
  let sw : Bool ≃ Bool :=
    { toFun := fun cb => cb == cU
      invFun := fun ch => if cU then ch else !ch
      left_inv := fun cb => by cases cU <;> cases cb <;> rfl
      right_inv := fun ch => by cases cU <;> cases ch <;> rfl }
  conv_lhs => rw [← uniformOfFintype_map_equiv sw.symm, PMF.bind_map]
  congr 1 with cb : 1
  refine congrArg PMF.pure ?_
  have hb0 : (if cb then (unseenPair a).2 else (unseenPair a).1) ≠ a.1 := by
    cases cb <;> simp [hu]
  have hb1 : (if cb then (unseenPair a).2 else (unseenPair a).1) ≠ a.2 := by
    cases cb <;> simp [hu]
  have hbob := deal211ROTBobOut_send ha_ne hb0 hb1 s₀ s₁ cA cU
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · rcases i with ⟨i, hi⟩; obtain rfl := Finset.mem_singleton.mp hi; rfl
  · fin_cases i <;> fin_cases j
    · rfl
    · dsimp only [Function.comp_def, sw]
      rw [hbob.1, hbob.2]
      cases cb <;> cases cU <;> simp [hu.1, hu.1.symm]

private theorem ithOtherCard_pos_unique :
    ∀ (P : Fin 4 × Fin 4) (b : Fin 4), P.1 < P.2 → (b = P.1 ∨ b = P.2) →
      ∃ j : Fin 3, mkSortedPair b (ithOtherCard b j) = P ∧
        ∀ j' : Fin 3, mkSortedPair b (ithOtherCard b j') = P → j' = j := by
  decide

private theorem ithOtherCard_neg_unique :
    ∀ (P : Fin 4 × Fin 4) (b : Fin 4), P.1 < P.2 → ¬(b = P.1 ∨ b = P.2) →
      ∃ j : Fin 3, unseenPair (b, ithOtherCard b j) = P ∧
        ∀ j' : Fin 3, unseenPair (b, ithOtherCard b j') = P → j' = j := by
  decide

private def recoverCoords (b : Fin 4) (P : Fin 4 × Fin 4) (bitOut bitIn : Bool) :
    (Bool → Fin 4 × Fin 4) × Bool :=
  let Pc := unseenPair P
  if decide (b = P.1 ∨ b = P.2) then
    let aCard := if b = P.1 then P.2 else P.1
    let uOther := if bitOut then Pc.1 else Pc.2
    let aOther := if bitOut then Pc.2 else Pc.1
    (fun cA => if cA then (aOther, aCard) else (aCard, aOther), decide (uOther < b))
  else
    let aOther := if b = Pc.1 then Pc.2 else Pc.1
    let uCard := if bitIn then P.1 else P.2
    let aCard := if bitIn then P.2 else P.1
    (fun cA => if cA then (aOther, aCard) else (aCard, aOther), decide (b < uCard))

private theorem recoverCoords_forward :
    ∀ {a : Fin 4 × Fin 4} {b : Fin 4},
      a.1 ≠ a.2 → b ≠ a.1 → b ≠ a.2 → ∀ (cA cU cA' : Bool),
        let u := unseenPair a
        let aCard := if cA then a.2 else a.1
        let aOther := if cA then a.1 else a.2
        let uCard := if cU then u.2 else u.1
        let uOther := if cU then u.1 else u.2
        let P := mkSortedPair aCard uCard
        let r := recoverCoords b P (decide (uOther < aOther)) (decide (uCard < aCard))
        r.1 cA = a ∧ r.2 = cU ∧
          r.1 cA' = if cA' then (aOther, aCard) else (aCard, aOther) := by
  decide

private theorem recoverCoords_backward :
    ∀ (P : Fin 4 × Fin 4) (b : Fin 4) (bitOut bitIn cA : Bool),
      P.1 < P.2 →
        let r := recoverCoords b P bitOut bitIn
        let a := r.1 cA
        let cU := r.2
        let u := unseenPair a
        let aCard := if cA then a.2 else a.1
        let aOther := if cA then a.1 else a.2
        let uCard := if cU then u.2 else u.1
        let uOther := if cU then u.1 else u.2
        a.1 ≠ a.2 ∧ b ≠ a.1 ∧ b ≠ a.2 ∧
          mkSortedPair aCard uCard = P ∧
          (if decide (b = P.1 ∨ b = P.2) then
            decide (uOther < aOther) = bitOut ∧ decide (uCard < aCard) = decide (b = P.1)
          else
            decide (uCard < aCard) = bitIn ∧
              decide (uOther < aOther) = decide (b = (unseenPair P).1)) := by
  decide

private def validBobViewOut
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (out : (i : Fin 2) → Fin 1 → Bool × Bool) : Prop :=
  let v := v₁ ⟨1, Finset.mem_singleton_self 1⟩
  let msg := v.received.1 rfl
  msg.1.1 < msg.1.2 ∧
    out 1 = (fun _ => deal211ROTBobOut (bobInput v₁) msg) ∧
    (out 1 0).2 = otSelect (out 0 0) (out 1 0).1

private theorem eval_idealJoint_deal211ROT_bob :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} deal211ROTSimBob fun _ => ()) =
      (PMF.uniformOfFintype ((Fin 1 → Bool × Bool) × (Fin 1 → Bool))).bind fun (sb, ch) =>
        (PMF.uniformOfFintype (Fin 4 × Fin 3 × Bool)).map fun (b, j, mFree) =>
          let other := ithOtherCard b j
          let c := ch 0
          let sc := otSelect (sb 0) c
          let P := if c then mkSortedPair b other else unseenPair (b, other)
          let Pc := unseenPair P
          let msg : Deal211ROTMsg :=
            if c then (P, mFree, Bool.xor sc (decide (b = P.1)))
            else (P, Bool.xor sc (decide (b = Pc.1)), mFree)
          (singletonView (mkBobView b msg),
            pairVec sb fun j => (ch j, otSelect (sb j) (ch j))) := by
  rw [eval_idealJoint, eval_rotFunctionality, idealROT, PMF.bind_map]
  congr 1 with ⟨sb, ch⟩ : 1
  simp only [deal211ROTSimBob, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.map_bind, PMF.map_comp, Function.comp_def, Finset.restrict_def]
  rw [← bind_bind_map_uniform_prod]
  congr 1 with b : 1
  congr 1 with j : 1
  exact congrArg (PMF.map · _) (funext fun mFree => Prod.ext rfl
    (funext fun i => by fin_cases i <;> rfl))

private theorem deal211ROT_bob_msg_of_valid {b : Fin 4} {msg : Deal211ROTMsg}
    {s : Bool × Bool} {c sc : Bool} (hdec : deal211ROTBobOut b msg = (c, sc))
    (hsel : sc = otSelect s c) :
    let mFree := if c then msg.2.1 else msg.2.2
    (if c then (msg.1, mFree, Bool.xor (otSelect s c) (decide (b = msg.1.1)))
      else (msg.1, Bool.xor (otSelect s c) (decide (b = (unseenPair msg.1).1)), mFree)) = msg := by
  rcases msg with ⟨mP, m0, m1⟩
  dsimp only [deal211ROTBobOut] at hdec
  by_cases hc : decide (b = mP.1 ∨ b = mP.2)
  · simp only [hc, ↓reduceIte] at hdec
    have hc' : c = true := (congrArg Prod.fst hdec).symm
    have hsc' : sc = Bool.xor m1 (decide (b = mP.1)) := (congrArg Prod.snd hdec).symm
    subst hc'
    simp only [↓reduceIte, ← hsel, hsc']
    cases m1 <;> cases decide (b = mP.1) <;> rfl
  · have hc0 : decide (b = mP.1 ∨ b = mP.2) = false := Bool.eq_false_iff.mpr hc
    simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hdec
    have hc' : c = false := (congrArg Prod.fst hdec).symm
    have hsc' : sc = Bool.xor m0 (decide (b = (unseenPair mP).1)) := (congrArg Prod.snd hdec).symm
    subst hc'
    simp only [Bool.false_eq_true, ↓reduceIte, ← hsel, hsc']
    cases m0 <;> cases decide (b = (unseenPair mP).1) <;> rfl

private theorem idealJoint_deal211ROT_bob_exists_j
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hval : validBobViewOut v₁ out) :
    let msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    ∃ j : Fin 3,
      (if (out 1 0).1 then mkSortedPair (bobInput v₁) (ithOtherCard (bobInput v₁) j)
        else unseenPair (bobInput v₁, ithOtherCard (bobInput v₁) j)) = msg.1 ∧
      ∀ j' : Fin 3,
        (if (out 1 0).1 then mkSortedPair (bobInput v₁) (ithOtherCard (bobInput v₁) j')
          else unseenPair (bobInput v₁, ithOtherCard (bobInput v₁) j')) = msg.1 → j' = j := by
  set msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
  rcases hval with ⟨hP, hout1, _⟩
  have hbob_fst : (out 1 0).1 = decide (bobInput v₁ = msg.1.1 ∨ bobInput v₁ = msg.1.2) := by
    have h0 := congrArg Prod.fst (congrFun hout1 0)
    dsimp only [deal211ROTBobOut] at h0
    split_ifs at h0 with hdec
    · exact h0.trans hdec.symm
    · exact h0.trans (Bool.eq_false_iff.mpr hdec).symm
  by_cases hc : bobInput v₁ = msg.1.1 ∨ bobInput v₁ = msg.1.2
  · simp only [hbob_fst, hc, decide_true, ↓reduceIte]
    exact ithOtherCard_pos_unique msg.1 (bobInput v₁) hP hc
  · simp only [hbob_fst, hc, decide_false]
    exact ithOtherCard_neg_unique msg.1 (bobInput v₁) hP hc

private theorem idealJoint_deal211ROT_bob_match_eq
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (j₀ : Fin 3)
    (hj₀_uniq : ∀ j' : Fin 3,
      (if (out 1 0).1 then mkSortedPair (bobInput v₁) (ithOtherCard (bobInput v₁) j')
        else unseenPair (bobInput v₁, ithOtherCard (bobInput v₁) j')) =
        ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).1 → j' = j₀)
    {b' : Fin 4} {j' : Fin 3} {m' : Bool}
    (heq : (v₁, out) =
      match (b', j', m') with
      | (b, j, mFree) =>
        have other := ithOtherCard b j
        have c := (out 1 0).1
        have sc := otSelect (out 0 0) c
        have P := if c then mkSortedPair b other else unseenPair (b, other)
        have Pc := unseenPair P
        have msg := if c then (P, mFree, Bool.xor sc (decide (b = P.1)))
          else (P, Bool.xor sc (decide (b = Pc.1)), mFree)
        (singletonView (mkBobView b msg),
          pairVec (out 0) fun j => ((out 1 0).1, otSelect (out 0 j) (out 1 0).1))) :
    (b', j', m') =
      (bobInput v₁, j₀,
        if (out 1 0).1 then ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.1
        else ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.2) := by
  have hvw := congrFun (congrArg Prod.fst heq) ⟨1, Finset.mem_singleton_self 1⟩
  dsimp only at hvw
  rw [singletonView_self] at hvw
  dsimp only [mkBobView] at hvw
  have hb' : b' = bobInput v₁ := (congrArg PartyView.input hvw).symm
  subst hb'
  have hmsg : (if (out 1 0).1 = true then
      mkSortedPair (bobInput v₁) (ithOtherCard (bobInput v₁) j')
      else unseenPair (bobInput v₁, ithOtherCard (bobInput v₁) j')) =
      ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).1 := by
    have h := (congrArg Prod.fst (congrFun (congrArg (fun x => x.received.1) hvw) rfl)).symm
    dsimp only at h
    by_cases hc : (out 1 0).1 = true <;>
      simpa only [hc, Bool.false_eq_true, ↓reduceIte] using h
  have hj' := hj₀_uniq j' hmsg
  subst hj'
  have hm0 := (congrFun (congrArg (fun x => x.received.1) hvw) rfl).symm
  by_cases hc : (out 1 0).1
  · simp only [hc, ↓reduceIte] at hm0 ⊢
    exact Prod.ext rfl (Prod.ext rfl (congrArg (fun p : Deal211ROTMsg => p.2.1) hm0))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hm0 ⊢
    exact Prod.ext rfl (Prod.ext rfl (congrArg (fun p : Deal211ROTMsg => p.2.2) hm0))

private theorem idealJoint_deal211ROT_bob_of_valid
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hval : validBobViewOut v₁ out) :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} deal211ROTSimBob fun _ => ()) (v₁, out) =
      (192 : ℝ≥0∞)⁻¹ := by
  classical
  set msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
  obtain ⟨j₀, hj₀_eq, hj₀_uniq⟩ := idealJoint_deal211ROT_bob_exists_j hval
  rcases hval with ⟨_, hout1, hsel⟩
  let mFree₀ := if (out 1 0).1 then msg.2.1 else msg.2.2
  rw [eval_idealJoint_deal211ROT_bob, PMF.bind_apply,
    tsum_eq_single ((out 0, fun _ => (out 1 0).1) : (Fin 1 → Bool × Bool) × (Fin 1 → Bool))]
  · rw [PMF.map_apply, tsum_eq_single (bobInput v₁, j₀, mFree₀)]
    · have hmsg_eq := deal211ROT_bob_msg_of_valid (congrFun hout1 0).symm hsel
      let P₀ := if (out 1 0).1 then mkSortedPair (bobInput v₁) (ithOtherCard (bobInput v₁) j₀)
        else unseenPair (bobInput v₁, ithOtherCard (bobInput v₁) j₀)
      let msg₀ : Deal211ROTMsg :=
        if (out 1 0).1 then (P₀, mFree₀, Bool.xor (otSelect (out 0 0) (out 1 0).1)
          (decide (bobInput v₁ = P₀.1)))
        else (P₀, Bool.xor (otSelect (out 0 0) (out 1 0).1)
          (decide (bobInput v₁ = (unseenPair P₀).1)), mFree₀)
      have hview : singletonView (mkBobView (bobInput v₁) msg₀) = v₁ := by
        funext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        refine PartyView.ext rfl rfl (Prod.ext (funext fun _ => ?_) rfl)
        change msg₀ = msg
        simp only [msg₀, P₀, mFree₀, hj₀_eq]
        simpa only [← hsel] using hmsg_eq
      have ho : pairVec (out 0) (fun j => ((out 1 0).1, otSelect (out 0 j) (out 1 0).1)) =
          out := funext fun i => funext fun j => by
        fin_cases i
        · rfl
        · obtain rfl : j = 0 := Subsingleton.elim j 0
          exact Prod.ext rfl hsel.symm
      split_ifs with heq_p
      · rw [PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
          ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      · exact absurd (Prod.ext hview ho).symm heq_p
    · rintro ⟨b', j', m'⟩ hne
      split_ifs with heq
      · exact absurd (idealJoint_deal211ROT_bob_match_eq j₀ hj₀_uniq heq) hne
      · rfl
  · rintro ⟨sb', ch'⟩ hne
    refine mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply, tsum_eq_zero_iff]
    rintro ⟨b', j', m'⟩
    split_ifs with heq
    · exfalso
      apply hne
      have ho := (congrArg Prod.snd heq).symm
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        exact congrFun (congrFun ho 0) 0
      · obtain rfl : j = 0 := Subsingleton.elim j 0
        exact congrArg Prod.fst (congrFun (congrFun ho 1) 0)
    · rfl

private theorem idealJoint_deal211ROT_bob_of_not_valid
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hn : ¬ validBobViewOut v₁ out) :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} deal211ROTSimBob fun _ => ()) (v₁, out) =
      0 := by
  rw [eval_idealJoint_deal211ROT_bob, PMF.bind_apply, tsum_eq_zero_iff]
  rintro ⟨sb', ch'⟩
  refine mul_eq_zero_of_right _ ?_
  rw [PMF.map_apply, tsum_eq_zero_iff]
  rintro ⟨b', j', m'⟩
  split_ifs with heq
  · exfalso; apply hn
    have hvw := congrFun (congrArg Prod.fst heq) ⟨1, Finset.mem_singleton_self 1⟩
    have ho := congrArg Prod.snd heq
    dsimp only at hvw ho
    rw [singletonView_self] at hvw
    dsimp only [mkBobView] at hvw
    have hb' : b' = bobInput v₁ := (congrArg PartyView.input hvw).symm
    have hmsg := (congrFun (congrArg (fun x => x.received.1) hvw) rfl).symm
    dsimp only at hmsg
    have hP_lt : ∀ (b₀ : Fin 4) (j₀ : Fin 3) (c₀ : Bool),
        (if c₀ then mkSortedPair b₀ (ithOtherCard b₀ j₀)
          else unseenPair (b₀, ithOtherCard b₀ j₀)).1 <
        (if c₀ then mkSortedPair b₀ (ithOtherCard b₀ j₀)
          else unseenPair (b₀, ithOtherCard b₀ j₀)).2 := by decide
    have hbob_sim : ∀ (b₀ : Fin 4) (j₀ : Fin 3) (c₀ sc₀ m₀ : Bool),
        let P := if c₀ then mkSortedPair b₀ (ithOtherCard b₀ j₀)
          else unseenPair (b₀, ithOtherCard b₀ j₀)
        let msg := if c₀ then (P, m₀, Bool.xor sc₀ (decide (b₀ = P.1)))
          else (P, Bool.xor sc₀ (decide (b₀ = (unseenPair P).1)), m₀)
        deal211ROTBobOut b₀ msg = (c₀, sc₀) := by decide
    refine ⟨?_, ?_, ?_⟩
    · have hp := congrArg Prod.fst hmsg
      rw [← hp]
      by_cases hc : ch' 0 = true <;>
        simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hP_lt b' j' (ch' 0)
    · funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [congrFun (congrFun ho 1) 0, ← hb', ← hmsg, hbob_sim]; rfl
    · rw [congrFun (congrFun ho 0) 0, congrFun (congrFun ho 1) 0]; rfl
  · rfl

private theorem deal211ROTSend_recover_eq
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hval : validBobViewOut v₁ out) (cA₀ : Bool) :
    let msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    let rc := recoverCoords (bobInput v₁) msg.1 (Bool.xor msg.2.1 (out 0 0).1)
      (Bool.xor msg.2.2 (out 0 0).2)
    deal211ROTSend (rc.1 cA₀) ((out 0 0).1, (out 0 0).2, cA₀, rc.2) = msg := by
  set msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
  rcases hval with ⟨hP, hout1, hsel⟩
  change out 1 = fun _ => deal211ROTBobOut (bobInput v₁) msg at hout1
  have hback := recoverCoords_backward msg.1 (bobInput v₁) (Bool.xor msg.2.1 (out 0 0).1)
    (Bool.xor msg.2.2 (out 0 0).2) cA₀ hP
  have hP' := hback.2.2.2.1
  have hbits := hback.2.2.2.2
  have hdec := congrFun hout1 0
  dsimp only [deal211ROTSend] at ⊢
  dsimp only [deal211ROTBobOut] at hdec
  refine Prod.ext hP' (Prod.ext ?_ ?_)
  · by_cases hc : bobInput v₁ = msg.1.1 ∨ bobInput v₁ = msg.1.2
    · simp only [hc, decide_true, ↓reduceIte] at hbits ⊢
      rw [hbits.1]; cases msg.2.1 <;> cases (out 0 0).1 <;> rfl
    · simp only [hc, decide_false, ↓reduceIte, Bool.false_eq_true] at hbits hdec ⊢
      rw [hbits.2]
      have hsc : (out 1 0).2 =
          Bool.xor msg.2.1 (decide (bobInput v₁ = (unseenPair msg.1).1)) :=
        congrArg Prod.snd hdec
      have hcf : (out 1 0).1 = false := congrArg Prod.fst hdec
      rw [hcf, otSelect_false] at hsel
      rw [← hsel, hsc]
      cases msg.2.1 <;> cases decide (bobInput v₁ = (unseenPair msg.1).1) <;> rfl
  · by_cases hc : bobInput v₁ = msg.1.1 ∨ bobInput v₁ = msg.1.2
    · simp only [hc, decide_true, ↓reduceIte] at hbits hdec ⊢
      rw [hbits.2]
      have hsc : (out 1 0).2 = Bool.xor msg.2.2 (decide (bobInput v₁ = msg.1.1)) :=
        congrArg Prod.snd hdec
      have hct : (out 1 0).1 = true := congrArg Prod.fst hdec
      rw [hct, otSelect_true] at hsel
      rw [← hsel, hsc]
      cases msg.2.2 <;> cases decide (bobInput v₁ = msg.1.1) <;> rfl
    · simp only [hc, decide_false, ↓reduceIte, Bool.false_eq_true] at hbits ⊢
      rw [hbits.1]; cases msg.2.2 <;> cases (out 0 0).2 <;> rfl

private theorem realJoint_deal211ROT_bob_coin_unique
    {b : Fin 4} {msg : Deal211ROTMsg} {s₀ s₁ : Bool} (hP : msg.1.1 < msg.1.2) (cA₀ : Bool)
    {cA' cU' : Bool}
    (hsend : deal211ROTSend
      ((recoverCoords b msg.1 (Bool.xor msg.2.1 s₀) (Bool.xor msg.2.2 s₁)).1 cA₀)
      (s₀, s₁, cA', cU') = msg) :
    cA' = cA₀ ∧
      cU' = (recoverCoords b msg.1 (Bool.xor msg.2.1 s₀) (Bool.xor msg.2.2 s₁)).2 := by
  let rc := recoverCoords b msg.1 (Bool.xor msg.2.1 s₀) (Bool.xor msg.2.2 s₁)
  have hback := recoverCoords_backward msg.1 b (Bool.xor msg.2.1 s₀) (Bool.xor msg.2.2 s₁) cA₀ hP
  have hrec := recoverCoords_forward hback.1 hback.2.1 hback.2.2.1 cA' cU' cA'
  have hP' := congrArg Prod.fst hsend
  have hbo : Bool.xor (deal211ROTSend (rc.1 cA₀) (s₀, s₁, cA', cU')).2.1 s₀ =
      Bool.xor msg.2.1 s₀ := by rw [hsend]
  have hbi : Bool.xor (deal211ROTSend (rc.1 cA₀) (s₀, s₁, cA', cU')).2.2 s₁ =
      Bool.xor msg.2.2 s₁ := by rw [hsend]
  dsimp only [deal211ROTSend] at hP' hbo hbi
  have hx : ∀ x y : Bool, Bool.xor (Bool.xor x y) x = y := fun x y => by cases x <;> cases y <;> rfl
  rw [hx] at hbo hbi
  dsimp only at hrec
  rw [hP', hbo, hbi] at hrec
  refine ⟨?_, hrec.2.1.symm⟩
  by_contra hne_cA
  have hswap : rc.1 cA' = ((rc.1 cA₀).2, (rc.1 cA₀).1) := by
    cases cA' <;> cases cA₀ <;> simp [rc, recoverCoords] at hne_cA ⊢ <;> split_ifs <;> rfl
  exact hback.1 (congrArg Prod.fst (hrec.1.symm.trans hswap))

private noncomputable def realJointBobIntegrand (a : Fin 4 × Fin 4) (b : Fin 4) :
    PMF (((i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val) ×
      ((i : Fin 2) → Fin 1 → Bool × Bool)) :=
  (PMF.uniformOfFintype (Bool × Bool × Bool × Bool)).map fun coins =>
    Prod.map ({1} : Finset (Fin 2)).restrict id
      (let m := deal211ROTSend a coins
       (pairVec (mkAliceView a coins) (mkBobView b m),
        pairVec (fun _ => (coins.1, coins.2.1)) (fun _ => deal211ROTBobOut b m)))

private theorem realJoint_deal211ROT_bob_term_of_cA
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hval : validBobViewOut v₁ out) (cA₀ : Bool) :
    let msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
    let rc := recoverCoords (bobInput v₁) msg.1 (Bool.xor msg.2.1 (out 0 0).1)
      (Bool.xor msg.2.2 (out 0 0).2)
    deal211 (rc.1 cA₀, bobInput v₁) *
      (realJointBobIntegrand (rc.1 cA₀) (bobInput v₁)) (v₁, out) = (384 : ℝ≥0∞)⁻¹ := by
  classical
  set msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
  let rc := recoverCoords (bobInput v₁) msg.1 (Bool.xor msg.2.1 (out 0 0).1)
    (Bool.xor msg.2.2 (out 0 0).2)
  have hback := recoverCoords_backward msg.1 (bobInput v₁) (Bool.xor msg.2.1 (out 0 0).1)
    (Bool.xor msg.2.2 (out 0 0).2) cA₀ hval.1
  have hm : (rc.1 cA₀, bobInput v₁) ∈ deal211.support :=
    mem_support_deal211.mpr ⟨hback.1, hback.2.1, hback.2.2.1⟩
  change deal211 (rc.1 cA₀, bobInput v₁) *
    (realJointBobIntegrand (rc.1 cA₀) (bobInput v₁)) (v₁, out) = (384 : ℝ≥0∞)⁻¹
  rw [deal211_apply_of_mem hm, realJointBobIntegrand, PMF.map_apply,
    tsum_eq_single ((out 0 0).1, (out 0 0).2, cA₀, rc.2)]
  · have hm_eq := deal211ROTSend_recover_eq hval cA₀
    have hview : singletonView (mkBobView (bobInput v₁)
        (deal211ROTSend (rc.1 cA₀) ((out 0 0).1, (out 0 0).2, cA₀, rc.2))) = v₁ := by
      funext ⟨i, hi⟩
      obtain rfl := Finset.mem_singleton.mp hi
      exact PartyView.ext rfl rfl (Prod.ext (funext fun _ => hm_eq) rfl)
    have ho : pairVec (fun _ : Fin 1 => ((out 0 0).1, (out 0 0).2))
        (fun _ => deal211ROTBobOut (bobInput v₁)
          (deal211ROTSend (rc.1 cA₀) ((out 0 0).1, (out 0 0).2, cA₀, rc.2))) =
        out := funext fun i => funext fun j => by
      fin_cases i <;> fin_cases j <;> dsimp only [pairVec]
      · rfl
      · rw [hm_eq, ← congrFun hval.2.1 0]; rfl
    split_ifs with heq
    · rw [PMF.uniformOfFintype_apply,
        ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    · exact absurd (Prod.ext (by
        funext ⟨i, hi⟩
        obtain rfl := Finset.mem_singleton.mp hi
        exact congrFun hview ⟨1, Finset.mem_singleton_self 1⟩) ho).symm heq
  · rintro ⟨s₀', s₁', cA', cU'⟩ hne
    split_ifs with heq
    · exfalso; apply hne
      have hvw := congrFun (congrArg Prod.fst heq) ⟨1, Finset.mem_singleton_self 1⟩
      have ho := congrArg Prod.snd heq
      have hs0 : s₀' = (out 0 0).1 := (congrArg Prod.fst (congrFun (congrFun ho 0) 0)).symm
      have hs1 : s₁' = (out 0 0).2 := (congrArg Prod.snd (congrFun (congrFun ho 0) 0)).symm
      subst hs0; subst hs1
      have hmsg : deal211ROTSend (rc.1 cA₀) ((out 0 0).1, (out 0 0).2, cA', cU') = msg :=
        (congrFun (congrArg (fun x => x.received.1) hvw) rfl).symm
      have hcu := realJoint_deal211ROT_bob_coin_unique hval.1 cA₀ hmsg
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext hcu.1 hcu.2))
    · rfl

private theorem realJoint_deal211ROT_bob_zero_of_ne
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool}
    {a' : Fin 4 × Fin 4} {b' : Fin 4}
    (hcond : ¬(b' = bobInput v₁ ∧
      (a' = (recoverCoords (bobInput v₁) ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).1
          (Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.1 (out 0 0).1)
          (Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.2
            (out 0 0).2)).1 false ∨
       a' = (recoverCoords (bobInput v₁) ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).1
          (Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.1 (out 0 0).1)
          (Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.2
            (out 0 0).2)).1 true))) :
    deal211 (a', b') * (realJointBobIntegrand a' b') (v₁, out) = 0 := by
  by_cases hab : (a', b') ∈ deal211.support
  · refine mul_eq_zero_of_right _ ?_
    rw [realJointBobIntegrand, PMF.map_apply, tsum_eq_zero_iff]
    rintro ⟨s₀', s₁', cA', cU'⟩
    split_ifs with heq
    · exfalso; apply hcond
      have hvw := congrFun (congrArg Prod.fst heq) ⟨1, Finset.mem_singleton_self 1⟩
      have ho := congrArg Prod.snd heq
      have hb' : b' = bobInput v₁ := (congrArg PartyView.input hvw).symm
      subst hb'
      have hs0 : s₀' = (out 0 0).1 := (congrArg Prod.fst (congrFun (congrFun ho 0) 0)).symm
      have hs1 : s₁' = (out 0 0).2 := (congrArg Prod.snd (congrFun (congrFun ho 0) 0)).symm
      subst hs0; subst hs1
      have hmsg := (congrFun (congrArg (fun x => x.received.1) hvw) rfl).symm
      obtain ⟨h01, hb0, hb1⟩ := mem_support_deal211.mp hab
      have hrec := (recoverCoords_forward h01 hb0 hb1 cA' cU' cA').1
      have hsend : deal211ROTSend a' ((out 0 0).1, (out 0 0).2, cA', cU') =
          (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl := hmsg
      have hP' := congrArg Prod.fst hsend
      have hbo : Bool.xor (deal211ROTSend a' ((out 0 0).1, (out 0 0).2, cA', cU')).2.1
          (out 0 0).1 =
          Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.1 (out 0 0).1 := by
        rw [hsend]
      have hbi : Bool.xor (deal211ROTSend a' ((out 0 0).1, (out 0 0).2, cA', cU')).2.2
          (out 0 0).2 =
          Bool.xor ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl).2.2 (out 0 0).2 := by
        rw [hsend]
      dsimp only [deal211ROTSend] at hP' hbo hbi
      have hx : ∀ x y : Bool, Bool.xor (Bool.xor x y) x = y := fun x y => by
        cases x <;> cases y <;> rfl
      rw [hx] at hbo hbi
      rw [hP', hbo, hbi] at hrec
      refine ⟨rfl, ?_⟩
      cases cA' <;> [exact Or.inl hrec.symm; exact Or.inr hrec.symm]
    · rfl
  · have hzero : deal211 (a', b') = 0 := by
      by_contra hne
      rw [PMF.mem_support_iff] at hab
      exact hab hne
    simp [hzero]

private theorem realJoint_deal211ROT_bob_of_valid
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hval : validBobViewOut v₁ out) :
    ((dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld {1})) (v₁, out) =
      (192 : ℝ≥0∞)⁻¹ := by
  classical
  set msg := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl
  let rc := recoverCoords (bobInput v₁) msg.1 (Bool.xor msg.2.1 (out 0 0).1)
    (Bool.xor msg.2.2 (out 0 0).2)
  rw [dealSource_bind_realJoint, realCorrelated_deal211ROTProto_eq, PMF.map_bind, PMF.bind_apply]
  have houter : ∀ ab : (Fin 4 × Fin 4) × Fin 4,
      deal211 ab * (realJointBobIntegrand ab.1 ab.2) (v₁, out) =
        if ab.2 = bobInput v₁ ∧ (ab.1 = rc.1 false ∨ ab.1 = rc.1 true)
        then (384 : ℝ≥0∞)⁻¹ else 0 := by
    rintro ⟨a', b'⟩
    by_cases hcond : b' = bobInput v₁ ∧ (a' = rc.1 false ∨ a' = rc.1 true)
    · rcases hcond with ⟨rfl, rfl | rfl⟩
      · simp only [↓reduceIte, true_and, true_or]
        exact realJoint_deal211ROT_bob_term_of_cA hval false
      · simp only [↓reduceIte, true_and, or_true]
        exact realJoint_deal211ROT_bob_term_of_cA hval true
    · simp only [hcond, ↓reduceIte]
      exact realJoint_deal211ROT_bob_zero_of_ne hcond
  have hsum_eq : (∑' x : (Fin 4 × Fin 4) × Fin 4,
        deal211 x * (PMF.map (Prod.map ({1} : Finset (Fin 2)).restrict id)
          (match x with
          | (a, b) => (PMF.uniformOfFintype (Bool × Bool × Bool × Bool)).map fun coins =>
            let msg := deal211ROTSend a coins
            (pairVec (mkAliceView a coins) (mkBobView b msg),
              pairVec (fun _ => (coins.1, coins.2.1)) (fun _ => deal211ROTBobOut b msg))))
          (v₁, out)) =
      ∑' ab : (Fin 4 × Fin 4) × Fin 4,
        if ab.2 = bobInput v₁ ∧ (ab.1 = rc.1 false ∨ ab.1 = rc.1 true)
        then (384 : ℝ≥0∞)⁻¹ else 0 := by
    refine tsum_congr fun ⟨a', b'⟩ => ?_
    dsimp only
    rw [PMF.map_comp]
    exact houter (a', b')
  rw [hsum_eq, tsum_fintype, ← Finset.sum_filter]
  have hne : rc.1 false ≠ rc.1 true := by
    intro heq
    have hback0 := recoverCoords_backward msg.1 (bobInput v₁) (Bool.xor msg.2.1 (out 0 0).1)
      (Bool.xor msg.2.2 (out 0 0).2) false hval.1
    have hrec : (rc.1 false).1 = (rc.1 true).2 := by
      dsimp only [rc, recoverCoords]; split_ifs <;> rfl
    have hrec2 : (rc.1 false).2 = (rc.1 true).2 := congrArg Prod.snd heq
    exact hback0.1 (hrec.trans hrec2.symm)
  have hfilt : (Finset.univ.filter fun ab : (Fin 4 × Fin 4) × Fin 4 =>
      ab.2 = bobInput v₁ ∧ (ab.1 = rc.1 false ∨ ab.1 = rc.1 true)) =
      {(rc.1 false, bobInput v₁), (rc.1 true, bobInput v₁)} := by
    ext ⟨a', b'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    tauto
  rw [hfilt, Finset.sum_pair (fun h => hne (congrArg Prod.fst h)), ← two_mul,
    show (384 : ℝ≥0∞) = 2 * 192 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem realJoint_deal211ROT_bob_of_not_valid
    {v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val}
    {out : (i : Fin 2) → Fin 1 → Bool × Bool} (hn : ¬ validBobViewOut v₁ out) :
    ((dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld {1})) (v₁, out) = 0 := by
  rw [dealSource_bind_realJoint, realCorrelated_deal211ROTProto_eq, PMF.map_bind, PMF.bind_apply,
    tsum_eq_zero_iff]
  rintro ⟨a', b'⟩
  by_cases hab : (a', b') ∈ deal211.support
  · obtain ⟨h01, hb0, hb1⟩ := mem_support_deal211.mp hab
    refine mul_eq_zero_of_right _ ?_
    dsimp only
    rw [PMF.map_comp]
    change (realJointBobIntegrand a' b') (v₁, out) = 0
    rw [realJointBobIntegrand, PMF.map_apply, tsum_eq_zero_iff]
    rintro ⟨s₀', s₁', cA', cU'⟩
    split_ifs with heq
    · exfalso; apply hn
      have hvw := congrFun (congrArg Prod.fst heq) ⟨1, Finset.mem_singleton_self 1⟩
      have ho := congrArg Prod.snd heq
      have hb' : b' = bobInput v₁ := (congrArg PartyView.input hvw).symm
      have hmsg := (congrFun (congrArg (fun x => x.received.1) hvw) rfl).symm
      have hcore := (deal211ROTBobOut_send_core a' b' cA' cU' h01 hb0 hb1).1
      have hbob := deal211ROTBobOut_send h01 hb0 hb1 s₀' s₁' cA' cU'
      dsimp only at hvw ho hb' hmsg
      refine ⟨?_, ?_, ?_⟩
      · rw [← congrArg Prod.fst hmsg]; exact hcore
      · funext j; obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [congrFun (congrFun ho 1) 0, ← hb', ← hmsg]; rfl
      · rw [congrFun (congrFun ho 0) 0, congrFun (congrFun ho 1) 0]
        dsimp only [Prod.map, id, pairVec]
        rw [hbob.1]
    · rfl
  · have hzero : deal211 (a', b') = 0 := by
      by_contra hne
      rw [PMF.mem_support_iff] at hab
      exact hab hne
    simp [hzero]

private theorem eval_idealJoint_deal211ROT_bob_eq :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} deal211ROTSimBob fun _ => ()) =
      (dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld {1}) := by
  ext ⟨v₁, out⟩
  by_cases hval : validBobViewOut v₁ out
  · exact (idealJoint_deal211ROT_bob_of_valid hval).trans
      (realJoint_deal211ROT_bob_of_valid hval).symm
  · exact (idealJoint_deal211ROT_bob_of_not_valid hval).trans
      (realJoint_deal211ROT_bob_of_not_valid hval).symm

/-- Combined setup simulator for `deal211ROTProto` across all proper coalitions. -/
noncomputable def deal211ROTSim (I : Finset (Fin 2)) :
    SetupSimulator deal211ROTSc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) I :=
  if h0 : I = {0} then h0 ▸ deal211ROTSimAlice
  else if h1 : I = {1} then h1 ▸ deal211ROTSimBob
  else fun _ _ => pure fun i => match i.val with
    | ⟨0, _⟩ => mkAliceView (0, 0) (false, false, false, false)
    | ⟨1, _⟩ => mkBobView 0 ((0, 0), false, false)

private theorem eval_idealJoint_deal211ROT_empty_eq :
    ProbComp.eval (idealJoint (rotFunctionality 1) ∅ (deal211ROTSim ∅) fun _ => ()) =
      (dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld ∅) := by
  have hL : ProbComp.eval (idealJoint (rotFunctionality 1) ∅ (deal211ROTSim ∅) fun _ => ()) =
      (ProbComp.eval (idealJoint (rotFunctionality 1) {0} deal211ROTSimAlice fun _ => ())).map
        (fun p => (fun i => False.elim (Finset.notMem_empty i.val i.property), p.2)) := by
    simp only [eval_idealJoint, eval_rotFunctionality, idealROT, deal211ROTSim,
      show (∅ : Finset (Fin 2)) ≠ {0} by decide, ↓reduceDIte,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide, ProbComp.eval_pure, PMF.pure_map,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1 with y : 1
    refine Eq.trans ?_ (PMF.map_const _ (fun i : (∅ : Finset (Fin 2)) =>
      False.elim (Finset.notMem_empty i.val i.property), y)).symm
    exact congrArg PMF.pure (Prod.ext (funext fun i : (∅ : Finset (Fin 2)) =>
      False.elim (Finset.notMem_empty i.val i.property)) rfl)
  have hR : (dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld ∅) =
      ((dealSource deal211).bind (deal211ROTProto.realJoint noOracleWorld {0})).map
        (fun p => (fun i => False.elim (Finset.notMem_empty i.val i.property), p.2)) := by
    rw [dealSource_bind_realJoint, dealSource_bind_realJoint, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun p => ?_)
    exact Prod.ext (funext fun i => False.elim (Finset.notMem_empty i.val i.property)) rfl
  rw [hL, hR, eval_idealJoint_deal211ROT_alice_eq]

/-- Tightness at `k = 1`: `deal211ROTProto` realizes `rotFunctionality 1` with
`PerfectSemiHonestPrivateProperWithSetup` over `dealSource deal211`. -/
theorem perfectSemiHonestPrivate_deal211ROTProto :
    PerfectSemiHonestPrivateProperWithSetup deal211ROTProto noOracleWorld
      (fun _ => dealSource deal211) (rotFunctionality 1) deal211ROTSim := by
  intro I hI x
  have hx : x = fun _ => () := funext fun _ => rfl
  subst hx
  have hcases : I = ∅ ∨ I = {0} ∨ I = {1} := by revert hI I; decide
  rcases hcases with rfl | rfl | rfl
  · exact eval_idealJoint_deal211ROT_empty_eq
  · simpa [deal211ROTSim] using eval_idealJoint_deal211ROT_alice_eq
  · simpa [deal211ROTSim] using eval_idealJoint_deal211ROT_bob_eq

/-- Concrete zero-error `Game.IndistinguishableWithin` guarantee for `deal211ROTProto` against any
proper coalition `I n ≠ Finset.univ` and arbitrary adversary resource predicate `Within`. -/
theorem deal211ROTProto_indistinguishableWithin {Resource : Type*}
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (Within : ℕ → Resource → (∀ n, (((i : I n) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val) ×
      ((i : Fin 2) → Fin 1 → Bool × Bool)) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211)
        I (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 1) (fun _ => deal211ROTSim)
        I (fun _ _ => ()))
      Within (fun _ _ => 0) :=
  corrSemiHonest_indistinguishableWithin_of_perfect
    (fun _ => deal211ROTProto) (fun _ _ => dealSource deal211) (fun _ => rotFunctionality 1)
    (fun _ => deal211ROTSim) I hI (fun _ => perfectSemiHonestPrivate_deal211ROTProto)
    (fun _ _ => ()) Within

end Deal211ROTTightness

/-! ### Explicit `k = 2` concrete distinguishing attack on `deal211` -/

section Deal211LeakTwoROT

/-- 2-round schedule for the leaky `2`-ROT attempt over `deal211`: round 1 runs `deal211ROTProto`
on slot 0 and round 2 sends Alice's slot-1 bit-pair directly to Bob. -/
abbrev deal211LeakTwoROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 Deal211ROTMsg, .message 0 1 (Bool × Bool)]

/-- Private coins for `deal211LeakTwoROTProto`: Alice flips slot-0 coins plus `(t₀, t₁)` and
Bob flips his slot-1 choice bit `c₁`. -/
abbrev Deal211LeakTwoROTCoins (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => (Bool × Bool × Bool × Bool) × (Bool × Bool)
  | ⟨1, _⟩ => Bool

/-- Explicit `2`-ROT protocol over `deal211` that realizes exact `2`-ROT output correctness by
implementing slot 0 via `deal211ROTProto` and leaking Alice's slot-1 pair `(t₀, t₁)`. -/
noncomputable def deal211LeakTwoROTProto :
    Protocol 2 noOracleSpec deal211LeakTwoROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins (fun _ => Fin 2 → Bool × Bool) where
  sampleCoins := pairVec (ProbComp.uniform ((Bool × Bool × Bool × Bool) × (Bool × Bool)))
    (ProbComp.uniform Bool)
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, c0, _⟩ => deal211ROTSend a c0)
      (.message (sender := 0) (receiver := 1) (fun ⟨⟨_, _, c1⟩, _⟩ => c1)
        (.done fun i => match i with
          | ⟨0, _⟩ => fun ⟨⟨⟨_, (s₀, s₁, _, _), c1⟩, _⟩, _⟩ j => match j with
            | ⟨0, _⟩ => (s₀, s₁)
            | ⟨1, _⟩ => c1
          | ⟨1, _⟩ => fun ⟨⟨⟨b, c1⟩, r0⟩, r1⟩ j => match j with
            | ⟨0, _⟩ => deal211ROTBobOut b (r0 rfl)
            | ⟨1, _⟩ => (c1, otSelect (r1 rfl) c1)))

private def defaultLeakAliceRecv : deal211LeakTwoROTSc.Received 0 :=
  (fun h => absurd h (by decide), (fun h => absurd h (by decide), ()))

private theorem eq_defaultLeakAliceRecv (r : deal211LeakTwoROTSc.Received 0) :
    r = defaultLeakAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide))
    (Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl)

private def mkLeakAliceView (a : Fin 4 × Fin 4)
    (coins : (Bool × Bool × Bool × Bool) × (Bool × Bool)) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 0 :=
  ⟨a, coins, defaultLeakAliceRecv⟩

private def mkLeakBobView (b : Fin 4) (ch1 : Bool) (m0 : Deal211ROTMsg) (c1 : Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 1 :=
  ⟨b, ch1, (fun _ => m0, (fun _ => c1, ()))⟩

private theorem realCorrelated_deal211LeakTwoROTProto_eq :
    realCorrelated deal211LeakTwoROTProto deal211 =
      deal211.bind fun (a, b) =>
        (PMF.uniformOfFintype ((Bool × Bool × Bool × Bool) × (Bool × Bool))).bind
          fun (c0, c1) => (PMF.uniformOfFintype Bool).map fun ch1 =>
            let m0 := deal211ROTSend a c0
            let views : (i : Fin 2) →
                PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
                  Deal211LeakTwoROTCoins deal211LeakTwoROTSc i :=
              pairVec (mkLeakAliceView a (c0, c1)) (mkLeakBobView b ch1 m0 c1)
            let out : (i : Fin 2) → Fin 2 → Bool × Bool :=
              pairVec (fun j => match j with | ⟨0, _⟩ => (c0.1, c0.2.1) | ⟨1, _⟩ => c1)
                (fun j => match j with
                  | ⟨0, _⟩ => deal211ROTBobOut b m0
                  | ⟨1, _⟩ => (ch1, otSelect c1 ch1))
            (views, out) := by
  dsimp only [realCorrelated]
  congr 1 with ⟨a, b⟩ : 1
  rw [show (Fin.cases a fun _ => b : (i : Fin 2) → Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) i) =
      mkDealInput a b from funext fun i => by fin_cases i <;> rfl]
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi deal211LeakTwoROTProto.sampleCoins) =
      (PMF.uniformOfFintype ((Bool × Bool × Bool × Bool) × (Bool × Bool))).bind fun r0 =>
        (PMF.uniformOfFintype Bool).map fun r1 =>
          (pairVec r0 r1 : (i : Fin 2) → Deal211LeakTwoROTCoins i) := by
    rw [eval_pi_fin2 deal211LeakTwoROTProto.sampleCoins]
    dsimp only [deal211LeakTwoROTProto, pairVec]
    simp only [ProbComp.eval_uniform]
  rw [hpi, PMF.bind_bind]
  congr 1 with r0 : 1
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  congr 1 with r1 : 1
  dsimp only [Function.comp_def]
  have hsteps :
      deal211LeakTwoROTProto.steps.evalWith noOracleWorld
        (fun i => (mkDealInput a b i, (pairVec r0 r1 : (i : Fin 2) → Deal211LeakTwoROTCoins i) i)) =
      let m := Round.deliverMessage (deal211ROTSend a r0.1)
      PMF.pure (fun k => (m k, (Round.deliverMessage r0.2 k, ()))) :=
    steps_evalWith_two_msg _ _ _ _
  rw [hsteps, PMF.pure_map]
  dsimp only [deal211LeakTwoROTProto, Protocol.outputOfView, Steps.outputAt]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultLeakAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> fin_cases j <;> rfl

/-- `deal211LeakTwoROTProto` achieves exact `2`-ROT correctness on every supported execution over
`deal211`. -/
theorem deal211LeakTwoROTProto_correct :
    ∀ ω ∈ (realCorrelated deal211LeakTwoROTProto deal211).support, ∀ j : Fin 2,
      (ω.2 1 j).2 = otSelect (ω.2 0 j) (ω.2 1 j).1 := by
  rintro ⟨views, out⟩ hω j
  rw [realCorrelated_deal211LeakTwoROTProto_eq, PMF.mem_support_bind_iff] at hω
  rcases hω with ⟨⟨a, b⟩, hab, hω⟩
  obtain ⟨h01, hb0, hb1⟩ := mem_support_deal211.mp hab
  rw [PMF.mem_support_bind_iff] at hω
  rcases hω with ⟨⟨⟨s₀, s₁, cA, cU⟩, c1⟩, _, hω⟩
  rw [PMF.mem_support_map_iff] at hω
  rcases hω with ⟨ch1, _, hω⟩
  rw [← hω]
  fin_cases j
  · have hbob := (deal211ROTBobOut_send h01 hb0 hb1 s₀ s₁ cA cU).1
    exact (congrArg Prod.snd hbob).trans
      (congrArg (otSelect (s₀, s₁)) (congrArg Prod.fst hbob).symm)
  · rfl

/-- Explicit distinguisher against corrupt Bob (`{1}`) testing whether his leaked slot-1 bit-pair
agrees with Alice's unselected slot-1 bit `otSelect (out 0 1) (!(out 1 1).1)`. -/
def leakTwoROTDistinguisher :
    (((i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins deal211LeakTwoROTSc i.val) ×
      ((i : Fin 2) → Fin 2 → Bool × Bool)) → ProbComp Bool :=
  fun (v₁, out) =>
    let (_, r1, _) := (v₁ ⟨1, Finset.mem_singleton_self 1⟩).received
    pure (decide (otSelect (r1 rfl) (!(out 1 1).1) = otSelect (out 0 1) (!(out 1 1).1)))

private theorem eval_corrSemiHonestRealGame_deal211LeakTwoROT :
    corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 = PMF.pure true := by
  rw [corrSemiHonestRealGame, dealSource_bind_realJoint, realCorrelated_deal211LeakTwoROTProto_eq]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map]
  calc _ = (deal211.bind fun ⟨a, b⟩ =>
        (PMF.uniformOfFintype ((Bool × Bool × Bool × Bool) × (Bool × Bool))).bind fun ⟨c0, c1⟩ =>
          (PMF.uniformOfFintype Bool).bind fun _ => PMF.pure true) := by
        congr 1 with ⟨a, b⟩ : 1; congr 1 with ⟨c0, c1⟩ : 1; congr 1 with ch1 : 1
        simp [leakTwoROTDistinguisher, pairVec, mkLeakBobView]
    _ = PMF.pure true := by simp [PMF.bind_const]

private theorem idealROT_two_reparam :
    idealROT 2 =
      (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind fun rb =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).map fun ub =>
          pairVec (F := fun _ => Fin 2 → Bool × Bool)
            (fun j => if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j)) rb := by
  rw [idealROT]
  relabel_uniform (fun sc : (Fin 2 → Bool × Bool) × (Fin 2 → Bool) =>
    (fun j => (sc.2 j, otSelect (sc.1 j) (sc.2 j)),
      fun j => otSelect (sc.1 j) (!(sc.2 j)))) with sc
  · rintro ⟨s₁, c₁⟩ ⟨s₂, c₂⟩ h
    obtain ⟨hr, hu⟩ := Prod.mk.inj h
    obtain rfl : c₁ = c₂ := funext fun j => congrArg Prod.fst (congrFun hr j)
    refine Prod.ext (funext fun j => ?_) rfl
    have hrj := congrArg Prod.snd (congrFun hr j)
    have huj := congrFun hu j
    cases h1 : c₁ j <;> simp_all [otSelect, Prod.ext_iff]
  · funext i; fin_cases i
    · exact funext fun j => by
        dsimp only [pairVec]
        by_cases h1 : sc.2 j = true <;>
          simp only [h1, Bool.false_eq_true, ↓reduceIte, otSelect] <;> rfl
    · rfl

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 =
      PMF.uniformOfFintype Bool := by
  rw [corrSemiHonestIdealGame, ProbComp.eval_bind, eval_idealJoint, eval_rotFunctionality,
    idealROT_two_reparam, PMF.bind_bind]
  simp only [PMF.bind_bind, PMF.bind_map]
  have hdrop : (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind (fun rb =>
      (ProbComp.eval (S 0 {1} (fun _ => ())
        (({1} : Finset (Fin 2)).restrict
          (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)))).bind
            fun v₁ =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).map fun ub =>
          decide (otSelect ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl) (!(rb 1).1) =
            ub 1)) =
      PMF.uniformOfFintype Bool := by
    calc _ = (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind (fun rb =>
          (ProbComp.eval (S 0 {1} (fun _ => ())
            (({1} : Finset (Fin 2)).restrict
              (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)))).bind
                fun _ => PMF.uniformOfFintype Bool) := by
          congr 1 with rb : 1; congr 1 with v₁ : 1
          let target :=
            otSelect ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl) (!(rb 1).1)
          have hproj : (PMF.uniformOfFintype (Fin 2 → Bool)).map (fun ub => ub 1) =
              PMF.uniformOfFintype Bool := by
            let e1 : (Fin 2 → Bool) ≃ Bool × Bool :=
              { toFun := fun f => (f 0, f 1)
                invFun := fun p => Fin.cases p.1 (fun _ => p.2)
                left_inv := fun f => funext fun j => by fin_cases j <;> rfl
                right_inv := fun _ => rfl }
            rw [← uniformOfFintype_map_equiv e1.symm, PMF.map_comp]
            exact uniformOfFintype_prod_map_snd
          rw [show (fun ub : Fin 2 → Bool => decide (target = ub 1)) =
              (fun b => decide (target = b)) ∘ (fun ub : Fin 2 → Bool => ub 1) from rfl,
            ← PMF.map_comp, hproj]
          let sw : Bool ≃ Bool :=
            { toFun := fun b => decide (target = b)
              invFun := fun b => if target then b else !b
              left_inv := fun b => by cases target <;> cases b <;> rfl
              right_inv := fun b => by cases target <;> cases b <;> rfl }
          exact uniformOfFintype_map_equiv sw
      _ = PMF.uniformOfFintype Bool := by simp [PMF.bind_const]
  rw [← hdrop]
  congr 1 with rb : 1
  have hres : ∀ ub : Fin 2 → Bool,
      (({1} : Finset (Fin 2)).restrict (pairVec (F := fun _ => Fin 2 → Bool × Bool)
        (fun j => if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j)) rb)) =
      (({1} : Finset (Fin 2)).restrict
        (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)) :=
    fun ub => funext fun ⟨i, hi⟩ => by obtain rfl := Finset.mem_singleton.mp hi; rfl
  simp only [hres, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1 with v₁ : 1
  rw [← PMF.bind_pure_comp]
  congr 1 with ub : 1
  dsimp only [leakTwoROTDistinguisher, ProbComp.eval_pure, Function.comp_def, pairVec]
  by_cases hc : (rb 1).1 = true <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte, otSelect, Bool.not_true, Bool.not_false]

/-- Against every setup simulator `S`, `leakTwoROTDistinguisher` distinguishes
`deal211LeakTwoROTProto` from ideal `2`-ROT with exact advantage `1 / 2`. -/
theorem advantage_deal211LeakTwoROT_eq_half
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    Game.advantage
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0)
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0) = 1 / 2 := by
  rw [eval_corrSemiHonestRealGame_deal211LeakTwoROT,
    eval_corrSemiHonestIdealGame_deal211LeakTwoROT S]
  rw [Game.advantage, Game.succProbability, Game.succProbability]
  simp only [PMF.pure_apply, PMF.uniformOfFintype_apply, ↓reduceIte, NNReal.nndist_eq,
    ENNReal.toNNReal_one, ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat, Fintype.card_bool,
    Nat.cast_ofNat]
  rw [show (1 / 2 : ℝ≥0) = 2⁻¹ from one_div 2,
    show (2⁻¹ - 1 : ℝ≥0) = 0 from tsub_eq_zero_of_le (by norm_num),
    show (1 - 2⁻¹ : ℝ≥0) = 2⁻¹ from by
      rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
      push_cast; norm_num,
    max_eq_left (by norm_num)]

/-- Concrete `Game.IndistinguishableWithin` refutation for `deal211LeakTwoROTProto`: under any
resource predicate `Within` admitting `leakTwoROTDistinguisher` at `(0, r)`, no simulator `S` can
achieve `Game.IndistinguishableWithin` advantage strictly below `1 / 2`. -/
theorem not_deal211LeakTwoROT_indistinguishableWithin_lt {Resource : Type*}
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I)
    (Within : ℕ → Resource → (ℕ → (((i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211LeakTwoROTCoins deal211LeakTwoROTSc i.val) ×
      ((i : Fin 2) → Fin 2 → Bool × Bool)) → ProbComp Bool) → Prop)
    (ε : ℕ → Resource → ℝ≥0) (r : Resource)
    (hD : Within 0 r fun _ => leakTwoROTDistinguisher) (hlt : ε 0 r < 1 / 2) :
    ¬ Game.IndistinguishableWithin
      (corrSemiHonestRealGame (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
        (fun _ => {1}) (fun _ _ => ()))
      (corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
        (fun _ => {1}) (fun _ _ => ()))
      Within ε :=
  not_corrSemiHonest_indistinguishableWithin_lt
    (fun _ => deal211LeakTwoROTProto) (fun _ _ => dealSource deal211)
    (fun _ => rotFunctionality 2) S (fun _ => {1}) (fun _ _ => ()) Within ε 0 r
    (fun _ => leakTwoROTDistinguisher) hD
    (hlt.trans_eq (advantage_deal211LeakTwoROT_eq_half S).symm)

end Deal211LeakTwoROT

end Cslib.Crypto.Protocols.OT
