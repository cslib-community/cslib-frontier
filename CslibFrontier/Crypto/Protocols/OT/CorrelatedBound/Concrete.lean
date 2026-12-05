/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.DealClient
public import CslibFrontier.Crypto.Protocols.OT.Tetrahedral
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product

/-!
# Concrete Semi-Honest Correlated-Source OT Bounds and Sharpness

Resource-indexed concrete `Game.IndistinguishableWithin` security games, impossibility results,
explicit `1`-ROT tightness via `Cslib.Crypto.Protocols.OT.Tetrahedral`, and an explicit `2`-ROT
distinguishing attack for two-party plain-channel protocols over correlated randomness
(`Cslib.Crypto.Protocols.OT.CorrelatedBound.Protocol` and
`Cslib.Crypto.Protocols.OT.CorrelatedBound.DealClient`).

## Main definitions

* `Cslib.Crypto.Protocols.OT.corrSemiHonestRealGame`,
  `Cslib.Crypto.Protocols.OT.corrSemiHonestIdealGame`: concrete real-vs-ideal coalition
  distinguishing games for correlated-setup protocols.
* `Cslib.Crypto.Protocols.OT.eqViewDistinguisher`: point-equality view distinguisher.
* `Cslib.Crypto.Protocols.OT.deal211ROTSc`, `Cslib.Crypto.Protocols.OT.Deal211ROTCoins`,
  `Cslib.Crypto.Protocols.OT.deal211ROTProto`, `Cslib.Crypto.Protocols.OT.deal211ROTSim`:
  1-round 0-coin `1`-ROT protocol and setup simulator over `deal211` wrapping
  `Tetrahedral.aliceTable` and `Tetrahedral.bobTable`.
* `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTSc`,
  `Cslib.Crypto.Protocols.OT.Deal211LeakTwoROTCoins`,
  `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTProto`,
  `Cslib.Crypto.Protocols.OT.leakTwoROTDistinguisher`: `2`-ROT protocol over `deal211` realizing
  `idealROT 2` outputs while leaking Alice's slot-1 bits, together with its distinguisher.

## Main results

* `Cslib.Crypto.Protocols.OT.advantage_corrSemiHonest_eq_zero_of_perfect`,
  `Cslib.Crypto.Protocols.OT.corrSemiHonest_indistinguishableWithin_of_perfect`,
  `Cslib.Crypto.Protocols.OT.not_corrSemiHonest_indistinguishableWithin_lt`: zero-advantage and
  concrete-refutation bridges for `MPC.PerfectSemiHonestPrivateProperWithSetup`.
* `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_mutualInfo_lt`,
  `Cslib.Crypto.Protocols.OT.not_corrChosenOT_zeroIndistinguishable_of_mutualInfo_lt`,
  `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_deal211_two_le`,
  `Cslib.Crypto.Protocols.OT.not_corrROT_zeroIndistinguishable_of_deal211Batch_lt`: zero-error
  concrete impossibility when `mutualInfo source < k`.
* `Cslib.Crypto.Protocols.OT.perfectSemiHonestPrivate_deal211ROTProto`,
  `Cslib.Crypto.Protocols.OT.deal211ROTProto_indistinguishableWithin`: `k = 1` tightness over
  `dealSource deal211`.
* `Cslib.Crypto.Protocols.OT.deal211LeakTwoROTProto_correct`,
  `Cslib.Crypto.Protocols.OT.advantage_deal211LeakTwoROT_eq_half`,
  `Cslib.Crypto.Protocols.OT.not_deal211LeakTwoROT_indistinguishableWithin_lt`: exact `idealROT 2`
  output correctness and advantage-`1 / 2` separation against every setup simulator.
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

/-- Perfect proper-coalition privacy with a setup at `n` gives zero distinguishing advantage
between `corrSemiHonestRealGame` and `corrSemiHonestIdealGame` for every distinguisher. -/
theorem advantage_corrSemiHonest_eq_zero_of_perfect {X In Coins Out : ℕ → Fin 2 → Type}
    {sc : ℕ → Schedule 2 noOracleSpec}
    (proto : ∀ n, Protocol 2 noOracleSpec (sc n) (In n) (Coins n) (Out n))
    (setup : ∀ n, ((i : Fin 2) → X n i) → PMF ((i : Fin 2) → In n i))
    (f : ∀ n, Functionality 2 (X n) (Out n))
    (S : ∀ n (I : Finset (Fin 2)), SetupSimulator (sc n) (X n) (In n) (Coins n) (Out n) I)
    (I : ℕ → Finset (Fin 2)) (x : ∀ n (i : Fin 2), X n i)
    (D : ∀ n, (((i : I n) → PartyView (In n) (Coins n) (sc n) i.val) ×
      ((i : Fin 2) → Out n i)) → ProbComp Bool) (n : ℕ)
    (hI : I n ≠ Finset.univ)
    (hPriv : PerfectSemiHonestPrivateProperWithSetup (proto n) noOracleWorld (setup n)
      (f n) (S n)) :
    Game.advantage (corrSemiHonestRealGame proto setup I x D n)
      (corrSemiHonestIdealGame f S I x D n) = 0 := by
  have heq : corrSemiHonestRealGame proto setup I x D n =
      corrSemiHonestIdealGame f S I x D n := by
    simp only [corrSemiHonestRealGame, corrSemiHonestIdealGame, ProbComp.eval_bind]
    rw [← hPriv (I n) hI (x n)]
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
    proto setup f S I x D n (hI n) (hPriv n))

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
@[expose] noncomputable def eqViewDistinguisher {α : Type} (v₀ : α) : α → ProbComp Bool :=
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
  refine (not_le_of_gt hlt) (rot_le_mutualInfo proto source S fun I hI x => ?_)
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

/-! ### Explicit `k = 1` tightness protocol over `deal211` via `Tetrahedral` -/

section Deal211ROTTightness

/-- 1-round plain-channel schedule for `deal211ROTProto` using `Tetrahedral` announcements. -/
abbrev deal211ROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 3)]

/-- Private coins for `deal211ROTProto`: both parties are deterministic given the dealt cards. -/
abbrev Deal211ROTCoins (_ : Fin 2) : Type :=
  Unit

/-- Explicit 1-round 0-coin protocol realizing `rotFunctionality 1` over `dealSource deal211` via
`Tetrahedral.aliceTable` and `Tetrahedral.bobTable`. -/
@[expose] def deal211ROTProto :
    Protocol 2 noOracleSpec deal211ROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) where
  sampleCoins _ := pure ()
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, _⟩ => (Tetrahedral.aliceTable a.1 a.2).1)
      (.done fun i => match i with
        | ⟨0, _⟩ => fun ⟨⟨a, _⟩, _⟩ _ => (Tetrahedral.aliceTable a.1 a.2).2
        | ⟨1, _⟩ => fun ⟨⟨b, _⟩, r0⟩ _ => Tetrahedral.bobTable (r0 rfl) b)

private theorem deal211_eq_map_shuffle :
    deal211 = (PMF.uniformOfFintype (Fin 24)).map
      fun k => ((Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1), Tetrahedral.shuffle k 2) := by
  let perm (k : Fin 24) : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (Tetrahedral.shuffle k)
      (Finite.injective_iff_bijective.mp (Tetrahedral.shuffle_injective k))
  have hinj : Function.Injective perm :=
    fun _ _ h => Tetrahedral.shuffle_index_injective (congrArg (fun e : Equiv.Perm (Fin 4) => ⇑e) h)
  have hsurj : Function.Surjective perm := by
    intro e
    obtain ⟨k, hk⟩ := Tetrahedral.shuffle_complete e e.injective
    exact ⟨k, Equiv.ext (congrFun hk)⟩
  rw [deal211, ← uniformOfFintype_map_equiv (Equiv.ofBijective perm ⟨hinj, hsurj⟩), PMF.map_comp]
  rfl

private def defaultAliceRecv : deal211ROTSc.Received 0 :=
  (fun h => absurd h (by decide), ())

private theorem eq_defaultAliceRecv (r : deal211ROTSc.Received 0) : r = defaultAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl

/-- Unified setup simulator for `deal211ROTProto`: samples uniformly from the matching `Fin 24`
`Tetrahedral` shuffle fiber for `{0}` and `{1}`, and returns an empty tuple for `∅`. -/
@[expose] noncomputable def deal211ROTSim :
    (I : Finset (Fin 2)) →
      SetupSimulator deal211ROTSc (fun _ => Unit) (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins (fun _ => Fin 1 → Bool × Bool) I :=
  fun I _ yI =>
    if h0 : I = {0} then do
      let s := (h0 ▸ yI) ⟨0, Finset.mem_singleton_self 0⟩ 0
      let hex := (by decide :
        ∀ s : Bool × Bool, ∃ k : Fin 24, Tetrahedral.senderOutput k = s) s
      let k ← @ProbComp.uniform {k : Fin 24 // Tetrahedral.senderOutput k = s} inferInstance
        ⟨⟨_, hex.choose_spec⟩⟩
      return h0.symm ▸ singletonView
        ⟨(Tetrahedral.shuffle k.val 0, Tetrahedral.shuffle k.val 1), (),
          (fun h => False.elim (Nat.zero_ne_one (congrArg Fin.val h)), ())⟩
    else if h1 : I = {1} then do
      let r := (h1 ▸ yI) ⟨1, Finset.mem_singleton_self 1⟩ 0
      let hex := (by decide :
        ∀ r : Bool × Bool, ∃ k : Fin 24, Tetrahedral.receiverOutput k = r) r
      let k ← @ProbComp.uniform {k : Fin 24 // Tetrahedral.receiverOutput k = r} inferInstance
        ⟨⟨_, hex.choose_spec⟩⟩
      return h1.symm ▸ singletonView
        ⟨Tetrahedral.shuffle k.val 2, (), (fun _ => Tetrahedral.message k.val, ())⟩
    else
      pure fun ⟨⟨i, hi⟩, _⟩ => match i, hi with
        | 0, _ => ⟨(0, 0), (),
            (fun h => False.elim (Nat.zero_ne_one (congrArg Fin.val h)), ())⟩
        | 1, _ => ⟨(0 : Fin 4), (), (fun _ => 0, ())⟩
        | _ + 2, hi => False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) hi)

private def shuffleViews (k : Fin 24) :
    (i : Fin 2) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i
  | ⟨0, _⟩ => ⟨(Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1), (), defaultAliceRecv⟩
  | ⟨1, _⟩ => ⟨Tetrahedral.shuffle k 2, (), (fun _ => Tetrahedral.message k, ())⟩

private def shuffleOut (k : Fin 24) : (i : Fin 2) → Fin 1 → Bool × Bool :=
  pairVec (fun _ => Tetrahedral.senderOutput k) (fun _ => Tetrahedral.receiverOutput k)

private theorem card_senderOutput_eq :
    ∀ s : Bool × Bool,
      (Finset.univ.filter fun k : Fin 24 => Tetrahedral.senderOutput k = s).card = 6 := by
  decide

private theorem card_receiverOutput_eq :
    ∀ r : Bool × Bool,
      (Finset.univ.filter fun k : Fin 24 => Tetrahedral.receiverOutput k = r).card = 6 := by
  decide

private theorem realCorrelated_deal211_eq {sc : Schedule 2 noOracleSpec} {Coins Out : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Coins Out) :
    realCorrelated proto deal211 = (PMF.uniformOfFintype (Fin 24)).bind fun k =>
      proto.evalWith noOracleWorld
        (Fin.cases (motive := Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
          (cast (rfl : (Fin 4 × Fin 4) = Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) 0)
            (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1))
          fun j => cast (rfl : Fin 4 = Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4) j.succ)
            (Tetrahedral.shuffle k 2)) := by
  dsimp only [realCorrelated]
  rw [deal211_eq_map_shuffle, PMF.bind_map]
  congr 1 with k : 1

private theorem realCorrelated_deal211ROTProto :
    realCorrelated deal211ROTProto deal211 =
      (PMF.uniformOfFintype (Fin 24)).map fun k => (shuffleViews k, shuffleOut k) := by
  rw [realCorrelated_deal211_eq, ← PMF.bind_pure_comp]
  congr 1 with k : 1
  dsimp only [Function.comp_def]
  have hpi : ProbComp.eval (OracleComp.pi deal211ROTProto.sampleCoins) = PMF.pure (fun _ => ()) :=
    ProbComp.eval_pi_pure (fun _ => ())
  rw [Protocol.evalWith_eq, hpi, PMF.pure_bind]
  dsimp only [deal211ROTProto, Protocol.steps]
  rw [Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> rfl

private theorem idealROT_apply (k : ℕ) (y : (i : Fin 2) → Fin k → Bool × Bool) :
    idealROT k y =
      if ∀ j : Fin k, y 1 j = ((y 1 j).1, otSelect (y 0 j) (y 1 j).1)
      then ((8 ^ k : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [idealROT, PMF.map_apply, tsum_fintype]
  split_ifs with hy
  · rw [Finset.sum_eq_single (y 0, fun j => (y 1 j).1)]
    · have heq : Fin.cases (y 0) (fun _ j => ((y 1 j).1, otSelect (y 0 j) (y 1 j).1)) = y := by
        funext i; fin_cases i
        · rfl
        · funext j; exact (hy j).symm
      split_ifs with h1
      · simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        rw [← mul_pow]
        norm_num
      · exact absurd heq.symm h1
    · intro sc _ hsc
      have hne : y ≠ Fin.cases sc.1 fun _ j => (sc.2 j, otSelect (sc.1 j) (sc.2 j)) := by
        intro heq
        exact hsc (Prod.ext (congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 0) heq.symm)
          (funext fun j => congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => (f 1 j).1)
            heq.symm))
      split_ifs with h1
      · exact absurd h1 hne
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun sc _ => ?_
    have hne : y ≠ Fin.cases sc.1 fun _ j => (sc.2 j, otSelect (sc.1 j) (sc.2 j)) := by
      intro heq
      apply hy
      intro j
      have h0 : y 0 j = sc.1 j := congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 0 j) heq
      have h1 : y 1 j = (sc.2 j, otSelect (sc.1 j) (sc.2 j)) :=
        congrArg (fun f : (i : Fin 2) → Fin k → Bool × Bool => f 1 j) heq
      rw [h0, h1]
    split_ifs with h1
    · exact absurd h1 hne
    · rfl

private theorem map_uniform_fin24_apply {β : Type} [DecidableEq β] (f : Fin 24 → β) (x : β) :
    ((PMF.uniformOfFintype (Fin 24)).map f) x =
      (24 : ℝ≥0∞)⁻¹ * (Finset.univ.filter fun k : Fin 24 => f k = x).card := by
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, eq_comm,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem realCorrelated_deal211ROTProto_map_snd :
    (realCorrelated deal211ROTProto deal211).map Prod.snd = idealROT 1 := by
  classical
  rw [realCorrelated_deal211ROTProto, PMF.map_comp]
  dsimp only [Function.comp_def]
  ext out
  rw [map_uniform_fin24_apply, idealROT_apply 1]
  split_ifs with hout
  · have hfilter : (Finset.univ.filter fun k : Fin 24 => shuffleOut k = out) =
        Finset.univ.filter fun k : Fin 24 =>
          Tetrahedral.senderOutput k = out 0 0 ∧
            (Tetrahedral.receiverOutput k).1 = (out 1 0).1 := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 0 0) h,
          congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => (f 1 0).1) h⟩
      · rintro ⟨hs, hc⟩
        funext i
        fin_cases i
        · funext j; obtain rfl : j = 0 := Fin.eq_zero j; exact hs
        · funext j; obtain rfl : j = 0 := Fin.eq_zero j
          exact Prod.ext hc ((Tetrahedral.correctness k).trans
            (by rw [hs, hc]; exact congrArg Prod.snd (hout 0).symm))
    rw [hfilter, Tetrahedral.uniform_output (out 0 0) (out 1 0).1]
    rw [show (24 : ℝ≥0∞) = 8 * 3 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      mul_assoc, Nat.cast_ofNat, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      pow_one, Nat.cast_ofNat]
  · have hempty : (Finset.univ.filter fun k : Fin 24 => shuffleOut k = out) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      apply hout
      intro j
      obtain rfl : j = 0 := Fin.eq_zero j
      rw [← hk]
      exact Prod.ext rfl (Tetrahedral.correctness k)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private theorem idealROT_one_fiber_term_eq {α : Type} [DecidableEq α]
    (V : Fin 24 → α) (key : ((i : Fin 2) → Fin 1 → Bool × Bool) → Fin 24 → Prop)
    [∀ y, DecidablePred (key y)] [∀ y, Nonempty {k : Fin 24 // key y k}]
    (hcard : ∀ y, (Finset.univ.filter fun k : Fin 24 => key y k).card = 6)
    (v : α) (y out : (i : Fin 2) → Fin 1 → Bool × Bool) :
    idealROT 1 y *
      (((PMF.uniformOfFintype {k : Fin 24 // key y k}).map fun k => V k.val).map
        (·, y)) (v, out) =
    if y = out ∧ out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) then
      (8 : ℝ≥0∞)⁻¹ * ((6 : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun k : Fin 24 => key out k ∧ V k = v).card : ℝ≥0∞))
    else 0 := by
  classical
  split_ifs with hy
  · rcases hy with ⟨rfl, hout⟩
    rw [idealROT_apply 1]
    split_ifs with hout'
    · rw [PMF.map_comp, PMF.map_apply, tsum_fintype]
      have hcard6 : Fintype.card {k : Fin 24 // key y k} = 6 := by
        rw [Fintype.card_subtype]; exact hcard y
      simp_rw [PMF.uniformOfFintype_apply, hcard6, Nat.cast_ofNat, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_comm _ (6 : ℝ≥0∞)⁻¹]
      have hbij : (Finset.univ.filter fun k : {k : Fin 24 // key y k} =>
          (v, y) = ((fun x => (x, y)) ∘ fun k => V k.val) k).card =
          (Finset.univ.filter fun k : Fin 24 => key y k ∧ V k = v).card := by
        refine Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, k.property,
              (congrArg Prod.fst (Finset.mem_filter.mp hk).2).symm⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => let ⟨_, hk1, hk2⟩ := Finset.mem_filter.mp hk
            ⟨⟨k, hk1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext hk2.symm rfl⟩, rfl⟩)
      rw [hbij, pow_one, Nat.cast_ofNat]
    · exfalso; apply hout'; intro j; rw [Fin.eq_zero j]; exact hout
  · by_cases hyeq : y = out
    · subst hyeq
      rw [idealROT_apply 1]
      split_ifs with hnot
      · exact absurd (hnot 0) fun h => hy ⟨rfl, h⟩
      · rw [zero_mul]
    · rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ => by
        have hne : ∀ a, ¬(v, out) = (a, y) := fun a h => hyeq (congrArg Prod.snd h).symm
        split_ifs with hm
        · exact absurd hm (hne _)
        · rfl, mul_zero]

private theorem idealROT_one_fiber_sim_eq_real {α : Type} [DecidableEq α]
    (V : Fin 24 → α) (key : ((i : Fin 2) → Fin 1 → Bool × Bool) → Fin 24 → Prop)
    [∀ y, DecidablePred (key y)] [∀ y, Nonempty {k : Fin 24 // key y k}]
    (hcard : ∀ y, (Finset.univ.filter fun k : Fin 24 => key y k).card = 6)
    (_himp : ∀ k out, shuffleOut k = out → key out k)
    (hpriv : ∀ v out, out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) →
      2 * (Finset.univ.filter fun k : Fin 24 => V k = v ∧ shuffleOut k = out).card =
        (Finset.univ.filter fun k : Fin 24 => key out k ∧ V k = v).card) :
    (idealROT 1).bind (fun y =>
      ((PMF.uniformOfFintype {k : Fin 24 // key y k}).map fun k => V k.val).map (·, y)) =
    (PMF.uniformOfFintype (Fin 24)).map fun k => (V k, shuffleOut k) := by
  classical
  ext ⟨v, out⟩
  rw [map_uniform_fin24_apply, PMF.bind_apply]
  by_cases hout : out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1)
  · rw [tsum_eq_single out fun y hy => by
        rw [idealROT_one_fiber_term_eq V key hcard]
        split_ifs with h
        · exact absurd h.1 hy
        · rfl,
      idealROT_one_fiber_term_eq V key hcard]
    split_ifs with h
    · have hprod : (Finset.univ.filter fun k : Fin 24 => (V k, shuffleOut k) = (v, out)) =
          Finset.univ.filter fun k : Fin 24 => V k = v ∧ shuffleOut k = out := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      rw [hprod, ← hpriv v out hout, Nat.cast_mul, Nat.cast_ofNat]
      have hinv : (6 : ℝ≥0∞)⁻¹ * 2 = (3 : ℝ≥0∞)⁻¹ := by
        rw [show (6 : ℝ≥0∞) = 3 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      have h24 : (8 : ℝ≥0∞)⁻¹ * (3 : ℝ≥0∞)⁻¹ = (24 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        norm_num
      rw [mul_comm (2 : ℝ≥0∞) _, ← mul_assoc, mul_assoc (8 : ℝ≥0∞)⁻¹ (6 : ℝ≥0∞)⁻¹ _,
        mul_comm ((Finset.univ.filter _).card : ℝ≥0∞) (2 : ℝ≥0∞), ← mul_assoc (6 : ℝ≥0∞)⁻¹ 2 _,
        hinv, ← mul_assoc (8 : ℝ≥0∞)⁻¹ (3 : ℝ≥0∞)⁻¹ _, h24, mul_comm]
    · exact absurd ⟨rfl, hout⟩ h
  · rw [tsum_eq_zero_iff.mpr fun y => by
        rw [idealROT_one_fiber_term_eq V key hcard]
        split_ifs with h
        · exact absurd h.2 hout
        · rfl]
    have hempty : (Finset.univ.filter fun k : Fin 24 => (V k, shuffleOut k) = (v, out)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k _ hk
      have hso := (congrArg Prod.snd hk).symm
      dsimp only at hso
      apply hout
      rw [hso]
      exact Prod.ext rfl (Tetrahedral.correctness k)
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private theorem fin24_privacy_of_view {View : Type} [DecidableEq View]
    (view : Fin 24 → View) (P Q : Fin 24 → Prop) [DecidablePred P] [DecidablePred Q]
    (hview : ∀ k₀, P k₀ → ∀ k, P k ↔ view k = view k₀)
    (hpriv : ∀ v₀, 2 * (Finset.univ.filter fun k : Fin 24 => view k = v₀ ∧ Q k).card =
      (Finset.univ.filter fun k : Fin 24 => view k = v₀).card) :
    2 * (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k).card =
      (Finset.univ.filter fun k : Fin 24 => P k).card := by
  by_cases hex : ∃ k₀ : Fin 24, P k₀
  · obtain ⟨k₀, hk0⟩ := hex
    have h1 : (Finset.univ.filter fun k : Fin 24 => P k) =
        Finset.univ.filter fun k : Fin 24 => view k = view k₀ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hview k₀ hk0 k]
    have h2 : (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k) =
        Finset.univ.filter fun k : Fin 24 => view k = view k₀ ∧ Q k := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hview k₀ hk0 k]
    rw [h1, h2]
    exact hpriv (view k₀)
  · have h1 : (Finset.univ.filter fun k : Fin 24 => P k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ h => hex ⟨k, h⟩
    have h2 : (Finset.univ.filter fun k : Fin 24 => P k ∧ Q k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ ⟨h, _⟩ => hex ⟨k, h⟩
    rw [h1, h2, Finset.card_empty]

open Classical in
private theorem idealJoint_deal211ROTSim_singleton
    (I : Finset (Fin 2)) (key : ((i : Fin 2) → Fin 1 → Bool × Bool) → Fin 24 → Prop)
    [∀ y, DecidablePred (key y)] [∀ y, Nonempty {k : Fin 24 // key y k}]
    (hcard : ∀ y, (Finset.univ.filter fun k : Fin 24 => key y k).card = 6)
    (himp : ∀ k out, shuffleOut k = out → key out k)
    (hsim : (fun y : (i : Fin 2) → Fin 1 → Bool × Bool =>
        ((ProbComp.eval (deal211ROTSim I (fun _ => ()) (I.restrict y))).map (·, y))) =
      fun y : (i : Fin 2) → Fin 1 → Bool × Bool =>
        ((PMF.uniformOfFintype {k : Fin 24 // key y k}).map
          fun k => I.restrict (shuffleViews k.val)).map (·, y))
    (hpriv : ∀ (v : (i : I) → PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins deal211ROTSc i.val) (out : (i : Fin 2) → Fin 1 → Bool × Bool),
      out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1) →
      2 * (Finset.univ.filter fun k : Fin 24 =>
          I.restrict (shuffleViews k) = v ∧ shuffleOut k = out).card =
        (Finset.univ.filter fun k : Fin 24 =>
          key out k ∧ I.restrict (shuffleViews k) = v).card) :
    ProbComp.eval (idealJoint (rotFunctionality 1) I (deal211ROTSim I) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map (Prod.map I.restrict id) := by
  rw [eval_idealJoint, eval_rotFunctionality, realCorrelated_deal211ROTProto, PMF.map_comp, hsim]
  exact idealROT_one_fiber_sim_eq_real (fun k => I.restrict (shuffleViews k)) key hcard himp hpriv

open Classical in
private theorem idealJoint_deal211ROTSim_zero_filter
    (v₀ : (i : ({0} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (out : (i : Fin 2) → Fin 1 → Bool × Bool)
    (hout : out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1)) :
    (Finset.univ.filter fun k : Fin 24 =>
      ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀ ∧ shuffleOut k = out) =
    Finset.univ.filter fun k : Fin 24 =>
      (Tetrahedral.senderOutput k = out 0 0 ∧
        ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀) ∧
      (Tetrahedral.receiverOutput k).1 = (out 1 0).1 := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, ho⟩
    exact ⟨⟨congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 0 0) ho, hv⟩,
      congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => (f 1 0).1) ho⟩
  · rintro ⟨⟨hs, hv⟩, hc⟩
    refine ⟨hv, funext fun i => ?_⟩
    fin_cases i
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact hs
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact Prod.ext hc
        ((Tetrahedral.correctness k).trans (by rw [hs, hc]; exact congrArg Prod.snd hout.symm))

private theorem idealJoint_deal211ROTSim_zero_agree
    (v₀ : (i : ({0} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (k₀ : Fin 24) (hk0v : ({0} : Finset (Fin 2)).restrict (shuffleViews k₀) = v₀) (k : Fin 24) :
    ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀ ↔
      Tetrahedral.aliceView k = Tetrahedral.aliceView k₀ := by
  constructor
  · intro hv
    have hin :=
      congrArg (fun f => (f ⟨0, Finset.mem_singleton_self 0⟩).input) (hv.trans hk0v.symm)
    dsimp only [Finset.restrict, shuffleViews] at hin
    exact congrArg (fun a : Fin 4 × Fin 4 =>
      Tetrahedral.AliceView.mk a (Tetrahedral.aliceTable a.1 a.2).1
        (Tetrahedral.aliceTable a.1 a.2).2) hin
  · intro ha
    rw [← hk0v]
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    exact congrArg (fun a : Fin 4 × Fin 4 =>
      (⟨a, (), defaultAliceRecv⟩ :
        PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc 0))
      (congrArg Tetrahedral.AliceView.hand ha)

open Classical in
private theorem idealJoint_deal211ROTSim_zero :
    ProbComp.eval (idealJoint (rotFunctionality 1) {0} (deal211ROTSim {0}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({0} : Finset (Fin 2)).restrict id) := by
  have : ∀ s : Bool × Bool, Nonempty {k : Fin 24 // Tetrahedral.senderOutput k = s} :=
    fun s => ⟨⟨_, ((by decide :
      ∀ s : Bool × Bool, ∃ k : Fin 24, Tetrahedral.senderOutput k = s) s).choose_spec⟩⟩
  refine idealJoint_deal211ROTSim_singleton {0} (fun y k => Tetrahedral.senderOutput k = y 0 0)
    (fun y => card_senderOutput_eq (y 0 0))
    (fun k out h => congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 0 0) h)
    (funext fun y => by
      dsimp only [deal211ROTSim]
      simp only [↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.map (·, y))
        (congrArg (fun fn => (PMF.uniformOfFintype _).map fn)
          (funext fun k => funext fun ⟨i, hi⟩ => ?_))
      obtain rfl := Finset.mem_singleton.mp hi
      rfl)
    (fun v₀ out hout => ?_)
  rw [idealJoint_deal211ROTSim_zero_filter v₀ out hout]
  refine fin24_privacy_of_view Tetrahedral.aliceView
    (fun k => Tetrahedral.senderOutput k = out 0 0 ∧
      ({0} : Finset (Fin 2)).restrict (shuffleViews k) = v₀)
    (fun k => (Tetrahedral.receiverOutput k).1 = (out 1 0).1)
    (fun k₀ ⟨hk0s, hk0v⟩ k => by
      rw [idealJoint_deal211ROTSim_zero_agree v₀ k₀ hk0v k]
      exact ⟨And.right, fun ha => ⟨(congrArg Tetrahedral.AliceView.outputs ha).trans hk0s, ha⟩⟩)
    (fun _ => Tetrahedral.alice_privacy _ (out 1 0).1)

open Classical in
private theorem idealJoint_deal211ROTSim_one_filter
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (out : (i : Fin 2) → Fin 1 → Bool × Bool)
    (hout : out 1 0 = ((out 1 0).1, otSelect (out 0 0) (out 1 0).1)) :
    (Finset.univ.filter fun k : Fin 24 =>
      ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁ ∧ shuffleOut k = out) =
    Finset.univ.filter fun k : Fin 24 =>
      (Tetrahedral.receiverOutput k = out 1 0 ∧
        ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁) ∧
      otSelect (Tetrahedral.senderOutput k) (!(Tetrahedral.receiverOutput k).1) =
        otSelect (out 0 0) (!(out 1 0).1) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hv, ho⟩
    have hs : Tetrahedral.senderOutput k = out 0 0 :=
      congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 0 0) ho
    have hr : Tetrahedral.receiverOutput k = out 1 0 :=
      congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 1 0) ho
    exact ⟨⟨hr, hv⟩, by rw [hs, hr]⟩
  · rintro ⟨⟨hr, hv⟩, hunsel⟩
    refine ⟨hv, funext fun i => ?_⟩
    fin_cases i
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      have hsel : otSelect (Tetrahedral.senderOutput k) (out 1 0).1 =
          otSelect (out 0 0) (out 1 0).1 := by
        have hc := Tetrahedral.correctness k
        rw [hr] at hc
        rw [← hc, hout]
      have hunsel' : otSelect (Tetrahedral.senderOutput k) (!(out 1 0).1) =
          otSelect (out 0 0) (!(out 1 0).1) := by
        simpa only [hr] using hunsel
      rcases hks : Tetrahedral.senderOutput k with ⟨ka, kb⟩
      rcases hos : out 0 0 with ⟨oa, ob⟩
      cases hc1 : (out 1 0).1 <;> cases ka <;> cases kb <;> cases oa <;> cases ob <;>
        simp only [hc1, hks, hos, otSelect, Bool.not_true, Bool.not_false,
          ↓reduceIte] at hsel hunsel' <;>
        first | contradiction | exact hks.trans hos.symm
    · funext j
      obtain rfl : j = 0 := Fin.eq_zero j
      exact hr

private theorem idealJoint_deal211ROTSim_one_agree
    (v₁ : (i : ({1} : Finset (Fin 2))) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211ROTCoins deal211ROTSc i.val)
    (k₀ : Fin 24) (hk0v : ({1} : Finset (Fin 2)).restrict (shuffleViews k₀) = v₁) (k : Fin 24) :
    ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁ ↔
      Tetrahedral.bobView k = Tetrahedral.bobView k₀ := by
  constructor
  · intro hv
    have hv' := hv.trans hk0v.symm
    have hin := congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).input) hv'
    have hmsg := congrArg (fun f => (f ⟨1, Finset.mem_singleton_self 1⟩).received.1 rfl) hv'
    dsimp only [Finset.restrict, shuffleViews] at hin hmsg
    have hrec : Tetrahedral.receiverOutput k = Tetrahedral.receiverOutput k₀ := by
      simp only [Tetrahedral.receiverOutput, hin, hmsg]
    have hcard1 : (Tetrahedral.bobView k).card = (Tetrahedral.bobView k₀).card := hin
    have hann :
        (Tetrahedral.bobView k).announcement = (Tetrahedral.bobView k₀).announcement := hmsg
    have hcho : (Tetrahedral.bobView k).selection = (Tetrahedral.bobView k₀).selection :=
      congrArg Prod.fst hrec
    have hbit : (Tetrahedral.bobView k).received = (Tetrahedral.bobView k₀).received :=
      congrArg Prod.snd hrec
    cases hb1 : Tetrahedral.bobView k
    cases hb2 : Tetrahedral.bobView k₀
    simp only [hb1, hb2] at hcard1 hann hcho hbit
    simp only [hcard1, hann, hcho, hbit]
  · intro hb
    rw [← hk0v]
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    have hin : (shuffleViews k 1).input = (shuffleViews k₀ 1).input :=
      congrArg Tetrahedral.BobView.card hb
    have hmsg : (shuffleViews k 1).received = (shuffleViews k₀ 1).received := by
      refine Prod.ext (Round.received_message_ext fun _ =>
        congrArg Tetrahedral.BobView.announcement hb) rfl
    exact PartyView.ext hin rfl hmsg

open Classical in
private theorem idealJoint_deal211ROTSim_one :
    ProbComp.eval (idealJoint (rotFunctionality 1) {1} (deal211ROTSim {1}) fun _ => ()) =
      (realCorrelated deal211ROTProto deal211).map
        (Prod.map ({1} : Finset (Fin 2)).restrict id) := by
  have : ∀ r : Bool × Bool, Nonempty {k : Fin 24 // Tetrahedral.receiverOutput k = r} :=
    fun r => ⟨⟨_, ((by decide :
      ∀ r : Bool × Bool, ∃ k : Fin 24, Tetrahedral.receiverOutput k = r) r).choose_spec⟩⟩
  have h10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  refine idealJoint_deal211ROTSim_singleton {1} (fun y k => Tetrahedral.receiverOutput k = y 1 0)
    (fun y => card_receiverOutput_eq (y 1 0))
    (fun k out h => congrArg (fun f : (i : Fin 2) → Fin 1 → Bool × Bool => f 1 0) h)
    (funext fun y => by
      dsimp only [deal211ROTSim]
      simp only [h10, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
      rw [← PMF.bind_pure_comp]
      refine congrArg (PMF.map (·, y))
        (congrArg (fun fn => (PMF.uniformOfFintype _).map fn)
          (funext fun k => funext fun ⟨i, hi⟩ => ?_))
      obtain rfl := Finset.mem_singleton.mp hi
      rfl)
    (fun v₁ out hout => ?_)
  rw [idealJoint_deal211ROTSim_one_filter v₁ out hout]
  refine fin24_privacy_of_view Tetrahedral.bobView
    (fun k => Tetrahedral.receiverOutput k = out 1 0 ∧
      ({1} : Finset (Fin 2)).restrict (shuffleViews k) = v₁)
    (fun k => otSelect (Tetrahedral.senderOutput k) (!(Tetrahedral.receiverOutput k).1) =
      otSelect (out 0 0) (!(out 1 0).1))
    (fun k₀ ⟨hk0r, hk0v⟩ k => by
      rw [idealJoint_deal211ROTSim_one_agree v₁ k₀ hk0v k]
      refine ⟨And.right, fun hb => ⟨?_, hb⟩⟩
      have hin : Tetrahedral.shuffle k 2 = Tetrahedral.shuffle k₀ 2 :=
        congrArg Tetrahedral.BobView.card hb
      have hmsg : Tetrahedral.message k = Tetrahedral.message k₀ :=
        congrArg Tetrahedral.BobView.announcement hb
      simpa only [Tetrahedral.receiverOutput, hin, hmsg] using hk0r)
    (fun _ => Tetrahedral.bob_privacy _ _)

/-- `deal211ROTProto` realizes `rotFunctionality 1` with `PerfectSemiHonestPrivateProperWithSetup`
over `dealSource deal211`. -/
theorem perfectSemiHonestPrivate_deal211ROTProto :
    PerfectSemiHonestPrivateProperWithSetup deal211ROTProto noOracleWorld
      (fun _ => dealSource deal211) (rotFunctionality 1) deal211ROTSim := by
  intro I hI x
  obtain rfl : x = fun _ => () := Subsingleton.elim _ _
  have hI_cases : I = ∅ ∨ I = {0} ∨ I = {1} := by revert I hI; decide
  rcases hI_cases with rfl | rfl | rfl
  · refine Eq.trans ?_ (dealSource_bind_realJoint deal211ROTProto deal211 ∅).symm
    rw [eval_idealJoint, eval_rotFunctionality, ← realCorrelated_deal211ROTProto_map_snd,
      PMF.bind_map]
    dsimp only [deal211ROTSim]
    split_ifs with h0 h1
    · exfalso; revert h0; decide
    · exfalso; revert h1; decide
    · simp only [ProbComp.eval_pure, PMF.pure_map]
      congr 1 with ω : 1
      dsimp only [Function.comp_def]
      refine congrArg PMF.pure (Prod.ext (funext fun ⟨i, hi⟩ => ?_) rfl)
      exact False.elim (Finset.notMem_empty i hi)
  · exact idealJoint_deal211ROTSim_zero.trans
      (dealSource_bind_realJoint deal211ROTProto deal211 {0}).symm
  · exact idealJoint_deal211ROTSim_one.trans
      (dealSource_bind_realJoint deal211ROTProto deal211 {1}).symm

/-- Concrete `k = 1` tightness on `deal211`: `deal211ROTProto` achieves zero concrete
`Game.IndistinguishableWithin` distinguishing advantage over `dealSource deal211` for any resource
predicate `Within`. -/
theorem deal211ROTProto_indistinguishableWithin {Resource : Type*}
    (I : ℕ → Finset (Fin 2)) (hI : ∀ n, I n ≠ Finset.univ)
    (Within : ℕ → Resource → (∀ n, (((i : I n) →
      PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
        Deal211ROTCoins deal211ROTSc i.val) ×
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

/-- 2-round schedule for the leaky `2`-ROT attempt over `deal211`: round 1 runs `Tetrahedral`
tables on slot 0 and round 2 sends Alice's slot-1 bit-pair directly to Bob. -/
abbrev deal211LeakTwoROTSc : Schedule 2 noOracleSpec :=
  [.message 0 1 (Fin 3), .message 0 1 (Bool × Bool)]

/-- Private coins for `deal211LeakTwoROTProto`: Alice flips slot-1 pair `Bool × Bool` and Bob
flips slot-1 choice bit `Bool`. -/
abbrev Deal211LeakTwoROTCoins (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => Bool × Bool
  | ⟨1, _⟩ => Bool

private instance instFintypeLeakTwoCoins (i : Fin 2) : Fintype (Deal211LeakTwoROTCoins i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

private instance instNonemptyLeakTwoCoins (i : Fin 2) : Nonempty (Deal211LeakTwoROTCoins i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- Explicit `2`-ROT protocol over `deal211` realizing exact `idealROT 2` output distribution
(slot 0 via `Tetrahedral`, slot 1 via fresh coins) while leaking Alice's slot-1 bit-pair. -/
@[expose] noncomputable def deal211LeakTwoROTProto :
    Protocol 2 noOracleSpec deal211LeakTwoROTSc (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins (fun _ => Fin 2 → Bool × Bool) where
  sampleCoins := pairVec (ProbComp.uniform (Bool × Bool)) (ProbComp.uniform Bool)
  steps :=
    .message (sender := 0) (receiver := 1) (fun ⟨a, _⟩ => (Tetrahedral.aliceTable a.1 a.2).1)
      (.message (sender := 0) (receiver := 1) (fun ⟨⟨_, c1⟩, _⟩ => c1)
        (.done fun i => match i with
          | ⟨0, _⟩ => fun ⟨⟨⟨a, c1⟩, _⟩, _⟩ j => match j with
            | ⟨0, _⟩ => (Tetrahedral.aliceTable a.1 a.2).2
            | ⟨1, _⟩ => c1
          | ⟨1, _⟩ => fun ⟨⟨⟨b, ch1⟩, r0⟩, r1⟩ j => match j with
            | ⟨0, _⟩ => Tetrahedral.bobTable (r0 rfl) b
            | ⟨1, _⟩ => (ch1, otSelect (r1 rfl) ch1)))

private def defaultLeakAliceRecv : deal211LeakTwoROTSc.Received 0 :=
  (fun h => absurd h (by decide), (fun h => absurd h (by decide), ()))

private theorem eq_defaultLeakAliceRecv (r : deal211LeakTwoROTSc.Received 0) :
    r = defaultLeakAliceRecv :=
  Prod.ext (Round.received_message_ext fun h => absurd h (by decide))
    (Prod.ext (Round.received_message_ext fun h => absurd h (by decide)) rfl)

private def mkLeakAliceView (a : Fin 4 × Fin 4) (c1 : Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 0 :=
  ⟨a, c1, defaultLeakAliceRecv⟩

private def mkLeakBobView (b : Fin 4) (ch1 : Bool) (m0 : Fin 3) (c1 : Bool × Bool) :
    PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
      Deal211LeakTwoROTCoins deal211LeakTwoROTSc 1 :=
  ⟨b, ch1, (fun _ => m0, (fun _ => c1, ()))⟩

private theorem realCorrelated_deal211LeakTwoROTProto_eq :
    realCorrelated deal211LeakTwoROTProto deal211 =
      (PMF.uniformOfFintype (Fin 24)).bind fun k =>
        (PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).map fun coins =>
          let views : (i : Fin 2) →
              PartyView (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4))
                Deal211LeakTwoROTCoins deal211LeakTwoROTSc i :=
            pairVec (mkLeakAliceView (Tetrahedral.shuffle k 0, Tetrahedral.shuffle k 1) (coins 0))
              (mkLeakBobView (Tetrahedral.shuffle k 2) (coins 1) (Tetrahedral.message k) (coins 0))
          let out : (i : Fin 2) → Fin 2 → Bool × Bool :=
            pairVec (fun j => match j with
                | ⟨0, _⟩ => Tetrahedral.senderOutput k
                | ⟨1, _⟩ => coins 0)
              (fun j => match j with
                | ⟨0, _⟩ => Tetrahedral.receiverOutput k
                | ⟨1, _⟩ => (coins 1, otSelect (coins 0) (coins 1)))
          (views, out) := by
  rw [realCorrelated_deal211_eq]
  congr 1 with k : 1
  have hpi : ProbComp.eval (OracleComp.pi deal211LeakTwoROTProto.sampleCoins) =
      PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i) := by
    rw [ProbComp.eval_pi]
    rw [← pi_uniformOfFintype (ι := Fin 2) (α := Deal211LeakTwoROTCoins)]
    congr 1 with i : 1
    fin_cases i <;> simp [deal211LeakTwoROTProto, pairVec]
  rw [Protocol.evalWith_eq, hpi, ← PMF.bind_pure_comp]
  congr 1 with coins : 1
  dsimp only [Function.comp_def, deal211LeakTwoROTProto, Protocol.steps]
  rw [Steps.evalWith_message, Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map,
    PMF.pure_map, PMF.pure_map]
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · fin_cases i
    · exact PartyView.ext rfl rfl (eq_defaultLeakAliceRecv _)
    · rfl
  · fin_cases i <;> funext j <;> fin_cases j <;> rfl

private theorem deal211LeakTwoROTProto_coin_marginal (k : Fin 24)
    (out : (i : Fin 2) → Fin 2 → Bool × Bool) :
    ((PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).map fun coins =>
      pairVec (fun j : Fin 2 => match j with
          | ⟨0, _⟩ => Tetrahedral.senderOutput k
          | ⟨1, _⟩ => coins 0)
        (fun j : Fin 2 => match j with
          | ⟨0, _⟩ => Tetrahedral.receiverOutput k
          | ⟨1, _⟩ => (coins 1, otSelect (coins 0) (coins 1)))) out =
    if Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
        out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1) then (8 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  split_ifs with h
  · rcases h with ⟨hs, hr, hout1⟩
    let c₀ : ∀ i : Fin 2, Deal211LeakTwoROTCoins i := fun i => match i with
      | ⟨0, _⟩ => out 0 1
      | ⟨1, _⟩ => (out 1 1).1
    rw [Finset.sum_eq_single c₀]
    · have heq : pairVec (fun j : Fin 2 => match j with
            | ⟨0, _⟩ => Tetrahedral.senderOutput k
            | ⟨1, _⟩ => c₀ 0)
          (fun j : Fin 2 => match j with
            | ⟨0, _⟩ => Tetrahedral.receiverOutput k
            | ⟨1, _⟩ => (c₀ 1, otSelect (c₀ 0) (c₀ 1))) = out := by
        funext i j
        fin_cases i <;> fin_cases j <;> dsimp only [pairVec, c₀]
        · exact hs
        · rfl
        · exact hr
        · exact hout1.symm
      simp only [heq.symm, ↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_pi,
        Fin.prod_univ_two, Deal211LeakTwoROTCoins, Fintype.card_prod, Fintype.card_bool]
      norm_num
    · intro c _ hc
      have hne : out ≠ pairVec (fun j : Fin 2 => match j with
            | ⟨0, _⟩ => Tetrahedral.senderOutput k
            | ⟨1, _⟩ => c 0)
          (fun j : Fin 2 => match j with
            | ⟨0, _⟩ => Tetrahedral.receiverOutput k
            | ⟨1, _⟩ => (c 1, otSelect (c 0) (c 1))) := by
        intro heq
        apply hc
        funext i; fin_cases i
        · exact (congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 1) heq).symm
        · exact (congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => (f 1 1).1) heq).symm
      simp only [hne, ↓reduceIte]
    · simp
  · refine Finset.sum_eq_zero fun c _ => ?_
    have hne : out ≠ pairVec (fun j : Fin 2 => match j with
          | ⟨0, _⟩ => Tetrahedral.senderOutput k
          | ⟨1, _⟩ => c 0)
        (fun j : Fin 2 => match j with
          | ⟨0, _⟩ => Tetrahedral.receiverOutput k
          | ⟨1, _⟩ => (c 1, otSelect (c 0) (c 1))) := by
      intro heq
      apply h
      have h0 := (congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 1) heq).symm
      have h1 := (congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 1 1) heq).symm
      dsimp only [pairVec] at h0 h1
      refine ⟨(congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 0 0) heq).symm,
        (congrArg (fun f : (i : Fin 2) → Fin 2 → Bool × Bool => f 1 0) heq).symm, ?_⟩
      rw [← h1, ← h0]
    simp only [hne, ↓reduceIte]

/-- `deal211LeakTwoROTProto` realizes the exact `idealROT 2` output distribution over `deal211`. -/
theorem deal211LeakTwoROTProto_correct :
    (realCorrelated deal211LeakTwoROTProto deal211).map Prod.snd = idealROT 2 := by
  classical
  rw [realCorrelated_deal211LeakTwoROTProto_eq, PMF.map_bind]
  simp_rw [PMF.map_comp]
  ext out
  rw [idealROT_apply 2, PMF.bind_apply, tsum_fintype]
  dsimp only [Function.comp_def]
  simp_rw [deal211LeakTwoROTProto_coin_marginal, PMF.uniformOfFintype_apply,
    Fintype.card_fin, Nat.cast_ofNat]
  split_ifs with hout
  · have hout0 := hout 0
    have hout1 := hout 1
    have hsum : (∑ k : Fin 24, ((24 : ℝ≥0∞)⁻¹ *
        if Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
            out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1) then (8 : ℝ≥0∞)⁻¹ else 0)) =
        ∑ _ ∈ Finset.univ.filter (fun k : Fin 24 =>
            Tetrahedral.senderOutput k = out 0 0 ∧ (Tetrahedral.receiverOutput k).1 = (out 1 0).1),
          (24 : ℝ≥0∞)⁻¹ * (8 : ℝ≥0∞)⁻¹ := by
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hs, hr, _⟩ => ⟨hs, congrArg Prod.fst hr⟩,
          fun ⟨hs, hc⟩ => ⟨hs, Prod.ext hc
            ((Tetrahedral.correctness k).trans
              (by rw [hs, hc]; exact congrArg Prod.snd hout0.symm)), hout1⟩⟩)
        fun _ _ => rfl
    rw [hsum, Finset.sum_const, Tetrahedral.uniform_output (out 0 0) (out 1 0).1, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [show (24 : ℝ≥0∞) = 3 * 8 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
      ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  · refine Finset.sum_eq_zero fun k _ => by
      by_cases hk : Tetrahedral.senderOutput k = out 0 0 ∧ Tetrahedral.receiverOutput k = out 1 0 ∧
          out 1 1 = ((out 1 1).1, otSelect (out 0 1) (out 1 1).1)
      · exfalso
        apply hout
        intro j
        fin_cases j
        · have hc := Tetrahedral.correctness k
          rw [hk.1, hk.2.1] at hc
          exact Prod.ext rfl hc
        · exact hk.2.2
      · simp [hk]

/-- Explicit distinguisher against corrupt Bob (`{1}`) testing whether his leaked slot-1 bit-pair
agrees with Alice's unselected slot-1 bit `otSelect (out 0 1) (!(out 1 1).1)`. -/
@[expose] def leakTwoROTDistinguisher :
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
  simp only [pmf_norm]
  calc _ = (PMF.uniformOfFintype (Fin 24)).bind fun _ =>
        (PMF.uniformOfFintype (∀ i : Fin 2, Deal211LeakTwoROTCoins i)).bind fun _ =>
          PMF.pure true := by
        congr 1 with k : 1; congr 1 with coins : 1
        simp [leakTwoROTDistinguisher, pairVec, mkLeakBobView]
    _ = PMF.pure true := by simp [PMF.bind_const]

private def idealROTReparamEquiv (k : ℕ) :
    (Fin k → Bool × Bool) × (Fin k → Bool) ≃ (Fin k → Bool × Bool) × (Fin k → Bool) where
  toFun sc :=
    (fun j => (sc.2 j, otSelect (sc.1 j) (sc.2 j)),
      fun j => otSelect (sc.1 j) (!(sc.2 j)))
  invFun ru :=
    (fun j => if (ru.1 j).1 then (ru.2 j, (ru.1 j).2) else ((ru.1 j).2, ru.2 j),
      fun j => (ru.1 j).1)
  left_inv sc := Prod.ext (funext fun j => by
    rcases hsc : sc.1 j with ⟨a, b⟩
    cases a <;> cases b <;> cases hc : sc.2 j <;> simp [otSelect, hsc, hc]) rfl
  right_inv ru := Prod.ext
    (funext fun j => by
      rcases hru : ru.1 j with ⟨a, b⟩
      cases a <;> cases b <;> cases hc : ru.2 j <;> simp [otSelect, hru, hc])
    (funext fun j => by
      rcases hru : ru.1 j with ⟨a, b⟩
      cases a <;> cases b <;> cases hc : ru.2 j <;> simp [otSelect, hru, hc])

private def boolEqEquiv (target : Bool) : Bool ≃ Bool where
  toFun b := decide (target = b)
  invFun b := if target then b else !b
  left_inv b := by cases target <;> cases b <;> rfl
  right_inv b := by cases target <;> cases b <;> rfl

private theorem idealROT_two_reparam_eq :
    idealROT 2 =
      (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind fun rb =>
        (PMF.uniformOfFintype (Fin 2 → Bool)).map fun ub =>
          let sc := (idealROTReparamEquiv 2).symm (rb, ub)
          Fin.cases sc.1 fun _ j => (sc.2 j, otSelect (sc.1 j) (sc.2 j)) := by
  rw [idealROT, ← uniformOfFintype_map_equiv (idealROTReparamEquiv 2).symm, PMF.map_comp,
    ← uniformOfFintype_prod, PMF.map_bind]
  congr 1 with rb : 1
  rw [PMF.map_comp]
  rfl

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT_drop
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    (PMF.uniformOfFintype (Fin 2 → Bool × Bool)).bind (fun rb =>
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
          rw [← pi_uniformOfFintype (ι := Fin 2) (α := fun _ => Bool)]
          exact pi_map_eval (fun _ => PMF.uniformOfFintype Bool) 1
        rw [show (fun ub : Fin 2 → Bool => decide (target = ub 1)) =
            (fun b => decide (target = b)) ∘ (fun ub : Fin 2 → Bool => ub 1) from rfl,
          ← PMF.map_comp, hproj]
        exact uniformOfFintype_map_equiv (boolEqEquiv target)
    _ = PMF.uniformOfFintype Bool := by simp [PMF.bind_const]

private theorem eval_corrSemiHonestIdealGame_deal211LeakTwoROT
    (S : ℕ → (I : Finset (Fin 2)) → SetupSimulator deal211LeakTwoROTSc (fun _ => Unit)
      (Fin.cases (Fin 4 × Fin 4) (fun _ => Fin 4)) Deal211LeakTwoROTCoins
      (fun _ => Fin 2 → Bool × Bool) I) :
    corrSemiHonestIdealGame (fun _ => rotFunctionality 2) S
      (fun _ => {1}) (fun _ _ => ()) (fun _ => leakTwoROTDistinguisher) 0 =
      PMF.uniformOfFintype Bool := by
  rw [corrSemiHonestIdealGame, ProbComp.eval_bind, eval_idealJoint, eval_rotFunctionality,
    idealROT_two_reparam_eq, PMF.bind_bind]
  simp only [pmf_norm]
  rw [← eval_corrSemiHonestIdealGame_deal211LeakTwoROT_drop S]
  congr 1 with rb : 1
  have hres : ∀ ub : Fin 2 → Bool,
      (({1} : Finset (Fin 2)).restrict
        (let sc := (idealROTReparamEquiv 2).symm (rb, ub)
         (Fin.cases sc.1 (fun _ j => (sc.2 j, otSelect (sc.1 j) (sc.2 j))) :
           (i : Fin 2) → Fin 2 → Bool × Bool))) =
      (({1} : Finset (Fin 2)).restrict
        (pairVec (F := fun _ => Fin 2 → Bool × Bool) (fun _ => (false, false)) rb)) := by
    intro ub
    funext ⟨i, hi⟩
    obtain rfl := Finset.mem_singleton.mp hi
    funext j
    dsimp only [idealROTReparamEquiv, Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
    change ((rb j).1, otSelect (if (rb j).1 = true then (ub j, (rb j).2) else ((rb j).2, ub j))
      (rb j).1) = rb j
    rcases rb j with ⟨a, b⟩
    cases a <;> cases b <;> cases ub j <;> rfl
  simp only [hres]
  rw [PMF.bind_comm]
  congr 1 with v₁ : 1
  rw [← PMF.bind_pure_comp]
  congr 1 with ub : 1
  dsimp only [leakTwoROTDistinguisher, ProbComp.eval_pure, Function.comp_def, idealROTReparamEquiv,
    Equiv.symm_apply_apply, Equiv.coe_fn_symm_mk]
  change PMF.pure (decide (otSelect ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl)
      (!(rb 1).1) =
    otSelect (if (rb 1).1 = true then (ub 1, (rb 1).2) else ((rb 1).2, ub 1)) (!(rb 1).1))) =
    PMF.pure (decide (otSelect ((v₁ ⟨1, Finset.mem_singleton_self 1⟩).received.2.1 rfl)
      (!(rb 1).1) = ub 1))
  congr 2
  rcases rb 1 with ⟨a, b⟩
  cases a <;> cases b <;> cases ub 1 <;> rfl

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
  rw [← NNReal.coe_inj, eval_corrSemiHonestRealGame_deal211LeakTwoROT,
    eval_corrSemiHonestIdealGame_deal211LeakTwoROT S, Game.coe_advantage_pure_true_left,
    PMF.uniformOfFintype_apply, Fintype.card_bool]
  simp only [Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  norm_num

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
