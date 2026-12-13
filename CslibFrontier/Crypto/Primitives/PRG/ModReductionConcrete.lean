/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.ModReduction
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-!
# Concrete security transfers for modular PRG reduction

This module equips `Cslib.Crypto.PRG.Generator.modNat` from
`CslibFrontier/Crypto/Primitives/PRG/ModReduction.lean` ([BonehShoup2023], Example 3.3, pp. 86–87)
with resource-indexed `Game.IndistinguishableWithin` transfer theorems, exact divisibility and
`m = 1` regimes, and concrete-to-asymptotic recovery.

## Resource model and scope

* **Resource-polymorphic transfers:** The transfer theorems quantify over caller-supplied adversary
  resource predicates `SourceWithin` and `TargetWithin` with a caller-supplied budget map
  `mapRes` and reduction-admissibility hypothesis `hwithin`. As documented in
  `CslibFrontier/Crypto/Game/Concrete.lean`, statistical and query-only bounds do not depend on
  machine description sizes, whereas computational instantiations must instantiate `SourceWithin`
  and `TargetWithin` with machine-size-aware predicates.
* **Tight modular bias:** `gameAdvantage_modNat_le_mod` achieves the remainder-tight
  `(N % m : ℝ≥0) / N` error term in `Game.advantage` using
  `Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le`, and `modNat_indistinguishable`
  recovers asymptotic `Game.Indistinguishable` along any unary resource schedule class
  `PolyResource : (ℕ → TargetResource) → Prop` assuming negligibility of `(N n % m n : ℝ≥0) / N n`
  rather than the looser `m n / N n`.

## Main results

* `Cslib.Crypto.PRG.Generator.gameAdvantage_modNat_le_mod`:
  `Game.advantage` version of Example 3.3 with remainder-tight error `(N % m : ℝ≥0) / N`.
* `Cslib.Crypto.PRG.Generator.modNat_one_indistinguishableWithin`: degenerate modulus `m = 1`
  always yields `0`-indistinguishability without any assumption on `G`.
* `Cslib.Crypto.PRG.Generator.modNat_indistinguishableWithin_mod`,
  `Cslib.Crypto.PRG.Generator.modNat_indistinguishableWithin`,
  `Cslib.Crypto.PRG.Generator.modNat_indistinguishableWithin_of_dvd`,
  `Cslib.Crypto.PRG.Generator.modNat_indistinguishable`: resource-indexed concrete security
  transfers and asymptotic `Game.Indistinguishable` recovery.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11 (Example 3.3, pp. 86–87).
-/

public section

namespace Cslib.Crypto.PRG.Generator

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section AdvantageBounds

variable {Seed : Type*} [Fintype Seed] [Nonempty Seed]

/-- Remainder-tight concrete game-advantage bound for modular PRG reduction: replaces `m / N` in
`advantage_modNat_le` with `(N % m : ℝ≥0) / N` in `ℝ≥0`. -/
theorem gameAdvantage_modNat_le_mod {N : ℕ} [NeZero N] (G : Generator Seed (Fin N)) (m : ℕ)
    [NeZero m] (adversary : Adversary (ZMod m)) :
    Game.advantage ((G.modNat m).realExperiment adversary) (idealExperiment adversary) ≤
      Game.advantage (G.realExperiment fun y : Fin N => adversary (y.val : ZMod m))
        (idealExperiment fun y : Fin N => adversary (y.val : ZMod m)) +
        (N % m : ℝ≥0) / N := by
  rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
    Game.coe_advantage, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    Game.coe_succProbability, Game.coe_succProbability]
  have hreal : (G.modNat m).realExperiment adversary =
      G.realExperiment fun y => adversary (y.val : ZMod m) := by
    simp only [realExperiment, outputDist, PMF.bind_map]
    rfl
  have hmid := PMF.abs_bind_apply_toReal_sub_le_dist
    ((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod m))
    (PMF.uniformOfFintype (ZMod m)) adversary true
  rw [PMF.bind_map] at hmid
  rw [hreal]
  refine (abs_sub_le _ ((idealExperiment fun y : Fin N => adversary (y.val : ZMod m)) true).toReal
    _).trans (add_le_add le_rfl ?_)
  exact hmid.trans (PMF.dist_map_natCast_uniformOfFintype_le N m)

end AdvantageBounds

section ConcreteTransfers

/-- Concrete `Game.IndistinguishableWithin` transfer for `Generator.modNat` with the exact
remainder term `(N n % m n : ℝ≥0) / N n`, parameterized by arbitrary caller resource predicates
`SourceWithin` and `TargetWithin`. -/
theorem modNat_indistinguishableWithin_mod
    {Seed : ℕ → Type*} {N m : ℕ → ℕ}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (∀ n, Adversary (Fin (N n))) → Prop}
    {TargetWithin : ℕ → TargetResource → (∀ n, Adversary (ZMod (m n))) → Prop}
    (G : ∀ n, Generator (Seed n) (Fin (N n)))
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun B n => (G n).realExperiment (B n))
      (fun B n => idealExperiment (Output := Fin (N n)) (B n))
      SourceWithin ε)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) fun k y => adversary k (y.val : ZMod (m k))) :
    Game.IndistinguishableWithin
      (fun A n => ((G n).modNat (m n)).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod (m n)) (A n))
      TargetWithin (fun n r => ε n (mapRes n r) + (N n % m n : ℝ≥0) / N n) := by
  simpa using Game.IndistinguishableWithin.of_reduction hG
    (fun A k y => A k (y.val : ZMod (m k))) mapRes
    (fun _ _ => 1) (fun n _ => (N n % m n : ℝ≥0) / N n) hwithin
    fun n _ A _ => by simpa using gameAdvantage_modNat_le_mod (G n) (m n) (A n)

/-- Concrete `Game.IndistinguishableWithin` transfer for `Generator.modNat` with Boneh–Shoup
Example 3.3's `(m n : ℝ≥0) / N n` statistical distance bound. -/
theorem modNat_indistinguishableWithin
    {Seed : ℕ → Type*} {N m : ℕ → ℕ}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (∀ n, Adversary (Fin (N n))) → Prop}
    {TargetWithin : ℕ → TargetResource → (∀ n, Adversary (ZMod (m n))) → Prop}
    (G : ∀ n, Generator (Seed n) (Fin (N n)))
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun B n => (G n).realExperiment (B n))
      (fun B n => idealExperiment (Output := Fin (N n)) (B n))
      SourceWithin ε)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) fun k y => adversary k (y.val : ZMod (m k))) :
    Game.IndistinguishableWithin
      (fun A n => ((G n).modNat (m n)).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod (m n)) (A n))
      TargetWithin (fun n r => ε n (mapRes n r) + (m n : ℝ≥0) / N n) := by
  refine (modNat_indistinguishableWithin_mod G mapRes hG hwithin).mono fun n _ => ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.mod_lt (N n) (NeZero.pos (m n))).le) zero_le)

/-- Exact zero-statistical-gap concrete transfer when `m n ∣ N n` at every security parameter. -/
theorem modNat_indistinguishableWithin_of_dvd
    {Seed : ℕ → Type*} {N m : ℕ → ℕ}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (∀ n, Adversary (Fin (N n))) → Prop}
    {TargetWithin : ℕ → TargetResource → (∀ n, Adversary (ZMod (m n))) → Prop}
    (G : ∀ n, Generator (Seed n) (Fin (N n)))
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hdvd : ∀ n, m n ∣ N n)
    (hG : Game.IndistinguishableWithin
      (fun B n => (G n).realExperiment (B n))
      (fun B n => idealExperiment (Output := Fin (N n)) (B n))
      SourceWithin ε)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) fun k y => adversary k (y.val : ZMod (m k))) :
    Game.IndistinguishableWithin
      (fun A n => ((G n).modNat (m n)).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod (m n)) (A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  simpa [Nat.mod_eq_zero_of_dvd (hdvd _)] using
    modNat_indistinguishableWithin_mod G mapRes hG hwithin

/-- Degenerate modulus `m = 1`: `G.modNat 1` is `0`-indistinguishable from uniform against any
resource class without any security assumption on `G`. -/
theorem modNat_one_indistinguishableWithin
    {Seed : ℕ → Type*} {N : ℕ → ℕ}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Adversary (ZMod 1)) → Prop}
    (G : ∀ n, Generator (Seed n) (Fin (N n))) :
    Game.IndistinguishableWithin
      (fun A n => ((G n).modNat 1).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod 1) (A n))
      Within (fun _ _ => 0) := by
  intro n _ A _
  have hA : A n = fun _ => A n 0 := funext fun y => congrArg (A n) (Subsingleton.elim y 0)
  have h0 : ((G n).modNat 1).advantage (A n) = 0 := by rw [hA, Generator.advantage_const]
  rw [← NNReal.coe_le_coe, ← Generator.advantage_eq_game, h0]
  exact NNReal.coe_nonneg _

/-- Concrete-to-asymptotic recovery ([BonehShoup2023], Example 3.3) along any resource schedule
class `PolyResource` where both base PRG error and `(N n % m n : ℝ≥0) / N n` are negligible. -/
theorem modNat_indistinguishable
    {Seed : ℕ → Type*} {N m : ℕ → ℕ}
    [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, NeZero (N n)] [∀ n, NeZero (m n)]
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → (∀ n, Adversary (Fin (N n))) → Prop}
    {TargetWithin : ℕ → TargetResource → (∀ n, Adversary (ZMod (m n))) → Prop}
    {Admissible : (∀ n, Adversary (ZMod (m n))) → Prop}
    (PolyResource : (ℕ → TargetResource) → Prop)
    (G : ∀ n, Generator (Seed n) (Fin (N n)))
    (mapRes : ℕ → TargetResource → SourceResource)
    {ε : ℕ → SourceResource → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun B n => (G n).realExperiment (B n))
      (fun B n => idealExperiment (Output := Fin (N n)) (B n))
      SourceWithin ε)
    (hwithin : ∀ n r adversary, TargetWithin n r adversary →
      SourceWithin n (mapRes n r) fun k y => adversary k (y.val : ZMod (m k)))
    (hsched : ∀ adversary, Admissible adversary →
      ∃ r : ℕ → TargetResource, PolyResource r ∧
        ∀ᶠ n in Filter.atTop, TargetWithin n (r n) adversary)
    (hnegε : ∀ r : ℕ → TargetResource, PolyResource r → Negligible fun n => ε n (mapRes n (r n)))
    (hnegMod : Negligible fun n => (N n % m n : ℝ≥0) / N n) :
    Game.Indistinguishable
      (fun A n => ((G n).modNat (m n)).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod (m n)) (A n))
      Admissible :=
  (modNat_indistinguishableWithin_mod G mapRes hG hwithin).indistinguishable PolyResource hsched
    fun r hr => (hnegε r hr).add hnegMod

end ConcreteTransfers

end Cslib.Crypto.PRG.Generator
