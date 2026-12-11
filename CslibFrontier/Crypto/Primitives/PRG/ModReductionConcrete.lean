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
# Concrete security transfers and bias separations for modular PRG reduction

This module equips `Cslib.Crypto.PRG.Generator.modNat` from
`CslibFrontier/Crypto/Primitives/PRG/ModReduction.lean` ([BonehShoup2023], Example 3.3, pp. 86–87)
with resource-indexed `Game.IndistinguishableWithin` transfer theorems, concrete-to-asymptotic
recovery, exact divisibility and `m = 1` regimes, and tight `0`-coin distinguisher separations.

## Resource model and scope

* **Resource-polymorphic transfers:** Sections 1–2 quantify over caller-supplied adversary
  resource predicates `SourceWithin` and `TargetWithin` with a caller-supplied budget map
  `mapRes` and reduction-admissibility hypothesis `hwithin`. As documented in
  `CslibFrontier/Crypto/Game/Concrete.lean`, statistical and query-only bounds do not depend on
  machine description sizes, whereas computational instantiations must instantiate `SourceWithin`
  and `TargetWithin` with machine-size-aware predicates.
* **Tight modular bias:** `gameAdvantage_modNat_le_mod` sharpens `Generator.advantage_modNat_le`'s
  `m / N` error term to `(N % m : ℝ≥0) / N` using
  `Cslib.Probability.PMF.dist_map_natCast_uniformOfFintype_le`. For the `0`-advantage uniform
  generator `idGenerator`, `modRemainderDistinguisher` achieves exact advantage
  `(N % m * (m - N % m) : ℝ≥0) / (m * N)` against `idealExperiment`, combining directly with
  `Game.IndistinguishableWithin.not_of_lt` to rule out zero-error modular reduction whenever
  `¬ m ∣ N`. Conversely, `constZeroGenerator` separates base PRG security from divisibility even
  when `m ∣ N`.

## Main definitions

* `Cslib.Crypto.PRG.Generator.idGenerator`: the identity generator on `Fin N`.
* `Cslib.Crypto.PRG.Generator.constZeroGenerator`: the constant-zero generator on `Fin N`.
* `Cslib.Crypto.PRG.Generator.modRemainderDistinguisher`: the deterministic `0`-coin test
  accepting residues `r : ZMod m` with `r.val < N % m`.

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
* `Cslib.Crypto.PRG.Generator.idGenerator_indistinguishableWithin`,
  `Cslib.Crypto.PRG.Generator.advantage_idGenerator_modNat_modRemainderDistinguisher`,
  `Cslib.Crypto.PRG.Generator.advantage_constZeroGenerator_modNat`: exact modular-residue and
  constant-generator advantage formulas for tightness and base-PRG necessity separations via
  `Game.IndistinguishableWithin.not_of_lt`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 3.11 (Example 3.3, pp. 86–87).
-/

public section

namespace Cslib.Crypto.PRG.Generator

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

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

/-- Concrete-to-asymptotic recovery ([BonehShoup2023], Example 3.3) along any polynomial resource
schedule class `PolyResource` where both base PRG error and `m n / N n` are negligible. -/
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
    (hnegMod : Negligible fun n => (m n : ℝ≥0) / N n) :
    Game.Indistinguishable
      (fun A n => ((G n).modNat (m n)).realExperiment (A n))
      (fun A n => idealExperiment (Output := ZMod (m n)) (A n))
      Admissible :=
  (modNat_indistinguishableWithin G mapRes hG hwithin).indistinguishable PolyResource hsched
    fun r hr => (hnegε r hr).add hnegMod

end ConcreteTransfers

section Separations

/-- The ideal identity generator on `Fin N`, whose output distribution is uniform on `Fin N`. -/
@[expose] def idGenerator (N : ℕ) : Generator (Fin N) (Fin N) := ⟨id⟩

/-- `idGenerator` has exact `0` base advantage against every adversary under any resource class. -/
theorem idGenerator_indistinguishableWithin
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] {Resource : Type*}
    {Within : ℕ → Resource → (∀ n, Adversary (Fin (N n))) → Prop} :
    Game.IndistinguishableWithin
      (fun B n => (idGenerator (N n)).realExperiment (B n))
      (fun B n => idealExperiment (Output := Fin (N n)) (B n))
      Within (fun _ _ => 0) := by
  intro n _ B _
  have hout : (idGenerator (N n)).outputDist = PMF.uniformOfFintype (Fin (N n)) := by
    simp [outputDist, idGenerator, PMF.map_id]
  simp [realExperiment, idealExperiment, hout]

/-- The constant-zero generator on `Fin N`. -/
@[expose] def constZeroGenerator (N : ℕ) [NeZero N] : Generator (Fin N) (Fin N) := ⟨fun _ => 0⟩

/-- Deterministic `0`-coin distinguisher on `ZMod m` accepting residues with `r.val < N % m`,
the exact optimal Neyman–Pearson test separating uniform `Fin N` reduced modulo `m` from uniform
`ZMod m`. -/
@[expose] noncomputable def modRemainderDistinguisher (N m : ℕ) : Adversary (ZMod m) :=
  fun r => PMF.pure (decide (r.val < N % m))

private theorem toReal_bind_modRemainderDistinguisher (N m : ℕ) [NeZero m] (μ : PMF (ZMod m)) :
    ((μ.bind (modRemainderDistinguisher N m)) true).toReal =
      ∑ r : ZMod m, if r.val < N % m then (μ r).toReal else 0 := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r.val < N % m <;> simp [modRemainderDistinguisher, hr]

/-- Exact modular-residue bias of `idGenerator N` modulo `m`: `modRemainderDistinguisher N m`
achieves advantage `(N % m * (m - N % m) : ℕ) / (m * N)`. When `m ∣ N` this is `0`; when
`¬ m ∣ N` it is strictly positive (e.g. `1 / 6` for `N = 3, m = 2`; `1 / 4` for `N = 3, m = 4`;
`1 / 2` for `N = 1, m = 2`). -/
theorem advantage_idGenerator_modNat_modRemainderDistinguisher
    (N m : ℕ) [NeZero N] [NeZero m] :
    Game.advantage
        (((idGenerator N).modNat m).realExperiment (modRemainderDistinguisher N m))
        (idealExperiment (modRemainderDistinguisher N m)) =
      ((N % m * (m - N % m) : ℕ) : ℝ≥0) / (m * N) := by
  classical
  have hreal :
      ((((idGenerator N).modNat m).realExperiment (modRemainderDistinguisher N m)) true).toReal =
        ∑ r : ZMod m, if r.val < N % m then ((N / m + 1 : ℕ) : ℝ) / N else 0 := by
    change (((((PMF.uniformOfFintype (Fin N)).map fun x => (x.val : ZMod m)).bind
      (modRemainderDistinguisher N m))) true).toReal = _
    rw [toReal_bind_modRemainderDistinguisher]
    exact Finset.sum_congr rfl fun r _ => by
      split_ifs with hr
      · simp only [PMF.toReal_map_natCast_apply, hr, ↓reduceIte]
      · rfl
  have hideal :
      ((idealExperiment (modRemainderDistinguisher N m)) true).toReal =
        ∑ r : ZMod m, if r.val < N % m then (m : ℝ)⁻¹ else 0 := by
    change (((PMF.uniformOfFintype (ZMod m)).bind
      (modRemainderDistinguisher N m)) true).toReal = _
    rw [toReal_bind_modRemainderDistinguisher]
    exact Finset.sum_congr rfl fun r _ => by
      split_ifs with hr <;> simp [PMF.uniformOfFintype_apply]
  have hcard : (∑ r : ZMod m, if r.val < N % m then (1 : ℝ) else 0) = (N % m : ℕ) := by
    rw [Finset.sum_boole]
    have hinj : Finset.filter (fun r : ZMod m => r.val < N % m) Finset.univ =
        (Finset.range (N % m)).image (Nat.cast : ℕ → ZMod m) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
      refine ⟨fun hr => ⟨r.val, hr, ZMod.natCast_zmod_val r⟩, ?_⟩
      rintro ⟨k, hk, rfl⟩
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans (Nat.mod_lt N (NeZero.pos m)))]
    rw [hinj, Finset.card_image_of_injOn]
    · simp
    · intro a ha b hb hab
      have ha' := (Finset.mem_range.mp ha).trans (Nat.mod_lt N (NeZero.pos m))
      have hb' := (Finset.mem_range.mp hb).trans (Nat.mod_lt N (NeZero.pos m))
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using
        congrArg ZMod.val hab
  have hmod : N % m ≤ m := (Nat.mod_lt N (NeZero.pos m)).le
  rw [← NNReal.coe_inj, Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    hreal, hideal, ← Finset.sum_sub_distrib]
  have hterm : ∑ r : ZMod m, ((if r.val < N % m then ((N / m + 1 : ℕ) : ℝ) / N else 0) -
      if r.val < N % m then (m : ℝ)⁻¹ else 0) =
      ((N % m : ℕ) : ℝ) * (((N / m + 1 : ℕ) : ℝ) / N - (m : ℝ)⁻¹) := by
    rw [← hcard, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by by_cases hr : r.val < N % m <;> simp [hr]
  rw [hterm, show ((N % m : ℕ) : ℝ) * (((N / m + 1 : ℕ) : ℝ) / N - (m : ℝ)⁻¹) =
      ((N % m * (m - N % m) : ℕ) : ℝ) / (m * N) by
    have hdiv : (N : ℝ) = m * (N / m : ℕ) + (N % m : ℕ) := mod_cast (Nat.div_add_mod N m).symm
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    rw [Nat.cast_mul, Nat.cast_sub hmod]
    push_cast
    field_simp
    nlinarith [hdiv]]
  rw [abs_of_nonneg (by positivity), NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_natCast, NNReal.coe_natCast]

/-- Exact advantage `(m - 1) / m` of `constZeroGenerator N` reduced modulo `m` against
`modRemainderDistinguisher 1 m` (which tests `r = 0` whenever `2 ≤ m`, and gives `0` when
`m = 1`). -/
theorem advantage_constZeroGenerator_modNat (N m : ℕ) [NeZero N] [NeZero m] :
    Game.advantage
        (((constZeroGenerator N).modNat m).realExperiment (modRemainderDistinguisher 1 m))
        (idealExperiment (modRemainderDistinguisher 1 m)) =
      ((m - 1 : ℕ) : ℝ≥0) / m := by
  have hmpos : 0 < m := NeZero.pos m
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hmpos
  rw [← NNReal.coe_inj]
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : ((constZeroGenerator N).modNat 1).advantage (modRemainderDistinguisher 1 1) = 0 := by
      have hA : modRemainderDistinguisher 1 1 = fun _ => modRemainderDistinguisher 1 1 0 :=
        funext fun y => congrArg _ (Subsingleton.elim y 0)
      rw [hA, Generator.advantage_const]
    rw [← Generator.advantage_eq_game, h0]
    simp
  · rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    have h1lt : 1 < m := lt_of_le_of_ne hmpos (Ne.symm hm1)
    have hreal :
        (((constZeroGenerator N).modNat m).realExperiment
          (modRemainderDistinguisher 1 m) true).toReal = 1 := by
      have hconst : (⇑((constZeroGenerator N).modNat m)) = fun _ : Fin N => (0 : ZMod m) := by
        funext _; simp [constZeroGenerator]
      simp [realExperiment, outputDist, hconst, modRemainderDistinguisher, Nat.mod_eq_of_lt h1lt]
    have hideal :
        (idealExperiment (modRemainderDistinguisher 1 m) true).toReal = (m : ℝ)⁻¹ := by
      change (((PMF.uniformOfFintype (ZMod m)).bind
        (modRemainderDistinguisher 1 m)) true).toReal = _
      rw [toReal_bind_modRemainderDistinguisher, Nat.mod_eq_of_lt h1lt]
      have hsingle : ∀ r : ZMod m,
          (if r.val < 1 then (PMF.uniformOfFintype (ZMod m) r).toReal else 0) =
            if r = 0 then (m : ℝ)⁻¹ else 0 := by
        intro r
        by_cases hr : r = 0
        · subst hr; simp [PMF.uniformOfFintype_apply]
        · have hrval : r.val ≠ 0 :=
            fun h => hr (by simpa using congrArg (Nat.cast : ℕ → ZMod m) h)
          simp [hr, Nat.not_lt.mpr (Nat.pos_of_ne_zero hrval)]
      rw [Finset.sum_congr rfl fun r _ => hsingle r]
      simp
    rw [hreal, hideal]
    have hnn : 0 ≤ 1 - (m : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hmpos))
    rw [abs_of_nonneg hnn, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_sub hmpos, Nat.cast_one]
    field_simp

end Separations

end Cslib.Crypto.PRG.Generator
