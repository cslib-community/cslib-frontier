/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Salted Davies-Meyer Compression Function: Definitions and XOR-Shift Reduction

This module defines the salted Davies-Meyer compression function
`dmCompress H a (h, m) = H (a, m, h) + h` over `Cslib.BitString n`, reusing `+` (coordinatewise
XOR) from `CslibFrontier.Foundations.Data.BitString.Basic`, together with its iterated
Merkle-Damgard evaluation `dmIter` and oracle-program counterpart `dmIterM`.

It also establishes the exact XOR-mask involution `dmShift H (a, m, h) = H (a, m, h) + h` on
oracles `Salt x Msg x BitString n -> BitString n`, its pushforward `dmShiftOracle` on
`BitFixingOracle`, and the query-preserving oracle substitution `dmSim` built directly on
`ProbOracleComp.simulate`. Together these reduce any `BF-ROM` experiment against `dmCompress`
to a plain salted random-oracle experiment with zero loss in query or bit-fixing budget.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress`: salted Davies-Meyer compression
  `H (a, m, h) + h` over `BitString n`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShift`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShiftOracle`: XOR-mask involution on random oracles
  and its pushforward on bit-fixing oracles.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmSim`: query-preserving oracle substitution translating
  between `H` and `dmShift H` via `ProbOracleComp.simulate`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.sliceOracle`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.spliceOracle`: salt-slice restriction of a
  `BitFixingOracle` and oracle splicing at a fixed salt.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmIter`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmIterM`: deterministic and oracle-program Merkle-Damgard
  iteration over `dmCompress`.

## Main results

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress_eq_iff`: feed-forward cancellation
  `dmCompress H a (h, m) = y <-> H (a, m, h) = y + h`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress_eq_zero_iff_fixed`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmCompress_collision_of_fixedPoints`: fixed-point
  zero-XOR cancellation and resulting collisions at `0`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.toPMF_apply_toReal_of_mem`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.toPMF_bind_splice`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.dmShift_involutive`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.toPMF_map_dmShift`: exact point-mass formula and
  salt-slice resampling identity for `BitFixingOracle.toPMF`, and `dmShift` is an involution
  preserving bit-fixing oracle laws.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_dmSim`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.run_dmSim`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.evalAgainstOracle_dmShift`: exact query-preserving
  transport of `BF-ROM` experiments across `dmShift`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_dmIterM`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.run_dmIterM`: query bound and evaluation law for
  `dmIterM`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDaviesMeyer

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal

variable {Salt Msg : Type} {n : ℕ}

/-! ### Salted Davies-Meyer Compression and Feed-Forward Algebra -/

/-- Salted Davies-Meyer compression function `dmCompress H a (h, m) = H (a, m, h) + h` over
`BitString n`, where `+` is coordinatewise XOR from `Cslib.BitString`. -/
@[expose] def dmCompress (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (p : BitString n × Msg) : BitString n :=
  H (a, p.2, p.1) + p.1

/-- Feed-forward XOR cancellation: `dmCompress H a (h, m) = y` iff `H (a, m, h) = y + h`. -/
theorem dmCompress_eq_iff (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h y : BitString n) (m : Msg) :
    dmCompress H a (h, m) = y ↔ H (a, m, h) = y + h := by
  unfold dmCompress
  constructor
  · intro heq
    simpa only [BitString.add_cancel_right] using congrArg (· + h) heq
  · intro heq
    simp [heq]

/-- Over `BitString n`, salted Davies-Meyer outputs `0` exactly on fixed points
`H (a, m, h) = h`. -/
theorem dmCompress_eq_zero_iff_fixed (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h : BitString n) (m : Msg) :
    dmCompress H a (h, m) = 0 ↔ H (a, m, h) = h := by
  simpa only [zero_add] using dmCompress_eq_iff H a h 0 m

/-- Any two fixed points `H (a, m1, h1) = h1` and `H (a, m2, h2) = h2` under the same salt `a`
collide at `0` under `dmCompress`. -/
theorem dmCompress_collision_of_fixedPoints (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    {h₁ h₂ : BitString n} {m₁ m₂ : Msg}
    (hf₁ : H (a, m₁, h₁) = h₁) (hf₂ : H (a, m₂, h₂) = h₂) :
    dmCompress H a (h₁, m₁) = dmCompress H a (h₂, m₂) :=
  ((dmCompress_eq_zero_iff_fixed H a h₁ m₁).mpr hf₁).trans
    ((dmCompress_eq_zero_iff_fixed H a h₂ m₂).mpr hf₂).symm

/-! ### Oracle XOR-Shift Involution and Substitution -/

/-- Pointwise feed-forward XOR mask turning a Davies-Meyer oracle `H` into the plain random oracle
`(a, m, h) |-> H (a, m, h) + h`. -/
@[expose] def dmShift (H : Salt × Msg × BitString n → BitString n) :
    Salt × Msg × BitString n → BitString n :=
  fun (a, m, h) => H (a, m, h) + h

/-- `dmShift` is an involution since every `BitString n` is its own additive inverse. -/
theorem dmShift_involutive : Function.Involutive (dmShift (Salt := Salt) (Msg := Msg) (n := n)) :=
  fun H => funext fun (_, _, h) => BitString.add_cancel_right (H (_, _, h)) h

/-- `dmCompress` reads `dmShift H` directly. -/
@[simp]
theorem dmShift_dmCompress (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h : BitString n) (m : Msg) :
    dmCompress H a (h, m) = dmShift H (a, m, h) :=
  rfl

/-- Push a `BitFixingOracle` forward along `dmShift`, preserving the exact fixed set and bound. -/
@[expose] def dmShiftOracle {P : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P) :
    BitFixingOracle (Salt × Msg × BitString n) (BitString n) P where
  fixed := O.fixed
  card_le := O.card_le
  vals := dmShift O.vals

/-- Every oracle `G` agreeing with `O.vals` on `O.fixed` has exact probability
`1 / |R| ^ |O.fixed^c|` under `O.toPMF`. -/
theorem toPMF_apply_toReal_of_mem {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] {P : ℕ} (O : BitFixingOracle D R P) (G : D → R)
    (hG : ∀ x ∈ O.fixed, G x = O.vals x) :
    (O.toPMF G).toReal = 1 / (Fintype.card R : ℝ) ^ O.fixedᶜ.card := by
  have hset : ({G} : Set (D → R)) = {H | ∀ x ∈ O.fixedᶜ, H x = G x} ∩
      {H | ∀ x ∈ O.fixed, H x = O.vals x} := Set.ext fun H => by
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_compl]
    refine ⟨fun h => ⟨fun x _ => h ▸ rfl, fun x hx => h ▸ hG x hx⟩,
      fun ⟨h1, h2⟩ => funext fun x => ?_⟩
    by_cases hx : x ∈ O.fixed
    · exact (h2 x hx).trans (hG x hx).symm
    · exact h1 x hx
  have hle : O.toPMF.toOuterMeasure {G} =
      O.toPMF.toOuterMeasure {H | ∀ x ∈ O.fixedᶜ, H x = G x} := by
    rw [hset, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    refine tsum_congr fun H => ?_
    by_cases hHs : H ∈ O.toPMF.support
    · have hfix := (O.mem_support_toPMF_iff H).mp hHs
      by_cases hc : ∀ x ∈ O.fixedᶜ, H x = G x
      · have h1 : H ∈ {H | ∀ x ∈ O.fixedᶜ, H x = G x} ∩ {H | ∀ x ∈ O.fixed, H x = O.vals x} :=
          ⟨hc, hfix⟩
        have h2 : H ∈ {H | ∀ x ∈ O.fixedᶜ, H x = G x} := hc
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : H ∉ {H | ∀ x ∈ O.fixedᶜ, H x = G x} ∩ {H | ∀ x ∈ O.fixed, H x = O.vals x} :=
          fun h => hc h.1
        have h2 : H ∉ {H | ∀ x ∈ O.fixedᶜ, H x = G x} := hc
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · simp [Set.indicator, (O.toPMF.apply_eq_zero_iff H).mpr hHs]
  have hcyl := O.toPMF_cylinder_toReal disjoint_compl_left G
  rw [← hle, PMF.toOuterMeasure_apply_singleton] at hcyl
  exact hcyl

/-- Restrict a `BitFixingOracle` on `Salt x X` to its fixed coordinates under salt `a`. -/
@[expose] def sliceOracle {Salt X R : Type} [DecidableEq Salt] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (Salt × X) R P) (a : Salt) :
    BitFixingOracle X R (O.fixed.filter fun q => q.1 = a).card where
  fixed := (O.fixed.filter fun q => q.1 = a).image Prod.snd
  card_le := Finset.card_image_le
  vals x := O.vals (a, x)

/-- Replace the `a`-slice of `H : Salt x X -> R` with `f : X -> R`, leaving other salts fixed. -/
@[expose] def spliceOracle {Salt X R : Type} [DecidableEq Salt] (a : Salt)
    (H : Salt × X → R) (f : X → R) : Salt × X → R :=
  fun q => if q.1 = a then f q.2 else H q

/-- The unfixed coordinates of `sliceOracle O a` correspond bijectively to the unfixed salt-`a`
coordinates of `O`. -/
theorem sliceOracle_fixed_compl_card {Salt X R : Type} [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] {P : ℕ} (O : BitFixingOracle (Salt × X) R P) (a : Salt) :
    (sliceOracle O a).fixedᶜ.card = (O.fixedᶜ.filter fun q => q.1 = a).card :=
  Finset.card_bij (fun x _ => (a, x))
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun hf =>
      Finset.mem_compl.mp hx (Finset.mem_image.mpr ⟨(a, x), Finset.mem_filter.mpr ⟨hf, rfl⟩,
        rfl⟩), rfl⟩)
    (fun _ _ _ _ h => congrArg Prod.snd h) fun ⟨_, x⟩ hq => by
      obtain ⟨hf, rfl⟩ := Finset.mem_filter.mp hq
      exact ⟨x, Finset.mem_compl.mpr fun hx => by
        obtain ⟨⟨_, _⟩, hq', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hqf, rfl⟩ := Finset.mem_filter.mp hq'
        exact Finset.mem_compl.mp hf hqf, rfl⟩

private theorem map_spliceOracle_eq_zero {Salt X R : Type} [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (Salt × X) R P) (a : Salt) (H G : Salt × X → R)
    (hno : ∀ f ∈ (sliceOracle O a).toPMF.support, G ≠ spliceOracle a H f) :
    ((sliceOracle O a).toPMF.map fun f => spliceOracle a H f) G = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro f
  by_cases hf : f ∈ (sliceOracle O a).toPMF.support
  · exact ite_eq_right (hno f hf)
  · simp [((sliceOracle O a).toPMF.apply_eq_zero_iff f).mpr hf]

/-- Splicing a valid `a`-slice into a valid oracle stays in the support of `O.toPMF`. -/
theorem spliceOracle_mem_support {Salt X R : Type} [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (Salt × X) R P) (a : Salt) (H : Salt × X → R) (f : X → R)
    (hH : H ∈ O.toPMF.support) (hf : f ∈ (sliceOracle O a).toPMF.support) :
    spliceOracle a H f ∈ O.toPMF.support :=
  (O.mem_support_toPMF_iff _).mpr fun ⟨a', x⟩ hq => by
    by_cases hqa : a' = a
    · cases hqa
      simpa [spliceOracle, sliceOracle] using ((sliceOracle O a).mem_support_toPMF_iff f).mp hf x
        (Finset.mem_image.mpr ⟨(a, x), Finset.mem_filter.mpr ⟨hq, rfl⟩, rfl⟩)
    · rw [spliceOracle, ite_eq_right hqa]
      exact (O.mem_support_toPMF_iff H).mp hH (a', x) hq

/-- Sampling `H <- O.toPMF` and independently resampling its `a`-slice from
`(sliceOracle O a).toPMF` leaves the distribution `O.toPMF` invariant. -/
theorem toPMF_bind_splice {Salt X R : Type} [Fintype Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] {P : ℕ}
    (O : BitFixingOracle (Salt × X) R P) (a : Salt) :
    (O.toPMF.bind fun H => (sliceOracle O a).toPMF.map fun f => spliceOracle a H f) = O.toPMF := by
  classical
  ext G
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  let Oa := sliceOracle O a
  let Sa : Finset (Salt × X) := O.fixedᶜ.filter fun q => q.1 = a
  rw [Probability.PMF.bind_apply_toReal]
  by_cases hG : G ∈ O.toPMF.support
  · have hGfix := (O.mem_support_toPMF_iff G).mp hG
    let fG : X → R := fun x => G (a, x)
    have hfG : fG ∈ Oa.toPMF.support := (Oa.mem_support_toPMF_iff fG).mpr fun x hx => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      simpa only [fG, Oa, sliceOracle, ← (Finset.mem_filter.mp hq).2] using
        hGfix q (Finset.mem_filter.mp hq).1
    let HG := Fintype.piFinset fun q : Salt × X => if q ∈ Sa then Finset.univ else {G q}
    have hmem_HG (H : Salt × X → R) : H ∈ HG ↔ ∀ q, q ∉ Sa → H q = G q := by
      simp only [HG, Fintype.mem_piFinset]
      exact forall_congr' fun q => by by_cases hq : q ∈ Sa <;> simp [hq]
    have hcard : HG.card = Fintype.card R ^ Sa.card := by
      simp only [HG, Fintype.card_piFinset, apply_ite Finset.card, Finset.card_univ,
        Finset.card_singleton, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_const, one_pow, mul_one]
    have hterm (H : Salt × X → R) :
        (O.toPMF H).toReal * ((Oa.toPMF.map fun f => spliceOracle a H f) G).toReal =
          if H ∈ HG then (O.toPMF G).toReal * (Oa.toPMF fG).toReal else 0 := by
      by_cases hH : H ∈ HG
      · have hHfix : ∀ q ∈ O.fixed, H q = O.vals q := fun q hq => by
          rw [(hmem_HG H).mp hH q fun hm =>
            Finset.mem_compl.mp (Finset.mem_filter.mp hm).1 hq, hGfix q hq]
        rw [ite_eq_left hH, toPMF_apply_toReal_of_mem O H hHfix,
          toPMF_apply_toReal_of_mem O G hGfix, PMF.map_apply, tsum_eq_single fG]
        · have hsp : spliceOracle a H fG = G := funext fun ⟨a', x⟩ => by
            by_cases ha : a' = a
            · simp [spliceOracle, fG, ha]
            · rw [spliceOracle, ite_eq_right ha]
              exact (hmem_HG H).mp hH (a', x) fun hm => ha (Finset.mem_filter.mp hm).2
          simp [hsp]
        · exact fun f hf => by simp [show G ≠ spliceOracle a H f from fun heq => hf <|
            funext fun x => by simpa [spliceOracle, fG] using (congrFun heq (a, x)).symm]
      · rw [ite_eq_right hH]
        by_cases hHs : H ∈ O.toPMF.support
        · rw [map_spliceOracle_eq_zero O a H G fun f _ heq => hH ((hmem_HG H).mpr fun q hq => by
            by_cases hqa : q.1 = a
            · have hqf : q ∈ O.fixed := by_contra fun hn =>
                hq (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hn, hqa⟩)
              rw [(O.mem_support_toPMF_iff H).mp hHs q hqf, hGfix q hqf]
            · simpa [spliceOracle, hqa] using (congrFun heq q).symm),
            ENNReal.toReal_zero, mul_zero]
        · rw [(O.toPMF.apply_eq_zero_iff H).mpr hHs, ENNReal.toReal_zero, zero_mul]
    rw [Finset.sum_congr rfl fun H _ => hterm H, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, hcard, ← sliceOracle_fixed_compl_card O a,
      toPMF_apply_toReal_of_mem Oa fG ((Oa.mem_support_toPMF_iff fG).mp hfG),
      Nat.cast_pow, one_div]
    field_simp [show ((Fintype.card R : ℝ) ^ Oa.fixedᶜ.card) ≠ 0 by positivity]
    exact mul_comm _ _
  · rw [(O.toPMF.apply_eq_zero_iff G).mpr hG, ENNReal.toReal_zero]
    refine Finset.sum_eq_zero fun H _ => ?_
    by_cases hH : H ∈ O.toPMF.support
    · rw [map_spliceOracle_eq_zero O a H G fun f hf heq =>
        hG (heq ▸ spliceOracle_mem_support O a H f hH hf), ENNReal.toReal_zero, mul_zero]
    · rw [(O.toPMF.apply_eq_zero_iff H).mpr hH, ENNReal.toReal_zero, zero_mul]

/-- Mapping `O.toPMF` through `dmShift` yields `(dmShiftOracle O).toPMF` identically. -/
theorem toPMF_map_dmShift [Fintype Salt] [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg]
    {P : ℕ} (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P) :
    O.toPMF.map dmShift = (dmShiftOracle O).toPMF := by
  ext G
  have hmap : O.toPMF.map dmShift G = O.toPMF (dmShift G) := by
    rw [PMF.map_apply, tsum_eq_single (dmShift G)]
    · simp [dmShift_involutive G]
    · intro H hne
      have : G ≠ dmShift H := fun h => hne (by rw [h, dmShift_involutive H])
      simp [this]
  rw [hmap]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  have hiff : (∀ x ∈ O.fixed, dmShift G x = O.vals x) ↔
      ∀ x ∈ (dmShiftOracle O).fixed, G x = (dmShiftOracle O).vals x := by
    refine forall₂_congr fun (a, m, h) _ => ?_
    change G (a, m, h) + h = O.vals (a, m, h) ↔ G (a, m, h) = O.vals (a, m, h) + h
    exact ⟨fun heq => by simpa only [BitString.add_cancel_right] using congrArg (· + h) heq,
      fun heq => by simp [heq]⟩
  by_cases hG : ∀ x ∈ O.fixed, dmShift G x = O.vals x
  · rw [toPMF_apply_toReal_of_mem O (dmShift G) hG,
      toPMF_apply_toReal_of_mem (dmShiftOracle O) G (hiff.mp hG)]
    rfl
  · have h1 : O.toPMF (dmShift G) = 0 :=
      (O.toPMF.apply_eq_zero_iff _).mpr (mt (O.mem_support_toPMF_iff _).mp hG)
    have h2 : (dmShiftOracle O).toPMF G = 0 :=
      ((dmShiftOracle O).toPMF.apply_eq_zero_iff _).mpr
        (mt ((dmShiftOracle O).mem_support_toPMF_iff _).mp (mt hiff.mpr hG))
    simp [h1, h2]

/-- Oracle substitution that answers each query `q = (a, m, h)` by querying `q` and XORing `h`
back in, built directly on `ProbOracleComp.simulate`. -/
@[expose] noncomputable def dmSim {α : Type}
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α :=
  ProbOracleComp.simulate (fun (a, m, h) => (· + h) <$> ProbOracleComp.query (a, m, h)) p

/-- `dmSim` preserves online query bounds exactly. -/
theorem isQueryBounded_dmSim {α : Type} {k : ℕ}
    {p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α}
    (hp : p.IsQueryBounded k) :
    (dmSim p).IsQueryBounded k := by
  induction hp with
  | pure a m => exact .pure a m
  | liftBind q cont m _ ih =>
    rw [dmSim, simulate_bind]
    cases q with
    | inl d =>
      have hs : OracleComp.query (Sum.inl d) =
          ProbOracleComp.sample (spec := fun _ : Salt × Msg × BitString n => BitString n)
            (ProbComp.unifFin d) := rfl
      simp only [hs, simulate_sample, Sum.elim_inl, add_zero]
      simpa only [Nat.zero_add, dmSim] using (IsQueryBounded.sample (ProbComp.unifFin d)).bind ih
    | inr q =>
      rcases q with ⟨a, m', h⟩
      change (ProbOracleComp.simulate
          (fun (a', m'', h') => (· + h') <$> ProbOracleComp.query (a', m'', h'))
          (ProbOracleComp.query (spec := fun _ : Salt × Msg × BitString n => BitString n)
            (a, m', h)) >>=
        fun r => dmSim (cont r)).IsQueryBounded (m + 1)
      rw [simulate_query]
      have hq : ((fun r => r + h) <$>
          ProbOracleComp.query (spec := fun _ : Salt × Msg × BitString n => BitString n)
            (a, m', h)).IsQueryBounded 1 :=
        (OracleComp.isCostBounded_map_iff _ _ _).mpr (IsQueryBounded.query (a, m', h))
      refine (hq.bind ih).mono (by omega)

/-- Running `dmSim p` against `dmShift H` agrees identically with running `p` against `H`. -/
@[simp]
theorem run_dmSim {α : Type} (H : Salt × Msg × BitString n → BitString n)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    (dmSim p).run (fun q => pure (dmShift H q)) = p.run (fun q => pure (H q)) := by
  unfold dmSim ProbOracleComp.run
  rw [ProbOracleComp.interpret_simulate]
  refine congrArg (fun handler =>
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin handler) p)
    (funext fun (a, m, h) => ?_)
  simp [dmShift, BitString.add_cancel_right]

/-- Evaluating any Boolean oracle program against `O.toPMF` equals evaluating `dmSim prog`
against `(dmShiftOracle O).toPMF`. -/
theorem evalAgainstOracle_dmShift [Fintype Salt] [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg]
    {P : ℕ} (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (prog : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool) :
    evalAgainstOracle O.toPMF prog = evalAgainstOracle (dmShiftOracle O).toPMF (dmSim prog) := by
  rw [← toPMF_map_dmShift, evalAgainstOracle, evalAgainstOracle, PMF.bind_map]
  exact congrArg (O.toPMF.bind ·) (funext fun H => by simp only [Function.comp_def, run_dmSim])

/-! ### Iterated Merkle-Damgard over Salted Davies-Meyer -/

/-- Deterministic Merkle-Damgard iteration of `dmCompress` from chaining value `iv` over `ms`. -/
@[expose] def dmIter (H : Salt × Msg × BitString n → BitString n) (a : Salt) (iv : BitString n)
    (ms : List Msg) : BitString n :=
  ms.foldl (fun h m => dmCompress H a (h, m)) iv

@[simp] theorem dmIter_nil (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) : dmIter H a iv [] = iv := rfl

@[simp] theorem dmIter_cons (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (m : Msg) (ms : List Msg) :
    dmIter H a iv (m :: ms) = dmIter H a (dmCompress H a (iv, m)) ms := rfl

theorem dmIter_append (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (ms₁ ms₂ : List Msg) :
    dmIter H a iv (ms₁ ++ ms₂) = dmIter H a (dmIter H a iv ms₁) ms₂ :=
  List.foldl_append

/-- Oracle-program Merkle-Damgard iteration of `dmCompress` from `iv` over `ms`. -/
@[expose] noncomputable def dmIterM (a : Salt) (iv : BitString n) :
    List Msg → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n)
  | [] => pure iv
  | m :: ms => do
    let z ← ProbOracleComp.query (a, m, iv)
    dmIterM a (z + iv) ms

/-- `dmIterM a iv ms` makes at most `ms.length` oracle queries. -/
theorem isQueryBounded_dmIterM (a : Salt) (iv : BitString n) (ms : List Msg) :
    (dmIterM a iv ms).IsQueryBounded ms.length := by
  induction ms generalizing iv with
  | nil => exact .pure iv 0
  | cons m ms ih =>
    unfold dmIterM
    simpa [Nat.add_comm] using (IsQueryBounded.query (a, m, iv)).bind fun z => ih (z + iv)

/-- Running `dmIterM a iv ms` against a fixed oracle `H` returns `dmIter H a iv ms`. -/
@[simp] theorem run_dmIterM (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (ms : List Msg) :
    (dmIterM a iv ms).run (fun q => pure (H q)) = pure (dmIter H a iv ms) := by
  induction ms generalizing iv with
  | nil => simp [dmIterM]
  | cons m ms ih => simp [dmIterM, dmCompress, ih]

end Cslib.Crypto.AIROM.SaltedDaviesMeyer
