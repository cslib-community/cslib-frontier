/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Davies-Meyer Collision Resistance in the `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision-resistance upper
bounds for the salted Davies-Meyer compression function `dmCompress H a (h, m) = H (a, m, h) + h`,
its fixed-IV specialization, and its length-strengthened iterated Merkle-Damgard extension,
together with an asymptotic `Negligible` corollary.

Using `evalAgainstOracle_dmShift` from `SaltedDaviesMeyer.Defs`, `bfrom_saltedDMCollision_le`
reduces directly with zero query or bit-fixing loss to `SaltedCollision.bfrom_saltedRoCollision_le`
because `Salt x Msg x BitString n` is definitionally `Salt x (Msg x BitString n)`.

## Model Scope

Here `H` is modeled as a forward-only random function `Salt x Msg x BitString n -> BitString n`
in the `BF-ROM` / `AI-ROM` (with no inverse block-cipher oracle `E^-1`, distinct from ideal-cipher /
`AI-ICM` Davies-Meyer such as `CslibFrontier.Crypto.Primitives.IdealCipher.Compression`).
In this forward-only model, `+ h` acts as an involutive relabeling (`dmShift`) of a salted
random oracle rather than an inverse-query defense.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMCollisionGame`: free-IV salted Davies-Meyer
  collision experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMFixedIVCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMFixedIVCollisionGame`: fixed-IV specialization.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMMDCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMMDCollisionGame`: length-strengthened iterated
  Merkle-Damgard collision experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMFixedIVCollisionExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMMDCollisionExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMCollision_le`: unconditional
  `(P, T)`-`BF-ROM` bound `P / |Salt| + (T + 1) ^ 2 / 2 ^ n` (valid at `P = 0`, `T = 0`).
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMCollision_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMCollision_le_two`: concrete
  `(S, T)`-`AI-ROM` presampling bounds (general slack with `1 <= P`, and factor-`2` regime).
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMFixedIVCollision_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVCollision_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVCollision_le_two`: fixed-IV bounds.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMMDCollision_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDCollision_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDCollision_le_two`: iterated
  Merkle-Damgard collision bounds `P / |Salt| + (T + 2 * (L + 1) + 1) ^ 2 / 2 ^ n`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.negligible_airom_saltedDMCollision`: asymptotic
  `Negligible` corollary for polynomially bounded `T`, `Negligible (S / |Salt|)`, and
  eventually `n <= m n`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDaviesMeyer

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt Msg : Type} {n : ℕ}

/-! ### Free-IV Collision Experiment and Bounds -/

/-- Salted Davies-Meyer collision experiment: sample a uniform salt `a <- Salt`, run
`((h1, m1), (h2, m2)) <- B a`, query `H (a, m1, h1)` and `H (a, m2, h2)`, and accept iff
`(h1, m1) != (h2, m2)` and `H (a, m1, h1) + h1 = H (a, m2, h2) + h2`. -/
@[expose] noncomputable def saltedDMCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg))) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ((h₁, m₁), (h₂, m₂)) ← B a
  let z₁ ← ProbOracleComp.query (a, m₁, h₁)
  let z₂ ← ProbOracleComp.query (a, m₂, h₂)
  return decide ((h₁, m₁) ≠ (h₂, m₂) ∧ z₁ + h₁ = z₂ + h₂)

/-- The `AI-ROM` salted Davies-Meyer collision game. -/
@[expose] noncomputable def saltedDMCollisionGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      ((BitString n × Msg) × (BitString n × Msg))) : Game :=
  airomGame saltedDMCollisionExp A

/-- `saltedDMCollisionExp` adds two oracle queries to a `T`-query adversary. -/
theorem isQueryBounded_saltedDMCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg))}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedDMCollisionExp B).IsQueryBounded (T + 2) := by
  unfold saltedDMCollisionExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun ((h₁, m₁), (h₂, m₂)) =>
      (IsQueryBounded.query (a, m₁, h₁)).bind fun _ =>
        (IsQueryBounded.query (a, m₂, h₂)).bind fun _ => .pure _ 0).mono (by omega)

private theorem dmSim_saltedDMCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg))) :
    dmSim (saltedDMCollisionExp B) =
      SaltedCollision.saltedRoCollisionExp
        (fun a => (Prod.map Prod.swap Prod.swap) <$> dmSim (B a)) := by
  unfold saltedDMCollisionExp SaltedCollision.saltedRoCollisionExp SaltedCollision.collCheck dmSim
  simp only [simulate_bind, simulate_sample, simulate_query, simulate_pure,
    bind_map_left, BitString.add_cancel_right]
  refine congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun ps => ?_))
  have hne : (ps.1.2, ps.1.1) ≠ (ps.2.2, ps.2.1) ↔ ps.1 ≠ ps.2 := by
    change ps.1.swap ≠ ps.2.swap ↔ ps.1 ≠ ps.2
    exact not_congr (Prod.swap_injective.eq_iff)
  simp [Prod.swap, hne]

/-- **BF-ROM Salted Davies-Meyer Collision Bound.** Reduces via `dmShift` directly to
`SaltedCollision.bfrom_saltedRoCollision_le`. Valid unconditionally for all `P, T : Nat`. -/
theorem bfrom_saltedDMCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg)))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedDMCollisionExp B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  let B' : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((Msg × BitString n) × (Msg × BitString n)) :=
    fun a => (Prod.map Prod.swap Prod.swap) <$> dmSim (B a)
  have hB' : ∀ a, (B' a).IsQueryBounded T := fun a =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_dmSim (hB a))
  have heq : bfromGame O saltedDMCollisionExp B =
      bfromGame (dmShiftOracle O) SaltedCollision.saltedRoCollisionExp B' := by
    rw [bfromGame_eq, bfromGame_eq, evalAgainstOracle_dmShift, dmSim_saltedDMCollisionExp]
  rw [heq]
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BitString.card (n := n)
  simpa only [hcard] using SaltedCollision.bfrom_saltedRoCollision_le (dmShiftOracle O) B' hB'

/-- **AI-ROM Salted Davies-Meyer Collision Bound.** General presampling bound for all `1 <= P`
and `0 < slack`. -/
theorem airom_saltedDMCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      ((BitString n × Msg) × (BitString n × Msg)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMCollisionGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMCollisionGame
  exact airom_to_bfrom_search_of_le saltedDMCollisionExp
    (fun _ hB => isQueryBounded_saltedDMCollisionExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMCollision_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Davies-Meyer Collision Bound (`(S + slack) * (T + 2) <= P`).** -/
theorem airom_saltedDMCollision_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      ((BitString n × Msg) × (BitString n × Msg)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMCollisionGame A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T saltedDMCollisionExp : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card Salt : ℝ≥0) +
      ((T + 1 : ℝ≥0) ^ 2) / (2 : ℝ≥0) ^ n
    have hle : bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T saltedDMCollisionExp ≤
        bound := bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedDMCollision_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedDMCollisionGame
  exact (airom_to_bfrom_search_two saltedDMCollisionExp
    (fun _ hB => isQueryBounded_saltedDMCollisionExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-! ### Fixed-IV Collision Specialization -/

/-- Fixed-IV salted Davies-Meyer collision experiment for chaining value `iv`. -/
@[expose] noncomputable def saltedDMFixedIVCollisionExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq Msg] (iv : BitString n)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (Msg × Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let ms ← B a
  let z₁ ← ProbOracleComp.query (a, ms.1, iv)
  let z₂ ← ProbOracleComp.query (a, ms.2, iv)
  return decide (ms.1 ≠ ms.2 ∧ z₁ + iv = z₂ + iv)

/-- The `AI-ROM` fixed-IV salted Davies-Meyer collision game. -/
@[expose] noncomputable def saltedDMFixedIVCollisionGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg] {S : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt (Msg × Msg)) : Game :=
  airomGame (saltedDMFixedIVCollisionExp iv) A

/-- `saltedDMFixedIVCollisionExp iv` adds two oracle queries to a `T`-query adversary. -/
theorem isQueryBounded_saltedDMFixedIVCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (iv : BitString n) {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (Msg × Msg)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedDMFixedIVCollisionExp iv B).IsQueryBounded (T + 2) := by
  unfold saltedDMFixedIVCollisionExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun ms => (IsQueryBounded.query (a, ms.1, iv)).bind fun _ =>
      (IsQueryBounded.query (a, ms.2, iv)).bind fun _ => .pure _ 0).mono (by omega)

/-- **BF-ROM Fixed-IV Salted Davies-Meyer Collision Bound.** -/
theorem bfrom_saltedDMFixedIVCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T : ℕ} (iv : BitString n)
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (Msg × Msg))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDMFixedIVCollisionExp iv) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  let B' : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg)) :=
    fun a => (fun ms => ((iv, ms.1), (iv, ms.2))) <$> B a
  have heq : saltedDMFixedIVCollisionExp iv B = saltedDMCollisionExp B' := by
    simp [saltedDMFixedIVCollisionExp, saltedDMCollisionExp, B', bind_map_left]
  have hB' : ∀ a, (B' a).IsQueryBounded T := fun a =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hB a)
  rw [bfromGame_eq, heq, ← bfromGame_eq]
  exact bfrom_saltedDMCollision_le O B' hB'

/-- **AI-ROM Fixed-IV Salted Davies-Meyer Collision Bound.** -/
theorem airom_saltedDMFixedIVCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt (Msg × Msg))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMFixedIVCollisionGame iv A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMFixedIVCollisionGame
  exact airom_to_bfrom_search_of_le (saltedDMFixedIVCollisionExp iv)
    (fun _ hB => isQueryBounded_saltedDMFixedIVCollisionExp iv hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMFixedIVCollision_le iv O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Fixed-IV Salted Davies-Meyer Collision Bound (`(S + slack) * (T + 2) <= P`).** -/
theorem airom_saltedDMFixedIVCollision_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt (Msg × Msg))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMFixedIVCollisionGame iv A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  let A' : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      ((BitString n × Msg) × (BitString n × Msg)) :=
    { preprocess := A.preprocess
      online := fun σ a => (fun ms => ((iv, ms.1), (iv, ms.2))) <$> A.online σ a }
  have hA' : A'.IsQueryBounded T := AIROMAdversary.isQueryBounded_of_forall fun σ a =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA.online_bounded σ a)
  have heq : saltedDMFixedIVCollisionGame iv A = saltedDMCollisionGame A' := by
    unfold saltedDMFixedIVCollisionGame saltedDMCollisionGame airomGame
    simp [saltedDMFixedIVCollisionExp, saltedDMCollisionExp, A', bind_map_left]
  rw [heq]
  exact airom_saltedDMCollision_le_two A' hA' hslack hregime

/-! ### Length-Strengthened Iterated Merkle-Damgard Collision Variant -/

/-- Length-strengthened Merkle-Damgard collision experiment over `dmCompress`: given a length
block encoding `pad : Nat -> Msg` (intended to be injective on lengths `<= L`), accept distinct
block lists of length at most `L` whose padded hashes `dmIter H a iv (ms ++ [pad ms.length])`
agree. -/
@[expose] noncomputable def saltedDMMDCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (iv : BitString n) (L : ℕ) (pad : ℕ → Msg)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let p ← B a
  if p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L then
    let r₁ ← dmIterM a iv (p.1 ++ [pad p.1.length])
    let r₂ ← dmIterM a iv (p.2 ++ [pad p.2.length])
    return decide (r₁ = r₂)
  else
    return false

/-- The `AI-ROM` length-strengthened Merkle-Damgard collision game over salted Davies-Meyer. -/
@[expose] noncomputable def saltedDMMDCollisionGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg] {S : ℕ} (iv : BitString n) (L : ℕ)
    (pad : ℕ → Msg)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      (List Msg × List Msg)) : Game :=
  airomGame (saltedDMMDCollisionExp iv L pad) A

/-- `saltedDMMDCollisionExp iv L pad` adds at most `2 * (L + 1)` oracle queries. -/
theorem isQueryBounded_saltedDMMDCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (iv : BitString n) (L : ℕ) (pad : ℕ → Msg) {T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedDMMDCollisionExp iv L pad B).IsQueryBounded (T + 2 * (L + 1)) := by
  unfold saltedDMMDCollisionExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 2 * (L + 1)) fun a =>
    (hB a).bind (m := 2 * (L + 1)) fun p => ?_).mono (by omega)
  by_cases h : p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L
  · rw [ite_eq_left h]
    exact ((isQueryBounded_dmIterM a iv (p.1 ++ [pad p.1.length])).bind fun _ =>
      (isQueryBounded_dmIterM a iv (p.2 ++ [pad p.2.length])).bind fun _ => .pure _ 0).mono
        (by simp; omega)
  · rw [ite_eq_right h]
    exact .pure false (2 * (L + 1))

private def extractEqAux [DecidableEq Msg]
    (H : Salt × Msg × BitString n → BitString n) (a : Salt) :
    BitString n → BitString n → List Msg → List Msg →
      Option ((BitString n × Msg) × (BitString n × Msg)) →
      Option ((BitString n × Msg) × (BitString n × Msg))
  | h₁, h₂, m₁ :: r₁, m₂ :: r₂, found =>
    let y₁ := dmCompress H a (h₁, m₁)
    let y₂ := dmCompress H a (h₂, m₂)
    let found' := match found with
      | some q => some q
      | none => if (h₁, m₁) ≠ (h₂, m₂) ∧ y₁ = y₂ then some ((h₁, m₁), (h₂, m₂)) else none
    extractEqAux H a y₁ y₂ r₁ r₂ found'
  | _, _, _, _, found => found

private noncomputable def extractEqAuxM [DecidableEq Msg] (a : Salt) :
    BitString n → BitString n → List Msg → List Msg →
      Option ((BitString n × Msg) × (BitString n × Msg)) →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
        (Option ((BitString n × Msg) × (BitString n × Msg)))
  | h₁, h₂, m₁ :: r₁, m₂ :: r₂, found => do
    let z₁ ← ProbOracleComp.query (a, m₁, h₁)
    let z₂ ← ProbOracleComp.query (a, m₂, h₂)
    let y₁ := z₁ + h₁
    let y₂ := z₂ + h₂
    let found' := match found with
      | some q => some q
      | none => if (h₁, m₁) ≠ (h₂, m₂) ∧ y₁ = y₂ then some ((h₁, m₁), (h₂, m₂)) else none
    extractEqAuxM a y₁ y₂ r₁ r₂ found'
  | _, _, _, _, found => pure found

private theorem isQueryBounded_extractEqAuxM [DecidableEq Msg] (a : Salt)
    (h₁ h₂ : BitString n) (ms₁ ms₂ : List Msg)
    (found : Option ((BitString n × Msg) × (BitString n × Msg))) :
    (extractEqAuxM a h₁ h₂ ms₁ ms₂ found).IsQueryBounded (2 * ms₁.length) := by
  induction ms₁ generalizing h₁ h₂ ms₂ found with
  | nil => exact .pure found 0
  | cons m₁ r₁ ih =>
    cases ms₂ with
    | nil => exact (OracleComp.IsCostBounded.pure found 0).mono (by simp)
    | cons m₂ r₂ =>
      unfold extractEqAuxM
      refine ((IsQueryBounded.query (a, m₁, h₁)).bind fun _ =>
        (IsQueryBounded.query (a, m₂, h₂)).bind fun _ => ih _ _ r₂ _).mono (by simp; omega)

private theorem run_extractEqAuxM [DecidableEq Msg]
    (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h₁ h₂ : BitString n) (ms₁ ms₂ : List Msg)
    (found : Option ((BitString n × Msg) × (BitString n × Msg))) :
    (extractEqAuxM a h₁ h₂ ms₁ ms₂ found).run (fun q => pure (H q)) =
      pure (extractEqAux H a h₁ h₂ ms₁ ms₂ found) := by
  induction ms₁ generalizing h₁ h₂ ms₂ found with
  | nil => simp [extractEqAuxM, extractEqAux]
  | cons m₁ r₁ ih =>
    cases ms₂ with
    | nil => simp [extractEqAuxM, extractEqAux]
    | cons m₂ r₂ => simp [extractEqAuxM, extractEqAux, dmCompress, ih]

private theorem extractEqAux_valid [DecidableEq Msg]
    (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h₁ h₂ : BitString n) (ms₁ ms₂ : List Msg)
    (found : Option ((BitString n × Msg) × (BitString n × Msg)))
    (hfound : ∀ u v, found = some (u, v) → u ≠ v ∧ dmCompress H a u = dmCompress H a v)
    {u v : BitString n × Msg} (h : extractEqAux H a h₁ h₂ ms₁ ms₂ found = some (u, v)) :
    u ≠ v ∧ dmCompress H a u = dmCompress H a v := by
  induction ms₁ generalizing h₁ h₂ ms₂ found with
  | nil => exact hfound u v h
  | cons m₁ r₁ ih =>
    cases ms₂ with
    | nil => exact hfound u v h
    | cons m₂ r₂ =>
      simp only [extractEqAux] at h
      refine ih _ _ r₂ _ (fun u' v' h' => ?_) h
      cases found with
      | some q => exact hfound u' v' h'
      | none =>
        split_ifs at h' with hc
        cases h'
        exact hc

private theorem extractEqAux_isSome_of_isSome [DecidableEq Msg]
    (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h₁ h₂ : BitString n) (ms₁ ms₂ : List Msg)
    {found : Option ((BitString n × Msg) × (BitString n × Msg))} (hf : found.isSome) :
    (extractEqAux H a h₁ h₂ ms₁ ms₂ found).isSome := by
  induction ms₁ generalizing h₁ h₂ ms₂ found with
  | nil => exact hf
  | cons m₁ r₁ ih =>
    cases ms₂ with
    | nil => exact hf
    | cons m₂ r₂ =>
      obtain ⟨q, rfl⟩ := Option.isSome_iff_exists.mp hf
      exact ih _ _ r₂ rfl

private theorem extractEqAux_isSome [DecidableEq Msg]
    (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (h₁ h₂ : BitString n) (ms₁ ms₂ : List Msg)
    (hlen : ms₁.length = ms₂.length) (hdiff : h₁ ≠ h₂ ∨ ms₁ ≠ ms₂)
    (hcol : dmIter H a h₁ ms₁ = dmIter H a h₂ ms₂) :
    (extractEqAux H a h₁ h₂ ms₁ ms₂ none).isSome := by
  induction ms₁ generalizing h₁ h₂ ms₂ with
  | nil =>
    cases ms₂ with
    | nil =>
      rcases hdiff with h | h
      · exact absurd hcol h
      · exact absurd rfl h
    | cons _ _ => simp at hlen
  | cons m₁ r₁ ih =>
    cases ms₂ with
    | nil => simp at hlen
    | cons m₂ r₂ =>
      simp only [extractEqAux, dmIter_cons] at hcol ⊢
      by_cases hpair : (h₁, m₁) ≠ (h₂, m₂) ∧
          dmCompress H a (h₁, m₁) = dmCompress H a (h₂, m₂)
      · rw [ite_eq_left hpair]
        exact extractEqAux_isSome_of_isSome H a _ _ r₁ r₂ rfl
      · have hdiff' : dmCompress H a (h₁, m₁) ≠ dmCompress H a (h₂, m₂) ∨ r₁ ≠ r₂ := by
          by_cases hy : dmCompress H a (h₁, m₁) = dmCompress H a (h₂, m₂)
          · right
            have heq : (h₁, m₁) = (h₂, m₂) := by_contra fun hne => hpair ⟨hne, hy⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            rcases hdiff with h | h
            · exact absurd rfl h
            · exact fun hr => h (congrArg (m₁ :: ·) hr)
          · exact Or.inl hy
        rw [ite_eq_right hpair]
        exact ih _ _ r₂ (by simpa using hlen) hdiff' hcol

private noncomputable def extractMDM [DecidableEq Msg] (iv : BitString n)
    (pad : ℕ → Msg) (a : Salt) (ms₁ ms₂ : List Msg) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg)) :=
  let m₀ : Msg := pad 0
  if ms₁.length = ms₂.length then
    (fun o => o.getD ((iv, m₀), (iv, m₀))) <$>
      extractEqAuxM a iv iv (ms₁ ++ [pad ms₁.length]) (ms₂ ++ [pad ms₂.length]) none
  else do
    let h₁ ← dmIterM a iv ms₁
    let h₂ ← dmIterM a iv ms₂
    return ((h₁, pad ms₁.length), (h₂, pad ms₂.length))

private theorem prob_md_col_step_le [DecidableEq Msg] {L : ℕ}
    (iv : BitString n) {pad : ℕ → Msg} (hpad : Set.InjOn pad (Set.Iic L))
    (H : Salt × Msg × BitString n → BitString n) (a : Salt) (p : List Msg × List Msg) :
    let m₀ : Msg := pad 0
    ProbComp.eval ((if p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L then
        dmIterM a iv (p.1 ++ [pad p.1.length]) >>= fun r₁ =>
          dmIterM a iv (p.2 ++ [pad p.2.length]) >>= fun r₂ => pure (decide (r₁ = r₂))
      else pure false).run fun q => pure (H q)) true ≤
      ((ProbComp.eval ((if p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L then
          extractMDM iv pad a p.1 p.2
        else pure ((iv, m₀), (iv, m₀))).run fun q => pure (H q))).bind fun ps =>
        ProbComp.eval ((ProbOracleComp.query (a, ps.1.2, ps.1.1) >>= fun z₁ =>
          ProbOracleComp.query (a, ps.2.2, ps.2.1) >>= fun z₂ =>
            pure (decide (ps.1 ≠ ps.2 ∧ z₁ + ps.1.1 = z₂ + ps.2.1))).run fun q => pure (H q)))
        true := by
  intro m₀
  by_cases h : p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L
  · rw [ite_eq_left h, ite_eq_left h]
    unfold extractMDM
    by_cases hlen : p.1.length = p.2.length
    · rw [ite_eq_left hlen]
      have hne_pad : p.1 ++ [pad p.1.length] ≠ p.2 ++ [pad p.2.length] := by
        rw [hlen]
        exact fun heq => h.1 (List.append_cancel_right heq)
      simp only [run_bind, run_dmIterM, run_pure, run_map, run_extractEqAuxM, pure_bind,
        ProbComp.eval_pure, ProbComp.eval_map, PMF.pure_bind, PMF.pure_map, run_query]
      by_cases hcol : dmIter H a iv (p.1 ++ [pad p.1.length]) =
          dmIter H a iv (p.2 ++ [pad p.2.length])
      · obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp
          (extractEqAux_isSome H a iv iv _ _ (by simp [hlen]) (Or.inr hne_pad) hcol)
        obtain ⟨hne, heq⟩ := extractEqAux_valid H a iv iv _ _ none
          (fun _ _ hc => by cases hc) huv
        rw [huv]
        unfold dmCompress at heq
        simp [hne, heq, hcol]
      · simp [hcol]
    · rw [ite_eq_right hlen]
      have hne : (dmIter H a iv p.1, pad p.1.length) ≠ (dmIter H a iv p.2, pad p.2.length) :=
        fun heq => hlen (hpad h.2.1 h.2.2 (Prod.mk.inj heq).2)
      simp only [run_bind, run_dmIterM, run_pure, run_query, pure_bind,
        ProbComp.eval_pure, PMF.pure_bind, dmIter_append, dmIter_cons, dmIter_nil, dmCompress,
        hne, ne_eq, not_false_eq_true, true_and, le_rfl]
  · rw [ite_eq_right h, ite_eq_right h]
    simp [run_pure, ProbComp.eval_pure]

/-- **BF-ROM Length-Strengthened Merkle-Damgard Collision Bound.** Reduces any collision between
distinct padded messages of length at most `L` to a compression collision using at most
`2 * (L + 1)` extra oracle queries. -/
theorem bfrom_saltedDMMDCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T L : ℕ} (iv : BitString n)
    {pad : ℕ → Msg} (hpad : Set.InjOn pad (Set.Iic L))
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDMMDCollisionExp iv L pad) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  let m₀ : Msg := pad 0
  let B' : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      ((BitString n × Msg) × (BitString n × Msg)) := fun a => do
    let p ← B a
    if p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L then extractMDM iv pad a p.1 p.2
    else return ((iv, m₀), (iv, m₀))
  have hB' : ∀ a, (B' a).IsQueryBounded (T + 2 * (L + 1)) := fun a => (hB a).bind fun p => by
    by_cases h : p.1 ≠ p.2 ∧ p.1.length ≤ L ∧ p.2.length ≤ L
    · rw [ite_eq_left h]
      unfold extractMDM
      split_ifs
      · exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
          (isQueryBounded_extractEqAuxM a iv iv _ _ none)).mono (by simp; omega)
      · exact ((isQueryBounded_dmIterM a iv p.1).bind fun _ =>
          (isQueryBounded_dmIterM a iv p.2).bind fun _ => .pure _ 0).mono (by omega)
    · rw [ite_eq_right h]
      exact .pure _ (2 * (L + 1))
  have hle : (Game.succProbability (bfromGame O (saltedDMMDCollisionExp iv L pad) B) : ℝ) ≤
      (Game.succProbability (bfromGame O saltedDMCollisionExp B') : ℝ) := by
    simp only [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold saltedDMMDCollisionExp saltedDMCollisionExp
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [run_bind, run_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [B', run_bind, ProbComp.eval_bind, PMF.bind_bind]
    exact Probability.PMF.bind_apply_mono_on_support _ true fun p _ => by
      simpa only [run_bind, ProbComp.eval_bind] using prob_md_col_step_le (L := L) iv hpad H a p
  exact hle.trans (by simpa [add_assoc] using bfrom_saltedDMCollision_le O B' hB')

/-- **AI-ROM Length-Strengthened Merkle-Damgard Collision Bound.** -/
theorem airom_saltedDMMDCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n)
    {pad : ℕ → Msg} (hpad : Set.InjOn pad (Set.Iic L))
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      (List Msg × List Msg))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMMDCollisionGame iv L pad A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * (L + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMMDCollisionGame
  exact airom_to_bfrom_search_of_le (saltedDMMDCollisionExp iv L pad)
    (fun _ hB => isQueryBounded_saltedDMMDCollisionExp iv L pad hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMMDCollision_le iv hpad O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Length-Strengthened Merkle-Damgard Collision Bound
(`(S + slack) * (T + 2 * (L + 1)) <= P`).** -/
theorem airom_saltedDMMDCollision_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n)
    {pad : ℕ → Msg} (hpad : Set.InjOn pad (Set.Iic L))
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S Salt
      (List Msg × List Msg))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * (L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMMDCollisionGame iv L pad A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T
      (saltedDMMDCollisionExp iv L pad) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card Salt : ℝ≥0) +
      ((T + 2 * (L + 1) + 1 : ℝ≥0) ^ 2) / (2 : ℝ≥0) ^ n
    have hle : bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T
        (saltedDMMDCollisionExp iv L pad) ≤ bound := bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedDMMDCollision_le iv hpad O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedDMMDCollisionGame
  exact (airom_to_bfrom_search_two (saltedDMMDCollisionExp iv L pad)
    (fun _ hB => isQueryBounded_saltedDMMDCollisionExp iv L pad hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-! ### Asymptotic `AI-ROM` Collision Security -/

/-- **Asymptotic Salted Davies-Meyer Collision Resistance.** For polynomially bounded online
queries `T`, negligible ratio `S n / |Salt n|`, and eventually `n <= m n`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible collision probability. -/
theorem negligible_airom_saltedDMCollision
    {Salt Msg : ℕ → Type} [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)]
    {m S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hS : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × Msg n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n) ((BitString (m n) × Msg n) × (BitString (m n) × Msg n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedDMCollisionGame (A n))) := by
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * (T n + 2)
  let polyD : ℕ → ℕ := fun n => 2 * (T n + 1) * (T n + 1)
  have hpolyS : PolynomiallyBounded polyS :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul
      (hT.add (.const 2))
  have hpolyD : PolynomiallyBounded polyD :=
    ((PolynomiallyBounded.const 2).mul (hT.add (.const 1))).mul (hT.add (.const 1))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedDMCollisionGame (A n)) : ℝ) ≤
        (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          (polyD n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hm] with n hmn
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmn
    have hD : 2 * (((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ m n) ≤ (polyD n : ℝ) / (2 : ℝ) ^ n := by
      rw [show (polyD n : ℝ) / (2 : ℝ) ^ n = 2 * (((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) by
        dsimp only [polyD]; push_cast; ring]
      gcongr
    by_cases hS0 : S n = 0
    · have hzero : ∀ s (A₀ : AIROMAdversary (Salt n × Msg n × BitString (m n))
          (BitString (m n)) s (Salt n)
          ((BitString (m n) × Msg n) × (BitString (m n) × Msg n))),
          s = 0 → A₀.IsQueryBounded (T n) →
          (Game.succProbability (saltedDMCollisionGame A₀) : ℝ) ≤
            ((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ m n := by
        rintro _ A₀ rfl hA₀
        have hb := bfrom_saltedDMCollision_le (⟨∅, le_rfl, fun _ => 0⟩ : BitFixingOracle _ _ 0)
          (A₀.online (fun _ => false)) (hA₀.online_bounded (fun _ => false))
        rw [← airomGame_zero_advice_eq_bfromGame saltedDMCollisionExp A₀ _ _,
          Nat.cast_zero, zero_div, zero_add] at hb
        exact hb
      have hb := hzero (S n) (A n) hS0 (hA n)
      have hnn : 0 ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
      linarith [show (0 : ℝ) ≤ ((T n + 1 : ℝ) ^ 2) / (2 : ℝ) ^ m n by positivity]
    · set P : ℕ := (S n + (n + 1)) * (T n + 2)
      have hb := airom_saltedDMCollision_le_two (A n) (hA n) (P := P)
        (slack := ((n + 1 : ℕ) : ℝ)) (by positivity) (le_of_eq (by dsimp only [P]; push_cast; ring))
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
      have hS1 : 1 ≤ S n := Nat.pos_of_ne_zero hS0
      have hP : (P : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((T n + 2 : ℕ) : ℝ) * (S n : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right (T n + 2)
          (show S n + (n + 1) ≤ (n + 2) * S n by nlinarith)).trans_eq (by ring)
      have htermS : 2 * ((P : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
          (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        rw [show (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) =
          2 * ((((n + 2 : ℕ) : ℝ) * ((T n + 2 : ℕ) : ℝ) * (S n : ℝ)) /
            (Fintype.card (Salt n) : ℝ)) by dsimp only [polyS]; push_cast; ring]
        gcongr
      linarith
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedDaviesMeyer
