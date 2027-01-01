/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Probability.PMF.UniformEval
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

/-- Length-strengthened Merkle-Damgard collision experiment over `dmCompress`: given any block
encoding `pad : Nat -> Msg`, accept distinct block lists of length at most `L` whose padded hashes
`dmIter H a iv (ms ++ [pad ms.length])` agree. -/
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

private def roIter (G : Salt × Msg × BitString n → BitString n) (a : Salt) (iv : BitString n)
    (ms : List Msg) : BitString n :=
  ms.foldl (fun h m => G (a, m, h)) iv

@[simp] private theorem roIter_nil (G : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) : roIter G a iv [] = iv := rfl

@[simp] private theorem roIter_cons (G : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (m : Msg) (ms : List Msg) :
    roIter G a iv (m :: ms) = roIter G a (G (a, m, iv)) ms := rfl

private theorem roIter_append (G : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) (ms₁ ms₂ : List Msg) :
    roIter G a iv (ms₁ ++ ms₂) = roIter G a (roIter G a iv ms₁) ms₂ :=
  List.foldl_append

private noncomputable def roIterM (a : Salt) (iv : BitString n) :
    List Msg → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n)
  | [] => pure iv
  | m :: ms => do
    let h ← ProbOracleComp.query (a, m, iv)
    roIterM a h ms

private theorem dmSim_dmIterM (a : Salt) (iv : BitString n) (ms : List Msg) :
    dmSim (dmIterM a iv ms) = roIterM a iv ms := by
  induction ms generalizing iv with
  | nil => simp [dmSim, dmIterM, roIterM]
  | cons m ms ih =>
    unfold dmIterM roIterM
    rw [dmSim, simulate_bind, simulate_query, bind_map_left]
    congr 1
    funext x
    rw [BitString.add_cancel_right]
    exact ih x

private noncomputable def roMDCollCheck [DecidableEq Msg] (iv : BitString n) (L : ℕ)
    (pad : ℕ → Msg) (a : Salt)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg × List Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let ps ← p
  if ps.1 ≠ ps.2 ∧ ps.1.length ≤ L ∧ ps.2.length ≤ L then
    let r₁ ← roIterM a iv (ps.1 ++ [pad ps.1.length])
    let r₂ ← roIterM a iv (ps.2 ++ [pad ps.2.length])
    return decide (r₁ = r₂)
  else
    return false

private theorem roMDCollCheck_bind [DecidableEq Msg] {α : Type} (iv : BitString n) (L : ℕ)
    (pad : ℕ → Msg) (a : Salt)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α)
    (cont : α → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg)) :
    roMDCollCheck iv L pad a (p >>= cont) = p >>= fun b => roMDCollCheck iv L pad a (cont b) := by
  simp [roMDCollCheck, bind_assoc]

private theorem dmSim_saltedDMMDCollisionExp [Fintype Salt] [Nonempty Salt] [DecidableEq Msg]
    (iv : BitString n) (L : ℕ) (pad : ℕ → Msg)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg)) :
    dmSim (saltedDMMDCollisionExp iv L pad B) =
      ProbOracleComp.sample ($ᵗ Salt) >>= fun a => roMDCollCheck iv L pad a (dmSim (B a)) := by
  unfold saltedDMMDCollisionExp roMDCollCheck
  rw [dmSim, simulate_bind, simulate_sample]
  refine congrArg (ProbOracleComp.sample ($ᵗ Salt) >>= ·) (funext fun a => ?_)
  rw [simulate_bind]
  refine congrArg (dmSim (B a) >>= ·) (funext fun p => ?_)
  split_ifs with h
  · simp only [simulate_bind, simulate_pure]
    change (dmSim (dmIterM a iv (p.1 ++ [pad p.1.length])) >>= fun r₁ =>
      dmSim (dmIterM a iv (p.2 ++ [pad p.2.length])) >>= fun r₂ =>
        pure (decide (r₁ = r₂))) = _
    simp only [dmSim_dmIterM]
  · simp [simulate_pure]

private def DMInv (a : Salt) (iv : BitString n) (J : Finset (Salt × Msg × BitString n))
    (z : Salt × Msg × BitString n → BitString n) : Prop :=
  (∀ u ∈ J, ∀ v ∈ J, u.1 = a → v.1 = a → u ≠ v → z u ≠ z v) ∧
    (∀ u ∈ J, u.1 = a → z u ≠ iv)

private theorem dmInv_insert [DecidableEq Salt] [DecidableEq Msg] {a : Salt} {iv : BitString n}
    {J : Finset (Salt × Msg × BitString n)} {z : Salt × Msg × BitString n → BitString n}
    (hz : DMInv a iv J z) {q : Salt × Msg × BitString n} (hqJ : q ∉ J) {r : BitString n}
    (hr : r ∉ insert iv ((J.filter fun u => u.1 = a).image z)) :
    DMInv a iv (insert q J) (Function.update z q r) := by
  have hne {w} (hw : w ∈ J) : w ≠ q := fun h => hqJ (h ▸ hw)
  have hne_iv : r ≠ iv := by
    intro h
    subst h
    exact hr (Finset.mem_insert_self _ _)
  have hbad {w} (hw : w ∈ J) (ha : w.1 = a) (h : z w = r) :=
    hr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, ha⟩, h⟩))
  refine ⟨fun u hu v hv hua hva huv => ?_, fun u hu hua => ?_⟩
  · rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · simpa [Function.update_of_ne (hne hv')] using fun h => hbad hv' hva h.symm
    · simpa [Function.update_of_ne (hne hu')] using hbad hu' hua
    · simpa [Function.update_of_ne (hne hu'), Function.update_of_ne (hne hv')] using
        hz.1 u hu' v hv' hua hva huv
  · rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using hne_iv
    · simpa [Function.update_of_ne (hne hu')] using hz.2 u hu' hua

private def IterIn (a : Salt) (J : Finset (Salt × Msg × BitString n))
    (z : Salt × Msg × BitString n → BitString n) : BitString n → List Msg → Prop
  | _, [] => True
  | h, m :: ms => (a, m, h) ∈ J ∧ IterIn a J z (z (a, m, h)) ms

private theorem iterIn_mono {a : Salt} {J J' : Finset (Salt × Msg × BitString n)}
    {z z' : Salt × Msg × BitString n → BitString n} (hsub : J ⊆ J')
    (hag : ∀ u ∈ J, z' u = z u) :
    ∀ {h : BitString n} {ms : List Msg}, IterIn a J z h ms →
      IterIn a J' z' h ms ∧ roIter z' a h ms = roIter z a h ms
  | _, [], _ => ⟨trivial, rfl⟩
  | h, m :: ms, ⟨hm, hrest⟩ => by
    have hzeq : z' (a, m, h) = z (a, m, h) := hag _ hm
    obtain ⟨hi', hro⟩ := iterIn_mono hsub hag hrest
    exact ⟨⟨hsub hm, hzeq ▸ hi'⟩, by simpa [roIter_cons, hzeq] using hro⟩

private theorem iterIn_append_singleton {a : Salt} {J : Finset (Salt × Msg × BitString n)}
    {z : Salt × Msg × BitString n → BitString n} {h : BitString n} {ms : List Msg} {m : Msg} :
    IterIn a J z h (ms ++ [m]) → IterIn a J z h ms ∧ (a, m, roIter z a h ms) ∈ J := by
  induction ms generalizing h with
  | nil => exact fun ⟨hm, _⟩ => ⟨trivial, hm⟩
  | cons x xs ih =>
    intro ⟨hx, hrest⟩
    obtain ⟨hxs, hm⟩ := ih hrest
    exact ⟨⟨hx, hxs⟩, hm⟩

private theorem roIter_ne_of_dmInv {a : Salt} {iv : BitString n}
    {J : Finset (Salt × Msg × BitString n)} {z : Salt × Msg × BitString n → BitString n}
    (hz : DMInv a iv J z) :
    ∀ {k : ℕ} {xs₁ xs₂ : List Msg}, xs₁.length ≤ k →
      xs₁ ≠ [] → xs₂ ≠ [] → xs₁ ≠ xs₂ →
      IterIn a J z iv xs₁ → IterIn a J z iv xs₂ →
      roIter z a iv xs₁ ≠ roIter z a iv xs₂
  | 0, xs₁, _, hlen, hne₁, _, _, _, _ =>
    absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)) hne₁
  | k + 1, xs₁, xs₂, hlen, hne₁, hne₂, hne, hi₁, hi₂ => by
    have h₁ : xs₁.dropLast ++ [xs₁.getLast hne₁] = xs₁ := List.dropLast_append_getLast hne₁
    have h₂ : xs₂.dropLast ++ [xs₂.getLast hne₂] = xs₂ := List.dropLast_append_getLast hne₂
    obtain ⟨hi₁', hm₁⟩ := iterIn_append_singleton (h₁ ▸ hi₁)
    obtain ⟨hi₂', hm₂⟩ := iterIn_append_singleton (h₂ ▸ hi₂)
    intro hcol
    have heq : z (a, xs₁.getLast hne₁, roIter z a iv xs₁.dropLast) =
        z (a, xs₂.getLast hne₂, roIter z a iv xs₂.dropLast) := by
      have hcol' := hcol
      rw [← h₁, roIter_append, roIter_cons, roIter_nil] at hcol'
      rw [← h₂, roIter_append, roIter_cons, roIter_nil] at hcol'
      exact hcol'
    have hpt : (a, xs₁.getLast hne₁, roIter z a iv xs₁.dropLast) =
        (a, xs₂.getLast hne₂, roIter z a iv xs₂.dropLast) :=
      by_contra fun hpt_ne => hz.1 _ hm₁ _ hm₂ rfl rfl hpt_ne heq
    have hlast : xs₁.getLast hne₁ = xs₂.getLast hne₂ := congrArg (fun p => p.2.1) hpt
    have hprev : roIter z a iv xs₁.dropLast = roIter z a iv xs₂.dropLast :=
      congrArg (fun p => p.2.2) hpt
    have hdl_ne : xs₁.dropLast ≠ xs₂.dropLast := fun hdl =>
      hne (by rw [← h₁, ← h₂, hdl, hlast])
    by_cases hd₁ : xs₁.dropLast = []
    · have hd₂ : xs₂.dropLast ≠ [] := fun h => hdl_ne (hd₁.trans h.symm)
      have h₂' : xs₂.dropLast.dropLast ++ [xs₂.dropLast.getLast hd₂] = xs₂.dropLast :=
        List.dropLast_append_getLast hd₂
      obtain ⟨_, hm₂'⟩ := iterIn_append_singleton (h₂' ▸ hi₂')
      have hbad := hprev.symm
      rw [hd₁, roIter_nil, ← h₂', roIter_append, roIter_cons, roIter_nil] at hbad
      exact hz.2 _ hm₂' rfl hbad
    · by_cases hd₂ : xs₂.dropLast = []
      · have h₁' : xs₁.dropLast.dropLast ++ [xs₁.dropLast.getLast hd₁] = xs₁.dropLast :=
          List.dropLast_append_getLast hd₁
        obtain ⟨_, hm₁'⟩ := iterIn_append_singleton (h₁' ▸ hi₁')
        have hbad := hprev
        rw [hd₂, roIter_nil, ← h₁', roIter_append, roIter_cons, roIter_nil] at hbad
        exact hz.2 _ hm₁' rfl hbad
      · exact roIter_ne_of_dmInv hz (List.length_dropLast ▸ Nat.sub_le_of_le_add hlen) hd₁ hd₂
          hdl_ne hi₁' hi₂' hprev

private theorem cylinderAcc_query_dmInv_le [Fintype Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    {a : Salt} {iv : BitString n} {m : ℕ} {J : Finset (Salt × Msg × BitString n)}
    (hJI : Disjoint J O.fixed) {z : Salt × Msg × BitString n → BitString n} (hz : DMInv a iv J z)
    {q : Salt × Msg × BitString n} (hqI : q ∉ O.fixed)
    (f : BitString n → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool)
    (ih : ∀ r, ∀ J' : Finset (Salt × Msg × BitString n), Disjoint J' O.fixed →
      ∀ z', DMInv a iv J' z' → J ⊆ J' → q ∈ J' → z' q = r → (∀ u ∈ J, z' u = z u) →
      cylinderAcc O.toPMF J' z' (f r) ≤
        ((m : ℝ) * (2 * (J'.card : ℝ) + m + 1) / 2) /
          (Fintype.card (BitString n) : ℝ) ^ (J'.card + 1)) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= f) ≤
      (((m + 1 : ℕ) : ℝ) * (2 * (J.card : ℝ) + (m + 1 : ℕ) + 1) / 2) /
        (Fintype.card (BitString n) : ℝ) ^ (J.card + 1) := by
  have hN : (0 : ℝ) < Fintype.card (BitString n) := by exact_mod_cast Fintype.card_pos
  by_cases hqJ : q ∈ J
  · rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    refine (ih (z q) J hJI z hz Finset.Subset.rfl hqJ rfl fun _ _ => rfl).trans
      (div_le_div_of_nonneg_right (by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) J.card])
        (by positivity))
  have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
  have hcard : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hqJ
  set Bad := insert iv ((J.filter fun u => u.1 = a).image z)
  have hBad : (Bad.card : ℝ) ≤ J.card + 1 := by
    exact_mod_cast (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans (Finset.card_filter_le _ _)))
  set M : ℝ := (m : ℝ) * (2 * (J.card : ℝ) + m + 3) / 2
  rw [cylinderAcc_split_coord O.toPMF z hqJ]
  have hterm (r : BitString n) :
      cylinderAcc O.toPMF (insert q J) (Function.update z q r) (f r) ≤
        (if r ∈ Bad then 1 / (Fintype.card (BitString n) : ℝ) ^ (J.card + 1) else 0) +
          M / (Fintype.card (BitString n) : ℝ) ^ (J.card + 1 + 1) := by
    by_cases hr : r ∈ Bad
    · have h := cylinderAcc_le_cylinder O.toPMF (insert q J) (Function.update z q r) (f r)
      rw [O.toPMF_cylinder_toReal hJI', hcard] at h
      exact (ite_eq_left hr).symm ▸ le_add_of_le_of_nonneg h (by positivity)
    · rw [ite_eq_right hr, zero_add]
      have h := ih r (insert q J) hJI' _ (dmInv_insert hz hqJ hr) (Finset.subset_insert _ _)
        (Finset.mem_insert_self _ _) (Function.update_self _ _ _)
        fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu hqJ) _ _
      rwa [hcard, show (m : ℝ) * (2 * ((J.card + 1 : ℕ) : ℝ) + m + 1) / 2 = M by
        simp only [M]; push_cast; ring] at h
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
    show (Bad.card : ℝ) * (1 / (Fintype.card (BitString n) : ℝ) ^ (J.card + 1)) +
      (Fintype.card (BitString n) : ℝ) * (M / (Fintype.card (BitString n) : ℝ) ^ (J.card + 1 + 1)) =
      ((Bad.card : ℝ) + M) / (Fintype.card (BitString n) : ℝ) ^ (J.card + 1) by
        rw [pow_succ _ (J.card + 1)]; field_simp]
  gcongr
  linarith [show (J.card : ℝ) + 1 + M =
    (((m + 1 : ℕ) : ℝ) * (2 * (J.card : ℝ) + (m + 1 : ℕ) + 1) / 2) by
      simp only [M]; push_cast; ring]

private theorem cylinderAcc_roIterM_le [Fintype Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    {a : Salt} (hfa : ∀ u ∈ O.fixed, u.1 ≠ a) {iv : BitString n} (xs : List Msg) :
    ∀ {m : ℕ} {h : BitString n} {J : Finset (Salt × Msg × BitString n)},
      Disjoint J O.fixed → ∀ {z : Salt × Msg × BitString n → BitString n}, DMInv a iv J z →
      ∀ (cont : BitString n →
        ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool),
      (∀ r, ∀ J' : Finset (Salt × Msg × BitString n), Disjoint J' O.fixed →
        ∀ z', DMInv a iv J' z' → J ⊆ J' → (∀ u ∈ J, z' u = z u) →
        IterIn a J' z' h xs → r = roIter z' a h xs →
        cylinderAcc O.toPMF J' z' (cont r) ≤
          ((m : ℝ) * (2 * (J'.card : ℝ) + m + 1) / 2) /
            (Fintype.card (BitString n) : ℝ) ^ (J'.card + 1)) →
      cylinderAcc O.toPMF J z (roIterM a h xs >>= cont) ≤
        (((m + xs.length : ℕ) : ℝ) * (2 * (J.card : ℝ) + (m + xs.length : ℕ) + 1) / 2) /
          (Fintype.card (BitString n) : ℝ) ^ (J.card + 1) := by
  induction xs with
  | nil =>
    intro m h J hJI z hz cont ih
    exact ih h J hJI z hz Finset.Subset.rfl (fun _ _ => rfl) trivial rfl
  | cons msg rest ih_rest =>
    intro m h J hJI z hz cont ih
    have hqI : (a, msg, h) ∉ O.fixed := fun hmem => hfa _ hmem rfl
    rw [show roIterM a h (msg :: rest) >>= cont =
        OracleComp.query (Sum.inr (a, msg, h)) >>= fun r => roIterM a r rest >>= cont by
      simp [roIterM, ProbOracleComp.query, bind_assoc]]
    rw [show m + (msg :: rest).length = (m + rest.length) + 1 by simp; omega]
    refine cylinderAcc_query_dmInv_le O hJI hz hqI _ fun r J₁ hJ₁ z₁ hz₁ hJsub h1m h1z hag₁ => ?_
    refine ih_rest hJ₁ hz₁ cont fun r' J₂ hJ₂ z₂ hz₂ hJ₁₂ hag₂ hi_rest hr' => ?_
    have hz_eq : z₂ (a, msg, h) = r := by rw [hag₂ _ h1m, h1z]
    exact ih r' J₂ hJ₂ z₂ hz₂ (hJsub.trans hJ₁₂)
      (fun u hu => (hag₂ u (hJsub hu)).trans (hag₁ u hu))
      ⟨hJ₁₂ h1m, hz_eq ▸ hi_rest⟩ (by simpa [roIter_cons, hz_eq] using hr')

private theorem cylinderAcc_roMDCollCheck_le [Fintype Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    {a : Salt} (hfa : ∀ u ∈ O.fixed, u.1 ≠ a) (iv : BitString n) (L : ℕ) (pad : ℕ → Msg)
    {p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg × List Msg)}
    {k : ℕ} (hp : p.IsQueryBounded k) :
    ∀ J : Finset (Salt × Msg × BitString n), Disjoint J O.fixed →
      ∀ z : Salt × Msg × BitString n → BitString n, DMInv a iv J z →
      cylinderAcc O.toPMF J z (roMDCollCheck iv L pad a p) ≤
        (((k + 2 * (L + 1) : ℕ) : ℝ) *
          (2 * (J.card : ℝ) + (k + 2 * (L + 1) : ℕ) + 1) / 2) /
          (Fintype.card (BitString n) : ℝ) ^ (J.card + 1) := by
  induction hp with
  | pure ps t =>
    intro J hJI z hz
    by_cases h : ps.1 ≠ ps.2 ∧ ps.1.length ≤ L ∧ ps.2.length ≤ L
    · rw [show roMDCollCheck iv L pad a (pure ps) =
          roIterM a iv (ps.1 ++ [pad ps.1.length]) >>= fun r₁ =>
            roIterM a iv (ps.2 ++ [pad ps.2.length]) >>= fun r₂ => pure (decide (r₁ = r₂)) by
        simp [roMDCollCheck, h]]
      set xs₁ := ps.1 ++ [pad ps.1.length]
      set xs₂ := ps.2 ++ [pad ps.2.length]
      have hne : xs₁ ≠ xs₂ := fun heq => h.1 (by simpa [xs₁, xs₂] using congrArg List.dropLast heq)
      have hlen : xs₂.length + xs₁.length ≤ t + 2 * (L + 1) := by simp [xs₁, xs₂]; omega
      refine (cylinderAcc_roIterM_le O hfa xs₁ hJI hz _ fun r₁ J₁ hJ₁ z₁ hz₁ _ _ hi₁ hr₁ =>
        cylinderAcc_roIterM_le (m := 0) O hfa xs₂ hJ₁ hz₁ _
          fun r₂ J₂ _ z₂ hz₂ hJ₁₂ hag₂ hi₂ hr₂ => ?_).trans
          (div_le_div_of_nonneg_right (by
            have hle : ((0 + xs₂.length + xs₁.length : ℕ) : ℝ) ≤ (t + 2 * (L + 1) : ℕ) := by
              exact_mod_cast (by simpa using hlen :
                0 + xs₂.length + xs₁.length ≤ t + 2 * (L + 1))
            push_cast at hle ⊢
            nlinarith [Nat.cast_nonneg (α := ℝ) J.card]) (by positivity))
      obtain ⟨hi₁', hr₁'⟩ := iterIn_mono hJ₁₂ hag₂ hi₁
      have hcol_ne : r₁ ≠ r₂ := by
        rw [hr₁, ← hr₁', hr₂]
        exact roIter_ne_of_dmInv hz₂ le_rfl (by simp [xs₁]) (by simp [xs₂]) hne hi₁' hi₂
      rw [decide_eq_false hcol_ne, cylinderAcc_pure_false]; simp
    · simp only [roMDCollCheck, pure_bind, ite_eq_right h, cylinderAcc_pure_false]; positivity
  | liftBind q cont t _ ih =>
    intro J hJI z hz; rw [roMDCollCheck_bind]
    cases q with
    | inl m =>
      rw [cylinderAcc_query_inl]; simp only [Sum.elim_inl, add_zero]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z hz)
        (by positivity)).trans_eq (by simp; field_simp)
    | inr q =>
      simp only [Sum.elim_inr]
      by_cases hqI : q ∈ O.fixed
      · have hs := fun H hH => (O.mem_support_toPMF_iff H).mp hH
        rw [cylinderAcc_query_inr_fixed O.toPMF J z hs hqI]
        exact (ih _ J hJI z hz).trans (div_le_div_of_nonneg_right (by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t, Nat.cast_nonneg (α := ℝ) L,
            Nat.cast_nonneg (α := ℝ) J.card]) (by positivity))
      · rw [show t + 1 + 2 * (L + 1) = (t + 2 * (L + 1)) + 1 by omega]
        exact cylinderAcc_query_dmInv_le O hJI hz hqI _ fun r J' hJ' z' hz' _ _ _ _ =>
          ih r J' hJ' z' hz'

/-- **BF-ROM Length-Strengthened Merkle-Damgard Collision Bound.** Bounds any collision between
distinct padded messages of length at most `L` for any `pad : Nat -> Msg`, using at most
`2 * (L + 1)` extra oracle queries. -/
theorem bfrom_saltedDMMDCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T L : ℕ} (iv : BitString n) (pad : ℕ → Msg)
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt → ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n)
      (List Msg × List Msg))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDMMDCollisionExp iv L pad) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
  have hK : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BitString.card (n := n)
  let O' := dmShiftOracle O
  have havg : (Game.succProbability (bfromGame O (saltedDMMDCollisionExp iv L pad) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        Pr[evalAgainstOracle O'.toPMF (roMDCollCheck iv L pad a (dmSim (B a)))] := by
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle_dmShift,
      dmSim_saltedDMMDCollisionExp]
    simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, run_bind, run_sample,
      ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring
  let img : Finset Salt := O'.fixed.image Prod.fst
  rw [havg]
  calc (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        Pr[evalAgainstOracle O'.toPMF (roMDCollCheck iv L pad a (dmSim (B a)))]
      ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          ((if a ∈ img then (1 : ℝ) else 0) + ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) := by
        gcongr with a
        by_cases ha : a ∈ img
        · rw [ite_eq_left ha]
          exact (Probability.PMF.toReal_apply_le_one _ _).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right ha, zero_add]
          have hfa : ∀ u ∈ O'.fixed, u.1 ≠ a := fun u hu h => ha (Finset.mem_image.mpr ⟨u, hu, h⟩)
          have h0 := cylinderAcc_roMDCollCheck_le O' hfa iv L pad (isQueryBounded_dmSim (hB a))
            ∅ (Finset.disjoint_empty_left _) O'.vals
            ⟨fun _ h => absurd h (Finset.notMem_empty _),
             fun _ h => absurd h (Finset.notMem_empty _)⟩
          rw [cylinderAcc_empty, Finset.card_empty, zero_add, pow_one, hcard] at h0
          exact h0.trans (div_le_div_of_nonneg_right (by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) L])
            (by positivity))
    _ = (img.card : ℝ) / (Fintype.card Salt : ℝ) +
          ((T + 2 * (L + 1) + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
          ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul, inv_mul_eq_div]
    _ ≤ _ := by
        gcongr
        exact_mod_cast Finset.card_image_le.trans O'.card_le

/-- **AI-ROM Length-Strengthened Merkle-Damgard Collision Bound.** -/
theorem airom_saltedDMMDCollision_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n) (pad : ℕ → Msg)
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
        bfrom_saltedDMMDCollision_le iv pad O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Length-Strengthened Merkle-Damgard Collision Bound
(`(S + slack) * (T + 2 * (L + 1)) <= P`).** -/
theorem airom_saltedDMMDCollision_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n) (pad : ℕ → Msg)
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
      simpa [bound] using bfrom_saltedDMMDCollision_le iv pad O B hB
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
