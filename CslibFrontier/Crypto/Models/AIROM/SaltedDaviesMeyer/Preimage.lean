/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedDaviesMeyer.Defs
import CslibFrontier.Crypto.Models.AIROM
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Davies-Meyer Preimage Resistance in the `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` random-target preimage upper
bounds for the salted Davies-Meyer compression function `dmCompress H a (h, m) = H (a, m, h) + h`,
its fixed-IV specialization, and its iterated Merkle-Damgard extension, together with an asymptotic
`Negligible` corollary using `Filter.Eventually` hypotheses.

Via `evalAgainstOracle_dmShift` from `SaltedDaviesMeyer.Defs`, every Davies-Meyer preimage
experiment reduces with zero query or bit-fixing loss to a plain salted random-oracle preimage
experiment, where each fixed coordinate `(a, m, h)` covers only a single `(salt, target)` pair
`(a, y)` out of `|Salt| * 2 ^ n`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMPreimageGame`: free-IV salted Davies-Meyer
  random-target preimage experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMFixedIVPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMFixedIVPreimageGame`: fixed-IV specialization.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMMDPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.saltedDMMDPreimageGame`: bounded-length iterated
  Merkle-Damgard preimage experiment and `AI-ROM` game.

## Main results

* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMFixedIVPreimageExp`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.isQueryBounded_saltedDMMDPreimageExp`: query bounds.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMPreimage_le`: unconditional
  `(P, T)`-`BF-ROM` bound `P / (|Salt| * 2 ^ n) + (T + 1) / 2 ^ n` (valid at `P = 0`, `T = 0`).
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMPreimage_le_two`: concrete
  `(S, T)`-`AI-ROM` presampling bounds (general slack with `1 <= P`, and factor-`2` regime).
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMFixedIVPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMFixedIVPreimage_le_two`: fixed-IV bounds.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.bfrom_saltedDMMDPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDPreimage_le`,
  `Cslib.Crypto.AIROM.SaltedDaviesMeyer.airom_saltedDMMDPreimage_le_two`: iterated
  Merkle-Damgard preimage bounds `P / (|Salt| * 2 ^ n) + (T + L) / 2 ^ n`.
* `Cslib.Crypto.AIROM.SaltedDaviesMeyer.negligible_airom_saltedDMPreimage`: asymptotic
  `Negligible` corollary for polynomially bounded `T` and `forall^f n, S n * 2 ^ n <= |Salt n| *
  2 ^ m n` and `n <= m n`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedDaviesMeyer

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt Msg : Type} {n : ℕ}

/-! ### Free-IV Random-Target Preimage Experiment -/

/-- Salted Davies-Meyer random-target preimage experiment: sample uniform salt `a <- Salt` and
target `y <- BitString n`, run `(h, m) <- B (a, y)`, query `H (a, m, h)`, and accept iff
`H (a, m, h) + h = y`. -/
@[expose] noncomputable def saltedDMPreimageExp [Fintype Salt] [Nonempty Salt]
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let y ← ProbOracleComp.sample ($ᵗ BitString n)
  let hm ← B (a, y)
  let z ← ProbOracleComp.query (a, hm.2, hm.1)
  return decide (z + hm.1 = y)

/-- The `AI-ROM` salted Davies-Meyer random-target preimage game. -/
@[expose] noncomputable def saltedDMPreimageGame [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (BitString n × Msg)) : Game :=
  airomGame saltedDMPreimageExp A

/-- `saltedDMPreimageExp` adds one oracle query to a `T`-query adversary. -/
theorem isQueryBounded_saltedDMPreimageExp [Fintype Salt] [Nonempty Salt] {T : ℕ}
    {B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDMPreimageExp B).IsQueryBounded (T + 1) := by
  unfold saltedDMPreimageExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString n)).bind fun y =>
      (hB (a, y)).bind fun hm => (IsQueryBounded.query (a, hm.2, hm.1)).bind fun _ => .pure _ 0

section PreimageProof

private noncomputable def saltedRoPreimageExp [Fintype Salt] [Nonempty Salt]
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let y ← ProbOracleComp.sample ($ᵗ BitString n)
  let hm ← B (a, y)
  let g ← ProbOracleComp.query (a, hm.2, hm.1)
  return decide (g = y)

private theorem dmSim_saltedDMPreimageExp [Fintype Salt] [Nonempty Salt]
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg)) :
    dmSim (saltedDMPreimageExp B) = saltedRoPreimageExp (fun c => dmSim (B c)) := by
  unfold saltedDMPreimageExp saltedRoPreimageExp dmSim
  simp only [simulate_bind, simulate_sample, simulate_query, simulate_pure,
    bind_map_left, BitString.add_cancel_right]

private noncomputable def simFixOther [DecidableEq Salt] {α : Type} (a : Salt)
    (H : Salt × Msg × BitString n → BitString n)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    ProbOracleComp (fun _ : Msg × BitString n => BitString n) α :=
  ProbOracleComp.simulate (fun (a', m, h) =>
    if a' = a then ProbOracleComp.query (m, h) else pure (H (a', m, h))) p

private theorem isQueryBounded_simFixOther [DecidableEq Salt] {α : Type} {k : ℕ} (a : Salt)
    (H : Salt × Msg × BitString n → BitString n)
    {p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α}
    (hp : p.IsQueryBounded k) : (simFixOther a H p).IsQueryBounded k := by
  induction hp with
  | pure v m => exact .pure v m
  | liftBind q cont m _ ih =>
    rw [simFixOther, simulate_bind]
    cases q with
    | inl d =>
      have hs : OracleComp.query (Sum.inl d) =
          ProbOracleComp.sample (spec := fun _ : Salt × Msg × BitString n => BitString n)
            (ProbComp.unifFin d) := rfl
      simp only [hs, simulate_sample, Sum.elim_inl, add_zero]
      simpa only [Nat.zero_add, simFixOther] using
        (IsQueryBounded.sample (ProbComp.unifFin d)).bind ih
    | inr q =>
      rcases q with ⟨a', m', h⟩
      change (ProbOracleComp.simulate _
          (ProbOracleComp.query (spec := fun _ : Salt × Msg × BitString n => BitString n)
            (a', m', h)) >>= fun r => simFixOther a H (cont r)).IsQueryBounded (m + 1)
      rw [simulate_query]
      dsimp only
      by_cases ha : a' = a
      · rw [ite_eq_left ha]
        exact ((IsQueryBounded.query (m', h)).bind ih).mono (by omega)
      · rw [ite_eq_right ha]
        simpa only [Nat.zero_add] using ((OracleComp.IsCostBounded.pure (H (a', m', h)) 0).bind
          ih).mono (by omega)

private theorem run_simFixOther [DecidableEq Salt] {α : Type} (a : Salt)
    (H : Salt × Msg × BitString n → BitString n) (f : Msg × BitString n → BitString n)
    (p : ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) α) :
    (simFixOther a H p).run (fun x => pure (f x)) =
      p.run (fun q => pure (spliceOracle a H f q)) := by
  unfold simFixOther ProbOracleComp.run
  rw [ProbOracleComp.interpret_simulate]
  refine congrArg (fun handler =>
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifFin handler) p)
    (funext fun (a', m, h) => ?_)
  by_cases ha : a' = a <;> simp [spliceOracle, ha]

private theorem bfrom_saltedRoPreimage_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg]
    {P T : ℕ} (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have hK : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos
  have hR : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast BitString.card (n := n)
  let sliceExp (a : Salt) :
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool :=
    ProbOracleComp.sample ($ᵗ BitString n) >>= fun y => B (a, y) >>= fun hm =>
      ProbOracleComp.query (a, hm.2, hm.1) >>= fun g => pure (decide (g = y))
  have hsalt (a : Salt) :
      Pr[evalAgainstOracle O.toPMF (sliceExp a)] ≤
        (((O.fixed.filter fun q => q.1 = a).card + T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    rw [evalAgainstOracle, ← toPMF_bind_splice O a, PMF.bind_bind,
      Probability.PMF.bind_apply_toReal]
    refine (Finset.sum_le_sum fun H _ =>
      mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    let Ba : BitString n → ProbOracleComp (fun _ : Msg × BitString n => BitString n)
        (Msg × BitString n) := fun y => Prod.swap <$> simFixOther a H (B (a, y))
    have hBa : ∀ y, (Ba y).IsQueryBounded T := fun y =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_simFixOther a H (hB (a, y)))
    have hro := bfrom_roPreimage_le (sliceOracle O a) Ba hBa
    rw [hR, Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal] at hro
    rw [PMF.bind_map, Probability.PMF.bind_apply_toReal]
    refine (le_of_eq (Finset.sum_congr rfl fun f _ => congrArg _ ?_)).trans hro
    congr 1
    unfold sliceExp roPreimageExp
    simp only [Ba, Function.comp_def, run_bind, run_sample, run_query, run_pure,
      bind_map_left, run_simFixOther, spliceOracle, ↓reduceIte, Prod.swap]
  have hsplit : (Game.succProbability (bfromGame O saltedRoPreimageExp B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[evalAgainstOracle O.toPMF (sliceExp a)] := by
    have hrun (H : Salt × Msg × BitString n → BitString n) :
        Pr[(saltedRoPreimageExp B).run fun q => pure (H q)] =
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, Pr[(sliceExp a).run fun q => pure (H q)] := by
      unfold saltedRoPreimageExp sliceExp
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring
  have hcard : ∑ a : Salt, (O.fixed.filter fun q => q.1 = a).card ≤ P :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := O.fixed) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _).symm.trans_le O.card_le
  rw [hsplit]
  calc (Fintype.card Salt : ℝ)⁻¹ * _
      ≤ (Fintype.card Salt : ℝ)⁻¹ *
          ∑ a : Salt, (((O.fixed.filter fun q => q.1 = a).card + T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr with a
        exact hsalt a
    _ = ((∑ a : Salt, (O.fixed.filter fun q => q.1 = a).card : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        simp only [Nat.cast_add, add_div, Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
        field_simp [hK.ne']
        push_cast
        ring
    _ ≤ _ := by gcongr

end PreimageProof

/-- **BF-ROM Salted Davies-Meyer Random-Target Preimage Bound.** Valid unconditionally for all
`P : Nat` and `T : Nat` (including `P = 0` and `T = 0`). -/
theorem bfrom_saltedDMPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T : ℕ}
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O saltedDMPreimageExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  have heq : bfromGame O saltedDMPreimageExp B =
      bfromGame (dmShiftOracle O) saltedRoPreimageExp (fun c => dmSim (B c)) := by
    rw [bfromGame_eq, bfromGame_eq, evalAgainstOracle_dmShift, dmSim_saltedDMPreimageExp]
  rw [heq]
  exact bfrom_saltedRoPreimage_le (dmShiftOracle O) (fun c => dmSim (B c))
    fun c => isQueryBounded_dmSim (hB c)

/-- **AI-ROM Salted Davies-Meyer Random-Target Preimage Bound.** General presampling bound for
all `1 <= P` and `0 < slack`. -/
theorem airom_saltedDMPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (BitString n × Msg))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMPreimageGame A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMPreimageGame
  exact airom_to_bfrom_search_of_le saltedDMPreimageExp
    (fun _ hB => isQueryBounded_saltedDMPreimageExp hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMPreimage_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Davies-Meyer Preimage Bound (`(S + slack) * (T + 1) <= P`).** -/
theorem airom_saltedDMPreimage_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ}
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (BitString n × Msg))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMPreimageGame A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T saltedDMPreimageExp : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (2 : ℝ≥0) ^ n) +
      ((T + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hle : bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T saltedDMPreimageExp ≤
        bound := bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedDMPreimage_le O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedDMPreimageGame
  exact (airom_to_bfrom_search_two saltedDMPreimageExp
    (fun _ hB => isQueryBounded_saltedDMPreimageExp hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-! ### Fixed-IV Preimage Specialization -/

/-- Fixed-IV salted Davies-Meyer random-target preimage experiment for chaining value `iv`. -/
@[expose] noncomputable def saltedDMFixedIVPreimageExp [Fintype Salt] [Nonempty Salt]
    (iv : BitString n)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Msg) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let y ← ProbOracleComp.sample ($ᵗ BitString n)
  let m ← B (a, y)
  let z ← ProbOracleComp.query (a, m, iv)
  return decide (z + iv = y)

/-- The `AI-ROM` fixed-IV salted Davies-Meyer preimage game. -/
@[expose] noncomputable def saltedDMFixedIVPreimageGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg] {S : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S (Salt × BitString n) Msg) :
    Game :=
  airomGame (saltedDMFixedIVPreimageExp iv) A

/-- `saltedDMFixedIVPreimageExp iv` adds one oracle query to a `T`-query adversary. -/
theorem isQueryBounded_saltedDMFixedIVPreimageExp [Fintype Salt] [Nonempty Salt]
    (iv : BitString n) {T : ℕ}
    {B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Msg}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDMFixedIVPreimageExp iv B).IsQueryBounded (T + 1) := by
  unfold saltedDMFixedIVPreimageExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ BitString n)).bind fun y =>
      (hB (a, y)).bind fun m => (IsQueryBounded.query (a, m, iv)).bind fun _ => .pure _ 0

/-- **BF-ROM Fixed-IV Salted Davies-Meyer Preimage Bound.** -/
theorem bfrom_saltedDMFixedIVPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T : ℕ} (iv : BitString n)
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Msg)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDMFixedIVPreimageExp iv) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  let B' : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg) :=
    fun c => (fun m => (iv, m)) <$> B c
  have heq : saltedDMFixedIVPreimageExp iv B = saltedDMPreimageExp B' := by
    simp [saltedDMFixedIVPreimageExp, saltedDMPreimageExp, B', bind_map_left]
  have hB' : ∀ c, (B' c).IsQueryBounded T := fun c =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hB c)
  rw [bfromGame_eq, heq, ← bfromGame_eq]
  exact bfrom_saltedDMPreimage_le O B' hB'

/-- **AI-ROM Fixed-IV Salted Davies-Meyer Preimage Bound.** -/
theorem airom_saltedDMFixedIVPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S (Salt × BitString n) Msg)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMFixedIVPreimageGame iv A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMFixedIVPreimageGame
  exact airom_to_bfrom_search_of_le (saltedDMFixedIVPreimageExp iv)
    (fun _ hB => isQueryBounded_saltedDMFixedIVPreimageExp iv hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMFixedIVPreimage_le iv O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Fixed-IV Salted Davies-Meyer Preimage Bound (`(S + slack) * (T + 1) <= P`).** -/
theorem airom_saltedDMFixedIVPreimage_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S (Salt × BitString n) Msg)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMFixedIVPreimageGame iv A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  let A' : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (BitString n × Msg) :=
    { preprocess := A.preprocess
      online := fun σ c => (fun m => (iv, m)) <$> A.online σ c }
  have hA' : A'.IsQueryBounded T := AIROMAdversary.isQueryBounded_of_forall fun σ c =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA.online_bounded σ c)
  have heq : saltedDMFixedIVPreimageGame iv A = saltedDMPreimageGame A' := by
    unfold saltedDMFixedIVPreimageGame saltedDMPreimageGame airomGame
    simp [saltedDMFixedIVPreimageExp, saltedDMPreimageExp, A', bind_map_left]
  rw [heq]
  exact airom_saltedDMPreimage_le_two A' hA' hslack hregime

/-! ### Iterated Merkle-Damgard Preimage Variant -/

/-- Bounded-length iterated Merkle-Damgard preimage experiment over `dmCompress`: sample uniform
`a <- Salt` and `y <- BitString n`, run `ms <- B (a, y)`, accept iff `1 <= ms.length <= L` and
`dmIter H a iv ms = y`. -/
@[expose] noncomputable def saltedDMMDPreimageExp [Fintype Salt] [Nonempty Salt]
    (iv : BitString n) (L : ℕ)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg)) :
    ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let y ← ProbOracleComp.sample ($ᵗ BitString n)
  let ms ← B (a, y)
  if 1 ≤ ms.length ∧ ms.length ≤ L then
    let h ← dmIterM a iv ms
    return decide (h = y)
  else
    return false

/-- The `AI-ROM` iterated Merkle-Damgard preimage game over salted Davies-Meyer. -/
@[expose] noncomputable def saltedDMMDPreimageGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype Msg] [DecidableEq Msg] {S : ℕ} (iv : BitString n) (L : ℕ)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (List Msg)) : Game :=
  airomGame (saltedDMMDPreimageExp iv L) A

/-- `saltedDMMDPreimageExp iv L` adds at most `L` oracle queries. -/
theorem isQueryBounded_saltedDMMDPreimageExp [Fintype Salt] [Nonempty Salt]
    (iv : BitString n) (L : ℕ) {T : ℕ}
    {B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDMMDPreimageExp iv L B).IsQueryBounded (T + L) := by
  unfold saltedDMMDPreimageExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + L) fun a =>
    ((IsQueryBounded.sample ($ᵗ BitString n)).bind (m := T + L) fun y =>
      (hB (a, y)).bind (m := L) fun ms => ?_).mono (by omega)).mono (by omega)
  by_cases hlen : 1 ≤ ms.length ∧ ms.length ≤ L
  · rw [ite_eq_left hlen]
    exact ((isQueryBounded_dmIterM a iv ms).bind fun _ => .pure _ 0).mono (by omega)
  · rw [ite_eq_right hlen]
    exact .pure false L

private theorem dmIter_split_last (H : Salt × Msg × BitString n → BitString n) (a : Salt)
    (iv : BitString n) {ms : List Msg} (hne : ms ≠ []) :
    dmIter H a iv ms = dmCompress H a (dmIter H a iv ms.dropLast, ms.getLast hne) := by
  have heq : ms.dropLast ++ [ms.getLast hne] = ms := List.dropLast_append_getLast hne
  conv_lhs => rw [← heq]
  simp [dmIter_append, dmIter_cons]

private theorem prob_saltedDMMDPreimage_zero [Fintype Salt] [Nonempty Salt]
    (iv : BitString n) (L : ℕ) (hfalse : ∀ ms : List Msg, ¬ (1 ≤ ms.length ∧ ms.length ≤ L))
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg))
    (H : Salt × Msg × BitString n → BitString n) :
    Pr[(saltedDMMDPreimageExp iv L B).run fun q => pure (H q)] = 0 := by
  have hbody (a : Salt) (y : BitString n) :
      Pr[(B (a, y) >>= fun ms =>
        if 1 ≤ ms.length ∧ ms.length ≤ L then
          dmIterM a iv ms >>= fun h => pure (decide (h = y))
        else pure false).run fun q => pure (H q)] = 0 := by
    rw [run_bind]
    have heq : (ProbComp.eval ((B (a, y)).run fun q => pure (H q))).bind
        (fun ms => ProbComp.eval ((if 1 ≤ ms.length ∧ ms.length ≤ L then
          dmIterM a iv ms >>= fun h => pure (decide (h = y))
        else pure false).run fun q => pure (H q))) = PMF.pure false :=
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun ms _ => by
        rw [ite_eq_right (hfalse ms)]
        simp [run_pure, ProbComp.eval_pure]).trans (PMF.bind_const _ _)
    simpa [ProbComp.eval_bind] using congrArg (fun p : PMF Bool => (p true).toReal) heq
  unfold saltedDMMDPreimageExp
  rw [run_bind, run_sample, ProbComp.probability_bind]
  refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ?_
  rw [run_bind, run_sample, ProbComp.probability_bind]
  exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_right _ (hbody a y)

/-- **BF-ROM Iterated Merkle-Damgard Preimage Bound.** Reduces any `1 <= ms.length <= L` preimage
to a compression preimage of the final block step in at most `L - 1` extra queries. -/
theorem bfrom_saltedDMMDPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {P T L : ℕ} (iv : BitString n)
    (O : BitFixingOracle (Salt × Msg × BitString n) (BitString n) P)
    (B : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (List Msg))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedDMMDPreimageExp iv L) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + L : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  by_cases htriv : L = 0 ∨ IsEmpty Msg
  · have hfalse : ∀ ms : List Msg, ¬ (1 ≤ ms.length ∧ ms.length ≤ L) := fun ms h => by
      rcases htriv with rfl | hE
      · omega
      · cases ms with
        | nil => simp at h
        | cons m _ => exact hE.false m
    rw [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    simp_rw [prob_saltedDMMDPreimage_zero iv L hfalse B, mul_zero, Finset.sum_const_zero]
    positivity
  have hL : L ≠ 0 := fun h => htriv (Or.inl h)
  obtain ⟨m₀⟩ := not_isEmpty_iff.mp fun h => htriv (Or.inr h)
  let B' : Salt × BitString n →
      ProbOracleComp (fun _ : Salt × Msg × BitString n => BitString n) (BitString n × Msg) :=
    fun c => do
      let ms ← B c
      if h : 1 ≤ ms.length ∧ ms.length ≤ L then
        let hprev ← dmIterM c.1 iv ms.dropLast
        return (hprev, ms.getLast (List.ne_nil_of_length_pos (by omega)))
      else return (iv, m₀)
  have hB' : ∀ c, (B' c).IsQueryBounded (T + (L - 1)) := fun c => (hB c).bind fun ms => by
    by_cases h : 1 ≤ ms.length ∧ ms.length ≤ L
    · rw [dite_eq_left h]
      exact ((isQueryBounded_dmIterM c.1 iv ms.dropLast).bind fun _ => .pure _ 0).mono
        (by rw [List.length_dropLast]; omega)
    · rw [dite_eq_right h]
      exact .pure (iv, m₀) (L - 1)
  have hle : (Game.succProbability (bfromGame O (saltedDMMDPreimageExp iv L) B) : ℝ) ≤
      (Game.succProbability (bfromGame O saltedDMPreimageExp B') : ℝ) := by
    simp only [Game.coe_succProbability, bfromGame_eq, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold saltedDMMDPreimageExp saltedDMPreimageExp
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [run_bind, run_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [B', run_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine Probability.PMF.bind_apply_mono_on_support _ true fun ms _ => ?_
    by_cases h : 1 ≤ ms.length ∧ ms.length ≤ L
    · have hne : ms ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [ite_eq_left h, dite_eq_left h]
      simp only [run_bind, run_dmIterM, run_pure, run_query, pure_bind,
        ProbComp.eval_pure, PMF.pure_bind, dmIter_split_last H a iv hne, dmCompress, le_rfl]
    · rw [ite_eq_right h, dite_eq_right h]
      simp [run_pure, ProbComp.eval_pure]
  exact hle.trans (by simpa only [show T + (L - 1) + 1 = T + L by omega] using
    bfrom_saltedDMPreimage_le O B' hB')

/-- **AI-ROM Iterated Merkle-Damgard Preimage Bound.** -/
theorem airom_saltedDMMDPreimage_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (List Msg))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedDMMDPreimageGame iv L A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + L : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + L : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedDMMDPreimageGame
  exact airom_to_bfrom_search_of_le (saltedDMMDPreimageExp iv L)
    (fun _ hB => isQueryBounded_saltedDMMDPreimageExp iv L hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedDMMDPreimage_le iv O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Iterated Merkle-Damgard Preimage Bound (`(S + slack) * (T + L) <= P`).** -/
theorem airom_saltedDMMDPreimage_le_two [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Msg] [DecidableEq Msg] {S T L P : ℕ} (iv : BitString n)
    (A : AIROMAdversary (Salt × Msg × BitString n) (BitString n) S
      (Salt × BitString n) (List Msg))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + L : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedDMMDPreimageGame iv L A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) +
            ((T + L : ℕ) : ℝ) / (2 : ℝ) ^ n) +
        (2 : ℝ) ^ (-slack) := by
  have hbf : (bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T
      (saltedDMMDPreimageExp iv L) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ n) + ((T + L : ℕ) : ℝ) / (2 : ℝ) ^ n := by
    let bound : ℝ≥0 := (P : ℝ≥0) / ((Fintype.card Salt : ℝ≥0) * (2 : ℝ≥0) ^ n) +
      ((T + L : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
    have hle : bfromMaxSucc (Salt × Msg × BitString n) (BitString n) P T
        (saltedDMMDPreimageExp iv L) ≤ bound := bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedDMMDPreimage_le iv O B hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedDMMDPreimageGame
  exact (airom_to_bfrom_search_two (saltedDMMDPreimageExp iv L)
    (fun _ hB => isQueryBounded_saltedDMMDPreimageExp iv L hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-! ### Asymptotic `AI-ROM` Preimage Security -/

/-- **Asymptotic Salted Davies-Meyer Preimage Resistance.** For polynomially bounded online
queries `T` and any advice schedule `S` eventually satisfying
`S n * 2 ^ n <= |Salt n| * 2 ^ (m n)` together with `n <= m n`, every `(S n, T n)`-`AI-ROM`
adversary family has negligible random-target preimage probability. -/
theorem negligible_airom_saltedDMPreimage
    {Salt Msg : ℕ → Type} [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)]
    [∀ n, DecidableEq (Salt n)] [∀ n, Fintype (Msg n)] [∀ n, DecidableEq (Msg n)]
    {m S T : ℕ → ℕ} (hT : PolynomiallyBounded T)
    (hS : ∀ᶠ n in Filter.atTop, S n * 2 ^ n ≤ Fintype.card (Salt n) * 2 ^ m n)
    (hm : ∀ᶠ n in Filter.atTop, n ≤ m n)
    (A : ∀ n, AIROMAdversary (Salt n × Msg n × BitString (m n)) (BitString (m n)) (S n)
      (Salt n × BitString (m n)) (BitString (m n) × Msg n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedDMPreimageGame (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * ((n + 3) * (T n + 1))
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      ((PolynomiallyBounded.id.add (.const 3)).mul (hT.add (.const 1)))
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedDMPreimageGame (A n)) : ℝ) ≤
        (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hS, hm] with n hSn hmn
    set P : ℕ := (S n + (n + 1)) * (T n + 1)
    have hb := airom_saltedDMPreimage_le_two (A n) (hA n) (P := P)
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
      (le_of_eq (by dsimp only [P]; push_cast; ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hK1 : (1 : ℝ) ≤ (Fintype.card (Salt n) : ℝ) := by exact_mod_cast Fintype.card_pos
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m n := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmn
    have hS' : (S n : ℝ) * (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n := by
      exact_mod_cast hSn
    have ht1 : (S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) ≤ 1 / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have ht2 : ((n + 1 : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) ≤
        ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr
      calc (2 : ℝ) ^ n = 1 * (2 : ℝ) ^ n := (one_mul _).symm
        _ ≤ (Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n := by gcongr
    have hterm : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) +
        ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m n ≤
        (((n + 3) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have hsplit : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) =
          ((T n + 1 : ℕ) : ℝ) * ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) +
            ((n + 1 : ℕ) : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n)) := by
        dsimp only [P]
        push_cast
        ring
      have h1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (2 : ℝ) ^ m n) ≤
          ((T n + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n + ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
        rw [hsplit]
        exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
      have h2 : ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m n ≤ ((T n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        gcongr
      refine (add_le_add h1 h2).trans_eq ?_
      push_cast
      ring
    refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_left hterm zero_le_two) le_rfl).trans_eq ?_)
    dsimp only [poly]
    push_cast
    ring
  negligible eventually hle

end Cslib.Crypto.AIROM.SaltedDaviesMeyer
