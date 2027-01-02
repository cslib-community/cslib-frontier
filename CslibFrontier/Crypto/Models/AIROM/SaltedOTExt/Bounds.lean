/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedOTExt.Engine
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM`, `AI-ROM`, Pure-ROM, and Asymptotic Bounds for Salted IKNP OT Extension

All bounds in this module are unconditional in the bit-fixing (`BF-ROM`) and auxiliary-input
(`AI-ROM`) random oracle models (no computational assumption required).

## Main results

* `Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedCR_le`:
  `P / (|Salt| * 2^k) + 2 * T / 2^k` (exact `0` at `P = 0, T = 0`).
* `Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedOTExt_le`:
  `P / (|Salt| * 2^k) + (2 * T + min 1 m) / 2^k` for real-vs-random extended-sender hiding
  executing `saltedIKNPSend`.
* `Cslib.Crypto.AIROM.SaltedOTExt.bfrom_saltedOTExtMsg_le`:
  `P / (|Salt| * 2^k) + (3 * T + min 1 m) / 2^k` for left-vs-right extended-sender message hiding
  executing `saltedIKNPSend`.
* Concrete `(S, T)`-`AI-ROM` bounds (exponential, linear, balanced square-root) and junk-free
  `S = 0` pure-ROM corollaries for all three games.
* Sharp `Filter.Eventually` `Negligible` lifts requiring NO separate `2^n <= |Salt n|` hypothesis:
  `negligible_airom_saltedCR`, `negligible_airom_saltedOTExt`, `negligible_airom_saltedOTExtMsg`.
-/

namespace Cslib.Crypto.AIROM.SaltedOTExt

open Cslib.Crypto.AIROM Cslib.Crypto.AIROM.SaltedOTExt.Internal
open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Internal Uniform-Masking and Game-Splitting Helpers -/

private theorem uniform_map_add_vec {m msgLen : ℕ} (offset : Fin m → BitString msgLen) :
    (PMF.uniformOfFintype (Fin m → BitString msgLen)).map (fun v j => offset j + v j) =
      PMF.uniformOfFintype (Fin m → BitString msgLen) := by
  have heq : (fun v j => offset j + v j) = fun v => offset + v := rfl
  rw [heq]
  exact Probability.PMF.uniformOfFintype_map_add_left offset

private theorem prob_bfrom_exp_eq_avg {Salt α β : Type} {k m msgLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : Salt ⊕ β → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (α ⊕ Bool))
    (realC : Salt → BitString k → α →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
        B (.inl a) >>= Sum.elim
          (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC a s ch) pure)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
        ∑ s : BitString k, Pr[evalAgainstOracle O.toPMF
          (B (.inl a) >>= Sum.elim (realC a s) pure)] := by
  have hpoint (H : SaltedOTExtDomain Salt k m → BitString msgLen) :
      Pr[(ProbOracleComp.sample ($ᵗ Salt) >>= fun a => B (.inl a) >>= Sum.elim
          (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC a s ch) pure).run
          fun x => pure (H x)] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
          ∑ s : BitString k, Pr[(B (.inl a) >>= Sum.elim (realC a s) pure).run
            fun x => pure (H x)] := by
    have hswap (a : Salt) :
        ProbComp.eval ((B (.inl a) >>= Sum.elim
          (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC a s ch) pure).run
          fun x => pure (H x)) =
        (PMF.uniformOfFintype (BitString k)).bind fun s =>
          ProbComp.eval ((B (.inl a) >>= Sum.elim (realC a s) pure).run fun x => pure (H x)) := by
      simp only [run_bind, ProbComp.eval_bind]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | inr g => simp [run_pure, ProbComp.eval_pure, PMF.bind_const]
      | inl ch => simp [run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform]
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal]
    rw [← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
    have ha := congrArg (fun ν : PMF Bool => (ν true).toReal) (hswap a)
    rw [Probability.PMF.bind_apply_toReal] at ha
    simp_rw [Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum] at ha
    exact ha
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun H _ => by ring

private theorem prob_bfrom_ideal_eq_avg {Salt α β : Type} {k m msgLen P : ℕ}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : Salt ⊕ β → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (α ⊕ Bool))
    (idealC : Salt → α →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool) :
    Pr[evalAgainstOracle O.toPMF (ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
        B (.inl a) >>= Sum.elim (idealC a) pure)] =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
        ∑ _s : BitString k, Pr[evalAgainstOracle O.toPMF
          (B (.inl a) >>= Sum.elim (idealC a) pure)] := by
  have hK : (Fintype.card (BitString k) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := BitString k)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK]
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, run_bind, run_sample,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring

private def stage2Run {D R γ α : Type}
    (B : γ → ProbOracleComp (fun _ : D => R) (α ⊕ Bool)) (c : γ) :
    ProbOracleComp (fun _ : D => R) Bool :=
  B c >>= Sum.elim (fun _ => pure false) pure

private theorem isQueryBounded_stage2Run {D R γ α : Type} {T : ℕ}
    (B : γ → ProbOracleComp (fun _ : D => R) (α ⊕ Bool))
    (hB : ∀ c, (B c).IsQueryBounded T) (c : γ) :
    (stage2Run B c).IsQueryBounded T :=
  ((hB c).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (Nat.add_zero T).le

private theorem bfrom_avg_sub_eq {Salt α β : Type} {k m msgLen P : ℕ}
    [Fintype Salt] [DecidableEq Salt]
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : Salt ⊕ β → ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen)
      (α ⊕ Bool))
    (realC : Bool → Salt → BitString k → α →
      ProbOracleComp (fun _ : SaltedOTExtDomain Salt k m => BitString msgLen) Bool)
    (g0 g1 : Game)
    (h0 : Pr[g0] = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
      ∑ s : BitString k, Pr[evalAgainstOracle O.toPMF
        (B (.inl a) >>= Sum.elim (realC false a s) pure)])
    (h1 : Pr[g1] = (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
      ∑ s : BitString k, Pr[evalAgainstOracle O.toPMF
        (B (.inl a) >>= Sum.elim (realC true a s) pure)]) :
    |Pr[g0] - Pr[g1]| =
      |(Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card (BitString k) : ℝ)⁻¹ *
        ∑ s : BitString k,
          (Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC false a s) pure)] -
           Pr[evalAgainstOracle O.toPMF (B (.inl a) >>= Sum.elim (realC true a s) pure)])| := by
  refine congrArg abs ?_
  rw [h0, h1, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [← mul_sub, ← Finset.sum_sub_distrib]

/-! ### Concrete `(P, T)`-`BF-ROM` Bounds -/

section BFROM

variable {Salt State : Type} {k m msgLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- **Concrete `(P, T)`-`BF-ROM` Salted Correlation-Robustness Bound.** Unconditional in `BF-ROM`:
every adaptive two-stage `T`-query adversary distinguishes `H(a, t_j + s, j)` from uniform
with advantage at most `P / (|Salt| * 2^k) + 2 * T / 2^k` (evaluating to `0` at `P = 0, T = 0`). -/
public theorem bfrom_saltedCR_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : SaltedCROnline Salt State k m msgLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O saltedCRRealExp B) (bfromGame O saltedCRIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) + (2 * T : ℝ) / (2 : ℝ) ^ k := by
  let runS2 (a : Salt) (ch : SaltedCRChallenge k m State) (v : Fin m → BitString msgLen) :=
    stage2Run B (.inr (a, ch.state, v))
  let realC (side : Bool) (a : Salt) (s : BitString k) (ch : SaltedCRChallenge k m State) :=
    if side then ProbOracleComp.sample ($ᵗ (Fin m → BitString msgLen)) >>= runS2 a ch
    else queryVec (fun j => (a, ch.inputs j + s, j)) >>= runS2 a ch
  have h := bfrom_shift_challenge_le O B hB (fun ch => ch.inputs) false true realC
    (fun _ a ch _ v => runS2 a ch v)
    (fun side a s ch H v hs _ => by
      rcases hs with rfl | hbad
      · simp only [realC, Bool.false_eq_true, ↓reduceIte, run_bind, run_queryVec, pure_bind]
        have hu : (fun j => plantShift a ch.inputs s H v (a, ch.inputs j + s, j)) = v :=
          funext fun j => plantShift_apply_eq a ch.inputs s H v j
        rw [hu]
      · simp at hbad)
    (fun _ a s ch H => by
      simp only [realC, ↓reduceIte, run_bind, run_sample, ProbComp.eval_bind,
        Probability.PMF.bind_apply_toReal, ProbComp.eval_uniform, uniformOracle])
    (fun _ _ _ => rfl)
    (fun _ a ch _ v => isQueryBounded_stage2Run B hB (.inr (a, ch.state, v)))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_avg_sub_eq O B realC _ _
      (by
        rw [bfromGame_eq]
        have heq : saltedCRRealExp B = ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
            B (.inl a) >>= Sum.elim
              (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC false a s ch)
              pure := by
          refine congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun
            | .inr _ => rfl
            | .inl _ => congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
                congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))))
        rw [heq]
        exact prob_bfrom_exp_eq_avg O B (realC false))
      (by
        rw [bfromGame_eq]
        have heq : saltedCRIdealExp B = ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
            B (.inl a) >>= Sum.elim (realC true a (fun _ => false)) pure := by
          refine congrArg (_ >>= ·) (funext fun a => congrArg (_ >>= ·) (funext fun
            | .inr _ => rfl
            | .inl _ => congrArg (_ >>= ·) (funext fun _ =>
                congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl))))
        rw [heq]
        exact prob_bfrom_ideal_eq_avg O B (realC true · (fun _ => false)))]
  simpa [BitString.card] using h

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem run_saltedIKNPSend_plantShift (a : Salt) (r : Fin m → Bool)
    (rows : Fin m → BitString k) (mKeep mHide : Fin m → BitString msgLen)
    {s : BitString k} (hs : 0 < m → s ≠ 0)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen) (v : Fin m → BitString msgLen) :
    (saltedIKNPSendComp a (fun j b => if b = r j then mKeep j else mHide j) s
        (fun i => saltedIKNPColumns r rows i (s i))).run
        (fun x => pure (plantShift a rows s H v x)) =
      pure (fun j b => if b = r j then mKeep j + H (a, rows j, j) else mHide j + v j) := by
  classical
  rw [run_saltedIKNPSendComp]
  refine congrArg pure (funext fun j => funext fun b => ?_)
  rw [saltedIKNPSend_eq_branches]
  by_cases hb : b = r j
  · have hnot : (a, rows j, j) ∉ shiftCoordSet a rows s :=
      keep_notMem_shiftCoordSet a rows (hs j.pos) j
    simp [hb, plantShift_apply_of_notMem a rows s H v hnot]
  · simp [hb, plantShift_apply_eq a rows s H v j]

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] in
private theorem uniform_sum_add_ct_eq (choice : Fin m → Bool)
    (mKeep offset : Fin m → BitString msgLen) (a : Salt) (rows : Fin m → BitString k)
    (H : SaltedOTExtDomain Salt k m → BitString msgLen)
    (f : (Fin m → Bool → BitString msgLen) → ℝ) :
    ∑ v : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) v).toReal *
          f (fun j b => if b = choice j then mKeep j + H (a, rows j, j) else offset j + v j) =
      ∑ u : Fin m → BitString msgLen,
        (uniformOracle (Fin m) (BitString msgLen) u).toReal *
          f (fun j b => if b = choice j then mKeep j + H (a, rows j, j) else u j) := by
  have hmap := Probability.PMF.sum_map_mul (PMF.uniformOfFintype (Fin m → BitString msgLen))
    (fun v j => offset j + v j)
    (fun u => f (fun j b => if b = choice j then mKeep j + H (a, rows j, j) else u j))
  rw [uniform_map_add_vec offset] at hmap
  simpa only [uniformOracle] using hmap.symm

/-- **Concrete `(P, T)`-`BF-ROM` Extended-Sender Real-vs-Random Bound.** Unconditional in `BF-ROM`:
every adaptive two-stage `T`-query adversary distinguishing honest `saltedIKNPSend` ciphertexts
from uniform unchosen ciphertexts has advantage at most
`P / (|Salt| * 2^k) + (2 * T + min 1 m) / 2^k`. -/
public theorem bfrom_saltedOTExt_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : SaltedOTExtOnline Salt State k m msgLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O saltedOTExtRealExp B)
      (bfromGame O saltedOTExtIdealExp B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((2 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  let runS2 (a : Salt) (ch : SaltedOTExtChallenge k m msgLen State)
      (ct : Fin m → Bool → BitString msgLen) :=
    stage2Run B (.inr (a, ch.state, ct))
  let mkCt (side : Bool) (a : Salt) (ch : SaltedOTExtChallenge k m msgLen State)
      (H : SaltedOTExtDomain Salt k m → BitString msgLen) (v : Fin m → BitString msgLen) :
      Fin m → Bool → BitString msgLen :=
    fun j b => if b = ch.choice j then ch.mKeep j + H (a, ch.rows j, j)
      else if side then v j else ch.mHide j + v j
  let realC (side : Bool) (a : Salt) (s : BitString k)
      (ch : SaltedOTExtChallenge k m msgLen State) :=
    if side then
      queryVec (fun j => (a, ch.rows j, j)) >>= fun pKeep =>
        ProbOracleComp.sample ($ᵗ (Fin m → BitString msgLen)) >>= fun v =>
          runS2 a ch fun j b => if b = ch.choice j then ch.mKeep j + pKeep j else v j
    else
      saltedIKNPSendComp a (fun j b => if b = ch.choice j then ch.mKeep j else ch.mHide j) s
        (fun i => saltedIKNPColumns ch.choice ch.rows i (s i)) >>= runS2 a ch
  have h := bfrom_shift_challenge_le O B hB (fun ch => ch.rows) true true realC
    (fun side a ch H v => runS2 a ch (mkCt side a ch H v))
    (fun side a s ch H v hs hne => by
      rcases hs with rfl | hbad
      · simp only [realC, Bool.false_eq_true, ↓reduceIte, run_bind,
          run_saltedIKNPSend_plantShift a ch.choice ch.rows ch.mKeep ch.mHide (hne rfl) H v,
          pure_bind, mkCt]
      · simp at hbad)
    (fun _ a s ch H => by
      simp only [realC, ↓reduceIte, mkCt, run_bind, run_queryVec, run_sample, pure_bind,
        ProbComp.eval_bind, Probability.PMF.bind_apply_toReal, ProbComp.eval_uniform,
        uniformOracle])
    (fun a ch H => uniform_sum_add_ct_eq ch.choice ch.mKeep ch.mHide a ch.rows H
      fun ct => Pr[(runS2 a ch ct).run fun x => pure (H x)])
    (fun side a ch H v => isQueryBounded_stage2Run B hB (.inr (a, ch.state, mkCt side a ch H v)))
  have hreal_eq : saltedOTExtRealExp B = ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
      B (.inl a) >>= Sum.elim
        (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC false a s ch) pure :=
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun
      | .inr _ => rfl
      | .inl _ => congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))))
  have hideal_eq : saltedOTExtIdealExp B = ProbOracleComp.sample ($ᵗ Salt) >>= fun a =>
      B (.inl a) >>= Sum.elim (realC true a (fun _ => false)) pure :=
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun
      | .inr _ => rfl
      | .inl _ => congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_avg_sub_eq O B realC _ _
      (by
        rw [bfromGame_eq, hreal_eq]
        exact prob_bfrom_exp_eq_avg O B (realC false))
      (by
        rw [bfromGame_eq, hideal_eq]
        exact prob_bfrom_ideal_eq_avg O B _)]
  simpa [BitString.card] using h

/-- **Concrete `(P, T)`-`BF-ROM` Extended-Sender Left-vs-Right Message Hiding Bound.**
Unconditional in `BF-ROM`: every adaptive two-stage `T`-query adversary distinguishes left from
right unchosen plaintexts under honest `saltedIKNPSend` with advantage at most
`P / (|Salt| * 2^k) + (3 * T + min 1 m) / 2^k`. -/
public theorem bfrom_saltedOTExtMsg_le {P T : ℕ}
    (O : BitFixingOracle (SaltedOTExtDomain Salt k m) (BitString msgLen) P)
    (B : SaltedOTExtMsgOnline Salt State k m msgLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedOTExtMsgExp false) B)
      (bfromGame O (saltedOTExtMsgExp true) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((3 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  let runS2 (a : Salt) (ch : SaltedOTExtMsgChallenge k m msgLen State)
      (ct : Fin m → Bool → BitString msgLen) :=
    stage2Run B (.inr (a, ch.state, ct))
  let mAlt (side : Bool) (ch : SaltedOTExtMsgChallenge k m msgLen State) :=
    if side then ch.mAlt₁ else ch.mAlt₀
  let mkCt (side : Bool) (a : Salt) (ch : SaltedOTExtMsgChallenge k m msgLen State)
      (H : SaltedOTExtDomain Salt k m → BitString msgLen) (v : Fin m → BitString msgLen) :
      Fin m → Bool → BitString msgLen :=
    fun j b => if b = ch.choice j then ch.mKeep j + H (a, ch.rows j, j)
      else mAlt side ch j + v j
  let realC (side : Bool) (a : Salt) (s : BitString k)
      (ch : SaltedOTExtMsgChallenge k m msgLen State) :=
    saltedIKNPSendComp a (fun j b => if b = ch.choice j then ch.mKeep j else mAlt side ch j) s
      (fun i => saltedIKNPColumns ch.choice ch.rows i (s i)) >>= runS2 a ch
  have h := bfrom_shift_challenge_le O B hB (fun ch => ch.rows) true false realC
    (fun side a ch H v => runS2 a ch (mkCt side a ch H v))
    (fun side a s ch H v _ hne => by
      simp only [realC, run_bind,
        run_saltedIKNPSend_plantShift a ch.choice ch.rows ch.mKeep (mAlt side ch) (hne rfl) H v,
        pure_bind, mkCt])
    (fun hid => by simp at hid)
    (fun a ch H =>
      (uniform_sum_add_ct_eq ch.choice ch.mKeep (mAlt false ch) a ch.rows H
        fun ct => Pr[(runS2 a ch ct).run fun x => pure (H x)]).trans
      (uniform_sum_add_ct_eq ch.choice ch.mKeep (mAlt true ch) a ch.rows H
        fun ct => Pr[(runS2 a ch ct).run fun x => pure (H x)]).symm)
    (fun side a ch H v => isQueryBounded_stage2Run B hB (.inr (a, ch.state, mkCt side a ch H v)))
  have heq_side (side : Bool) : saltedOTExtMsgExp side B =
      ProbOracleComp.sample ($ᵗ Salt) >>= fun a => B (.inl a) >>= Sum.elim
        (fun ch => ProbOracleComp.sample ($ᵗ BitString k) >>= fun s => realC side a s ch) pure :=
    congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun
      | .inr _ => rfl
      | .inl _ => congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)))))
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    bfrom_avg_sub_eq O B realC _ _
      (by
        rw [bfromGame_eq, heq_side false]
        exact prob_bfrom_exp_eq_avg O B (realC false))
      (by
        rw [bfromGame_eq, heq_side true]
        exact prob_bfrom_exp_eq_avg O B (realC true))]
  simpa [BitString.card] using h

end BFROM

/-! ### Concrete `(S, T)`-`AI-ROM` and Junk-Free `S = 0` Pure-ROM Bounds -/

section AIROM

variable {Salt State : Type} {k m msgLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- Concrete `(S, T)`-`AI-ROM` salted correlation-robustness bound (exponential form). -/
public theorem airom_saltedCR_le {S T P : ℕ}
    (A : SaltedCRAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCRRealGame A) (saltedCRIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) + (2 * T : ℝ) / (2 : ℝ) ^ k +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + m : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le saltedCRRealExp saltedCRIdealExp
    (fun _ hB => isQueryBounded_saltedCRRealExp hB)
    (fun _ hB => isQueryBounded_saltedCRIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedCR_le O (A.online σ) (hA.online_bounded σ)

/-- Concrete `(S, T)`-`AI-ROM` salted correlation-robustness bound (linear form). -/
public theorem airom_saltedCR_le_linear {S T P : ℕ}
    (A : SaltedCRAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedCRRealGame A) (saltedCRIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) + (2 * T : ℝ) / (2 : ℝ) ^ k +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le saltedCRRealExp saltedCRIdealExp
    (fun _ hB => isQueryBounded_saltedCRRealExp hB)
    (fun _ hB => isQueryBounded_saltedCRIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedCR_le O (A.online σ) (hA.online_bounded σ)

/-- Balanced square-root `(S, T)`-`AI-ROM` salted correlation-robustness bound. -/
public theorem airom_saltedCR_le_sqrt {S T : ℕ}
    (A : SaltedCRAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) * (2 : ℝ) ^ k
    (Game.advantage (saltedCRRealGame A) (saltedCRIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((2 * T + m : ℕ) : ℝ) / SK) +
        1 / SK + (2 * T : ℝ) / (2 : ℝ) ^ k + (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_exp_le (by positivity) (by positivity) fun P hP => by
    have h := airom_saltedCR_le (P := P) A hA hP hslack
    have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * T + m : ℕ) : ℝ) / (P : ℝ) =
        Real.log 2 * (((S : ℝ) + slack) * ((2 * T + m : ℕ) : ℝ)) / (P : ℝ) := by ring
    rw [harg] at h
    linarith

/-- Junk-free pure-ROM (`S = 0`) salted correlation-robustness bound (no `P` or `slack`). -/
public theorem airom_saltedCR_zero_le {T : ℕ}
    (A : SaltedCRAdversary Salt State k m msgLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedCRRealGame A) (saltedCRIdealGame A) : ℝ) ≤
      (2 * T : ℝ) / (2 : ℝ) ^ k := by
  let v₀ : SaltedOTExtDomain Salt k m → BitString msgLen := fun _ _ => false
  rw [saltedCRRealGame, saltedCRIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) saltedCRRealExp A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) saltedCRIdealExp A v₀ Fin.elim0]
  simpa using bfrom_saltedCR_le ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)

/-- Concrete `(S, T)`-`AI-ROM` extended-sender real-vs-random bound (exponential form). -/
public theorem airom_saltedOTExt_le {S T P : ℕ}
    (A : SaltedOTExtAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTExtRealGame A) (saltedOTExtIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((2 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le saltedOTExtRealExp saltedOTExtIdealExp
    (fun _ hB => isQueryBounded_saltedOTExtRealExp hB)
    (fun _ hB => isQueryBounded_saltedOTExtIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedOTExt_le O (A.online σ) (hA.online_bounded σ)

/-- Concrete `(S, T)`-`AI-ROM` extended-sender real-vs-random bound (linear form). -/
public theorem airom_saltedOTExt_le_linear {S T P : ℕ}
    (A : SaltedOTExtAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTExtRealGame A) (saltedOTExtIdealGame A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((2 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le saltedOTExtRealExp saltedOTExtIdealExp
    (fun _ hB => isQueryBounded_saltedOTExtRealExp hB)
    (fun _ hB => isQueryBounded_saltedOTExtIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedOTExt_le O (A.online σ) (hA.online_bounded σ)

/-- Balanced square-root `(S, T)`-`AI-ROM` extended-sender real-vs-random bound. -/
public theorem airom_saltedOTExt_le_sqrt {S T : ℕ}
    (A : SaltedOTExtAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) * (2 : ℝ) ^ k
    (Game.advantage (saltedOTExtRealGame A) (saltedOTExtIdealGame A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / SK) +
        1 / SK + ((2 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k + (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_exp_le (by positivity) (by positivity) fun P hP => by
    have h := airom_saltedOTExt_le (P := P) A hA hP hslack
    have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ) =
        Real.log 2 * (((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ)) / (P : ℝ) := by ring
    rw [harg] at h
    linarith

/-- Junk-free pure-ROM (`S = 0`) extended-sender real-vs-random bound (no `P` or `slack`). -/
public theorem airom_saltedOTExt_zero_le {T : ℕ}
    (A : SaltedOTExtAdversary Salt State k m msgLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedOTExtRealGame A) (saltedOTExtIdealGame A) : ℝ) ≤
      ((2 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  let v₀ : SaltedOTExtDomain Salt k m → BitString msgLen := fun _ _ => false
  rw [saltedOTExtRealGame, saltedOTExtIdealGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) saltedOTExtRealExp A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) saltedOTExtIdealExp A v₀ Fin.elim0]
  simpa using bfrom_saltedOTExt_le ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)

/-- Concrete `(S, T)`-`AI-ROM` extended-sender left-vs-right bound (exponential form). -/
public theorem airom_saltedOTExtMsg_le {S T P : ℕ}
    (A : SaltedOTExtMsgAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTExtMsgGame false A) (saltedOTExtMsgGame true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((3 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k +
        2 * (1 - Real.exp
          (-(Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ)))) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_exp_of_le (saltedOTExtMsgExp false) (saltedOTExtMsgExp true)
    (fun _ hB => isQueryBounded_saltedOTExtMsgExp false hB)
    (fun _ hB => isQueryBounded_saltedOTExtMsgExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedOTExtMsg_le O (A.online σ) (hA.online_bounded σ)

/-- Concrete `(S, T)`-`AI-ROM` extended-sender left-vs-right bound (linear form). -/
public theorem airom_saltedOTExtMsg_le_linear {S T P : ℕ}
    (A : SaltedOTExtMsgAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedOTExtMsgGame false A) (saltedOTExtMsgGame true A) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (2 : ℝ) ^ k) +
        ((3 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedOTExtMsgExp false) (saltedOTExtMsgExp true)
    (fun _ hB => isQueryBounded_saltedOTExtMsgExp false hB)
    (fun _ hB => isQueryBounded_saltedOTExtMsgExp true hB)
    A hA hP hslack fun O σ => bfrom_saltedOTExtMsg_le O (A.online σ) (hA.online_bounded σ)

/-- Balanced square-root `(S, T)`-`AI-ROM` extended-sender left-vs-right bound. -/
public theorem airom_saltedOTExtMsg_le_sqrt {S T : ℕ}
    (A : SaltedOTExtMsgAdversary Salt State k m msgLen S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack) :
    let SK : ℝ := (Fintype.card Salt : ℝ) * (2 : ℝ) ^ k
    (Game.advantage (saltedOTExtMsgGame false A) (saltedOTExtMsgGame true A) : ℝ) ≤
      (1 + 2 * Real.log 2) * Real.sqrt (((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / SK) +
        1 / SK + ((3 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k + (2 : ℝ) ^ (-slack) :=
  airom_sqrt_of_exp_le (by positivity) (by positivity) fun P hP => by
    have h := airom_saltedOTExtMsg_le (P := P) A hA hP hslack
    have harg : Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ) / (P : ℝ) =
        Real.log 2 * (((S : ℝ) + slack) * ((2 * T + 2 * m : ℕ) : ℝ)) / (P : ℝ) := by ring
    rw [harg] at h
    linarith

/-- Junk-free pure-ROM (`S = 0`) extended-sender left-vs-right bound (no `P` or `slack`). -/
public theorem airom_saltedOTExtMsg_zero_le {T : ℕ}
    (A : SaltedOTExtMsgAdversary Salt State k m msgLen 0) (hA : A.IsQueryBounded T) :
    (Game.advantage (saltedOTExtMsgGame false A) (saltedOTExtMsgGame true A) : ℝ) ≤
      ((3 * T + min 1 m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  let v₀ : SaltedOTExtDomain Salt k m → BitString msgLen := fun _ _ => false
  rw [saltedOTExtMsgGame, saltedOTExtMsgGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedOTExtMsgExp false) A v₀ Fin.elim0,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedOTExtMsgExp true) A v₀ Fin.elim0]
  simpa using bfrom_saltedOTExtMsg_le ⟨∅, le_rfl, v₀⟩ (A.online Fin.elim0)
    (hA.online_bounded Fin.elim0)

end AIROM

end Cslib.Crypto.AIROM.SaltedOTExt
