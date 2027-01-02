/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedPatchH2
import Mathlib.Tactic.Positivity

/-!
# Unconditional `BF-ROM` Security Bound for Hashed-Output Salted Key-Homomorphic PRFs

Proves the unconditional (information-theoretic) `(P, T)`-`BF-ROM` PRF security bound for
`saltedKhPrfHashed H a k x = H (a, x, some (k * H (a, x, none)))` over any finite additive
`ZMod q`-module `G` with prime `q`.

Because the secret key `k` is never exposed unhashed, no computational assumption (and no
`P < |G|` restriction) is needed: the proof delegates the inner `patchH2` distinguishing bound to
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedPatchH2` (which delegates to
`HashedHitZero`, `HashedHitZeroAux`, `ProbOracleComp.abs_run_agree_sub_le`, and
`OracleComp.latchHandler` from `CslibFrontier.Languages.Probabilistic.Oracle.Latch`).

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfHashed_le`: unconditional `(P, T)`-`BF-ROM`
  bound `P / |Salt| + ((m + 1) * T) / |G| + ((m + 1) * T) / q` for all `P, m, T` and all
  (even computationally unbounded) adversaries.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability
open Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

private theorem bind_comm_inner {α β γ δ : Type} (μ : PMF α) (ν : PMF β) (ρ : PMF γ)
    (F : α → β → γ → PMF δ) :
    (μ.bind fun a => ν.bind fun b => ρ.bind fun c => F a b c) =
    (μ.bind fun a => ρ.bind fun c => ν.bind fun b => F a b c) :=
  congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

/-- Unconditional `(P, T)`-`BF-ROM` PRF bound for `saltedKhPrfHashed`:
`P / |Salt| + ((m + 1) * T) / |G| + ((m + 1) * T) / q`. Holds for all `P, m, T` and all
(even computationally unbounded) adversaries, with no computational assumption or `P < |G|`
restriction. -/
public theorem bfrom_saltedKhPrfHashed_le {q : ℕ} {Salt X G State : Type} [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G]
    {P m T : ℕ}
    (O : BitFixingOracle (SaltedKhPrfHashedDomain Salt X G) G P)
    {B : SaltedKhPrfHashedOnline Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    haveI : Nonempty G := ⟨0⟩
    (Game.advantage (bfromGame O (saltedKhPrfHashedRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfHashedIdealExperiment m) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) +
        (((m + 1) * T : ℕ) : ℝ) / (q : ℝ) := by
  have : Nonempty G := ⟨0⟩
  let e : ℝ := (((m + 1) * T : ℕ) : ℝ) / (Fintype.card G : ℝ) +
    (((m + 1) * T : ℕ) : ℝ) / (q : ℝ)
  have hconst {ι : Type} [Fintype ι] (μ : PMF ι) (r i : ι → Game)
      (hpt : ∀ x, (Game.advantage (r x) (i x) : ℝ) ≤ e) :
      (Game.advantage (μ.bind r) (μ.bind i) : ℝ) ≤ e :=
    (coe_advantage_bind_le_sum μ r i (fun _ => e) (fun _ => by positivity) hpt).trans_eq
      (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  have hslice (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) :
      (Game.advantage (hashedRealSliceAt (q := q) O m B a) (hashedIdealSliceAt O m B a) : ℝ) ≤
        e := by
    let runH (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (f h₁ : X → G) : Game :=
      ProbComp.eval ((saltedKhPrfHashedTableLoop a f B m none).run
        fun p => pure (mkHashedOracle a H0 h₁ h₂ p))
    have hR : hashedRealSliceAt (q := q) O m B a =
        O.toPMF.bind fun H0 => (uniformOracle (X × G) G).bind fun h₂ =>
          (uniformOracle X G).bind fun f => (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (uniformOracle X G).bind fun h₁ => runH H0 (patchH2 α h₁ h₂ f) f h₁ := by
      unfold hashedRealSliceAt
      rw [hashed_slice_decomp O ha _]
      refine congrArg (PMF.bind _) (funext fun H0 => ?_)
      have hstep : ((uniformOracle X G).bind fun h₁ => (uniformOracle (X × G) G).bind fun h₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            ProbComp.eval ((saltedKhPrfHashedRealLoop a α B m none).run
              fun p => pure (mkHashedOracle a H0 h₁ h₂ p))) =
          (uniformOracle X G).bind fun h₁ => (PMF.uniformOfFintype (ZMod q)).bind fun α =>
            (uniformOracle (X × G) G).bind fun h₂ => (uniformOracle X G).bind fun f =>
              runH H0 (patchH2 α h₁ h₂ f) f h₁ :=
        congrArg (PMF.bind _) (funext fun h₁ =>
          (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun α =>
            (congrArg (PMF.bind _) (funext fun h₂ =>
              hashedRealLoop_eq_patched a H0 α h₁ h₂ B m none)).trans
            (uniform_patchH2_eq α h₁ fun h₂ f => runH H0 h₂ f h₁))))
      rw [hstep, bind_comm_inner, PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun _ =>
        (bind_comm_inner _ _ _ _).trans (PMF.bind_comm _ _ _ |>.trans (bind_comm_inner _ _ _ _)))
    have hI : hashedIdealSliceAt O m B a =
        O.toPMF.bind fun H0 => (uniformOracle (X × G) G).bind fun h₂ =>
          (uniformOracle X G).bind fun f => (uniformOracle X G).bind fun h₁ => runH H0 h₂ f h₁ := by
      unfold hashedIdealSliceAt
      rw [hashed_slice_decomp O ha _]
      exact congrArg (PMF.bind _) (funext fun _ =>
        (PMF.bind_comm _ _ _).trans (bind_comm_inner _ _ _ _))
    rw [hR, hI]
    exact hconst O.toPMF _ _ fun H0 => hconst _ _ _ fun h₂ => hconst _ _ _ fun f =>
      hashed_patchH2_adv_le a H0 h₂ f hB
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Salt)
  obtain ⟨hrEq, hiEq⟩ := bfrom_hashed_decomp (q := q) O m B
  rw [hrEq, hiEq]
  refine (bfrom_salt_avg_le O (hashedRealSliceAt (q := q) O m B) (hashedIdealSliceAt O m B)
    (fun _ => e) (fun _ => by positivity) hslice).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hSne, one_mul]
  dsimp only [e]
  ring

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
