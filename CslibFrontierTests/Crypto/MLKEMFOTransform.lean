/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Concrete ROM IND-CCA2 Advantage Bounds of `MLKEMTransform`

1. Direct tests of `mlkemRoHandler` on a challenge-punctured `.decaps cStar` query (returning
   `(none, st)` with unchanged caches) and on a non-challenge `.decaps c` query (`c ≠ cStar`)
   exercising `mlkemDecapsM` and caching in `jCache`.
2. A concrete `(qG = 1, qJ = 1)` adversary making one `G`, one `J`, and one punctured `decaps`
   query satisfies `MLKEMRandomizedROAdversary.QueryBounds` and instantiates
   `mlkem_concrete_indcca2_le` on `mlkem768` at `(B₁ := 242, B₂ := 483)`, together with an
   explicit non-triviality proof that the additive ROM + failure error term is `< 1`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.MLKEMFOTransform

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols

private instance : NeZero mlkem768.q := ⟨by decide⟩

/-- Challenge-punctured `.decaps cStar` under `mlkemRoHandler` returns `none` and leaves caches
unchanged. -/
example {PK SK M R Hk Z CT K : Type} [DecidableEq M] [DecidableEq Hk] [DecidableEq Z]
    [DecidableEq CT] (pke : ExplicitCoinPKE PK SK M R CT) (sampleKey : ProbComp K)
    (dk : MLKEMTransform.DecapsKey PK SK Hk Z) (cStar : CT)
    (st : MLKEMROCache M R Hk Z CT K) :
    (mlkemRoHandler pke sampleKey dk cStar (.decaps cStar)).run st = pure (none, st) := by
  simp [mlkemRoHandler, StateT.run]
  rfl

/-- Non-challenge `.decaps c` (`c ≠ cStar`) under `mlkemRoHandler` exercises `mlkemDecapsM` and
returns the cached implicit-rejection key from `jCache` when `pke.dec` rejects. -/
example :
    let pke : ExplicitCoinPKE Unit Unit Bool Bool Bool :=
      { keyGen := pure ((), ()), sampleCoins := pure false, encDet := fun _ m _ => m,
        dec := fun _ _ => none }
    let dk : MLKEMTransform.DecapsKey Unit Unit Unit Bool := ⟨(), (), (), false⟩
    let st : MLKEMROCache Bool Bool Unit Bool Bool Bool :=
      { gCache := [], jCache := [((false, true), true)] }
    (mlkemRoHandler pke (pure false) dk false (.decaps true)).run st = pure (some true, st) := by
  simp only [mlkemRoHandler, mlkemDecapsM, Bool.true_eq_false, ↓reduceIte,
    OracleComp.interpret_map, OracleComp.interpret_query, OracleComp.sumHandler, Cslib.memoize,
    StateT.run]
  rfl

private noncomputable def probeAdv :
    MLKEMRandomizedROAdversary (PublicKey mlkem768) (Fin mlkem768.n → Bool) (Coins mlkem768)
      (Fin 256 → Bool) (Fin 256 → Bool) (Ciphertext mlkem768) (Fin 256 → Bool) where
  Coins := Unit
  coins := pure ()
  run := fun () ch => do
    let _ ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.G (fun _ => false, fun _ => false))
    let _ ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.J (fun _ => false, ch.ct))
    let r ← OracleComp.query (spec := MLKEMROResp (Coins mlkem768) (Fin 256 → Bool))
      (.decaps ch.ct)
    return r.isNone

private theorem probeAdv_queryBounds : probeAdv.QueryBounds 1 1 := by
  intro ()
  refine ⟨fun ch => ?_, fun ch => ?_⟩ <;>
  · refine ((OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
      (OracleComp.IsCostBounded.query _).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)

example (H : PublicKey mlkem768 → Fin 256 → Bool) :
    let pke := toExplicitCoinPKE mlkem768
    let S : FujisakiOkamoto.Scheme (PublicKey mlkem768) (SecretKey mlkem768)
      (Fin mlkem768.n → Bool) (Coins mlkem768) (Ciphertext mlkem768) (Fin 256 → Bool) :=
      ⟨pke, ProbComp.uniform (Fin mlkem768.n → Bool), ProbComp.uniform (Fin 256 → Bool)⟩
    let cred := S.romCpaReduction (mlkemToFoAdversary pke.encDet pke.sampleCoins
      (ProbComp.uniform (Fin 256 → Bool)) H probeAdv)
    let cbdS := ProbComp.eval (sampleVecCBD mlkem768.k mlkem768.n mlkem768.q mlkem768.η₁)
    let cbdE := ProbComp.eval (sampleVecCBD (mlkem768.k + 1) mlkem768.n mlkem768.q mlkem768.η₂)
    (mlkemIndCcaRomAdvantage pke (ProbComp.uniform (Fin mlkem768.n → Bool))
        (ProbComp.uniform (Fin 256 → Bool)) (ProbComp.uniform (Fin 256 → Bool)) H probeAdv : ℝ) ≤
      2 * ((ModuleLWE.advantage cbdS cbdS (mlweKeyReduction mlkem768 cred false) : ℝ) +
        ModuleLWE.advantage cbdS cbdE (mlweReduction mlkem768 cred false) +
        ModuleLWE.advantage cbdS cbdS (mlweKeyReduction mlkem768 cred true) +
        ModuleLWE.advantage cbdS cbdE (mlweReduction mlkem768 cred true)) +
        2 * ((1 : ℕ) : ℝ) / 2 ^ 256 + 4 * ((1 : ℕ) : ℝ) / 2 ^ mlkem768.n +
        2 * ((2 * 1 + 1 : ℕ) : ℝ) * mlkemDeltaBound mlkem768 242 483 :=
  mlkem_concrete_indcca2_le mlkem768 H probeAdv probeAdv_queryBounds (B := 831) (B₁ := 242)
    (B₂ := 483) (by decide) (by norm_num [mlkem768, roundDiv]) (by norm_num) (by norm_num)

/-- The additive ROM + failure error term in the `mlkem768` instantiation above is strictly `< 1`
(non-vacuous concrete bound). -/
example :
    2 * ((1 : ℕ) : ℝ) / 2 ^ 256 + 4 * ((1 : ℕ) : ℝ) / 2 ^ mlkem768.n +
      2 * ((2 * 1 + 1 : ℕ) : ℝ) * mlkemDeltaBound mlkem768 242 483 < 1 := by
  have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp (m : ℕ) : Real.exp (-(m : ℝ)) ≤ ((27 / 10 : ℝ) ^ m)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    simpa [Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) he.le m
  have h1 : Real.exp (-(58564 / 6144 : ℝ)) ≤ ((27 / 10 : ℝ) ^ 9)⁻¹ :=
    (Real.exp_le_exp.mpr (by norm_num)).trans (hexp 9)
  have h2 : Real.exp (-(233289 / 24576 : ℝ)) ≤ ((27 / 10 : ℝ) ^ 9)⁻¹ :=
    (Real.exp_le_exp.mpr (by norm_num)).trans (hexp 9)
  have hround : roundDiv 3329 (2 ^ (10 + 1)) = 2 := by decide
  simp only [mlkemDeltaBound, cbdInnerTail, mlkem768, hround]
  norm_num at h1 h2 ⊢
  linarith

end CslibFrontierTests.Crypto.MLKEMFOTransform
