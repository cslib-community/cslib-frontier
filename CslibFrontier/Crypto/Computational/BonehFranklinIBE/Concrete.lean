/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bool

/-!
# Concrete security bounds for Boneh–Franklin `BasicIdent`

This module packages the finite-`PMF` header uniformity and wrong-key decryption results of
`CslibFrontier.Crypto.Computational.BonehFranklinIBE` in the concrete
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` interface:

* **Adaptive ephemeral header uniformity (`Cslib.Crypto.Game.IndistinguishableWithin`)**:
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracleRealGame_eq_sim` and
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracle_indistinguishableWithin` establish exact (`ε = 0`)
  indistinguishability of `ct.u` across arbitrary adaptive queries over any resource predicate
  `(Resource, Within)`.
* **Quantitative accidental wrong-key decryption bound (`Cslib.Crypto.Game.SuccWithin`)**:
  `Cslib.Crypto.BonehFranklinIBE.bfWrongKeyDecrypt_succWithin` proves that under prime `q` and
  injective mask `H`, any candidate wrong key `sk` (`P.pair P.g₁ sk ≠ P.pair pk qid`) succeeds
  in decrypting a fresh `BasicIdent` ciphertext with probability at most `q⁻¹`.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Game
open scoped ENNReal NNReal

/-! ### Adaptive ephemeral-header uniformity -/

/-- Oracle specification for querying the ephemeral `G₁` ciphertext component `(r • P.g₁)`
on arbitrary `(pk, qid, m)` inputs. -/
abbrev BFHeaderSpec (G₁ G₂ M : Type) : OracleSpec (G₁ × G₂ × M) :=
  fun _ => G₁

/-- Real header oracle drawing `r ← ZMod q` uniformly and outputting
`(P.encrypt H pk qid r m).u`. -/
@[expose] noncomputable def bfHeaderOracleReal (q : ℕ) [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Add M]
    (P : Params q G₁ G₂ GT) (H : GT → M) : G₁ × G₂ × M → ProbComp G₁ :=
  fun ⟨pk, qid, m⟩ => do
    let r ← ProbComp.uniform (ZMod q)
    return (P.encrypt H pk qid r m).u

/-- Adaptive real header-oracle experiment. -/
@[expose] noncomputable def bfHeaderOracleRealGame (q : ℕ) [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Add M]
    (P : Params q G₁ G₂ GT) (H : GT → M)
    (adv : ProbOracleComp (BFHeaderSpec G₁ G₂ M) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv (bfHeaderOracleReal q P H))

/-- Adaptive ideal header-oracle experiment. -/
@[expose] noncomputable def bfHeaderOracleSimGame (G₁ G₂ M : Type) [Fintype G₁] [Nonempty G₁]
    (adv : ProbOracleComp (BFHeaderSpec G₁ G₂ M) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv fun _ => ProbComp.uniform G₁)

/-- Over prime `q` with `|G₁| = q` and `P.g₁ ≠ 0`, every adaptive header-oracle program induces the
exact same `Game` distribution under real encryption headers and uniform `G₁`. -/
theorem bfHeaderOracleRealGame_eq_sim {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Add M]
    [Fintype G₁] [Nonempty G₁] (P : Params q G₁ G₂ GT) (H : GT → M)
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0)
    (adv : ProbOracleComp (BFHeaderSpec G₁ G₂ M) Bool) (n : ℕ) :
    bfHeaderOracleRealGame q P H adv n = bfHeaderOracleSimGame G₁ G₂ M adv n := by
  have heval : ∀ input : G₁ × G₂ × M,
      ProbComp.eval (bfHeaderOracleReal q P H input) = ProbComp.eval (ProbComp.uniform G₁) := by
    rintro ⟨pk, qid, m⟩
    simpa [bfHeaderOracleReal, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_map_eq_map] using
      P.map_encrypt_u_uniform hcard hg₁ H pk qid m
  simp only [bfHeaderOracleRealGame, bfHeaderOracleSimGame, ProbOracleComp.eval_run, heval]

/-- Concrete adaptive ephemeral-header indistinguishability (`ε = 0`) over any `(Resource,
Within)` under prime `q`, `|G₁| = q`, and `P.g₁ ≠ 0`. -/
theorem bfHeaderOracle_indistinguishableWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Add M]
    [Fintype G₁] [Nonempty G₁] (P : Params q G₁ G₂ GT) (H : GT → M)
    (hcard : Fintype.card G₁ = q) (hg₁ : P.g₁ ≠ 0)
    {Resource : Type*}
    (Within : ℕ → Resource → ProbOracleComp (BFHeaderSpec G₁ G₂ M) Bool → Prop) :
    Game.IndistinguishableWithin
      (bfHeaderOracleRealGame q P H) (bfHeaderOracleSimGame G₁ G₂ M) Within (fun _ _ => 0) := by
  intro n _ adv _
  rw [bfHeaderOracleRealGame_eq_sim P H hcard hg₁ adv n]
  simp

/-! ### Quantitative wrong-key decryption bound (`ε = q⁻¹`) -/

/-- Accidental wrong-key decryption game: `adv` receives `(pk, qid)` and outputs a candidate
key `sk`; it wins iff `P.pair P.g₁ sk ≠ P.pair pk qid` yet `sk` decrypts a fresh encryption of
`m` under `(pk, qid)`. -/
@[expose] noncomputable def bfWrongKeyDecryptGame {q : ℕ} [NeZero q] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [AddGroup M] [DecidableEq GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) (H : GT → M) (pk : G₁) (qid : G₂) (m : M)
    (adv : G₁ × G₂ → ProbComp G₂) (_n : ℕ) : Game :=
  (ProbComp.eval (adv (pk, qid))).bind fun sk =>
    (PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (P.pair P.g₁ sk ≠ P.pair pk qid ∧ P.decrypt H sk (P.encrypt H pk qid r m) = m)

/-- **Quantitative wrong-key decryption bound (`ε = q⁻¹`).** Over prime `q` with injective `H`,
every adversary trying to decrypt a fresh encryption of `m` under `(pk, qid)` using a non-matching
key (`P.pair P.g₁ sk ≠ P.pair pk qid`) succeeds with probability at most `q⁻¹` (only at `r = 0`). -/
theorem bfWrongKeyDecrypt_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [AddGroup M] [DecidableEq GT] [DecidableEq M]
    (P : Params q G₁ G₂ GT) {H : GT → M} (hH : Function.Injective H)
    (pk : G₁) (qid : G₂) (m : M)
    {Resource : Type*} (Within : ℕ → Resource → (G₁ × G₂ → ProbComp G₂) → Prop) :
    Game.SuccWithin
      (bfWrongKeyDecryptGame P H pk qid m) Within (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro _ _ adv _
  have hsk (sk : G₂) : ((PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (P.pair P.g₁ sk ≠ P.pair pk qid ∧
        P.decrypt H sk (P.encrypt H pk qid r m) = m)) true ≤ (q : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (0 : ZMod q)]
    · by_cases hok : P.pair P.g₁ sk ≠ P.pair pk qid ∧
          P.decrypt H sk (P.encrypt H pk qid 0 m) = m
      · simp [hok, PMF.uniformOfFintype_apply, ZMod.card]
      · simp [hok]
    · intro r hr
      by_cases hpair : P.pair P.g₁ sk = P.pair pk qid
      · simp [hpair]
      · have hne := P.decrypt_encrypt_ne_of_pair_ne hH hpair hr m
        simp [hne]
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, bfWrongKeyDecryptGame,
    PMF.bind_apply]
  calc
    ∑' sk : G₂, (ProbComp.eval (adv (pk, qid))) sk *
        ((PMF.uniformOfFintype (ZMod q)).map fun r =>
          decide (P.pair P.g₁ sk ≠ P.pair pk qid ∧
            P.decrypt H sk (P.encrypt H pk qid r m) = m)) true ≤
        ∑' sk : G₂, (ProbComp.eval (adv (pk, qid))) sk * (q : ℝ≥0∞)⁻¹ :=
      tsum_le_tsum fun sk => mul_le_mul_of_nonneg_left (hsk sk) zero_le
    _ = (∑' sk : G₂, (ProbComp.eval (adv (pk, qid))) sk) * (q : ℝ≥0∞)⁻¹ := ENNReal.tsum_mul_right
    _ = (((q : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
        rw [PMF.tsum_coe, one_mul, ENNReal.coe_inv
          (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero), ENNReal.coe_natCast]

end Cslib.Crypto.BonehFranklinIBE
