/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehFranklinIBE
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Concrete security bounds for Boneh–Franklin `BasicIdent`

This module packages the finite-`PMF` header uniformity and wrong-key decryption results of
`CslibFrontier.Crypto.Computational.BonehFranklinIBE` in the concrete
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin` interface.

## Main definitions

* `Cslib.Crypto.BonehFranklinIBE.BFHeaderSpec`,
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracleReal`,
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracleRealGame`,
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracleSimGame`: adaptive ephemeral-header uniformity
  experiments.
* `Cslib.Crypto.BonehFranklinIBE.bfWrongKeyDecryptGame`: accidental wrong-key decryption game.

## Main results

* `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracleRealGame_eq_sim`,
  `Cslib.Crypto.BonehFranklinIBE.bfHeaderOracle_indistinguishableWithin`: exact (`ε = 0`)
  indistinguishability of `ct.u` across arbitrary adaptive queries over any `(Resource, Within)`.
* `Cslib.Crypto.BonehFranklinIBE.bfWrongKeyDecrypt_succWithin`: `q⁻¹` accidental wrong-key
  decryption bound under prime `q` and injective mask `H`.
-/

public section

namespace Cslib.Crypto.BonehFranklinIBE

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Game
open scoped NNReal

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
    [Fintype G₁] (P : Params q G₁ G₂ GT) (H : GT → M)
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
    [Fintype G₁] (P : Params q G₁ G₂ GT) (H : GT → M)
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
  rw [← Game.advantage_pure_false, bfWrongKeyDecryptGame,
    ← PMF.bind_const (ProbComp.eval (adv (pk, qid))) (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun sk => ?_
  rw [← PMF.bind_pure_comp]
  refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ (PMF.pure false) fun r hr => ?_).trans
    (by simp [ZMod.card])
  by_cases hpair : P.pair P.g₁ sk = P.pair pk qid
  · simp [hpair]
  · simp [P.decrypt_encrypt_ne_of_pair_ne hH hpair hr m]

end Cslib.Crypto.BonehFranklinIBE
