/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SakaiKasaharaIBE
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import Mathlib.Algebra.Field.ZMod

/-!
# Concrete security bounds and forbidden-identity collapse for Sakai–Kasahara IBE

This module packages the finite-`PMF` marginal uniformity, wrong-identity failure, and
forbidden-identity collapse results of `CslibFrontier.Crypto.Computational.SakaiKasaharaIBE` in
the concrete `Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`
interface.

## Main definitions

* `Cslib.Crypto.SakaiKasaharaIBE.SKMarginalSpec`,
  `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracleReal`,
  `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracleSim`,
  `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracleRealGame`,
  `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracleSimGame`: combined adaptive marginal
  header/payload uniformity experiments.
* `Cslib.Crypto.SakaiKasaharaIBE.skWrongIdDecryptGame`: accidental wrong-identity decryption game.

## Main results

* `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracleRealGame_eq_sim`,
  `Cslib.Crypto.SakaiKasaharaIBE.skMarginalOracle_indistinguishableWithin`: exact (`ε = 0`)
  combined adaptive marginal indistinguishability across queries to `ct.u : G₂` (when
  `pk + id • g₂ ≠ 0`) or `ct.v : GT` (when `pair g₁ g₂ ≠ 0`).
* `Cslib.Crypto.SakaiKasaharaIBE.skWrongIdDecrypt_succWithin`: `q⁻¹` accidental wrong-identity
  decryption bound under prime `q` and `P.pair P.g₁ P.g₂ ≠ 0`.
* `Cslib.Crypto.SakaiKasaharaIBE.skForbiddenIdDecrypt_succWithin`: `q⁻¹` arbitrary-key
  decryption collapse at the forbidden identity `s + id = 0`.
-/

public section

namespace Cslib.Crypto.SakaiKasaharaIBE

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Game
open scoped NNReal

/-! ### Combined adaptive marginal ciphertext uniformity (`ct.u` and `ct.v`) -/

/-- Tagged query interface exposing either ciphertext header (`inl`, returning `G₂`) or payload
(`inr`, returning `GT`) for adaptive queries `(pk, id, m)`. -/
abbrev SKMarginalSpec (q : ℕ) (G₂ GT : Type) :
    OracleSpec ((G₂ × ZMod q × GT) ⊕ (G₂ × ZMod q × GT)) :=
  Sum.elim (fun _ => G₂) (fun _ => GT)

/-- Real marginal ciphertext oracle sampling `r ← ZMod q` uniformly and projecting to `ct.u` on
`.inl` or `ct.v` on `.inr`. -/
@[expose] noncomputable def skMarginalOracleReal (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) :
    (query : (G₂ × ZMod q × GT) ⊕ (G₂ × ZMod q × GT)) →
      ProbComp (SKMarginalSpec q G₂ GT query)
  | .inl ⟨pk, id, m⟩ => do
      let r ← ProbComp.uniform (ZMod q)
      return (P.encrypt pk id r m).u
  | .inr ⟨pk, id, m⟩ => do
      let r ← ProbComp.uniform (ZMod q)
      return (P.encrypt pk id r m).v

/-- Ideal marginal ciphertext oracle sampling uniformly from `G₂` on `.inl` and `GT` on `.inr`. -/
@[expose] noncomputable def skMarginalOracleSim (q : ℕ) (G₂ GT : Type)
    [Fintype G₂] [Nonempty G₂] [Fintype GT] [Nonempty GT] :
    (query : (G₂ × ZMod q × GT) ⊕ (G₂ × ZMod q × GT)) →
      ProbComp (SKMarginalSpec q G₂ GT query)
  | .inl _ => ProbComp.uniform G₂
  | .inr _ => ProbComp.uniform GT

/-- Combined adaptive real marginal oracle experiment. -/
@[expose] noncomputable def skMarginalOracleRealGame (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT)
    (adv : ProbOracleComp (SKMarginalSpec q G₂ GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv (skMarginalOracleReal q P))

/-- Combined adaptive ideal marginal oracle experiment. -/
@[expose] noncomputable def skMarginalOracleSimGame (q : ℕ) (G₂ GT : Type)
    [Fintype G₂] [Nonempty G₂] [Fintype GT] [Nonempty GT]
    (adv : ProbOracleComp (SKMarginalSpec q G₂ GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv (skMarginalOracleSim q G₂ GT))

/-- Over prime `q` with `|G₂| = |GT| = q` and `P.pair P.g₁ P.g₂ ≠ 0`, any adaptive adversary
querying non-collapsing identities (`pk + id • P.g₂ ≠ 0`) on `.inl` cannot distinguish real marginal
headers/payloads from independent uniform group elements (`ε = 0`). -/
theorem skMarginalOracleRealGame_eq_sim {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype G₂] [Fintype GT]
    (P : Params q G₁ G₂ GT)
    (hG₂ : Fintype.card G₂ = q) (hGT : Fintype.card GT = q) (hgt : P.pair P.g₁ P.g₂ ≠ 0)
    (adv : ProbOracleComp (SKMarginalSpec q G₂ GT) Bool)
    (hadm : adv.QueriesSatisfy (Sum.elim (fun ⟨pk, id, _⟩ => pk + id • P.g₂ ≠ 0)
      (fun _ => True)))
    (n : ℕ) :
    skMarginalOracleRealGame q P adv n = skMarginalOracleSimGame q G₂ GT adv n := by
  let ok : (G₂ × ZMod q × GT) ⊕ (G₂ × ZMod q × GT) → Prop :=
    Sum.elim (fun ⟨pk, id, _⟩ => pk + id • P.g₂ ≠ 0) (fun _ => True)
  have hag : ∀ query, ok query →
      ProbComp.eval (skMarginalOracleReal q P query) =
        ProbComp.eval (skMarginalOracleSim q G₂ GT query) := by
    rintro (⟨pk, id, m⟩ | ⟨pk, id, m⟩) hok
    · simpa [skMarginalOracleReal, skMarginalOracleSim, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_map_eq_map] using
        P.map_encrypt_u_uniform hG₂ hok m
    · simpa [skMarginalOracleReal, skMarginalOracleSim, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_map_eq_map] using
        P.map_encrypt_v_uniform hGT hgt pk id m
  exact hadm.eval_run_congr hag

/-- Concrete combined adaptive marginal indistinguishability (`ε = 0`) for any query-admissible
resource predicate `Within` enforcing `pk + id • P.g₂ ≠ 0` on header queries. -/
theorem skMarginalOracle_indistinguishableWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype G₂] [Fintype GT]
    (P : Params q G₁ G₂ GT)
    (hG₂ : Fintype.card G₂ = q) (hGT : Fintype.card GT = q) (hgt : P.pair P.g₁ P.g₂ ≠ 0)
    {Resource : Type*}
    {Within : ℕ → Resource → ProbOracleComp (SKMarginalSpec q G₂ GT) Bool → Prop}
    (hWithin : ∀ n r adv, Within n r adv →
      adv.QueriesSatisfy (Sum.elim (fun ⟨pk, id, _⟩ => pk + id • P.g₂ ≠ 0)
        (fun _ => True))) :
    Game.IndistinguishableWithin
      (skMarginalOracleRealGame q P) (skMarginalOracleSimGame q G₂ GT) Within (fun _ _ => 0) := by
  intro n r adv hw
  rw [skMarginalOracleRealGame_eq_sim P hG₂ hGT hgt adv (hWithin n r adv hw) n]
  simp

/-! ### Quantitative wrong-identity and forbidden-identity decryption bounds (`ε = q⁻¹`) -/

/-- Accidental wrong-identity decryption game: `adv` receives `(mpk s, id)` and outputs a
candidate identity `id'`; it wins iff `id' ≠ id`, `s + id' ≠ 0`, and `extractKey s id'` decrypts
a fresh encryption of `m` under `(mpk s, id)`. -/
@[expose] noncomputable def skWrongIdDecryptGame {q : ℕ} [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (s id : ZMod q) (m : GT)
    (adv : G₂ × ZMod q → ProbComp (ZMod q)) (_n : ℕ) : Game :=
  (ProbComp.eval (adv (P.mpk s, id))).bind fun id' =>
    (PMF.uniformOfFintype (ZMod q)).map fun r =>
      decide (id' ≠ id ∧ s + id' ≠ 0 ∧
        P.decrypt (P.extractKey s id') (P.encrypt (P.mpk s) id r m) = m)

/-- **Quantitative wrong-identity decryption bound (`ε = q⁻¹`).** Over prime `q` with
`P.pair P.g₁ P.g₂ ≠ 0`, a mismatched key (`id' ≠ id`, `s + id' ≠ 0`) accidentally decrypts a
fresh ciphertext with probability at most `q⁻¹` (only at `r = 0`). -/
theorem skWrongIdDecrypt_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hgt : P.pair P.g₁ P.g₂ ≠ 0) (s id : ZMod q) (m : GT)
    {Resource : Type*} (Within : ℕ → Resource → (G₂ × ZMod q → ProbComp (ZMod q)) → Prop) :
    Game.SuccWithin
      (skWrongIdDecryptGame P s id m) Within (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro _ _ adv _
  rw [← Game.advantage_pure_false, skWrongIdDecryptGame,
    ← PMF.bind_const (ProbComp.eval (adv (P.mpk s, id))) (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun id' => ?_
  rw [← PMF.bind_pure_comp]
  refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ (PMF.pure false) fun r hr => ?_).trans
    (by simp [ZMod.card])
  by_cases hne : id' ≠ id
  · by_cases hs' : s + id' ≠ 0
    · simp [P.decrypt_extractKey_ne_of_ne hne hs' hr hgt m]
    · simp [hs']
  · simp [hne]

/-- **Forbidden-identity decryption collapse (`s + id = 0`, `ε = q⁻¹`).** At the forbidden
identity `s + id = 0` with `P.pair P.g₁ P.g₂ ≠ 0` and prime `q`, any candidate secret key `sk`
supplied by `adv` succeeds in decrypting a fresh ciphertext with probability at most `q⁻¹`. -/
theorem skForbiddenIdDecrypt_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [DecidableEq GT]
    (P : Params q G₁ G₂ GT) (hgt : P.pair P.g₁ P.g₂ ≠ 0) {s id : ZMod q}
    (hzero : s + id = 0) (m : GT)
    {Resource : Type*} (Within : ℕ → Resource → (G₂ × ZMod q → ProbComp G₁) → Prop) :
    Game.SuccWithin
      (fun adv _ => (ProbComp.eval (adv (P.mpk s, id))).bind fun sk =>
        (PMF.uniformOfFintype (ZMod q)).map fun r =>
          decide (P.decrypt sk (P.encrypt (P.mpk s) id r m) = m))
      Within (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro _ _ adv _
  rw [← Game.advantage_pure_false,
    ← PMF.bind_const (ProbComp.eval (adv (P.mpk s, id))) (PMF.pure false)]
  refine Game.advantage_bind_le_nnreal _ _ _ fun sk => ?_
  rw [← PMF.bind_pure_comp]
  refine (Game.advantage_bind_uniformOfFintype_of_ne_le 0 _ (PMF.pure false) fun r hr => ?_).trans
    (by simp [ZMod.card])
  have hdec := (P.decrypt_encrypt_of_add_eq_zero hzero sk r m).2
  have hne : m + r • P.pair P.g₁ P.g₂ ≠ m := by simpa using smul_ne_zero hr hgt
  simp [hdec, hne]

end Cslib.Crypto.SakaiKasaharaIBE
