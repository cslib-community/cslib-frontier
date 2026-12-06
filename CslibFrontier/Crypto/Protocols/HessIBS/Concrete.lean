/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HessIBS
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Languages.Probabilistic.Oracle.Run

/-!
# Concrete security bounds and nonce-reuse attack for Hess IBS

This module packages the finite-`PMF` commitment uniformity and nonce-reuse key extraction of
`CslibFrontier.Crypto.Protocols.HessIBS` in the concrete `Cslib.Crypto.Game.IndistinguishableWithin`
and `Cslib.Crypto.Game.SuccWithin` interface.

## Main definitions

* `Cslib.Crypto.Protocols.HessIBS.HessCommitSpec`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleReal`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleSimGame`: adaptive commitment-oracle uniformity
  experiments.
* `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame`: adaptive fixed-nonce signing forgery
  experiment.
* `Cslib.Crypto.Protocols.HessIBS.hessNonceReuseForger`: explicit `2`-query nonce-reuse key
  recovery and universal forger.

## Main results

* `Cslib.Crypto.Protocols.HessIBS.hessCommitOracleRealGame_eq_sim`,
  `Cslib.Crypto.Protocols.HessIBS.hessCommitOracle_indistinguishableWithin`: exact (`ε = 0`)
  indistinguishability across arbitrary adaptive queries to `P.commit` vs uniform `GT` over any
  `(Resource, Within)`.
* `Cslib.Crypto.Protocols.HessIBS.isQueryBounded_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.queriesSatisfy_hessNonceReuseForger`,
  `Cslib.Crypto.Protocols.HessIBS.hessFixedNonceForgeGame_forger_eq_pure_true`,
  `Cslib.Crypto.Protocols.HessIBS.not_hessFixedNonceForge_succWithin`: `2`-query fresh-message
  forgery with probability `1` under fixed nonce `k`.
-/

public section

namespace Cslib.Crypto.Protocols.HessIBS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Game
open scoped NNReal

/-! ### Adaptive commitment-oracle uniformity -/

/-- Oracle specification for querying Hess IBS nonce commitments in `GT`. -/
abbrev HessCommitSpec (GT : Type) : OracleSpec Unit := fun _ => GT

/-- Real commitment oracle sampling `k ← ZMod q` uniformly and returning `P.commit k`. -/
@[expose] noncomputable def hessCommitOracleReal (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) : Unit → ProbComp GT :=
  fun _ => do
    let k ← ProbComp.uniform (ZMod q)
    return P.commit k

/-- Adaptive real commitment-oracle experiment for adversary `adv`. -/
@[expose] noncomputable def hessCommitOracleRealGame (q : ℕ) [NeZero q] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT)
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv (hessCommitOracleReal q P))

/-- Adaptive ideal commitment-oracle experiment for adversary `adv`. -/
@[expose] noncomputable def hessCommitOracleSimGame (GT : Type) [Fintype GT] [Nonempty GT]
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (_n : ℕ) : Game :=
  ProbComp.eval (ProbOracleComp.run adv fun _ => ProbComp.uniform GT)

/-- Over prime `q` with `|GT| = q` and `P.pair P.p₁ P.g₂ ≠ 0`, every adaptive commitment-oracle
program induces the exact same `Game` distribution under real commitments and uniform `GT`. -/
theorem hessCommitOracleRealGame_eq_sim {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype GT] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card GT = q) (hgen : P.pair P.p₁ P.g₂ ≠ 0)
    (adv : ProbOracleComp (HessCommitSpec GT) Bool) (n : ℕ) :
    hessCommitOracleRealGame q P adv n = hessCommitOracleSimGame GT adv n := by
  have heval : ∀ u : Unit,
      ProbComp.eval (hessCommitOracleReal q P u) = ProbComp.eval (ProbComp.uniform GT) := by
    intro _
    simpa [hessCommitOracleReal, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.monad_map_eq_map] using
      P.map_commit_uniform hcard hgen
  simp only [hessCommitOracleRealGame, hessCommitOracleSimGame, ProbOracleComp.eval_run, heval]

/-- Concrete adaptive commitment-oracle indistinguishability (`ε = 0`) over any `(Resource,
Within)` under prime `q`, `|GT| = q`, and `P.pair P.p₁ P.g₂ ≠ 0`. -/
theorem hessCommitOracle_indistinguishableWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    [Fintype GT] (P : Params q G₁ G₂ GT)
    (hcard : Fintype.card GT = q) (hgen : P.pair P.p₁ P.g₂ ≠ 0)
    {Resource : Type*}
    (Within : ℕ → Resource → ProbOracleComp (HessCommitSpec GT) Bool → Prop) :
    Game.IndistinguishableWithin
      (hessCommitOracleRealGame q P) (hessCommitOracleSimGame GT) Within (fun _ _ => 0) := by
  intro n _ adv _
  rw [hessCommitOracleRealGame_eq_sim P hcard hgen adv n]
  simp

/-! ### Two-query adaptive nonce-reuse universal forgery attack -/

/-- Adaptive fixed-nonce signing forgery game: answers each signing query `m` under secret key
`s • qid` using fixed nonce `k`, and accepts iff the output signature verifies on `target`. -/
@[expose] noncomputable def hessFixedNonceForgeGame {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (s : ZMod q) (qid : G₁) (target : M) (k : ZMod q)
    (adv : ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q)) (_n : ℕ) : Game :=
  (ProbComp.eval (ProbOracleComp.run adv fun m => pure (P.sign H (s • qid) m k))).map
    fun sig => decide (P.Verify H (P.mpk s) qid target sig)

/-- Explicit 2-query adaptive nonce-reuse forger: queries `m₁` and `m₂`, extracts `sk` via
`HessIBS.extractKey`, and signs `target` using fresh scalar `k₃`. -/
@[expose] def hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (m₁ m₂ target : M) (k₃ : ZMod q) :
    ProbOracleComp (fun _ : M => Signature G₁ q) (Signature G₁ q) := do
  let sig₁ ← ProbOracleComp.query (spec := fun _ : M => Signature G₁ q) m₁
  let sig₂ ← ProbOracleComp.query (spec := fun _ : M => Signature G₁ q) m₂
  let sk := extractKey sig₁ sig₂
  return P.sign H sk target k₃

/-- `hessNonceReuseForger` makes at most `2` signing-oracle queries on every path. -/
theorem isQueryBounded_hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (m₁ m₂ target : M) (k₃ : ZMod q) :
    (hessNonceReuseForger P H m₁ m₂ target k₃).IsQueryBounded 2 := by
  simpa [hessNonceReuseForger] using
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => Signature G₁ q) m₁).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : M => Signature G₁ q) m₂).bind fun _ =>
        IsCostBounded.pure _ 0

/-- `hessNonceReuseForger` never queries the challenge message `target` when `m₁ ≠ target` and
`m₂ ≠ target`. -/
theorem queriesSatisfy_hessNonceReuseForger {q : ℕ} {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target) (k₃ : ZMod q) :
    (hessNonceReuseForger P H m₁ m₂ target k₃).QueriesSatisfy (· ≠ target) := by
  simpa [hessNonceReuseForger, ProbOracleComp.QueriesSatisfy] using
    (ProbOracleComp.QueriesSatisfy.query
      (spec := fun _ : M => Signature G₁ q) (p := (· ≠ target)) hm₁).bind fun _ =>
      (ProbOracleComp.QueriesSatisfy.query
        (spec := fun _ : M => Signature G₁ q) (p := (· ≠ target)) hm₂).bind fun _ =>
        OracleComp.QueriesSatisfy.pure _

/-- Under prime `q` and distinct challenge hashes `v₁ ≠ v₂`, `hessNonceReuseForger` wins the
fixed-nonce forgery game with exact probability `1`. -/
theorem hessFixedNonceForgeGame_forger_eq_pure_true {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (s : ZMod q) (qid : G₁) (m₁ m₂ target : M) (k k₃ : ZMod q) (n : ℕ)
    (hv : (P.sign H (s • qid) m₁ k).v ≠ (P.sign H (s • qid) m₂ k).v) :
    hessFixedNonceForgeGame P H s qid target k
      (hessNonceReuseForger P H m₁ m₂ target k₃) n = PMF.pure true := by
  have hsk : extractKey (P.sign H (s • qid) m₁ k) (P.sign H (s • qid) m₂ k) = s • qid :=
    P.extractKey_of_nonce_reuse H (s • qid) m₁ m₂ k hv
  have hver : P.Verify H (P.mpk s) qid target
      (P.sign H (extractKey (P.sign H (s • qid) m₁ k) (P.sign H (s • qid) m₂ k)) target k₃) := by
    rw [hsk]
    exact P.verify_sign H s qid target k₃
  simp [hessFixedNonceForgeGame, hessNonceReuseForger, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbComp.eval_pure, hver]

/-- **Nonce-reuse universal forgery attack.** For any query-bounded fresh-message EUF class
allowing at least `2` signing queries (`2 ≤ qBound n r`) and any error bound `ε n r < 1`,
Hess IBS with fixed nonce `k` fails concrete `Game.SuccWithin` unforgeability whenever two
non-target messages yield distinct challenges. -/
theorem not_hessFixedNonceForge_succWithin {q : ℕ} [Fact q.Prime] {G₁ G₂ GT M : Type}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT]
    (P : Params q G₁ G₂ GT) (H : M → GT → ZMod q)
    (s : ZMod q) (qid : G₁) {m₁ m₂ target : M} (hm₁ : m₁ ≠ target) (hm₂ : m₂ ≠ target)
    (k : ZMod q)
    (hv : (P.sign H (s • qid) m₁ k).v ≠ (P.sign H (s • qid) m₂ k).v)
    {Resource : Type*} (qBound : ℕ → Resource → ℕ)
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {r : Resource}
    (hq2 : 2 ≤ qBound n r) (hlt : ε n r < 1) :
    ¬ Game.SuccWithin
      (hessFixedNonceForgeGame P H s qid target k)
      (fun n r adv => adv.IsQueryBounded (qBound n r) ∧ adv.QueriesSatisfy (· ≠ target))
      ε := by
  intro hsucc
  have hadm : (hessNonceReuseForger P H m₁ m₂ target 0).IsQueryBounded (qBound n r) ∧
      (hessNonceReuseForger P H m₁ m₂ target 0).QueriesSatisfy (· ≠ target) :=
    ⟨(isQueryBounded_hessNonceReuseForger P H m₁ m₂ target 0).mono hq2,
      queriesSatisfy_hessNonceReuseForger P H hm₁ hm₂ 0⟩
  have hb := hsucc n r (hessNonceReuseForger P H m₁ m₂ target 0) hadm
  rw [hessFixedNonceForgeGame_forger_eq_pure_true P H s qid m₁ m₂ target k 0 n hv] at hb
  simp only [Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one] at hb
  exact not_le_of_gt hlt hb

end Cslib.Crypto.Protocols.HessIBS
