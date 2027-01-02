/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedStealthAddr.Defs
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Negligible.Dyadic
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.NormNum.Prime

/-!
# Spend-Key Unforgeability Against View-Key Holders

This module proves the exact, tight `+1`-query reduction from faithful spend-key unforgeability of
salted dual-key stealth addresses against a view-key holder receiving `(a, v, B, R, P)` to the
discrete-log experiment `saltedStealthDLogExp` / `saltedStealthDLogGame` (which receives `B = b * g`
only and performs no oracle query itself):

* `spendToDLogOnline` / `spendToDLogAdversary` samples `(a, v, r)`, queries `h <- H(a, (v * r) * g)`
  in one extra oracle query, forms `P = B + h * g`, runs the spend-key adversary, and shifts its
  output by `-h`.
* Exact `BF-ROM` and `AI-ROM` equalities (`bfrom_saltedStealthSpend_eq_dlog`,
  `airom_saltedStealthSpend_eq_dlog`), per-adversary conditional bounds
  (`bfrom_saltedStealthSpend_of_dlog_le`, `airom_saltedStealthSpend_of_dlog_le`), and the
  asymptotic `Negligible` lift (`negligible_airom_saltedStealthSpend_of_dlog`), each hypothesizing
  directly on the reduced solver `spendToDLogOnline g B` / `spendToDLogAdversary g A` (which
  preserves advice `S` and lifts `T` queries to `T + 1` by `isQueryBounded_spendToDLogOnline` and
  `isQueryBounded_spendToDLogAdversary`).
* Zero-advice, zero-query unbounded winning witnesses (`unboundedStealthSpendAdversary`,
  `unboundedStealthDLogAdversary`) achieving exact probability `1` for every `Salt`, formally
  confirming that in the faithful model (where `P` is published), spend-key unforgeability is
  purely a computational property rather than an information-theoretic `T = 0` property.
* Non-vacuity witnesses showing that the constant-zero spend-key adversary yields exact discrete-log
  success probability `1 / |F|` under `spendToDLogOnline` / `spendToDLogAdversary` (concrete
  `1 / 17 < 1` bounds on `ZMod 17` and a `Negligible` prime-family instance).

**Scope disclosure (#25914):** The discrete-log reduction theorems relate `saltedStealthSpendGame`
to the proof-built target game `saltedStealthDLogGame` via `spendToDLogAdversary` for a
computationally unbounded `AIROMAdversary` without an adversary efficiency class or reduction
efficiency certificate. Standalone computational `DLog` security in `AI-ROM` remains open.
-/

namespace Cslib.Crypto.AIROM.SaltedStealthAddr

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Tight `+1`-Query Reduction to Discrete Log -/

section DLogReduction

variable {Salt F G : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G]

omit [DecidableEq Salt] [Fintype G] in
private theorem eval_saltedStealthSpendExp_eq_dlogExp (g : G)
    (H : SaltedStealthDomain Salt G → F) (B : SaltedStealthSpendOnline Salt F G) :
    ProbComp.eval ((saltedStealthSpendExp g B).run fun d => pure (H d)) =
      ProbComp.eval ((saltedStealthDLogExp g (spendToDLogOnline g B)).run fun d => pure (H d)) := by
  simp only [saltedStealthSpendExp, saltedStealthSpendLoop, saltedStealthDLogExp,
    spendToDLogOnline, run_bind, run_sample, run_query, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  have hshift (a : Salt) (v r : Fˣ) (b : F) :
      ((ProbComp.eval ((B ⟨a, (v : F), b • g, (r : F) • g,
          b • g + H (a, ((v : F) * (r : F)) • g) • g⟩).run fun d => pure (H d))).bind fun skP =>
        PMF.pure (decide (skP • g = b • g + H (a, ((v : F) * (r : F)) • g) • g))) =
      ((ProbComp.eval ((B ⟨a, (v : F), b • g, (r : F) • g,
          b • g + H (a, ((v : F) * (r : F)) • g) • g⟩).run fun d => pure (H d))).bind fun skP =>
        PMF.pure (decide ((skP - H (a, ((v : F) * (r : F)) • g)) • g = b • g))) :=
    congrArg _ (funext fun skP => congrArg PMF.pure (decide_eq_decide.mpr (by
      rw [sub_smul, sub_eq_iff_eq_add])))
  simp_rw [hshift, PMF.bind_bind, PMF.pure_bind]
  refine (congrArg (PMF.bind _) (funext fun a => PMF.bind_comm ..)).trans ?_
  exact PMF.bind_comm ..

/-- Exact `(P, T)`-to-`(P, T + 1)` `BF-ROM` equality between faithful spend-key unforgeability
and discrete log via `spendToDLogOnline`. -/
public theorem bfrom_saltedStealthSpend_eq_dlog {P : ℕ} (g : G)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    (B : SaltedStealthSpendOnline Salt F G) :
    Game.succProbability (bfromGame O (saltedStealthSpendExp g) B) =
      Game.succProbability (bfromGame O (saltedStealthDLogExp g) (spendToDLogOnline g B)) := by
  have heq : bfromGame O (saltedStealthSpendExp g) B =
      bfromGame O (saltedStealthDLogExp g) (spendToDLogOnline g B) := by
    simp only [bfromGame, evalAgainstOracle]
    exact congrArg (O.toPMF.bind ·) (funext fun H => eval_saltedStealthSpendExp_eq_dlogExp g H B)
  rw [heq]

/-- Conditional `BF-ROM` spend-key unforgeability bound from discrete log for the reduced solver
`spendToDLogOnline g B` (which lifts a `T`-query adversary to `T + 1` queries by
`isQueryBounded_spendToDLogOnline`). Intermediate reduction step (#25914). -/
public theorem bfrom_saltedStealthSpend_of_dlog_le {P : ℕ} (g : G)
    (O : BitFixingOracle (SaltedStealthDomain Salt G) F P)
    {B : SaltedStealthSpendOnline Salt F G} {ε : ℝ}
    (hdlog : (Game.succProbability
      (bfromGame O (saltedStealthDLogExp g) (spendToDLogOnline g B)) : ℝ) ≤ ε) :
    (Game.succProbability (bfromGame O (saltedStealthSpendExp g) B) : ℝ) ≤ ε := by
  rw [bfrom_saltedStealthSpend_eq_dlog]
  exact hdlog

/-- Exact `(S, T)`-to-`(S, T + 1)` `AI-ROM` equality between faithful spend-key unforgeability
and discrete log via `spendToDLogAdversary`. -/
public theorem airom_saltedStealthSpend_eq_dlog {S : ℕ} (g : G)
    (A : SaltedStealthSpendAdversary Salt F G S) :
    Game.succProbability (saltedStealthSpendGame g A) =
      Game.succProbability (saltedStealthDLogGame g (spendToDLogAdversary g A)) := by
  have heq : saltedStealthSpendGame g A = saltedStealthDLogGame g (spendToDLogAdversary g A) := by
    simp only [saltedStealthSpendGame, saltedStealthDLogGame, airomGame, spendToDLogAdversary]
    exact congrArg (PMF.bind (uniformOracle _ _)) (funext fun H =>
      eval_saltedStealthSpendExp_eq_dlogExp g H (A.online (A.preprocess H)))
  rw [heq]

/-- Conditional `AI-ROM` spend-key unforgeability bound from `saltedStealthDLogGame` for the
reduced solver `spendToDLogAdversary g A` (which preserves advice `S` and lifts `T` queries to
`T + 1` by `isQueryBounded_spendToDLogAdversary`). Intermediate reduction step (#25914). -/
public theorem airom_saltedStealthSpend_of_dlog_le {S : ℕ} (g : G)
    {A : SaltedStealthSpendAdversary Salt F G S} {ε : ℝ}
    (hdlog : (Game.succProbability
      (saltedStealthDLogGame g (spendToDLogAdversary g A)) : ℝ) ≤ ε) :
    (Game.succProbability (saltedStealthSpendGame g A) : ℝ) ≤ ε := by
  rw [airom_saltedStealthSpend_eq_dlog]
  exact hdlog

end DLogReduction

/-! ### Asymptotic `Negligible` Reduction to Discrete Log -/

section Asymptotic

variable {Salt F G : ℕ → Type}
  [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
  [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
  [∀ n, AddCommGroup (G n)] [∀ n, Fintype (G n)] [∀ n, DecidableEq (G n)]
  [∀ n, Module (F n) (G n)]

/-- Asymptotic `Negligible` reduction from faithful spend-key unforgeability to
`saltedStealthDLogGame` for the reduced solver family
`fun n => spendToDLogAdversary (g n) (A n)` (lifting `T n` queries to `T n + 1` by
`isQueryBounded_spendToDLogAdversary`). Intermediate reduction step (#25914). -/
public theorem negligible_airom_saltedStealthSpend_of_dlog {S : ℕ → ℕ}
    (g : ∀ n, G n) (A : ∀ n, SaltedStealthSpendAdversary (Salt n) (F n) (G n) (S n))
    (hdlog : Negligible fun n =>
      Game.succProbability (saltedStealthDLogGame (g n) (spendToDLogAdversary (g n) (A n)))) :
    Negligible fun n => Game.succProbability (saltedStealthSpendGame (g n) (A n)) := by
  have heq : (fun n => Game.succProbability (saltedStealthSpendGame (g n) (A n))) =
      fun n => Game.succProbability
        (saltedStealthDLogGame (g n) (spendToDLogAdversary (g n) (A n))) :=
    funext fun n => airom_saltedStealthSpend_eq_dlog (g n) (A n)
  rw [heq]
  exact hdlog

end Asymptotic

/-! ### Unbounded Zero-Advice, Zero-Query Winning Witnesses -/

section Witnesses

/-- Computationally unbounded `(S = 0, T = 0)` spend-key forger returning `dlog_g(P)` directly
from the published stealth address `c.stealthAddr`, succeeding with probability `1` for any `Salt`.
-/
public noncomputable def unboundedStealthSpendAdversary {Salt F G : Type}
    [Field F] [AddCommGroup G] [Module F G] (g : G) :
    SaltedStealthSpendAdversary Salt F G 0 where
  preprocess _ := Fin.elim0
  online _ c := pure (@Function.invFun F G ⟨0⟩ (fun k : F => k • g) c.stealthAddr)

/-- `unboundedStealthSpendAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unboundedStealthSpendAdversary {Salt F G : Type}
    [Field F] [AddCommGroup G] [Module F G] (g : G) :
    (unboundedStealthSpendAdversary (Salt := Salt) (F := F) g).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- Computationally unbounded `(S = 0, T = 0)` discrete-log solver returning `dlog_g(B)` directly,
succeeding with probability `1`. -/
public noncomputable def unboundedStealthDLogAdversary {Salt F G : Type}
    [Field F] [AddCommGroup G] [Module F G] (g : G) :
    SaltedStealthDLogAdversary Salt F G 0 where
  preprocess _ := Fin.elim0
  online _ spendPK := pure (@Function.invFun F G ⟨0⟩ (fun k : F => k • g) spendPK)

/-- `unboundedStealthDLogAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unboundedStealthDLogAdversary {Salt F G : Type}
    [Field F] [AddCommGroup G] [Module F G] (g : G) :
    (unboundedStealthDLogAdversary (Salt := Salt) (F := F) g).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

/-- In the faithful spend-key model (with `stealthAddr` published), an unbounded `(S = 0, T = 0)`
adversary forges with exact probability `1` regardless of salting. -/
public theorem succProbability_unboundedStealthSpendAdversary_eq_one {Salt F G : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G] (g : G) :
    Game.succProbability (saltedStealthSpendGame (Salt := Salt) (F := F) g
      (unboundedStealthSpendAdversary g)) = 1 := by
  have hinv (b h : F) :
      @Function.invFun F G ⟨0⟩ (fun k : F => k • g) (b • g + h • g) • g = b • g + h • g := by
    rw [← add_smul]
    exact @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) ((b + h) • g) ⟨b + h, rfl⟩
  have hgame : saltedStealthSpendGame (Salt := Salt) (F := F) g
      (unboundedStealthSpendAdversary g) = PMF.pure true := by
    simp only [saltedStealthSpendGame, airomGame, saltedStealthSpendExp, saltedStealthSpendLoop,
      unboundedStealthSpendAdversary, run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hinv, decide_true,
      PMF.bind_const]
  simp [hgame, Game.succProbability]

/-- An unbounded `(S = 0, T = 0)` adversary solves `saltedStealthDLogGame` with exact probability
`1`. -/
public theorem succProbability_unboundedStealthDLogAdversary_eq_one {Salt F G : Type}
    [Fintype Salt] [DecidableEq Salt]
    [Field F] [Fintype F]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module F G] (g : G) :
    Game.succProbability (saltedStealthDLogGame (Salt := Salt) (F := F) g
      (unboundedStealthDLogAdversary g)) = 1 := by
  have hinv (b : F) : @Function.invFun F G ⟨0⟩ (fun k : F => k • g) (b • g) • g = b • g :=
    @Function.invFun_eq F G ⟨0⟩ (fun k : F => k • g) (b • g) ⟨b, rfl⟩
  have hgame : saltedStealthDLogGame (Salt := Salt) (F := F) g
      (unboundedStealthDLogAdversary g) = PMF.pure true := by
    simp only [saltedStealthDLogGame, airomGame, saltedStealthDLogExp,
      unboundedStealthDLogAdversary, run_bind, run_sample, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, hinv, decide_true,
      PMF.bind_const]
  simp [hgame, Game.succProbability]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BS : SaltedStealthSpendOnline (BitString 4) (ZMod 17) (ZMod 17) :=
      fun c => pure c.stealthAddr
    Game.succProbability (bfromGame O (saltedStealthSpendExp (1 : ZMod 17)) BS) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  simp [bfromGame, evalAgainstOracle, saltedStealthSpendExp, saltedStealthSpendLoop,
    run_bind, run_sample, run_query, ProbComp.eval_bind, PMF.bind_const, Game.succProbability]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let BD : SaltedStealthDLogOnline (BitString 4) (ZMod 17) (ZMod 17) :=
      fun spendPK => pure spendPK
    Game.succProbability (bfromGame O (saltedStealthDLogExp (1 : ZMod 17)) BD) = 1 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O BD
  have hgame : bfromGame O (saltedStealthDLogExp (1 : ZMod 17)) BD = PMF.pure true := by
    simp only [bfromGame, evalAgainstOracle, saltedStealthDLogExp, BD, run_bind, run_sample,
      run_pure, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      smul_eq_mul, mul_one, decide_true, PMF.bind_const]
  simp [hgame, Game.succProbability]

private theorem eval_dlog_spendToDLog_const_zero_true {Salt F : Type}
    [Fintype Salt] [Nonempty Salt]
    [Field F] [Fintype F] [DecidableEq F]
    (H : SaltedStealthDomain Salt F → F) :
    (ProbComp.eval ((saltedStealthDLogExp (1 : F)
      (spendToDLogOnline (1 : F) fun _ => pure (0 : F))).run fun d => pure (H d))) true =
      (Fintype.card F : ENNReal)⁻¹ := by
  simp only [saltedStealthDLogExp, spendToDLogOnline, run_bind, run_sample, run_query, run_pure,
    pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    smul_eq_mul, mul_one, zero_sub]
  have hinner (x : F) :
      ((PMF.uniformOfFintype F).bind fun b => PMF.pure (decide (x = b))) true =
        (Fintype.card F : ENNReal)⁻¹ := by
    rw [PMF.bind_apply]
    simp [PMF.uniformOfFintype_apply, PMF.pure_apply]
  rw [PMF.bind_comm, PMF.bind_apply]
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let O : BitFixingOracle (SaltedStealthDomain (BitString 4) (ZMod 17)) (ZMod 17) 0 :=
      { fixed := ∅, card_le := by simp, vals := fun _ => 0 }
    let B : SaltedStealthSpendOnline (BitString 4) (ZMod 17) (ZMod 17) := fun _ => pure 0
    (Game.succProbability (bfromGame O (saltedStealthSpendExp (1 : ZMod 17)) B) : ℝ) ≤ 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro O B
  refine bfrom_saltedStealthSpend_of_dlog_le (1 : ZMod 17) O ?_
  rw [bfromGame, evalAgainstOracle, Game.coe_succProbability, PMF.bind_apply]
  simp only [B, eval_dlog_spendToDLog_const_zero_true, ZMod.card, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul, ENNReal.toReal_inv]
  norm_num

private example :
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    let A : SaltedStealthSpendAdversary (BitString 4) (ZMod 17) (ZMod 17) 0 :=
      { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure 0 }
    (Game.succProbability (saltedStealthSpendGame (1 : ZMod 17) A) : ℝ) ≤ 1 / 17 := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro A
  refine airom_saltedStealthSpend_of_dlog_le (1 : ZMod 17) ?_
  rw [saltedStealthDLogGame, airomGame, Game.coe_succProbability, PMF.bind_apply]
  simp only [A, spendToDLogAdversary, eval_dlog_spendToDLog_const_zero_true, ZMod.card,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_inv]
  norm_num

private example :
    ∃ (p : ℕ → ℕ) (_ : ∀ n, Fact (Nat.Prime (p n))),
      let A : ∀ n, SaltedStealthSpendAdversary Unit (ZMod (p n)) (ZMod (p n)) 0 :=
        fun _ => { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure 0 }
      Negligible fun n => Game.succProbability (saltedStealthSpendGame (1 : ZMod (p n)) (A n)) := by
  refine ⟨fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n)),
    fun n => ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩, ?_⟩
  let p : ℕ → ℕ := fun n => Classical.choose (Nat.exists_infinite_primes (2 ^ n))
  have : ∀ n, Fact (Nat.Prime (p n)) := fun n =>
    ⟨(Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).2⟩
  let A : ∀ n, SaltedStealthSpendAdversary Unit (ZMod (p n)) (ZMod (p n)) 0 :=
    fun _ => { preprocess := fun _ => Fin.elim0, online := fun _ _ => pure 0 }
  refine negligible_airom_saltedStealthSpend_of_dlog (fun n => (1 : ZMod (p n))) A ?_
  have heq : (fun n => Game.succProbability
      (saltedStealthDLogGame (1 : ZMod (p n)) (spendToDLogAdversary 1 (A n)))) =
      fun n => (p n : NNReal)⁻¹ := by
    funext n
    rw [Game.succProbability, saltedStealthDLogGame, airomGame, PMF.bind_apply]
    simp only [A, spendToDLogAdversary, eval_dlog_spendToDLog_const_zero_true, ZMod.card,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_natCast]
  rw [heq]
  exact negligible_of_le negligible_inv_two_pow fun n => by
    refine inv_anti₀ (by positivity) ?_
    exact_mod_cast (Classical.choose_spec (Nat.exists_infinite_primes (2 ^ n))).1

end Witnesses

end Cslib.Crypto.AIROM.SaltedStealthAddr
