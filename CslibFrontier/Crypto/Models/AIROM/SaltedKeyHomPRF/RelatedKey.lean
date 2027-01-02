/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH

/-!
# Zero-Loss Related-Key `BF-ROM` Reduction for Salted Key-Homomorphic PRFs

Proves a reduction with zero advantage loss (adding 1 random-oracle query per round) from adaptive
related-key PRF security (`eval delta x` returning `(k + delta) * H (a, x)`) to single-key PRF
security and `saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame` in the `(P, T)`-`BF-ROM`.

**Model note:** The ideal related-key oracle returns the homomorphically shifted value
`f x + delta * H (a, x)` (reflecting the unavoidable key homomorphism of `saltedKhPrf`), rather than
independent random functions per key offset `k + delta` as in the Bellare-Kohno RKA-PRF ideal
model.

**Scope disclosure (intermediate reduction step, issue `#25914`):** `bfrom_saltedKhPrfRk_le`
conditions directly on the proof-built `BF-ROM` DDH target games for `rkToSingle` without an
adversary efficiency class or reduction efficiency certificate (tracked in `#25914`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.rkToSingle`: zero-advantage-loss related-key to single-key
  adapter.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_rkToSingle`: adds at most one random-oracle
  query per round.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_eq_single`: exact equality between
  related-key advantage of `B` and single-key advantage of `rkToSingle B`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_le`: concrete `(P, T)`-`BF-ROM`
  related-key PRF bound conditioned on `saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame` for
  `rkToSingle`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Probability Cslib.ProbOracleComp

section RelatedKey

variable {q : ℕ} {Salt X G State : Type}

/-- Zero-advantage-loss adapter translating a related-key adversary (`eval delta x`) into a
single-key PRF adversary that queries `H (a, x)` and adds `delta * H (a, x)` to each single-key
reply. -/
@[expose] public def rkToSingle [Add G] [SMul (ZMod q) G]
    (B : SaltedKhPrfRkOnline q Salt X G State) :
    SaltedKhPrfOnline Salt X G (State × ZMod q × X)
  | (a, none) => B (a, none) >>= fun
    | .guess b => pure (.guess b)
    | .eval δ x st => pure (.eval x (st, δ, x))
  | (a, some ((st, δ, x), y)) => do
    let h ← ProbOracleComp.query (a, x)
    B (a, some (st, y + δ • h)) >>= fun
      | .guess b => pure (.guess b)
      | .eval δ' x' st' => pure (.eval x' (st', δ', x'))

/-- `rkToSingle B` adds at most one random-oracle query per round. -/
public theorem isQueryBounded_rkToSingle [Add G] [SMul (ZMod q) G] {T : ℕ}
    {B : SaltedKhPrfRkOnline q Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (rkToSingle B c).IsQueryBounded (T + 1)
  | (a, none) => by
    unfold rkToSingle
    refine ((hB (a, none)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | (a, some ((st, δ, x), y)) => by
    unfold rkToSingle
    have hcont (h : G) : (B (a, some (st, y + δ • h)) >>= fun
        | SaltedKhPrfRkAction.guess b => pure (SaltedKhPrfAction.guess b)
        | SaltedKhPrfRkAction.eval δ' x' st' =>
          pure (SaltedKhPrfAction.eval x' (st', δ', x'))).IsQueryBounded T := by
      refine ((hB (a, some (st, y + δ • h))).bind (m := 0) fun resp => ?_).mono (by omega)
      cases resp <;> exact .pure _ 0
    exact ((IsQueryBounded.query (a, x)).bind hcont).mono (by omega)

private theorem eval_rkLoop_aux [AddCommMonoid G] [Module (ZMod q) G] (isReal : Bool)
    (a : Salt) (H : Salt × X → G) (k : ZMod q) (f : X → G)
    (B : SaltedKhPrfRkOnline q Salt X G State) :
    ∀ (r : ℕ) (s : State) (δ : ZMod q) (x : X),
      ProbComp.eval (((if isReal then saltedKhPrfRealLoop a k (rkToSingle B) r
        (some ((s, δ, x), k • H (a, x)))
      else saltedKhPrfTableLoop a f (rkToSingle B) r
        (some ((s, δ, x), f x)))).run fun p => pure (H p)) =
      ProbComp.eval (((if isReal then saltedKhPrfRkRealLoop a k B r
        (some (s, (k + δ) • H (a, x)))
      else saltedKhPrfRkIdealLoop a f B r
        (some (s, f x + δ • H (a, x))))).run fun p => pure (H p))
  | 0, s, δ, x => by
    cases isReal <;>
      simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfRealLoop, saltedKhPrfTableLoop,
        saltedKhPrfRkRealLoop, saltedKhPrfRkIdealLoop, rkToSingle, run_bind, run_query,
        pure_bind, ProbComp.eval_bind, PMF.bind_bind, ← add_smul] <;>
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | r' + 1, s, δ, x => by
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop, saltedKhPrfRkIdealLoop,
        rkToSingle, run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.bind_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | guess _ => simp [run_pure]
      | eval δ' x' s' =>
        simpa only [Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind,
          run_bind, run_query, ProbComp.eval_bind] using eval_rkLoop_aux false a H k f B r' s' δ' x'
    · simp only [↓reduceIte, saltedKhPrfRealLoop, saltedKhPrfRkRealLoop,
        rkToSingle, run_bind, run_query, pure_bind, ProbComp.eval_bind, PMF.bind_bind, ← add_smul]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | guess _ => simp [run_pure]
      | eval δ' x' s' =>
        simpa only [↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind,
          run_bind, run_query, ProbComp.eval_bind] using eval_rkLoop_aux true a H k f B r' s' δ' x'

private theorem eval_rk_none_eq [AddCommMonoid G] [Module (ZMod q) G] (isReal : Bool)
    (a : Salt) (H : Salt × X → G) (k : ZMod q) (f : X → G) (m : ℕ)
    (B : SaltedKhPrfRkOnline q Salt X G State) :
    ProbComp.eval (((if isReal then saltedKhPrfRkRealLoop a k B m none
      else saltedKhPrfRkIdealLoop a f B m none)).run fun p => pure (H p)) =
    ProbComp.eval (((if isReal then saltedKhPrfRealLoop a k (rkToSingle B) m none
      else saltedKhPrfTableLoop a f (rkToSingle B) m none)).run fun p => pure (H p)) := by
  cases m with
  | zero =>
    cases isReal <;>
      simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfRkRealLoop, saltedKhPrfRkIdealLoop,
        saltedKhPrfRealLoop, saltedKhPrfTableLoop, rkToSingle, run_bind,
        ProbComp.eval_bind, PMF.bind_bind] <;>
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | succ r' =>
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfRkIdealLoop, saltedKhPrfTableLoop,
        rkToSingle, run_bind, ProbComp.eval_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by
        cases resp with
        | guess _ => simp [run_pure]
        | eval δ x s =>
          simpa only [Bool.false_eq_true, ↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind,
            run_bind, run_query, ProbComp.eval_bind] using
            (eval_rkLoop_aux false a H k f B r' s δ x).symm)
    · simp only [↓reduceIte, saltedKhPrfRkRealLoop, saltedKhPrfRealLoop,
        rkToSingle, run_bind, ProbComp.eval_bind, PMF.bind_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by
        cases resp with
        | guess _ => simp [run_pure]
        | eval δ x s =>
          simpa only [↓reduceIte, run_pure, ProbComp.eval_pure, PMF.pure_bind,
            run_bind, run_query, ProbComp.eval_bind] using
            (eval_rkLoop_aux true a H k f B r' s δ x).symm)

/-- Exact zero-advantage-loss reduction equality: the related-key advantage of `B` (against the
homomorphically shifted ideal oracle `f x + delta * H (a, x)`) equals the single-key advantage of
`rkToSingle B`. -/
public theorem bfrom_saltedKhPrfRk_eq_single [AddCommMonoid G] [Module (ZMod q) G]
    [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] {P m : ℕ}
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfRkOnline q Salt X G State) :
    Game.advantage (bfromGame O (saltedKhPrfRkRealExperiment m) B)
      (bfromGame O (saltedKhPrfRkIdealExperiment m) B) =
    Game.advantage (bfromGame O (saltedKhPrfRealExperiment (q := q) m) (rkToSingle B))
      (bfromGame O (saltedKhPrfIdealExperiment m) (rkToSingle B)) := by
  have hr : bfromGame O (saltedKhPrfRkRealExperiment m) B =
      bfromGame O (saltedKhPrfRealExperiment (q := q) m) (rkToSingle B) :=
    congrArg (PMF.bind _) (funext fun H => by
      simp only [saltedKhPrfRkRealExperiment, saltedKhPrfRealExperiment, run_bind, run_sample,
        ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k =>
        eval_rk_none_eq true a H k (fun _ => Classical.arbitrary G) m B)))
  have hi : bfromGame O (saltedKhPrfRkIdealExperiment m) B =
      bfromGame O (saltedKhPrfIdealExperiment m) (rkToSingle B) :=
    congrArg (PMF.bind _) (funext fun H => by
      simp only [saltedKhPrfRkIdealExperiment, saltedKhPrfIdealExperiment, run_bind, run_sample,
        ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun f =>
        eval_rk_none_eq false a H 0 f m B)))
  rw [hr, hi]

/-- Intermediate reduction step (`#25914`): concrete `(P, T)`-`BF-ROM` related-key PRF bound
(against the homomorphically shifted ideal oracle `f x + delta * H (a, x)`) conditioned on
`saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame` for `rkToSingle`. -/
public theorem bfrom_saltedKhPrfRk_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfRkOnline q Salt X G State)
    {eps_ddh : ℝ}
    (hDDH : (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (rkToSingle B))
      (saltedKhPrfDDHRandGame (q := q) g m O (rkToSingle B)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (bfromGame O (saltedKhPrfRkRealExperiment m) B)
      (bfromGame O (saltedKhPrfRkIdealExperiment m) B) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh := by
  rw [bfrom_saltedKhPrfRk_eq_single]
  exact (bfrom_saltedKhPrf_le hg O (rkToSingle B)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hDDH
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))))

end RelatedKey

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
