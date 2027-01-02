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

Proves a zero-loss reduction from adaptive related-key PRF security (`eval delta x` returning
`(k + delta) * H (a, x)`) to single-key PRF security and standard DDH in the `(P, T)`-`BF-ROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.rkToSingle`: zero-loss related-key to single-key adapter.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_rkToSingle`: adds at most one random-oracle
  query per round.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_eq_single`: exact zero-loss `BF-ROM`
  advantage equality against `rkToSingle B`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfRk_le`: concrete `(P, T)`-`BF-ROM`
  related-key PRF bound from standard DDH.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

section RelatedKey

variable {q : ℕ} {Salt X G State : Type}

/-- Zero-loss adapter translating a related-key adversary (`eval delta x`) into a single-key PRF
adversary that queries `H (a, x)` and adds `delta * H (a, x)` to each single-key reply. -/
@[expose] public def rkToSingle [AddCommMonoid G] [Module (ZMod q) G]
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
public theorem isQueryBounded_rkToSingle [AddCommMonoid G] [Module (ZMod q) G] {T : ℕ}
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

private theorem eval_rkReal_aux [AddCommMonoid G] [Module (ZMod q) G]
    (a : Salt) (H : Salt × X → G) (k : ZMod q)
    (B : SaltedKhPrfRkOnline q Salt X G State) :
    ∀ (r : ℕ) (s : State) (δ : ZMod q) (x : X),
      ProbComp.eval ((saltedKhPrfRealLoop a k (rkToSingle B) r
        (some ((s, δ, x), k • H (a, x)))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfRkRealLoop a k B r
        (some (s, (k + δ) • H (a, x)))).run fun p => pure (H p))
  | 0, s, δ, x => by
    simp only [saltedKhPrfRealLoop, saltedKhPrfRkRealLoop, rkToSingle, run_bind, run_query,
      pure_bind, ProbComp.eval_bind, PMF.bind_bind, ← add_smul]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | r' + 1, s, δ, x => by
    simp only [saltedKhPrfRealLoop, saltedKhPrfRkRealLoop, rkToSingle, run_bind, run_query,
      pure_bind, ProbComp.eval_bind, PMF.bind_bind, ← add_smul]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => simp [run_pure]
    | eval δ' x' s' =>
      simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_rkReal_aux a H k B r' s' δ' x'

private theorem eval_rkIdeal_aux [AddCommMonoid G] [Module (ZMod q) G]
    (a : Salt) (H : Salt × X → G) (f : X → G)
    (B : SaltedKhPrfRkOnline q Salt X G State) :
    ∀ (r : ℕ) (s : State) (δ : ZMod q) (x : X),
      ProbComp.eval ((saltedKhPrfTableLoop a f (rkToSingle B) r
        (some ((s, δ, x), f x))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfRkIdealLoop a f B r
        (some (s, f x + δ • H (a, x)))).run fun p => pure (H p))
  | 0, s, δ, x => by
    simp only [saltedKhPrfTableLoop, saltedKhPrfRkIdealLoop, rkToSingle, run_bind, run_query,
      pure_bind, ProbComp.eval_bind, PMF.bind_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | r' + 1, s, δ, x => by
    simp only [saltedKhPrfTableLoop, saltedKhPrfRkIdealLoop, rkToSingle, run_bind, run_query,
      pure_bind, ProbComp.eval_bind, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => simp [run_pure]
    | eval δ' x' s' =>
      simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
      exact eval_rkIdeal_aux a H f B r' s' δ' x'

/-- Zero-loss `BF-ROM` reduction from related-key PRF to single-key PRF. -/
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
      refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun k => ?_))
      cases m with
      | zero =>
        simp only [saltedKhPrfRkRealLoop, saltedKhPrfRealLoop, rkToSingle, run_bind,
          ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
      | succ r' =>
        simp only [saltedKhPrfRkRealLoop, saltedKhPrfRealLoop, rkToSingle, run_bind,
          ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by
          cases resp with
          | guess _ => simp [run_pure]
          | eval δ x s =>
            simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
            exact (eval_rkReal_aux a H k B r' s δ x).symm))
  have hi : bfromGame O (saltedKhPrfRkIdealExperiment m) B =
      bfromGame O (saltedKhPrfIdealExperiment m) (rkToSingle B) :=
    congrArg (PMF.bind _) (funext fun H => by
      simp only [saltedKhPrfRkIdealExperiment, saltedKhPrfIdealExperiment, run_bind, run_sample,
        ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun f => ?_))
      cases m with
      | zero =>
        simp only [saltedKhPrfRkIdealLoop, saltedKhPrfTableLoop, rkToSingle, run_bind,
          ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
      | succ r' =>
        simp only [saltedKhPrfRkIdealLoop, saltedKhPrfTableLoop, rkToSingle, run_bind,
          ProbComp.eval_bind, PMF.bind_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by
          cases resp with
          | guess _ => simp [run_pure]
          | eval δ x s =>
            simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
            exact (eval_rkIdeal_aux a H f B r' s δ x).symm))
  rw [hr, hi]

/-- Concrete `(P, T)`-`BF-ROM` related-key PRF bound from standard DDH. -/
public theorem bfrom_saltedKhPrfRk_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfRkOnline q Salt X G State) :
    (Game.advantage (bfromGame O (saltedKhPrfRkRealExperiment m) B)
      (bfromGame O (saltedKhPrfRkIdealExperiment m) B) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) *
          (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (rkToSingle B))
            (saltedKhPrfDDHRandGame (q := q) g m O (rkToSingle B)) : ℝ) := by
  rw [bfrom_saltedKhPrfRk_eq_single]
  exact bfrom_saltedKhPrf_le hg O (rkToSingle B)

end RelatedKey

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
