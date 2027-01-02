/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared-Salt Multi-Key Hybrid `BF-ROM` Reduction for Salted Key-Homomorphic PRFs

Proves a factor-`nKeys` hybrid reduction from shared-salt `nKeys`-key PRF security to single-key
PRF security and standard DDH in the `(P, T)`-`BF-ROM`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.mkToSingleStep`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.mkToSingle`: hybrid adapter embedding a single-key PRF
  challenge at key index `j`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_mkToSingle`: `(m + 1) * T + m` queries per
  round.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfMk_le`: concrete factor-`nKeys`
  shared-salt multi-key hybrid `BF-ROM` bound reducing directly to standard DDH.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section MultiKey

variable {q nKeys : ℕ} {Salt X G State : Type}

/-- Hybrid adapter embedding a single-key PRF challenge at key index `j` into an `nKeys`-key
shared-salt adversary, answering keys `i < j` with `f i` and keys `i > j` with
`k i * H (a, x)`. -/
@[expose] public def mkToSingleStep [SMul (ZMod q) G] (j : ℕ) (k : Fin nKeys → ZMod q)
    (f : Fin nKeys → X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) :
    ℕ → Option (State × G) →
      ProbOracleComp (fun _ : Salt × X => G) (SaltedKhPrfAction X (ℕ × State))
  | 0, st => B (a, st) >>= fun
    | .guess b => pure (.guess b)
    | .eval _ _ _ => pure (.guess false)
  | rem' + 1, st => B (a, st) >>= fun
    | .guess b => pure (.guess b)
    | .eval i x st' =>
      if i.val < j then mkToSingleStep j k f B a rem' (some (st', f i x))
      else if i.val = j then pure (.eval x (rem', st'))
      else do
        let h ← ProbOracleComp.query (a, x)
        mkToSingleStep j k f B a rem' (some (st', k i • h))

/-- Online single-key adversary produced by `mkToSingleStep`, clamping `rem` to `m`. -/
@[expose] public def mkToSingle [SMul (ZMod q) G] (m j : ℕ) (k : Fin nKeys → ZMod q)
    (f : Fin nKeys → X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    SaltedKhPrfOnline Salt X G (ℕ × State)
  | (a, none) => mkToSingleStep j k f B a m none
  | (a, some ((rem, st), y)) => mkToSingleStep j k f B a (min m rem) (some (st, y))

private theorem isQueryBounded_mkToSingleStep [SMul (ZMod q) G] {T : ℕ} (j : ℕ)
    (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    {B : SaltedKhPrfMkOnline nKeys Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    ∀ (r : ℕ) (st : Option (State × G)),
      (mkToSingleStep j k f B a r st).IsQueryBounded ((r + 1) * T + r)
  | 0, st => by
    unfold mkToSingleStep
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | r' + 1, st => by
    unfold mkToSingleStep
    have hsum : T + (1 + ((r' + 1) * T + r')) = (r' + 2) * T + (r' + 1) := by ring
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono hsum.le
    cases resp with
    | guess _ => exact .pure _ _
    | eval i x st' =>
      by_cases hlt : i.val < j
      · simp only [hlt, ↓reduceIte]
        exact (isQueryBounded_mkToSingleStep j k f hB a r' (some (st', f i x))).mono (by omega)
      · by_cases heq : i.val = j
        · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
          exact .pure _ _
        · simp only [hlt, heq, ↓reduceIte]
          exact (IsQueryBounded.query (a, x)).bind fun h =>
            isQueryBounded_mkToSingleStep j k f hB a r' (some (st', k i • h))

/-- Query bound for `mkToSingle`: `(m + 1) * T + m` queries per round. -/
public theorem isQueryBounded_mkToSingle [SMul (ZMod q) G] {m j T : ℕ} (k : Fin nKeys → ZMod q)
    (f : Fin nKeys → X → G) {B : SaltedKhPrfMkOnline nKeys Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (mkToSingle m j k f B c).IsQueryBounded ((m + 1) * T + m)
  | (a, none) => isQueryBounded_mkToSingleStep j k f hB a m none
  | (a, some ((rem, st), y)) =>
    (isQueryBounded_mkToSingleStep j k f hB a (min m rem) (some (st, y))).mono
      (Nat.add_le_add (Nat.mul_le_mul_right T (Nat.succ_le_succ (Nat.min_le_left m rem)))
        (Nat.min_le_left m rem))

private theorem mkToSingleStep_congr_at [SMul (ZMod q) G] (j : ℕ) (hj : j < nKeys)
    (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G) (kv : ZMod q) (fv : X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) :
    ∀ (r : ℕ) (st : Option (State × G)),
      mkToSingleStep j (Function.update k ⟨j, hj⟩ kv) (Function.update f ⟨j, hj⟩ fv) B a r st =
        mkToSingleStep j k f B a r st
  | 0, _ => rfl
  | r' + 1, st => by
    unfold mkToSingleStep
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      by_cases hlt : i.val < j
      · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        simp only [hlt, ↓reduceIte, Function.update_of_ne hne]
        exact mkToSingleStep_congr_at j hj k f kv fv B a r' (some (s', f i x))
      · by_cases heq : i.val = j
        · simp only [heq, Nat.lt_irrefl, ↓reduceIte]
        · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
          simp only [hlt, heq, ↓reduceIte, Function.update_of_ne hne]
          exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun h =>
            mkToSingleStep_congr_at j hj k f kv fv B a r' (some (s', k i • h)))

private theorem eval_mkStep_eq_hybrid [SMul (ZMod q) G] (m j : ℕ) (hj : j < nKeys) (isReal : Bool)
    (a : Salt) (H : Salt × X → G) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (rem' : ℕ)
    (ihLoop : ∀ r'', r'' ≤ rem' → ∀ s'',
      ProbComp.eval ((if isReal then
        saltedKhPrfRealLoop a (k ⟨j, hj⟩) (mkToSingle m j k f B) rem'
          (some ((r'', s''.1), s''.2))
      else
        saltedKhPrfTableLoop a (f ⟨j, hj⟩) (mkToSingle m j k f B) rem'
          (some ((r'', s''.1), s''.2))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a k f B r''
        (some s'')).run fun p => pure (H p))) :
    ∀ (r' : ℕ), r' ≤ rem' + 1 → ∀ (s' : Option (State × G)),
      ProbComp.eval ((do
        match ← mkToSingleStep j k f B a r' s' with
        | .guess b => pure b
        | .eval x st' =>
          if isReal then do
            let h ← ProbOracleComp.query (a, x)
            saltedKhPrfRealLoop a (k ⟨j, hj⟩) (mkToSingle m j k f B) rem'
              (some (st', k ⟨j, hj⟩ • h))
          else
            saltedKhPrfTableLoop a (f ⟨j, hj⟩) (mkToSingle m j k f B) rem'
              (some (st', f ⟨j, hj⟩ x))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a k f B r' s').run
        fun p => pure (H p)) := by
  intro r'
  induction r' with
  | zero =>
    intro _ s'
    simp only [mkToSingleStep, saltedKhPrfMkHybridLoop, bind_assoc, run_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp <;> simp [run_pure]
  | succ r'' ih =>
    intro hrr s'
    rw [mkToSingleStep, saltedKhPrfMkHybridLoop, bind_assoc, run_bind, run_bind,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => simp [run_pure]
    | eval i x s'' =>
      by_cases hlt : i.val < j
      · have hlt' : i.val < if isReal then j else j + 1 := by
          cases isReal <;> simp [hlt, Nat.lt_succ_of_lt hlt]
        simp only [hlt, hlt', ↓reduceIte]
        exact ih (by omega) (some (s'', f i x))
      · by_cases heq : i.val = j
        · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
          subst hfin
          cases isReal
          · simp only [Bool.false_eq_true, ↓reduceIte, hlt, Nat.lt_succ_self, pure_bind]
            simpa using ihLoop r'' (by omega) (s'', f ⟨j, hj⟩ x)
          · simp only [↓reduceIte, hlt, pure_bind, run_bind, run_query]
            simpa using ihLoop r'' (by omega) (s'', k ⟨j, hj⟩ • H (a, x))
        · have hnot' : ¬ i.val < if isReal then j else j + 1 := by
            cases isReal <;> simp <;> omega
          simp only [hlt, heq, hnot', ↓reduceIte]
          rw [bind_assoc, run_bind, ProbComp.eval_bind, run_query,
            ProbComp.eval_pure, PMF.pure_bind]
          exact ih (by omega) (some (s'', k i • H (a, x)))

private theorem eval_mkRealLoop_some [SMul (ZMod q) G] (m j : ℕ) (hj : j < nKeys)
    (a : Salt) (H : Salt × X → G) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ∀ (rem r : ℕ), r ≤ rem → rem ≤ m → ∀ (p : State × G),
      ProbComp.eval ((saltedKhPrfRealLoop a (k ⟨j, hj⟩) (mkToSingle m j k f B) rem
        (some ((r, p.1), p.2))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B r (some p)).run fun p => pure (H p))
  | 0, r, hr, _, p => by
    obtain rfl : r = 0 := by omega
    simp only [saltedKhPrfRealLoop, saltedKhPrfMkHybridLoop, mkToSingle, mkToSingleStep,
      Nat.min_zero, bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | rem' + 1, r, hr, hrem, p => by
    rw [saltedKhPrfRealLoop, mkToSingle, Nat.min_eq_right (le_trans hr hrem)]
    refine Eq.trans ?_ (by
      simpa only [↓reduceIte, Prod.mk.eta] using eval_mkStep_eq_hybrid m j hj true a H k f B rem'
        (fun r'' hr'' s'' => by
          simpa only [↓reduceIte, Prod.mk.eta] using
            eval_mkRealLoop_some m j hj a H k f B rem' r'' hr'' (by omega) s'')
        r hr (some p))
    exact congrArg (fun fn => ProbComp.eval ((mkToSingleStep j k f B a r (some p) >>= fn).run
      fun q => pure (H q))) (funext fun resp => by cases resp <;> rfl)

private theorem eval_mkIdealLoop_some [SMul (ZMod q) G] (m j : ℕ) (hj : j < nKeys)
    (a : Salt) (H : Salt × X → G) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ∀ (rem r : ℕ), r ≤ rem → rem ≤ m → ∀ (p : State × G),
      ProbComp.eval ((saltedKhPrfTableLoop a (f ⟨j, hj⟩) (mkToSingle m j k f B) rem
        (some ((r, p.1), p.2))).run fun p => pure (H p)) =
      ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k f B r (some p)).run
        fun p => pure (H p))
  | 0, r, hr, _, p => by
    obtain rfl : r = 0 := by omega
    simp only [saltedKhPrfTableLoop, saltedKhPrfMkHybridLoop, mkToSingle, mkToSingleStep,
      Nat.min_zero, bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | rem' + 1, r, hr, hrem, p => by
    rw [saltedKhPrfTableLoop, mkToSingle, Nat.min_eq_right (le_trans hr hrem)]
    refine Eq.trans ?_ (by
      simpa only [Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] using
        eval_mkStep_eq_hybrid m j hj false a H k f B rem'
        (fun r'' hr'' s'' => by
          simpa only [Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] using
            eval_mkIdealLoop_some m j hj a H k f B rem' r'' hr'' (by omega) s'')
        r hr (some p))
    exact congrArg (fun fn => ProbComp.eval ((mkToSingleStep j k f B a r (some p) >>= fn).run
      fun q => pure (H q))) (funext fun resp => by cases resp <;> rfl)

private theorem eval_mkRealLoop_none [SMul (ZMod q) G] (m j : ℕ) (hj : j < nKeys)
    (a : Salt) (H : Salt × X → G) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbComp.eval ((saltedKhPrfRealLoop a (k ⟨j, hj⟩) (mkToSingle m j k f B) m none).run
      fun p => pure (H p)) =
    ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p)) := by
  cases m with
  | zero =>
    simp only [saltedKhPrfRealLoop, saltedKhPrfMkHybridLoop, mkToSingle, mkToSingleStep,
      bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | succ m' =>
    rw [saltedKhPrfRealLoop, mkToSingle]
    refine Eq.trans ?_ (by
      simpa only [↓reduceIte, Prod.mk.eta] using
        eval_mkStep_eq_hybrid (m' + 1) j hj true a H k f B m'
          (fun r'' hr'' s'' => by
            simpa only [↓reduceIte, Prod.mk.eta] using
              eval_mkRealLoop_some (m' + 1) j hj a H k f B m' r'' hr'' (Nat.le_succ m') s'')
          (m' + 1) le_rfl none)
    exact congrArg (fun fn => ProbComp.eval ((mkToSingleStep j k f B a (m' + 1) none >>= fn).run
      fun q => pure (H q))) (funext fun resp => by cases resp <;> rfl)

private theorem eval_mkIdealLoop_none [SMul (ZMod q) G] (m j : ℕ) (hj : j < nKeys)
    (a : Salt) (H : Salt × X → G) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbComp.eval ((saltedKhPrfTableLoop a (f ⟨j, hj⟩) (mkToSingle m j k f B) m none).run
      fun p => pure (H p)) =
    ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k f B m none).run fun p => pure (H p)) := by
  cases m with
  | zero =>
    simp only [saltedKhPrfTableLoop, saltedKhPrfMkHybridLoop, mkToSingle, mkToSingleStep,
      bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | succ m' =>
    rw [saltedKhPrfTableLoop, mkToSingle]
    refine Eq.trans ?_ (by
      simpa only [Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] using
        eval_mkStep_eq_hybrid (m' + 1) j hj false a H k f B m'
          (fun r'' hr'' s'' => by
            simpa only [Bool.false_eq_true, ↓reduceIte, Prod.mk.eta] using
              eval_mkIdealLoop_some (m' + 1) j hj a H k f B m' r'' hr'' (Nat.le_succ m') s'')
          (m' + 1) le_rfl none)
    exact congrArg (fun fn => ProbComp.eval ((mkToSingleStep j k f B a (m' + 1) none >>= fn).run
      fun q => pure (H q))) (funext fun resp => by cases resp <;> rfl)

private theorem uniform_bind_update {ι α ε : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (F : (ι → α) → α → PMF ε) :
    ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i)) =
    ((PMF.uniformOfFintype (ι → α)).bind fun k =>
      (PMF.uniformOfFintype α).bind fun v => F (Function.update k i v) v) := by
  let e : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := fun ⟨k, v⟩ => Prod.ext (funext fun j => by by_cases hj : j = i <;> simp [hj])
        (by simp)
      right_inv := fun ⟨k, v⟩ => Prod.ext (funext fun j => by by_cases hj : j = i <;> simp [hj])
        (by simp) }
  have hconst : ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i)) =
      (PMF.uniformOfFintype (ι → α)).bind fun k =>
        (PMF.uniformOfFintype α).bind fun _ => F k (k i) :=
    congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)
  calc ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i))
      = (PMF.uniformOfFintype (ι → α)).bind (fun k =>
          (PMF.uniformOfFintype α).bind fun _ => F k (k i)) := hconst
    _ = (PMF.uniformOfFintype ((ι → α) × α)).bind (fun p => F p.1 (p.1 i)) := by
        rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp_rw [PMF.bind_map, Function.comp_def]
    _ = (PMF.uniformOfFintype ((ι → α) × α)).bind (fun p => F (Function.update p.1 i p.2) p.2) := by
        conv_lhs => rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun ⟨k, v⟩ => ?_)
        simp only [Function.comp_def, e, Equiv.coe_fn_mk, Function.update_self]
    _ = _ := by
        rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
        simp_rw [PMF.bind_map, Function.comp_def]

private theorem mkHybridLoop_zero_congr [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (a : Salt) (k : Fin nKeys → ZMod q) (f₁ f₂ : Fin nKeys → X → G) :
    ∀ r st, saltedKhPrfMkHybridLoop 0 a k f₁ B r st = saltedKhPrfMkHybridLoop 0 a k f₂ B r st
  | 0, _ => rfl
  | r' + 1, st => by
    simp only [saltedKhPrfMkHybridLoop, Nat.not_lt_zero, ↓reduceIte]
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun h =>
        mkHybridLoop_zero_congr B a k f₁ f₂ r' (some (s', k i • h)))

private theorem mkHybridLoop_last_congr [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (a : Salt) (k₁ k₂ : Fin nKeys → ZMod q) (f : Fin nKeys → X → G) :
    ∀ r st, saltedKhPrfMkHybridLoop nKeys a k₁ f B r st =
      saltedKhPrfMkHybridLoop nKeys a k₂ f B r st
  | 0, _ => rfl
  | r' + 1, st => by
    simp only [saltedKhPrfMkHybridLoop]
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      simp only [i.isLt, ↓reduceIte]
      exact mkHybridLoop_last_congr B a k₁ k₂ f r' (some (s', f i x))

private theorem eval_mkHybrid_eq_zero_or_last [NeZero q] [SMul (ZMod q) G] [Fintype Salt]
    [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P m : ℕ} (O : BitFixingOracle (Salt × X) G P)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop 0 a k f B m none).run fun p => pure (H p))) =
      bfromGame O (saltedKhPrfMkRealExperiment (q := q) m) B ∧
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop nKeys a k f B m none).run
            fun p => pure (H p))) =
      bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B := by
  constructor
  · simp_rw [show ∀ k f a, saltedKhPrfMkHybridLoop 0 a k f B m none =
      saltedKhPrfMkHybridLoop 0 a k (fun _ _ => Classical.arbitrary G) B m none
      from fun k f a => mkHybridLoop_zero_congr B a k f _ m none, PMF.bind_const]
    simp only [bfromGame, evalAgainstOracle, saltedKhPrfMkRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))
  · simp_rw [show ∀ k f a, saltedKhPrfMkHybridLoop nKeys a k f B m none =
      saltedKhPrfMkHybridLoop nKeys a (fun _ => 0) f B m none
      from fun k f a => mkHybridLoop_last_congr B a k _ f m none, PMF.bind_const]
    simp only [bfromGame, evalAgainstOracle, saltedKhPrfMkIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))

private theorem mkHybrid_eq_single_real [NeZero q] [SMul (ZMod q) G] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P m j : ℕ} (hj : j < nKeys) (O : BitFixingOracle (Salt × X) G P)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))) =
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        bfromGame O (saltedKhPrfRealExperiment (q := q) m) (mkToSingle m j k f B)) := by
  refine (PMF.bind_comm _ _ _).trans ((congrArg (PMF.bind _) (funext fun f => ?_)).trans
    (PMF.bind_comm _ _ _))
  refine (uniform_bind_update ⟨j, hj⟩ fun k _ => O.toPMF.bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))).trans
    (congrArg (PMF.bind _) (funext fun k => ?_))
  simp only [bfromGame, evalAgainstOracle, saltedKhPrfRealExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun H =>
    (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun kv => ?_)))))
  have h := (eval_mkRealLoop_none m j hj a H (Function.update k ⟨j, hj⟩ kv) f B).symm
  rw [Function.update_self] at h
  refine h.trans (congrArg (fun C => ProbComp.eval ((saltedKhPrfRealLoop a kv C m none).run
    fun p => pure (H p))) (funext fun c => ?_))
  cases c with
  | mk a' st =>
    cases st with
    | none =>
      have hc := mkToSingleStep_congr_at j hj k f kv (f ⟨j, hj⟩) B a' m none
      rwa [Function.update_eq_self] at hc
    | some p =>
      have hc := mkToSingleStep_congr_at j hj k f kv (f ⟨j, hj⟩) B a' (min m p.1.1)
        (some (p.1.2, p.2))
      rwa [Function.update_eq_self] at hc

private theorem mkHybrid_eq_single_ideal [NeZero q] [SMul (ZMod q) G] [Fintype Salt]
    [Nonempty Salt] [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P m j : ℕ} (hj : j < nKeys) (O : BitFixingOracle (Salt × X) G P)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k f B m none).run
            fun p => pure (H p))) =
    ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        bfromGame O (saltedKhPrfIdealExperiment m) (mkToSingle m j k f B)) := by
  refine congrArg (PMF.bind _) (funext fun k =>
    (uniform_bind_update ⟨j, hj⟩ fun f _ => O.toPMF.bind fun H =>
      (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k f B m none).run
          fun p => pure (H p))).trans (congrArg (PMF.bind _) (funext fun f => ?_)))
  simp only [bfromGame, evalAgainstOracle, saltedKhPrfIdealExperiment, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun H =>
    (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun a =>
      congrArg (PMF.bind _) (funext fun fv => ?_)))))
  have h := (eval_mkIdealLoop_none m j hj a H k (Function.update f ⟨j, hj⟩ fv) B).symm
  rw [Function.update_self] at h
  refine h.trans (congrArg (fun C => ProbComp.eval ((saltedKhPrfTableLoop a fv C m none).run
    fun p => pure (H p))) (funext fun c => ?_))
  cases c with
  | mk a' st =>
    cases st with
    | none =>
      have hc := mkToSingleStep_congr_at j hj k f (k ⟨j, hj⟩) fv B a' m none
      rwa [Function.update_eq_self] at hc
    | some p =>
      have hc := mkToSingleStep_congr_at j hj k f (k ⟨j, hj⟩) fv B a' (min m p.1.1)
        (some (p.1.2, p.2))
      rwa [Function.update_eq_self] at hc

/-- Concrete shared-salt `nKeys`-key hybrid `BF-ROM` bound reducing directly to standard DDH via
`mkToSingle`. -/
public theorem bfrom_saltedKhPrfMk_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    {eps_ddh : ℝ}
    (hDDH : ∀ (j : Fin nKeys) (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G),
      (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (mkToSingle m j.val k f B))
        (saltedKhPrfDDHRandGame (q := q) g m O (mkToSingle m j.val k f B)) : ℝ) ≤ eps_ddh) :
    (Game.advantage (bfromGame O (saltedKhPrfMkRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B) : ℝ) ≤
      (nKeys : ℝ) * (2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh) := by
  let hyb (j : ℕ) : Game :=
    (PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))
  let c : ℝ := 2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) + ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh
  have hstep (j : ℕ) (hj : j < nKeys) : (Game.advantage (hyb j) (hyb (j + 1)) : ℝ) ≤ c := by
    have hc_nn : 0 ≤ c := by
      have : 0 ≤ eps_ddh := (NNReal.coe_nonneg _).trans (hDDH ⟨j, hj⟩ (fun _ => 0) (fun _ _ => 0))
      positivity
    let μ := PMF.uniformOfFintype ((Fin nKeys → ZMod q) × (Fin nKeys → X → G))
    have hpack {F : (Fin nKeys → ZMod q) → (Fin nKeys → X → G) → Game} :
        ((PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
          (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f => F k f) =
        μ.bind fun p => F p.1 p.2 := by
      dsimp only [μ]
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
      simp_rw [PMF.bind_map, Function.comp_def]
    rw [show hyb j = _ from (mkHybrid_eq_single_real hj O B).trans hpack,
      show hyb (j + 1) = _ from (mkHybrid_eq_single_ideal hj O B).trans hpack]
    have havg := Game.coe_advantage_bind_le_affine_tsum μ
      (fun p => bfromGame O (saltedKhPrfRealExperiment (q := q) m) (mkToSingle m j p.1 p.2 B))
      (fun p => bfromGame O (saltedKhPrfIdealExperiment m) (mkToSingle m j p.1 p.2 B))
      (b := ENNReal.ofReal c) (c := 0) (err := fun _ => 0) fun ⟨k, f⟩ _ => by
        simp only [zero_mul, add_zero, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal ((bfrom_saltedKhPrf_le hg O (mkToSingle m j k f B)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDDH ⟨j, hj⟩ k f) (by positivity))))
    simp only [zero_mul, add_zero] at havg
    simpa only [ENNReal.coe_toReal, ENNReal.toReal_ofReal hc_nn] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top havg
  have htel : ∀ r ≤ nKeys, (Game.advantage (hyb 0) (hyb r) : ℝ) ≤ (r : ℝ) * c := fun r => by
    induction r with
    | zero =>
      intro _
      simp
    | succ r' ih =>
      intro hr
      have htri : (Game.advantage (hyb 0) (hyb (r' + 1)) : ℝ) ≤
          (Game.advantage (hyb 0) (hyb r') : ℝ) + (Game.advantage (hyb r') (hyb (r' + 1)) : ℝ) := by
        exact_mod_cast Game.advantage_triangle (hyb 0) (hyb r') (hyb (r' + 1))
      linarith [ih (by omega), hstep r' (by omega),
        show ((r' + 1 : ℕ) : ℝ) * c = (r' : ℝ) * c + c by
          push_cast
          ring]
  have ⟨h0, hL⟩ := eval_mkHybrid_eq_zero_or_last (q := q) (m := m) O B
  exact h0 ▸ hL ▸ htel nKeys le_rfl

end MultiKey

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
