/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared-Salt Multi-Key Hybrid `BF-ROM` Reduction for Salted Key-Homomorphic PRFs

Proves a factor-`nKeys` hybrid reduction from shared-salt `nKeys`-key PRF security to single-key
PRF security (`bfrom_saltedKhPrfMk_le_sum_single`) and to `saltedKhPrfDDHRealGame` vs
`saltedKhPrfDDHRandGame` (`bfrom_saltedKhPrfMk_le`) in the `(P, T)`-`BF-ROM`.

The hybrid adapter `mkToSingleLazy` samples the non-challenge keys `k` inside the online callback
and lazily samples entries for keys `i < j` into a finite association list of length at most `m`,
avoiding any worst-case universal quantification over exponential-size function tables `f`.

**Scope disclosure (intermediate reduction step, issue `#25914`):** `bfrom_saltedKhPrfMk_le`
conditions directly on the proof-built `BF-ROM` DDH target games for `mkToSingleLazy` without an
adversary efficiency class or reduction efficiency certificate (tracked in `#25914`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.mkToSingleLazyStep`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.mkToSingleLazy`: lazy probabilistic hybrid adapter embedding
  a single-key PRF challenge at key index `j`.

## Main results

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.isQueryBounded_mkToSingleLazy`: `(m + 1) * T + m` queries
  per round.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfMk_le_sum_single`: standalone factor-`nKeys`
  hybrid reduction to single-key PRF security of `mkToSingleLazy`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.bfrom_saltedKhPrfMk_le`: concrete factor-`nKeys`
  shared-salt multi-key hybrid `BF-ROM` bound conditioned on DDH for `mkToSingleLazy`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF

open Cslib.Crypto Cslib.Probability Cslib.ProbOracleComp

section MultiKey

variable {q nKeys : ℕ} {Salt X G State : Type}

/-- State carried by the lazy shared-salt multi-key hybrid adapter: remaining evaluations,
inner adversary state, sampled key vector, and lazily sampled table (at most `m` entries) for
keys `i < j`. -/
public abbrev MkLazyState (nKeys q : ℕ) (X G State : Type) : Type :=
  ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G)

/-- Lazy probabilistic hybrid adapter embedding a single-key PRF challenge at key index `j`:
keys `i < j` are lazily sampled into `tbl` (at most `m` entries) and keys `i > j` use
`k i * H (a, x)`. -/
@[expose] public noncomputable def mkToSingleLazyStep
    [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (j : ℕ) (k : Fin nKeys → ZMod q) (tbl : List ((Fin nKeys × X) × G))
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) :
    ℕ → Option (State × G) →
      ProbOracleComp (fun _ : Salt × X => G)
        (SaltedKhPrfAction X (MkLazyState nKeys q X G State))
  | 0, st => B (a, st) >>= fun
    | .guess b => pure (.guess b)
    | .eval _ _ _ => pure (.guess false)
  | rem' + 1, st => B (a, st) >>= fun
    | .guess b => pure (.guess b)
    | .eval i x st' =>
      if i.val < j then
        match tbl.lookup (i, x) with
        | some y => mkToSingleLazyStep j k tbl B a rem' (some (st', y))
        | none => do
          let y ← ProbOracleComp.sample ($ᵗ G)
          mkToSingleLazyStep j k (((i, x), y) :: tbl) B a rem' (some (st', y))
      else if i.val = j then pure (.eval x (rem', st', k, tbl))
      else do
        let h ← ProbOracleComp.query (a, x)
        mkToSingleLazyStep j k tbl B a rem' (some (st', k i • h))

/-- Online single-key adversary produced by `mkToSingleLazyStep`, sampling `k` on round `none`,
starting with an empty lazy table, and clamping `rem` to `m`. -/
@[expose] public noncomputable def mkToSingleLazy
    [NeZero q] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (m j : ℕ) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    SaltedKhPrfOnline Salt X G (MkLazyState nKeys q X G State)
  | (a, none) => do
    let k ← ProbOracleComp.sample ($ᵗ (Fin nKeys → ZMod q))
    mkToSingleLazyStep j k [] B a m none
  | (a, some ((rem, st, k, tbl), y)) =>
    mkToSingleLazyStep j k tbl B a (min m rem) (some (st, y))

private theorem isQueryBounded_mkToSingleLazyStep
    [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G] {T : ℕ} (j : ℕ)
    (k : Fin nKeys → ZMod q) {B : SaltedKhPrfMkOnline nKeys Salt X G State}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    ∀ (r : ℕ) (tbl : List ((Fin nKeys × X) × G)) (st : Option (State × G)),
      (mkToSingleLazyStep j k tbl B a r st).IsQueryBounded ((r + 1) * T + r)
  | 0, _, st => by
    unfold mkToSingleLazyStep
    refine ((hB (a, st)).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | r' + 1, tbl, st => by
    unfold mkToSingleLazyStep
    refine ((hB (a, st)).bind (m := 1 + ((r' + 1) * T + r')) fun resp => ?_).mono
      (le_of_eq (by ring))
    cases resp with
    | guess _ => exact .pure _ _
    | eval i x st' =>
      dsimp only
      split_ifs
      · cases tbl.lookup (i, x) with
        | some y =>
          exact (isQueryBounded_mkToSingleLazyStep j k hB a r' tbl (some (st', y))).mono
            (Nat.le_add_left _ _)
        | none =>
          exact ((IsQueryBounded.sample ($ᵗ G)).bind fun y =>
            isQueryBounded_mkToSingleLazyStep j k hB a r' (((i, x), y) :: tbl)
              (some (st', y))).mono (by omega)
      · exact .pure _ _
      · exact (IsQueryBounded.query (a, x)).bind fun h =>
          isQueryBounded_mkToSingleLazyStep j k hB a r' tbl (some (st', k i • h))

/-- Query bound for `mkToSingleLazy`: `(m + 1) * T + m` queries per round. -/
public theorem isQueryBounded_mkToSingleLazy
    [NeZero q] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G] {m j T : ℕ}
    {B : SaltedKhPrfMkOnline nKeys Salt X G State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ c, (mkToSingleLazy (q := q) m j B c).IsQueryBounded ((m + 1) * T + m)
  | (a, none) => by
    unfold mkToSingleLazy
    simpa using (IsQueryBounded.sample ($ᵗ (Fin nKeys → ZMod q))).bind fun k =>
      isQueryBounded_mkToSingleLazyStep j k hB a m [] none
  | (a, some ((rem, st, k, tbl), y)) =>
    (isQueryBounded_mkToSingleLazyStep j k hB a (min m rem) tbl (some (st, y))).mono
      (Nat.add_le_add (Nat.mul_le_mul_right T (Nat.succ_le_succ (Nat.min_le_left m rem)))
        (Nat.min_le_left m rem))

private def overlayAt [DecidableEq X] (j : ℕ) (fv : X → G)
    (tbl : List ((Fin nKeys × X) × G)) (f : Fin nKeys × X → G) (i : Fin nKeys) (x : X) : G :=
  if i.val = j then fv x else (tbl.lookup (i, x)).getD (f (i, x))

private theorem overlayAt_cons_of_none [DecidableEq X] {j : ℕ} (fv : X → G)
    (tbl : List ((Fin nKeys × X) × G)) (f : Fin nKeys × X → G)
    {i : Fin nKeys} {x : X} (y : G) (hnone : tbl.lookup (i, x) = none) :
    overlayAt j fv (((i, x), y) :: tbl) f = overlayAt j fv tbl (Function.update f (i, x) y) := by
  funext i' x'
  by_cases heq : (i', x') = (i, x)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp [overlayAt, hnone]
  · have hbeq : ((i', x') == (i, x)) = false := beq_false_of_ne heq
    simp [overlayAt, List.lookup_cons, hbeq, Function.update_of_ne heq]

private theorem uniform_bind_update {ι α ε : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (F : (ι → α) → α → PMF ε) :
    ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i)) =
    ((PMF.uniformOfFintype (ι → α)).bind fun k =>
      (PMF.uniformOfFintype α).bind fun v => F (Function.update k i v) v) := by
  let swap : (ι → α) × α → (ι → α) × α := fun (k, v) => (Function.update k i v, k i)
  have hinv : Function.Involutive swap := fun ⟨k, v⟩ =>
    Prod.ext (funext fun j => by by_cases hj : j = i <;> simp [swap, hj]) (by simp [swap])
  have hconst : ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i)) =
      (PMF.uniformOfFintype (ι → α)).bind fun k =>
        (PMF.uniformOfFintype α).bind fun _ => F k (k i) :=
    congrArg (PMF.bind _) (funext fun _ => (PMF.bind_const _ _).symm)
  have hlhs : ((PMF.uniformOfFintype (ι → α)).bind fun k =>
      (PMF.uniformOfFintype α).bind fun _ => F k (k i)) =
      (PMF.uniformOfFintype ((ι → α) × α)).bind fun p => F p.1 (p.1 i) := by
    rw [← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
    simp_rw [PMF.bind_map, Function.comp_def]
  rw [hconst, hlhs, ← Probability.PMF.uniformOfFintype_bind_equiv hinv.toPerm
      (fun p : (ι → α) × α => F p.1 (p.1 i)),
    ← Probability.PMF.uniformOfFintype_prod, PMF.bind_bind]
  simp_rw [PMF.bind_map, Function.comp_def]
  exact congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun v => by
    change F (Function.update k i v) (Function.update k i v i) = F (Function.update k i v) v
    rw [Function.update_self]))

private theorem eval_mkLazyStep_eq_hybrid
    [NeZero q] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (m j : ℕ) (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kAdv kHyb : Fin nKeys → ZMod q) (hk : ∀ i : Fin nKeys, j < i.val → kAdv i = kHyb i)
    (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) (rem' : ℕ)
    (ihLoop : ∀ r'', r'' ≤ rem' → ∀ tbl s'',
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((if isReal then
          saltedKhPrfRealLoop a (kHyb ⟨j, hj⟩) (mkToSingleLazy m j B) rem'
            (some ((r'', s''.1, kAdv, tbl), s''.2))
        else
          saltedKhPrfTableLoop a fv (mkToSingleLazy m j B) rem'
            (some ((r'', s''.1, kAdv, tbl), s''.2))).run fun p => pure (H p))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r'' (some s'')).run fun p => pure (H p)))) :
    ∀ (r' : ℕ), r' ≤ rem' + 1 → ∀ (tbl : List ((Fin nKeys × X) × G)) (s' : Option (State × G)),
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((do
          match ← mkToSingleLazyStep j kAdv tbl B a r' s' with
          | .guess b => pure b
          | .eval x st' =>
            if isReal then do
              let h ← ProbOracleComp.query (a, x)
              saltedKhPrfRealLoop a (kHyb ⟨j, hj⟩) (mkToSingleLazy m j B) rem'
                (some (st', kHyb ⟨j, hj⟩ • h))
            else
              saltedKhPrfTableLoop a fv (mkToSingleLazy m j B) rem' (some (st', fv x))).run
          fun p => pure (H p))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r' s').run fun p => pure (H p))) := by
  intro r'
  induction r' with
  | zero =>
    intro _ tbl s'
    refine congrArg (PMF.bind _) (funext fun f => ?_)
    simp only [mkToSingleLazyStep, saltedKhPrfMkHybridLoop, bind_assoc, run_bind,
      ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | succ r'' ih =>
    intro hrr tbl s'
    simp only [mkToSingleLazyStep, saltedKhPrfMkHybridLoop, bind_assoc, run_bind,
      ProbComp.eval_bind]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin nKeys × X → G)),
      PMF.bind_comm (PMF.uniformOfFintype (Fin nKeys × X → G))]
    refine congrArg (PMF.bind _) (funext fun resp => ?_)
    cases resp with
    | guess _ => simp [run_pure, PMF.bind_const]
    | eval i x s'' =>
      by_cases hlt : i.val < j
      · have hlt' : i.val < if isReal then j else j + 1 := by
          cases isReal <;> simp [hlt, Nat.lt_succ_of_lt hlt]
        have hne_j : i.val ≠ j := Nat.ne_of_lt hlt
        simp only [hlt, hlt', ↓reduceIte]
        cases hlu : tbl.lookup (i, x) with
        | some y =>
          simp only [overlayAt, hne_j, ↓reduceIte, hlu, Option.getD_some]
          simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
            ih (by omega) tbl (some (s'', y))
        | none =>
          simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
          rw [PMF.bind_bind, PMF.bind_comm (PMF.uniformOfFintype (Fin nKeys × X → G))]
          have hih_y (y : G) :=
            ih (by omega) (((i, x), y) :: tbl) (some (s'', y))
          simp only [run_bind, ProbComp.eval_bind] at hih_y
          refine (congrArg (PMF.bind _) (funext fun y => hih_y y)).trans ?_
          rw [PMF.bind_comm (PMF.uniformOfFintype G)]
          simp_rw [overlayAt_cons_of_none fv tbl _ _ hlu]
          rw [← uniform_bind_update (i, x) fun f y =>
            ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
              (overlayAt j fv tbl f) B r'' (some (s'', y))).run fun p => pure (H p))]
          exact congrArg (PMF.bind _) (funext fun f => by simp [overlayAt, hne_j, hlu])
      · by_cases heq : i.val = j
        · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
          subst hfin
          cases isReal
          · simpa only [Bool.false_eq_true, ↓reduceIte, hlt, Nat.lt_succ_self, pure_bind,
              overlayAt, run_bind, run_pure, ProbComp.eval_bind, ProbComp.eval_pure,
              PMF.pure_bind] using ihLoop r'' (by omega) tbl (s'', fv x)
          · simpa only [↓reduceIte, hlt, pure_bind, run_bind, run_query, run_pure,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
              ihLoop r'' (by omega) tbl (s'', kHyb ⟨j, hj⟩ • H (a, x))
        · have hnot' : ¬ i.val < if isReal then j else j + 1 := by
            cases isReal <;> simp <;> omega
          simp only [hlt, heq, hnot', ↓reduceIte, run_bind, ProbComp.eval_bind,
            run_query, ProbComp.eval_pure, PMF.pure_bind, hk i (by omega)]
          simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
            ih (by omega) tbl (some (s'', kHyb i • H (a, x)))

private theorem eval_mkLazyLoop_eq_hybrid
    [NeZero q] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (m j : ℕ) (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kAdv kHyb : Fin nKeys → ZMod q) (hk : ∀ i : Fin nKeys, j < i.val → kAdv i = kHyb i)
    (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ∀ (rem r : ℕ), r ≤ rem → rem ≤ m → ∀ (tbl : List ((Fin nKeys × X) × G)) (p : State × G),
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((if isReal then
          saltedKhPrfRealLoop a (kHyb ⟨j, hj⟩) (mkToSingleLazy m j B) rem
            (some ((r, p.1, kAdv, tbl), p.2))
        else
          saltedKhPrfTableLoop a fv (mkToSingleLazy m j B) rem
            (some ((r, p.1, kAdv, tbl), p.2))).run fun p => pure (H p))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r (some p)).run fun p => pure (H p)))
  | 0, r, hr, _, tbl, p => by
    obtain rfl : r = 0 := by omega
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop, saltedKhPrfMkHybridLoop,
        mkToSingleLazy, mkToSingleLazyStep, Nat.min_zero, bind_assoc, run_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
    · simp only [↓reduceIte, saltedKhPrfRealLoop, saltedKhPrfMkHybridLoop,
        mkToSingleLazy, mkToSingleLazyStep, Nat.min_zero, bind_assoc, run_bind, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | rem' + 1, r, hr, hrem, tbl, p => by
    have hstep := eval_mkLazyStep_eq_hybrid m j hj isReal a H kAdv kHyb hk fv B rem'
      (fun r'' hr'' tbl' s'' =>
        eval_mkLazyLoop_eq_hybrid m j hj isReal a H kAdv kHyb hk fv B rem' r'' hr''
          (by omega) tbl' s'')
      r hr tbl (some p)
    refine Eq.trans ?_ hstep
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop, mkToSingleLazy,
        Nat.min_eq_right (le_trans hr hrem)]
      exact congrArg (fun fn => ProbComp.eval
        ((mkToSingleLazyStep j kAdv tbl B a r (some p) >>= fn).run fun q => pure (H q)))
        (funext fun resp => by cases resp <;> rfl)
    · simp only [↓reduceIte, saltedKhPrfRealLoop, mkToSingleLazy,
        Nat.min_eq_right (le_trans hr hrem)]
      exact congrArg (fun fn => ProbComp.eval
        ((mkToSingleLazyStep j kAdv tbl B a r (some p) >>= fn).run fun q => pure (H q)))
        (funext fun resp => by cases resp <;> rfl)

private theorem mkHybridLoop_congr_ends [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) :
    (∀ (k : Fin nKeys → ZMod q) (f₁ f₂ : Fin nKeys → X → G) r st,
      saltedKhPrfMkHybridLoop 0 a k f₁ B r st = saltedKhPrfMkHybridLoop 0 a k f₂ B r st) ∧
    (∀ (k₁ k₂ : Fin nKeys → ZMod q) (f : Fin nKeys → X → G) r st,
      saltedKhPrfMkHybridLoop nKeys a k₁ f B r st =
      saltedKhPrfMkHybridLoop nKeys a k₂ f B r st) := by
  refine ⟨fun k f₁ f₂ r => ?_, fun k₁ k₂ f r => ?_⟩
  · induction r with
    | zero =>
      intro _
      rfl
    | succ r' ih =>
      intro st
      simp only [saltedKhPrfMkHybridLoop, Nat.not_lt_zero, ↓reduceIte]
      refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
      cases resp with
      | guess _ => rfl
      | eval i x s' => exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun _ => ih _)
  · induction r with
    | zero =>
      intro _
      rfl
    | succ r' ih =>
      intro st
      simp only [saltedKhPrfMkHybridLoop]
      refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
      cases resp with
      | guess _ => rfl
      | eval i x s' =>
        simp only [i.isLt, ↓reduceIte]
        exact ih _

private theorem uniform_overlayAt_empty [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {j : ℕ} (hj : j < nKeys) (F : (Fin nKeys → X → G) → PMF Bool) :
    ((PMF.uniformOfFintype (X → G)).bind fun fv =>
      (PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        F (overlayAt j fv [] f)) =
    (PMF.uniformOfFintype (Fin nKeys → X → G)).bind F := by
  let e : (Fin nKeys × X → G) ≃ (Fin nKeys → X → G) := Equiv.curry (Fin nKeys) X G
  rw [PMF.bind_comm]
  calc _ = (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
          (PMF.uniformOfFintype (X → G)).bind fun fv =>
            F (Function.update f ⟨j, hj⟩ fv) := by
        rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun f =>
          congrArg (PMF.bind _) (funext fun fv => congrArg F ?_))
        funext i x
        by_cases heq : i.val = j
        · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
          subst hfin
          simp [overlayAt, e]
        · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
          simp [overlayAt, heq, Function.update_of_ne hne, e]
    _ = _ := (uniform_bind_update ⟨j, hj⟩ fun f _ => F f).symm

private theorem swap2_to_outer {α β γ δ ε : Type}
    (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ) (μ₄ : PMF δ) (F : α → β → γ → δ → PMF ε) :
    (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => μ₄.bind fun d => F a b c d) =
    (μ₃.bind fun c => μ₄.bind fun d => μ₁.bind fun a => μ₂.bind fun b => F a b c d) := by
  calc (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => μ₄.bind fun d => F a b c d)
      = μ₁.bind fun a => μ₃.bind fun c => μ₂.bind fun b => μ₄.bind fun d => F a b c d :=
        congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
    _ = μ₃.bind fun c => μ₁.bind fun a => μ₂.bind fun b => μ₄.bind fun d => F a b c d :=
        PMF.bind_comm _ _ _
    _ = μ₃.bind fun c => μ₁.bind fun a => μ₄.bind fun d => μ₂.bind fun b => F a b c d :=
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          PMF.bind_comm _ _ _))
    _ = _ := congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

private noncomputable def mkHyb [NeZero q] [SMul (ZMod q) G] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P : ℕ} (O : BitFixingOracle (Salt × X) G P) (m : ℕ)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
    (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
      O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))

private theorem eval_mkLazy_start_eq [NeZero q] [SMul (ZMod q) G]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {m j : ℕ} (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbComp.eval ((if isReal then
      saltedKhPrfRealLoop a kv (mkToSingleLazy (q := q) m j B) m none
    else
      saltedKhPrfTableLoop a fv (mkToSingleLazy (q := q) m j B) m none).run fun p => pure (H p)) =
    (PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun kAdv =>
      (PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a
          (Function.update kAdv ⟨j, hj⟩ kv) (overlayAt j fv [] f) B m none).run
          fun p => pure (H p)) := by
  have hk_eq (kAdv : Fin nKeys → ZMod q) :
      (Function.update kAdv ⟨j, hj⟩ kv) ⟨j, hj⟩ = kv := Function.update_self _ _ _
  have hk_ag (kAdv : Fin nKeys → ZMod q) (i : Fin nKeys) (hi : j < i.val) :
      kAdv i = Function.update kAdv ⟨j, hj⟩ kv i :=
    (Function.update_of_ne (fun h => Nat.ne_of_gt hi (congrArg Fin.val h)) kv kAdv).symm
  cases m with
  | zero =>
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop,
        saltedKhPrfMkHybridLoop, mkToSingleLazy, mkToSingleLazyStep, run_bind, run_sample,
        bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg (PMF.bind _) (funext fun _ =>
        (PMF.bind_const _ _).symm.trans (congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure]))))
    · simp only [↓reduceIte, saltedKhPrfRealLoop,
        saltedKhPrfMkHybridLoop, mkToSingleLazy, mkToSingleLazyStep, run_bind, run_sample,
        bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg (PMF.bind _) (funext fun _ =>
        (PMF.bind_const _ _).symm.trans (congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure]))))
  | succ m' =>
    have hstep (kAdv : Fin nKeys → ZMod q) := by
      have h := eval_mkLazyStep_eq_hybrid (m' + 1) j hj isReal a H kAdv
        (Function.update kAdv ⟨j, hj⟩ kv) (hk_ag kAdv) fv B m'
        (fun r'' hr'' tbl' s'' =>
          eval_mkLazyLoop_eq_hybrid (m' + 1) j hj isReal a H kAdv
            (Function.update kAdv ⟨j, hj⟩ kv) (hk_ag kAdv) fv B m' r'' hr''
            (Nat.le_succ m') tbl' s'')
        (m' + 1) le_rfl [] none
      simpa only [hk_eq kAdv] using h
    cases isReal
    · simp only [Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop,
        mkToSingleLazy, run_bind, run_sample, bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun kAdv => Eq.trans ?_ (hstep kAdv))
      refine (PMF.bind_const (PMF.uniformOfFintype (Fin nKeys × X → G)) _).symm.trans ?_
      exact congrArg (PMF.bind _) (funext fun _ => by
        simp only [Bool.false_eq_true, ↓reduceIte, run_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl))
    · simp only [↓reduceIte, saltedKhPrfRealLoop,
        mkToSingleLazy, run_bind, run_sample, bind_assoc, ProbComp.eval_bind,
        ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun kAdv => Eq.trans ?_ (hstep kAdv))
      refine (PMF.bind_const (PMF.uniformOfFintype (Fin nKeys × X → G)) _).symm.trans ?_
      exact congrArg (PMF.bind _) (funext fun _ => by
        simp only [↓reduceIte, run_bind, ProbComp.eval_bind]
        exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl))

private theorem mkHybridLoop_congr_k_at [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) {j : ℕ} (hj : j < nKeys)
    (k : Fin nKeys → ZMod q) (kv : ZMod q) (f : Fin nKeys → X → G) :
    ∀ (r : ℕ) (st : Option (State × G)),
      saltedKhPrfMkHybridLoop (j + 1) a (Function.update k ⟨j, hj⟩ kv) f B r st =
      saltedKhPrfMkHybridLoop (j + 1) a k f B r st
  | 0, _ => rfl
  | r' + 1, st => by
    simp only [saltedKhPrfMkHybridLoop]
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      by_cases hlt : i.val < j + 1
      · simp only [hlt, ↓reduceIte]
        exact mkHybridLoop_congr_k_at B a hj k kv f r' (some (s', f i x))
      · have hne : i ≠ ⟨j, hj⟩ := fun h => by
          have hval : i.val = j := congrArg Fin.val h
          omega
        simp only [hlt, ↓reduceIte, Function.update_of_ne hne]
        exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun h =>
          mkHybridLoop_congr_k_at B a hj k kv f r' (some (s', k i • h)))

private theorem mkHybridLoop_congr_f_at [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) {j : ℕ} (hj : j < nKeys)
    (k : Fin nKeys → ZMod q) (f : Fin nKeys → X → G) (fv : X → G) :
    ∀ (r : ℕ) (st : Option (State × G)),
      saltedKhPrfMkHybridLoop j a k (Function.update f ⟨j, hj⟩ fv) B r st =
      saltedKhPrfMkHybridLoop j a k f B r st
  | 0, _ => rfl
  | r' + 1, st => by
    simp only [saltedKhPrfMkHybridLoop]
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      by_cases hlt : i.val < j
      · have hne : i ≠ ⟨j, hj⟩ := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
        simp only [hlt, ↓reduceIte, Function.update_of_ne hne]
        exact mkHybridLoop_congr_f_at B a hj k f fv r' (some (s', f i x))
      · simp only [hlt, ↓reduceIte]
        exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun h =>
          mkHybridLoop_congr_f_at B a hj k f fv r' (some (s', k i • h)))

private theorem mkHyb_eq_single [NeZero q] [SMul (ZMod q) G] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P m j : ℕ} (hj : j < nKeys) (isReal : Bool)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    mkHyb (q := q) O m B (if isReal then j else j + 1) =
      if isReal then
        bfromGame O (saltedKhPrfRealExperiment (q := q) m) (mkToSingleLazy (q := q) m j B)
      else
        bfromGame O (saltedKhPrfIdealExperiment m) (mkToSingleLazy (q := q) m j B) := by
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte, mkHyb, bfromGame, evalAgainstOracle,
      saltedKhPrfIdealExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [swap2_to_outer]
    refine congrArg (PMF.bind O.toPMF) (funext fun H =>
      congrArg (PMF.bind (PMF.uniformOfFintype Salt)) (funext fun a => ?_))
    simp_rw [show ∀ k, (PMF.uniformOfFintype (Fin nKeys → X → G)).bind (fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k f B m none).run fun p => pure (H p))) =
      (PMF.uniformOfFintype (X → G)).bind (fun fv =>
        (PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
          ProbComp.eval ((saltedKhPrfMkHybridLoop (j + 1) a k (overlayAt j fv [] f) B m none).run
            fun p => pure (H p))) from fun k => (uniform_overlayAt_empty hj _).symm]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin nKeys → ZMod q))]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (X → G))) (funext fun fv => ?_)
    have hs := eval_mkLazy_start_eq (q := q) (m := m) hj false a H 0 fv B
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin nKeys → ZMod q))) (funext fun k =>
      congrArg (PMF.bind (PMF.uniformOfFintype (Fin nKeys × X → G))) (funext fun f => ?_))
    exact congrArg (fun p => ProbComp.eval (p.run fun q => pure (H q)))
      (mkHybridLoop_congr_k_at B a hj k 0 (overlayAt j fv [] f) m none).symm
  · simp only [↓reduceIte, mkHyb, bfromGame, evalAgainstOracle,
      saltedKhPrfRealExperiment, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    rw [swap2_to_outer]
    refine congrArg (PMF.bind O.toPMF) (funext fun H =>
      congrArg (PMF.bind (PMF.uniformOfFintype Salt)) (funext fun a => ?_))
    rw [uniform_bind_update ⟨j, hj⟩ fun k kv =>
      (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin nKeys → ZMod q))]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (ZMod q))) (funext fun kv => ?_)
    let fv0 : X → G := fun _ => Classical.arbitrary G
    let e : (Fin nKeys × X → G) ≃ (Fin nKeys → X → G) := Equiv.curry (Fin nKeys) X G
    have hs := eval_mkLazy_start_eq (q := q) (m := m) hj true a H kv fv0 B
    simp only [↓reduceIte] at hs
    rw [hs]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (Fin nKeys → ZMod q))) (funext fun k => ?_)
    rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun f =>
      congrArg (fun p : ProbOracleComp (fun _ : Salt × X => G) Bool =>
        ProbComp.eval (p.run fun q => pure (H q))) ?_)
    have hcongr (hupd : Function.update (e f) ⟨j, hj⟩ fv0 = overlayAt j fv0 [] f) := by
      have h := mkHybridLoop_congr_f_at B a hj (Function.update k ⟨j, hj⟩ kv) (e f) fv0 m none
      exact (hupd ▸ h).symm
    exact hcongr (by
      funext i x
      by_cases heq : i.val = j
      · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
        subst hfin
        simp [overlayAt]
      · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
        simp [overlayAt, heq, Function.update_of_ne hne, e])

/-- Standalone factor-`nKeys` hybrid `BF-ROM` reduction from shared-salt `nKeys`-key PRF
security to single-key PRF security of `mkToSingleLazy`. -/
public theorem bfrom_saltedKhPrfMk_le_sum_single [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    {P m : ℕ} (O : BitFixingOracle (Salt × X) G P)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    (Game.advantage (bfromGame O (saltedKhPrfMkRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B) : ℝ) ≤
      ∑ j : Fin nKeys,
        (Game.advantage
          (bfromGame O (saltedKhPrfRealExperiment (q := q) m) (mkToSingleLazy (q := q) m j.val B))
          (bfromGame O (saltedKhPrfIdealExperiment m)
            (mkToSingleLazy (q := q) m j.val B)) : ℝ) := by
  have h0 : mkHyb (q := q) O m B 0 = bfromGame O (saltedKhPrfMkRealExperiment (q := q) m) B := by
    unfold mkHyb
    simp_rw [show ∀ k f a, saltedKhPrfMkHybridLoop 0 a k f B m none =
      saltedKhPrfMkHybridLoop 0 a k (fun _ _ => Classical.arbitrary G) B m none
      from fun k f a => (mkHybridLoop_congr_ends B a).1 k f _ m none, PMF.bind_const]
    simp only [bfromGame, evalAgainstOracle, saltedKhPrfMkRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))
  have hL : mkHyb (q := q) O m B nKeys =
      bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B := by
    unfold mkHyb
    simp_rw [show ∀ k f a, saltedKhPrfMkHybridLoop nKeys a k f B m none =
      saltedKhPrfMkHybridLoop nKeys a (fun _ => 0) f B m none
      from fun k f a => (mkHybridLoop_congr_ends B a).2 k _ f m none, PMF.bind_const]
    simp only [bfromGame, evalAgainstOracle, saltedKhPrfMkIdealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))
  have htel : ∀ r (hr : r ≤ nKeys),
      (Game.advantage (mkHyb (q := q) O m B 0) (mkHyb (q := q) O m B r) : ℝ) ≤
        ∑ j : Fin r,
          (Game.advantage (mkHyb (q := q) O m B j.val) (mkHyb (q := q) O m B (j.val + 1)) : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r' ih =>
      intro hr
      have htri : (Game.advantage (mkHyb (q := q) O m B 0) (mkHyb (q := q) O m B (r' + 1)) : ℝ) ≤
          (Game.advantage (mkHyb (q := q) O m B 0) (mkHyb (q := q) O m B r') : ℝ) +
          (Game.advantage (mkHyb (q := q) O m B r') (mkHyb (q := q) O m B (r' + 1)) : ℝ) := by
        exact_mod_cast Game.advantage_triangle (mkHyb (q := q) O m B 0)
          (mkHyb (q := q) O m B r') (mkHyb (q := q) O m B (r' + 1))
      rw [Fin.sum_univ_castSucc]
      exact htri.trans (add_le_add (ih (by omega)) le_rfl)
  rw [← h0, ← hL]
  refine (htel nKeys le_rfl).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  have hr := mkHyb_eq_single (q := q) (m := m) j.isLt true O B
  have hi := mkHyb_eq_single (q := q) (m := m) j.isLt false O B
  simp only [↓reduceIte, Bool.false_eq_true] at hr hi
  rw [hr, hi]

/-- Intermediate reduction step (`#25914`): concrete shared-salt `nKeys`-key hybrid `BF-ROM`
bound conditioned on `saltedKhPrfDDHRealGame` vs `saltedKhPrfDDHRandGame` for the lazy
probabilistic adapter `mkToSingleLazy` (no worst-case universal quantification over `k` or `f`). -/
public theorem bfrom_saltedKhPrfMk_le [Fact q.Prime]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [AddCommGroup G] [Module (ZMod q) G]
    {P m : ℕ} {g : G} (hg : Function.Bijective fun k : ZMod q => k • g)
    (O : BitFixingOracle (Salt × X) G P) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    {eps_ddh : ℝ}
    (hDDH : ∀ j : Fin nKeys,
      (Game.advantage (saltedKhPrfDDHRealGame (q := q) g m O (mkToSingleLazy (q := q) m j.val B))
        (saltedKhPrfDDHRandGame (q := q) g m O (mkToSingleLazy (q := q) m j.val B)) : ℝ) ≤
        eps_ddh) :
    (Game.advantage (bfromGame O (saltedKhPrfMkRealExperiment (q := q) m) B)
      (bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B) : ℝ) ≤
      (nKeys : ℝ) * (2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
        ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh) := by
  refine (bfrom_saltedKhPrfMk_le_sum_single O B).trans ?_
  calc _ ≤ ∑ _j : Fin nKeys, (2 * ((P : ℝ) / (Fintype.card Salt : ℝ)) +
          ((q : ℝ) / ((q - 1 : ℕ) : ℝ)) * eps_ddh) :=
        Finset.sum_le_sum fun j _ =>
          (bfrom_saltedKhPrf_le hg O (mkToSingleLazy m j.val B)).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hDDH j) (by positivity)))
    _ = _ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

end MultiKey

end Cslib.Crypto.AIROM.SaltedKeyHomPRF
