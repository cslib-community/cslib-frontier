/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.DDH
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKeyLazyAux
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
open Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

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

private noncomputable def singleLoop [NeZero q] [DecidableEq X] [Fintype G]
    [Nonempty G] [SMul (ZMod q) G] (m j : ℕ) (isReal : Bool) (a : Salt)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ℕ → Option (MkLazyState nKeys q X G State × G) → ProbOracleComp (fun _ : Salt × X => G) Bool :=
  if isReal then saltedKhPrfRealLoop a kv (mkToSingleLazy m j B)
  else saltedKhPrfTableLoop a fv (mkToSingleLazy m j B)

private noncomputable def singleCont [NeZero q] [DecidableEq X] [Fintype G]
    [Nonempty G] [SMul (ZMod q) G] (m j : ℕ) (isReal : Bool) (a : Salt)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (rem' : ℕ) (x : X) (st' : MkLazyState nKeys q X G State) :
    ProbOracleComp (fun _ : Salt × X => G) Bool :=
  if isReal then do
    let h ← ProbOracleComp.query (a, x)
    saltedKhPrfRealLoop a kv (mkToSingleLazy m j B) rem' (some (st', kv • h))
  else saltedKhPrfTableLoop a fv (mkToSingleLazy m j B) rem' (some (st', fv x))

private theorem singleLoop_succ [NeZero q] [DecidableEq X] [Fintype G]
    [Nonempty G] [SMul (ZMod q) G] (m j : ℕ) (isReal : Bool) (a : Salt)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (rem' : ℕ) (st : Option (MkLazyState nKeys q X G State × G)) :
    singleLoop m j isReal a kv fv B (rem' + 1) st =
      mkToSingleLazy m j B (a, st) >>= fun
        | .guess b => pure b
        | .eval x st' => singleCont m j isReal a kv fv B rem' x st' := by
  cases isReal <;>
    simp only [singleLoop, singleCont, Bool.false_eq_true, ↓reduceIte,
      saltedKhPrfTableLoop, saltedKhPrfRealLoop] <;>
    exact congrArg (mkToSingleLazy m j B (a, st) >>= ·)
      (funext fun resp => by cases resp <;> rfl)

private theorem eval_mkLazyLoop_eq_hybrid
    [NeZero q] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (m j : ℕ) (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kAdv kHyb : Fin nKeys → ZMod q) (hk : ∀ i : Fin nKeys, j < i.val → kAdv i = kHyb i)
    (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ∀ (rem r : ℕ), r ≤ rem → rem ≤ m → ∀ (tbl : List ((Fin nKeys × X) × G)) (p : State × G),
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((singleLoop m j isReal a (kHyb ⟨j, hj⟩) fv B rem
          (some ((r, p.1, kAdv, tbl), p.2))).run fun q' => pure (H q'))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r (some p)).run fun q' => pure (H q')))
  | 0, r, hr, _, tbl, p => by
    obtain rfl : r = 0 := by omega
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    cases isReal <;>
      simp only [singleLoop, Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop,
        saltedKhPrfRealLoop, saltedKhPrfMkHybridLoop, mkToSingleLazy, mkToSingleLazyStep,
        Nat.min_zero, bind_assoc, run_bind, ProbComp.eval_bind] <;>
      exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | rem' + 1, r, hr, hrem, tbl, p => by
    have hstep := eval_lazyStep_eq_hybrid j hj isReal a H kAdv kHyb hk fv B
      (fun tbl' => mkToSingleLazyStep j kAdv tbl' B a)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (singleCont m j isReal a (kHyb ⟨j, hj⟩) fv B rem')
      (fun r'' hr'' tbl' s'' x => by
        cases isReal
        · simpa only [singleCont, singleLoop, Bool.false_eq_true, ↓reduceIte] using
            eval_mkLazyLoop_eq_hybrid m j hj false a H kAdv kHyb hk fv B rem' r'' hr''
              (by omega) tbl' (s'', fv x)
        · simpa only [singleCont, singleLoop, ↓reduceIte, run_bind, run_query,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
            eval_mkLazyLoop_eq_hybrid m j hj true a H kAdv kHyb hk fv B rem' r'' hr''
              (by omega) tbl' (s'', kHyb ⟨j, hj⟩ • H (a, x)))
      r hr tbl (some p)
    refine Eq.trans ?_ hstep
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp only [singleLoop_succ, mkToSingleLazy, Nat.min_eq_right (le_trans hr hrem), Prod.mk.eta]
    exact congrArg (fun fn => ProbComp.eval
      ((mkToSingleLazyStep j kAdv tbl B a r (some p) >>= fn).run fun q' => pure (H q')))
      (funext fun resp => by cases resp <;> rfl)

private theorem eval_mkLazy_start_eq [NeZero q] [SMul (ZMod q) G]
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {m j : ℕ} (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State) :
    ProbComp.eval ((singleLoop m j isReal a kv fv B m none).run fun p => pure (H p)) =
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
    cases isReal <;>
      simp only [singleLoop, Bool.false_eq_true, ↓reduceIte, saltedKhPrfTableLoop,
        saltedKhPrfRealLoop, saltedKhPrfMkHybridLoop, mkToSingleLazy, mkToSingleLazyStep,
        run_bind, run_sample, bind_assoc, ProbComp.eval_bind, ProbComp.eval_uniform] <;>
      exact congrArg (PMF.bind _) (funext fun _ =>
        (PMF.bind_const _ _).symm.trans (congrArg (PMF.bind _) (funext fun _ =>
          congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure]))))
  | succ m' =>
    have hstep (kAdv : Fin nKeys → ZMod q) := by
      have h := eval_lazyStep_eq_hybrid j hj isReal a H kAdv (Function.update kAdv ⟨j, hj⟩ kv)
        (hk_ag kAdv) fv B (fun tbl' => mkToSingleLazyStep j kAdv tbl' B a)
        (fun _ _ => rfl) (fun _ _ _ => rfl)
        (singleCont (m' + 1) j isReal a (Function.update kAdv ⟨j, hj⟩ kv ⟨j, hj⟩) fv B m')
        (fun r'' hr'' tbl' s'' x => by
          cases isReal
          · simpa only [singleCont, singleLoop, Bool.false_eq_true, ↓reduceIte] using
              eval_mkLazyLoop_eq_hybrid (m' + 1) j hj false a H kAdv
                (Function.update kAdv ⟨j, hj⟩ kv) (hk_ag kAdv) fv B m' r'' hr''
                (Nat.le_succ m') tbl' (s'', fv x)
          · simpa only [singleCont, singleLoop, ↓reduceIte, run_bind, run_query,
              ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
              eval_mkLazyLoop_eq_hybrid (m' + 1) j hj true a H kAdv
                (Function.update kAdv ⟨j, hj⟩ kv) (hk_ag kAdv) fv B m' r'' hr''
                (Nat.le_succ m') tbl'
                (s'', Function.update kAdv ⟨j, hj⟩ kv ⟨j, hj⟩ • H (a, x)))
        (m' + 1) le_rfl [] none
      simpa only [hk_eq kAdv] using h
    rw [singleLoop_succ]
    simp only [mkToSingleLazy, bind_assoc, run_bind, run_sample, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun kAdv =>
      (PMF.bind_const (PMF.uniformOfFintype (Fin nKeys × X → G)) _).symm.trans
        (Eq.trans ?_ (hstep kAdv)))
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp only [run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> rfl)

private noncomputable def mkHyb [NeZero q] [SMul (ZMod q) G] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {P : ℕ} (O : BitFixingOracle (Salt × X) G P) (m : ℕ)
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun k =>
    (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
      O.toPMF.bind fun H => (PMF.uniformOfFintype Salt).bind fun a =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop j a k f B m none).run fun p => pure (H p))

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
    simp only [singleLoop, Bool.false_eq_true, ↓reduceIte] at hs
    rw [hs]
    refine congrArg (PMF.bind _) (funext fun k => congrArg (PMF.bind _) (funext fun f => ?_))
    exact congrArg (fun prog => ProbComp.eval (prog.run fun p => pure (H p)))
      (mkHybridLoop_congr B a (j + 1) (fun _ _ => rfl)
        (fun i hi => (Function.update_of_ne (fun h : i = ⟨j, hj⟩ => by
          have hv : i.val = j := congrArg Fin.val h
          omega) 0 k).symm)
        m none)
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
    simp only [singleLoop, ↓reduceIte] at hs
    rw [hs]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    rw [← Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun f =>
      congrArg (fun prog : ProbOracleComp (fun _ : Salt × X => G) Bool =>
        ProbComp.eval (prog.run fun p => pure (H p))) ?_)
    have hcongr := mkHybridLoop_congr B a j
      (k₁ := Function.update k ⟨j, hj⟩ kv) (k₂ := Function.update k ⟨j, hj⟩ kv)
      (f₁ := overlayAt j fv0 [] f) (f₂ := e f)
      (fun i hi => by
        rw [← update_curry_eq_overlayAt hj fv0 f]
        exact Function.update_of_ne (fun h : i = ⟨j, hj⟩ => by
          have hv : i.val = j := congrArg Fin.val h
          omega) _ _)
      (fun _ _ => rfl) m none
    exact hcongr.symm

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
      from fun k f a => mkHybridLoop_congr B a 0 (fun _ h => absurd h (Nat.not_lt_zero _))
        (fun _ _ => rfl) m none, PMF.bind_const]
    simp only [bfromGame, evalAgainstOracle, saltedKhPrfMkRealExperiment, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    exact (PMF.bind_comm _ _ _).trans (congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _))
  have hL : mkHyb (q := q) O m B nKeys =
      bfromGame O (saltedKhPrfMkIdealExperiment (q := q) m) B := by
    unfold mkHyb
    simp_rw [show ∀ k f a, saltedKhPrfMkHybridLoop nKeys a k f B m none =
      saltedKhPrfMkHybridLoop nKeys a (fun _ => 0) f B m none
      from fun k f a => mkHybridLoop_congr B a nKeys (fun _ _ => rfl)
        (fun i h => absurd i.isLt (Nat.not_lt.mpr h)) m none, PMF.bind_const]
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
