/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Defs
public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform

/-!
# Internal Lazy-Table Hybrid Helpers for Shared-Salt Multi-Key Salted Key-Homomorphic PRFs

Internal helper lemmas supporting
`CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.MultiKey`:

* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.overlayAt`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.update_curry_eq_overlayAt`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.uniform_overlayAt_empty`: lazy-table overlay
  function and its uniformity identity when the table is empty.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.uniform_bind_update`: single-coordinate resampling
  via `Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.mkHybridLoop_congr`: unified congruence lemma
  for `saltedKhPrfMkHybridLoop` (subsuming endpoint and single-coordinate congruences).
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.swap2_to_outer`: commute two outer `PMF.bind`
  draws past two inner `PMF.bind` draws.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.eval_lazyStep_eq_hybrid`: generic lazy-table step
  equivalence against `saltedKhPrfMkHybridLoop`.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.mkSingleLoop`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.mkSingleCont`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.eval_mkLazyStep_eq_hybrid`,
  `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.eval_mkLazy_start_eq`: multi-step and initial-round
  equivalences for lazy single-key hybrid adapters.
* `Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal.advantage_telescope_le`: telescoping triangle
  inequality for `Game.advantage`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open Cslib.Probability Cslib.ProbOracleComp

/-- Overlay a challenge function `fv` at key index `j` and a lazy association list `tbl` over a
background function table `f`. -/
@[expose] public def overlayAt {nKeys : ℕ} {X G : Type} [DecidableEq X] (j : ℕ) (fv : X → G)
    (tbl : List ((Fin nKeys × X) × G)) (f : Fin nKeys × X → G) (i : Fin nKeys) (x : X) : G :=
  if i.val = j then fv x else (tbl.lookup (i, x)).getD (f (i, x))

private theorem overlayAt_cons_of_none {nKeys : ℕ} {X G : Type} [DecidableEq X] {j : ℕ}
    (fv : X → G) (tbl : List ((Fin nKeys × X) × G)) (f : Fin nKeys × X → G)
    {i : Fin nKeys} {x : X} (y : G) (hnone : tbl.lookup (i, x) = none) :
    overlayAt j fv (((i, x), y) :: tbl) f = overlayAt j fv tbl (Function.update f (i, x) y) := by
  funext i' x'
  by_cases heq : (i', x') = (i, x)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    simp [overlayAt, hnone]
  · have hbeq : ((i', x') == (i, x)) = false := beq_false_of_ne heq
    simp [overlayAt, List.lookup_cons, hbeq, Function.update_of_ne heq]

/-- Updating slice `j` of a curried table agrees with `overlayAt` on an empty lazy table. -/
public theorem update_curry_eq_overlayAt {nKeys : ℕ} {X G : Type} [DecidableEq X] {j : ℕ}
    (hj : j < nKeys) (fv : X → G) (f : Fin nKeys × X → G) :
    Function.update (Equiv.curry (Fin nKeys) X G f) ⟨j, hj⟩ fv = overlayAt j fv [] f := by
  funext i x
  by_cases heq : i.val = j
  · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
    subst hfin
    simp [overlayAt]
  · have hne : i ≠ ⟨j, hj⟩ := fun h => heq (congrArg Fin.val h)
    simp [overlayAt, heq, Function.update_of_ne hne]

/-- Resampling coordinate `i` of a uniform function preserves `(k, k i)`. -/
public theorem uniform_bind_update {ι α ε : Type} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (i : ι) (F : (ι → α) → α → PMF ε) :
    ((PMF.uniformOfFintype (ι → α)).bind fun k => F k (k i)) =
    ((PMF.uniformOfFintype (ι → α)).bind fun k =>
      (PMF.uniformOfFintype α).bind fun v => F (Function.update k i v) v) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => i)
    (fun _ _ => rfl) fun k => F k (k i)]
  simp only [Function.update_self]

/-- Overlaying a uniform slice `fv` at `j` on top of a uniform background table `f` with an empty
lazy table yields a uniform function table. -/
public theorem uniform_overlayAt_empty {nKeys : ℕ} {X G ε : Type} [Fintype X] [DecidableEq X]
    [Fintype G] [Nonempty G] {j : ℕ} (hj : j < nKeys) (F : (Fin nKeys → X → G) → PMF ε) :
    ((PMF.uniformOfFintype (X → G)).bind fun fv =>
      (PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        F (overlayAt j fv [] f)) =
    (PMF.uniformOfFintype (Fin nKeys → X → G)).bind F := by
  let e : (Fin nKeys × X → G) ≃ (Fin nKeys → X → G) := Equiv.curry (Fin nKeys) X G
  rw [PMF.bind_comm]
  calc _ = (PMF.uniformOfFintype (Fin nKeys → X → G)).bind fun f =>
          (PMF.uniformOfFintype (X → G)).bind fun fv =>
            F (Function.update f ⟨j, hj⟩ fv) := by
        rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv e, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun f =>
          congrArg (PMF.bind _) (funext fun fv =>
            congrArg F (update_curry_eq_overlayAt hj fv f).symm))
    _ = _ := (uniform_bind_update ⟨j, hj⟩ fun f _ => F f).symm

/-- `saltedKhPrfMkHybridLoop j` depends only on `f i` for `i < j` and `k i` for `j ≤ i`. -/
public theorem mkHybridLoop_congr {q nKeys : ℕ} {Salt X G State : Type} [SMul (ZMod q) G]
    (B : SaltedKhPrfMkOnline nKeys Salt X G State) (a : Salt) (j : ℕ)
    {k₁ k₂ : Fin nKeys → ZMod q} {f₁ f₂ : Fin nKeys → X → G}
    (hf : ∀ i : Fin nKeys, i.val < j → f₁ i = f₂ i)
    (hk : ∀ i : Fin nKeys, j ≤ i.val → k₁ i = k₂ i) :
    ∀ (r : ℕ) (st : Option (State × G)),
      saltedKhPrfMkHybridLoop j a k₁ f₁ B r st =
      saltedKhPrfMkHybridLoop j a k₂ f₂ B r st
  | 0, _ => rfl
  | r' + 1, st => by
    simp only [saltedKhPrfMkHybridLoop]
    refine congrArg (B (a, st) >>= ·) (funext fun resp => ?_)
    cases resp with
    | guess _ => rfl
    | eval i x s' =>
      by_cases hlt : i.val < j
      · simp only [hlt, ↓reduceIte, hf i hlt]
        exact mkHybridLoop_congr B a j hf hk r' (some (s', f₂ i x))
      · simp only [hlt, ↓reduceIte, hk i (Nat.le_of_not_lt hlt)]
        exact congrArg (ProbOracleComp.query (a, x) >>= ·) (funext fun h =>
          mkHybridLoop_congr B a j hf hk r' (some (s', k₂ i • h)))

/-- Swap two outer `PMF.bind` draws past two inner `PMF.bind` draws. -/
public theorem swap2_to_outer {α β γ δ ε : Type}
    (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ) (μ₄ : PMF δ) (F : α → β → γ → δ → PMF ε) :
    (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => μ₄.bind fun d => F a b c d) =
    (μ₃.bind fun c => μ₄.bind fun d => μ₁.bind fun a => μ₂.bind fun b => F a b c d) := by
  calc _ = μ₁.bind fun a => μ₃.bind fun c => μ₂.bind fun b => μ₄.bind fun d => F a b c d :=
        congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)
    _ = μ₃.bind fun c => μ₁.bind fun a => μ₂.bind fun b => μ₄.bind fun d => F a b c d :=
        PMF.bind_comm _ _ _
    _ = μ₃.bind fun c => μ₁.bind fun a => μ₄.bind fun d => μ₂.bind fun b => F a b c d :=
        congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
          PMF.bind_comm _ _ _))
    _ = _ := congrArg (PMF.bind _) (funext fun _ => PMF.bind_comm _ _ _)

/-- Generic equivalence between one round of a lazy-sampling multi-key adapter and
`saltedKhPrfMkHybridLoop`. -/
public theorem eval_lazyStep_eq_hybrid {q nKeys : ℕ} {Salt X G State : Type}
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (j : ℕ) (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kAdv kHyb : Fin nKeys → ZMod q) (hk : ∀ i : Fin nKeys, j < i.val → kAdv i = kHyb i)
    (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (step : List ((Fin nKeys × X) × G) → ℕ → Option (State × G) →
      ProbOracleComp (fun _ : Salt × X => G)
        (SaltedKhPrfAction X (ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G))))
    (hzero : ∀ tbl s', step tbl 0 s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval _ _ _ => pure (.guess false))
    (hsucc : ∀ tbl r s', step tbl (r + 1) s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval i x st' =>
        if i.val < j then
          match tbl.lookup (i, x) with
          | some y => step tbl r (some (st', y))
          | none => do
            let y ← ProbOracleComp.sample ($ᵗ G)
            step (((i, x), y) :: tbl) r (some (st', y))
        else if i.val = j then pure (.eval x (r, st', kAdv, tbl))
        else do
          let h ← ProbOracleComp.query (a, x)
          step tbl r (some (st', kAdv i • h)))
    (cont : X → ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G) →
      ProbOracleComp (fun _ : Salt × X => G) Bool)
    {rMax : ℕ}
    (hcont : ∀ r'' ≤ rMax, ∀ tbl s'' x,
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((cont x (r'', s'', kAdv, tbl)).run fun p => pure (H p))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r''
          (some (s'', if isReal then kHyb ⟨j, hj⟩ • H (a, x) else fv x))).run
          fun p => pure (H p)))) :
    ∀ (r' : ℕ), r' ≤ rMax + 1 → ∀ (tbl : List ((Fin nKeys × X) × G)) (s' : Option (State × G)),
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((step tbl r' s' >>= fun
          | .guess b => pure b
          | .eval x st' => cont x st').run fun p => pure (H p))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r' s').run fun p => pure (H p))) := by
  intro r'
  induction r' with
  | zero =>
    intro _ tbl s'
    refine congrArg (PMF.bind _) (funext fun _ => ?_)
    simp only [hzero, saltedKhPrfMkHybridLoop, bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun resp => by cases resp <;> simp [run_pure])
  | succ r'' ih =>
    intro hrr tbl s'
    simp only [hsucc, saltedKhPrfMkHybridLoop, bind_assoc, run_bind, ProbComp.eval_bind]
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
          have hih_y (y : G) := ih (by omega) (((i, x), y) :: tbl) (some (s'', y))
          simp only [run_bind, ProbComp.eval_bind] at hih_y
          refine (congrArg (PMF.bind _) (funext hih_y)).trans ?_
          rw [PMF.bind_comm (PMF.uniformOfFintype G)]
          simp_rw [overlayAt_cons_of_none fv tbl _ _ hlu]
          rw [← uniform_bind_update (i, x) fun f y =>
            ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
              (overlayAt j fv tbl f) B r'' (some (s'', y))).run fun p => pure (H p))]
          exact congrArg (PMF.bind _) (funext fun _ => by simp [overlayAt, hne_j, hlu])
      · by_cases heq : i.val = j
        · have hfin : i = ⟨j, hj⟩ := Fin.ext heq
          subst hfin
          simp only [hlt, ↓reduceIte]
          cases isReal <;> simpa [overlayAt] using hcont r'' (by omega) tbl s'' x
        · have hnot' : ¬ i.val < if isReal then j else j + 1 := by
            cases isReal <;> simp <;> omega
          simp only [hlt, heq, hnot', ↓reduceIte, run_bind, ProbComp.eval_bind,
            run_query, ProbComp.eval_pure, PMF.pure_bind, hk i (by omega)]
          simpa only [bind_assoc, run_bind, ProbComp.eval_bind] using
            ih (by omega) tbl (some (s'', kHyb i • H (a, x)))

/-- Single-key game loop dispatch used by lazy multi-key hybrid reductions. -/
@[expose] public noncomputable def mkSingleLoop {q : ℕ} {Salt X G S : Type} [SMul (ZMod q) G]
    (isReal : Bool) (a : Salt) (kv : ZMod q) (fv : X → G)
    (single : SaltedKhPrfOnline Salt X G S) :
    ℕ → Option (S × G) → ProbOracleComp (fun _ : Salt × X => G) Bool :=
  if isReal then saltedKhPrfRealLoop a kv single else saltedKhPrfTableLoop a fv single

/-- Single-key continuation after a lazy hybrid step emits `.eval x st'`. -/
@[expose] public noncomputable def mkSingleCont {q : ℕ} {Salt X G S : Type} [SMul (ZMod q) G]
    (isReal : Bool) (a : Salt) (kv : ZMod q) (fv : X → G)
    (single : SaltedKhPrfOnline Salt X G S) (rem' : ℕ) (x : X) (st' : S) :
    ProbOracleComp (fun _ : Salt × X => G) Bool :=
  if isReal then do
    let h ← ProbOracleComp.query (a, x)
    mkSingleLoop isReal a kv fv single rem' (some (st', kv • h))
  else mkSingleLoop isReal a kv fv single rem' (some (st', fv x))

/-- Multi-step equivalence between a lazy-table step/online adapter and
`saltedKhPrfMkHybridLoop`. -/
public theorem eval_mkLazyStep_eq_hybrid {q nKeys : ℕ} {Salt X G State : Type}
    [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G] [SMul (ZMod q) G]
    (m j : ℕ) (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kAdv kHyb : Fin nKeys → ZMod q) (hk : ∀ i : Fin nKeys, j < i.val → kAdv i = kHyb i)
    (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (step : List ((Fin nKeys × X) × G) → ℕ → Option (State × G) →
      ProbOracleComp (fun _ : Salt × X => G)
        (SaltedKhPrfAction X (ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G))))
    (single : SaltedKhPrfOnline Salt X G
      (ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G)))
    (hzero : ∀ tbl s', step tbl 0 s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval _ _ _ => pure (.guess false))
    (hsucc : ∀ tbl r s', step tbl (r + 1) s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval i x st' =>
        if i.val < j then
          match tbl.lookup (i, x) with
          | some y => step tbl r (some (st', y))
          | none => do
            let y ← ProbOracleComp.sample ($ᵗ G)
            step (((i, x), y) :: tbl) r (some (st', y))
        else if i.val = j then pure (.eval x (r, st', kAdv, tbl))
        else do
          let h ← ProbOracleComp.query (a, x)
          step tbl r (some (st', kAdv i • h)))
    (hsome : ∀ tbl r s' y,
      single (a, some ((r, s', kAdv, tbl), y)) = step tbl (min m r) (some (s', y))) :
    ∀ (rem r : ℕ), r ≤ rem → rem ≤ m →
      ∀ (tbl : List ((Fin nKeys × X) × G)) (st : Option (State × G)),
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun _f =>
        ProbComp.eval ((step tbl r st >>= fun
          | .guess b => pure b
          | .eval x st' => mkSingleCont isReal a (kHyb ⟨j, hj⟩) fv single (rem - 1) x st').run
          fun q' => pure (H q'))) =
      ((PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a kHyb
          (overlayAt j fv tbl f) B r st).run fun q' => pure (H q')))
  | 0, r, hr, _, tbl, st => by
    obtain rfl : r = 0 := by omega
    simp only [hzero, saltedKhPrfMkHybridLoop, bind_assoc, run_bind, ProbComp.eval_bind]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _)
      (funext fun resp => by cases resp <;> simp [run_pure]))
  | rem' + 1, r, hr, hrem, tbl, st => by
    refine eval_lazyStep_eq_hybrid j hj isReal a H kAdv kHyb hk fv B step hzero hsucc
      _ (fun r'' hr'' tbl' s'' x => ?_) r hr tbl st
    have hloop (y : G) : mkSingleLoop isReal a (kHyb ⟨j, hj⟩) fv single rem'
        (some ((r'', s'', kAdv, tbl'), y)) = step tbl' r'' (some (s'', y)) >>= fun
          | .guess b => pure b
          | .eval x' st' =>
            mkSingleCont isReal a (kHyb ⟨j, hj⟩) fv single (rem' - 1) x' st' := by
      cases rem' with
      | zero =>
        obtain rfl : r'' = 0 := by omega
        cases isReal <;> simp only [mkSingleLoop, Bool.false_eq_true, ↓reduceIte,
          saltedKhPrfTableLoop, saltedKhPrfRealLoop, hsome, Nat.min_zero, hzero, bind_assoc] <;>
          exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
      | succ rem'' =>
        cases isReal <;> simp only [mkSingleLoop, mkSingleCont, Bool.false_eq_true, ↓reduceIte,
          saltedKhPrfTableLoop, saltedKhPrfRealLoop, hsome, Nat.add_sub_cancel,
          Nat.min_eq_right (le_trans hr'' (Nat.le_of_succ_le hrem))] <;>
          exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
    cases isReal
    · simpa only [mkSingleCont, Nat.add_sub_cancel, ↓reduceIte, Bool.false_eq_true, hloop] using
        eval_mkLazyStep_eq_hybrid m j hj false a H kAdv kHyb hk fv B step single
          hzero hsucc hsome rem' r'' hr'' (by omega) tbl' (some (s'', fv x))
    · simpa only [mkSingleCont, Nat.add_sub_cancel, ↓reduceIte, run_bind, run_query,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, hloop] using
        eval_mkLazyStep_eq_hybrid m j hj true a H kAdv kHyb hk fv B step single
          hzero hsucc hsome rem' r'' hr'' (by omega) tbl' (some (s'', kHyb ⟨j, hj⟩ • H (a, x)))

/-- Initial-round equivalence between `mkSingleLoop` and `saltedKhPrfMkHybridLoop` at `m` steps. -/
public theorem eval_mkLazy_start_eq {q nKeys : ℕ} {Salt X G State : Type}
    [NeZero q] [SMul (ZMod q) G] [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]
    {m j : ℕ} (hj : j < nKeys) (isReal : Bool) (a : Salt) (H : Salt × X → G)
    (kv : ZMod q) (fv : X → G) (B : SaltedKhPrfMkOnline nKeys Salt X G State)
    (step : (Fin nKeys → ZMod q) → List ((Fin nKeys × X) × G) → ℕ → Option (State × G) →
      ProbOracleComp (fun _ : Salt × X => G)
        (SaltedKhPrfAction X (ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G))))
    (single : SaltedKhPrfOnline Salt X G
      (ℕ × State × (Fin nKeys → ZMod q) × List ((Fin nKeys × X) × G)))
    (hzero : ∀ kAdv tbl s', step kAdv tbl 0 s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval _ _ _ => pure (.guess false))
    (hsucc : ∀ kAdv tbl r s', step kAdv tbl (r + 1) s' = B (a, s') >>= fun
      | .guess b => pure (.guess b)
      | .eval i x st' =>
        if i.val < j then
          match tbl.lookup (i, x) with
          | some y => step kAdv tbl r (some (st', y))
          | none => do
            let y ← ProbOracleComp.sample ($ᵗ G)
            step kAdv (((i, x), y) :: tbl) r (some (st', y))
        else if i.val = j then pure (.eval x (r, st', kAdv, tbl))
        else do
          let h ← ProbOracleComp.query (a, x)
          step kAdv tbl r (some (st', kAdv i • h)))
    (hnone : single (a, none) =
      ProbOracleComp.sample ($ᵗ (Fin nKeys → ZMod q)) >>= fun kAdv => step kAdv [] m none)
    (hsome : ∀ kAdv tbl r s' y,
      single (a, some ((r, s', kAdv, tbl), y)) = step kAdv tbl (min m r) (some (s', y))) :
    ProbComp.eval ((mkSingleLoop isReal a kv fv single m none).run fun p => pure (H p)) =
    (PMF.uniformOfFintype (Fin nKeys → ZMod q)).bind fun kAdv =>
      (PMF.uniformOfFintype (Fin nKeys × X → G)).bind fun f =>
        ProbComp.eval ((saltedKhPrfMkHybridLoop (if isReal then j else j + 1) a
          (Function.update kAdv ⟨j, hj⟩ kv) (overlayAt j fv [] f) B m none).run
          fun p => pure (H p)) := by
  have hstep (kAdv : Fin nKeys → ZMod q) := by
    simpa only [Function.update_self] using eval_mkLazyStep_eq_hybrid m j hj isReal a H kAdv
      (Function.update kAdv ⟨j, hj⟩ kv) (fun i hi => (Function.update_of_ne
        (fun h => Nat.ne_of_gt hi (congrArg Fin.val h)) _ _).symm) fv B (step kAdv) single
      (hzero kAdv) (hsucc kAdv) (hsome kAdv) m m le_rfl le_rfl [] none
  have hprog : mkSingleLoop isReal a kv fv single m none =
      ProbOracleComp.sample ($ᵗ (Fin nKeys → ZMod q)) >>= fun kAdv =>
        step kAdv [] m none >>= fun
          | .guess b => pure b
          | .eval x st' => mkSingleCont isReal a kv fv single (m - 1) x st' := by
    cases m with
    | zero =>
      cases isReal <;> simp only [mkSingleLoop, Bool.false_eq_true, ↓reduceIte,
        saltedKhPrfTableLoop, saltedKhPrfRealLoop, hnone, hzero, bind_assoc] <;>
        exact congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl))
    | succ m' =>
      cases isReal <;> simp only [mkSingleLoop, mkSingleCont, Bool.false_eq_true, ↓reduceIte,
        saltedKhPrfTableLoop, saltedKhPrfRealLoop, hnone, Nat.add_sub_cancel, bind_assoc] <;>
        exact congrArg (_ >>= ·) (funext fun _ =>
          congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl))
  rw [hprog, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  exact congrArg (PMF.bind _) (funext fun kAdv =>
    (PMF.bind_const (PMF.uniformOfFintype (Fin nKeys × X → G)) _).symm.trans (hstep kAdv))

/-- Telescoping triangle inequality for `Game.advantage` along a sequence of hybrid games. -/
public theorem advantage_telescope_le (hyb : ℕ → Game) :
    ∀ r : ℕ, (Game.advantage (hyb 0) (hyb r) : ℝ) ≤
      ∑ j : Fin r, (Game.advantage (hyb j.val) (hyb (j.val + 1)) : ℝ)
  | 0 => by simp
  | r' + 1 => by
    have htri : (Game.advantage (hyb 0) (hyb (r' + 1)) : ℝ) ≤
        (Game.advantage (hyb 0) (hyb r') : ℝ) + (Game.advantage (hyb r') (hyb (r' + 1)) : ℝ) := by
      exact_mod_cast Game.advantage_triangle (hyb 0) (hyb r') (hyb (r' + 1))
    rw [Fin.sum_univ_castSucc]
    exact htri.trans (add_le_add (advantage_telescope_le hyb r') le_rfl)

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
