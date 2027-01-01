/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Adaptive Pseudorandomness of Salted Random-Oracle VRFs in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive pseudorandomness
bounds (linear and balanced square-root forms) together with a sharp asymptotic `Negligible`
corollary for the salted random-oracle unique-output VRF defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedVRF.Defs`, reusing the slice-planting and key-hit
infrastructure of `CslibFrontier.Crypto.Models.AIROM.SaltedSlice`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedVrf_le`: concrete `(P, T)`-`BF-ROM` adaptive pseudorandomness
  bound `2 * P / (|Salt| * |K|) + 2 * (q + 2) * T / |K|`, valid at all boundaries `P = 0, q = 0,
  T = 0`.
* `Cslib.Crypto.AIROM.airom_saltedVrf_le`: concrete `(S, T)`-`AI-ROM` linear presampling bound.
* `Cslib.Crypto.AIROM.airom_saltedVrf_le_sqrt`: balanced square-root `(S, T)`-`AI-ROM` bound.
* `Cslib.Crypto.AIROM.negligible_airom_saltedVrf`: asymptotic `AI-ROM` pseudorandomness for
  polynomially bounded `(q, T)`, eventually `2 ^ n <= |K n|`, and `S n / (|Salt n| * |K n|)`
  negligible (with no redundant lower bound on `|Salt n|`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Private Blind Simulation and Slice-Planting Helpers -/

section Helpers

variable {Salt PK K X Out Proof State : Type}

private noncomputable def blindVrfDistinguish
    (H : SaltedVRFDomain Salt K X Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) (st : State) (y : Out) : ProbComp Bool :=
  (saltedVrfDistinguish a B st y).run fun d => pure (H d)

private noncomputable def blindVrfChallenge
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) (log : List X) (xStar : X) (stStar : State) :
    ProbOracleComp (fun _ : X × Proof => Out) Bool :=
  if xStar ∈ log then pure false
  else do
    let yStar ←
      if isReal then ProbOracleComp.query (xStar, spec.prove k₀ xStar)
      else ProbOracleComp.sample ($ᵗ Out)
    ProbOracleComp.sample (blindVrfDistinguish H a B stStar yStar)

private noncomputable def blindVrfLoop
    [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ℕ → List X → Option (State × (Out × Proof)) →
      ProbOracleComp (fun _ : X × Proof => Out) Bool
  | 0, log, st => do
    match ← ProbOracleComp.sample ((B (a, .inl st)).run fun d => pure (H d)) with
    | .guess b => pure b
    | .challenge xStar stStar => blindVrfChallenge spec k₀ isReal H a B log xStar stStar
    | .eval _ _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B (a, .inl st)).run fun d => pure (H d)) with
    | .guess b => pure b
    | .challenge xStar stStar => blindVrfChallenge spec k₀ isReal H a B log xStar stStar
    | .eval x st' =>
      let π := spec.prove k₀ x
      let out ← ProbOracleComp.query (x, π)
      blindVrfLoop spec k₀ isReal H a B r' (x :: log) (some (st', (out, π)))

private theorem cylinderAcc_sample_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R] (J : Finset D) (z : D → R) (p : ProbComp Bool) :
    cylinderAcc (uniformOracle D R) J z (ProbOracleComp.sample p) =
      (1 / (Fintype.card R : ℝ) ^ J.card) * Pr[p] := by
  rw [← uniformOracle_cylinder_toReal J z, ← cylinderAcc_pure_true]
  unfold cylinderAcc
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun H _ => ?_
  by_cases hJ : ∀ x ∈ J, H x = z x
  · simp [run_sample, run_pure]
  · simp [hJ]

private theorem cylinderAcc_sample_congr {D R α : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R)
    (p : ProbComp α) (f g : α → ProbOracleComp (fun _ : D => R) Bool)
    (h : ∀ v, cylinderAcc μ J z (f v) = cylinderAcc μ J z (g v)) :
    cylinderAcc μ J z (ProbOracleComp.sample p >>= f) =
      cylinderAcc μ J z (ProbOracleComp.sample p >>= g) := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m contP ih =>
    have hrew (k : α → ProbOracleComp (fun _ : D => R) Bool) :
        ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) contP) >>= k =
          OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) >>= k := by
      change ProbOracleComp.sample (OracleComp.query m >>= contP) >>= k = _
      rw [show ProbOracleComp.sample (OracleComp.query m >>= contP) =
          OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (contP a) from
            OracleComp.substitute_bind _ _ _]
      exact bind_assoc (m := ProbOracleComp (fun _ : D => R)) _ _ _
    rw [hrew f, hrew g, cylinderAcc_query_inl, cylinderAcc_query_inl]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => ih a)

private theorem cylinderAcc_challenge_eq
    [Fintype X] [DecidableEq X] [Fintype Proof] [DecidableEq Proof]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {J : Finset (X × Proof)} (z : X × Proof → Out) {p : X × Proof} (hp : p ∉ J)
    (next : Out → ProbComp Bool) :
    cylinderAcc (uniformOracle (X × Proof) Out) J z
        (ProbOracleComp.query p >>= fun y => ProbOracleComp.sample (next y)) =
      cylinderAcc (uniformOracle (X × Proof) Out) J z
        (ProbOracleComp.sample ($ᵗ Out) >>= fun y => ProbOracleComp.sample (next y)) := by
  have hOut : (Fintype.card Out : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Out)
  change cylinderAcc _ J z (OracleComp.query (Sum.inr p) >>= _) = _
  rw [cylinderAcc_split_coord _ z hp, cylinderAcc_sample_unif_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [cylinderAcc_sample_eq, cylinderAcc_sample_eq, Finset.card_insert_of_notMem hp, pow_succ]
  field_simp [hOut]

private theorem cylinderAcc_blindVrfLoop_eq
    [Fintype X] [DecidableEq X] [Fintype Proof] [DecidableEq Proof]
    [Fintype Out] [Nonempty Out] [DecidableEq Out]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ∀ (r : ℕ) (log : List X) (st : Option (State × (Out × Proof)))
      (J : Finset (X × Proof)) (z : X × Proof → Out),
      (∀ p ∈ J, p.1 ∈ log) →
      cylinderAcc (uniformOracle (X × Proof) Out) J z (blindVrfLoop spec k₀ true H a B r log st) =
        cylinderAcc (uniformOracle (X × Proof) Out) J z (blindVrfLoop spec k₀ false H a B r log st)
  | 0, log, st, J, z, hinv => by
    rw [blindVrfLoop, blindVrfLoop]
    refine cylinderAcc_sample_congr _ J z _ _ _ fun resp => ?_
    cases resp with
    | guess b => rfl
    | eval _ _ => rfl
    | challenge xStar stStar =>
      unfold blindVrfChallenge
      by_cases hmem : xStar ∈ log
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have hp : (xStar, spec.prove k₀ xStar) ∉ J := fun hm => hmem (hinv _ hm)
        exact cylinderAcc_challenge_eq z hp (blindVrfDistinguish H a B stStar)
  | r' + 1, log, st, J, z, hinv => by
    rw [blindVrfLoop, blindVrfLoop]
    refine cylinderAcc_sample_congr _ J z _ _ _ fun resp => ?_
    cases resp with
    | guess b => rfl
    | challenge xStar stStar =>
      unfold blindVrfChallenge
      by_cases hmem : xStar ∈ log
      · simp [hmem]
      · simp only [hmem, ↓reduceIte]
        have hp : (xStar, spec.prove k₀ xStar) ∉ J := fun hm => hmem (hinv _ hm)
        exact cylinderAcc_challenge_eq z hp (blindVrfDistinguish H a B stStar)
    | eval x st' =>
      dsimp only
      set p : X × Proof := (x, spec.prove k₀ x)
      change cylinderAcc _ J z (OracleComp.query (Sum.inr p) >>= _) =
        cylinderAcc _ J z (OracleComp.query (Sum.inr p) >>= _)
      by_cases hp : p ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hp, cylinderAcc_query_inr_mem _ z hp]
        exact cylinderAcc_blindVrfLoop_eq spec k₀ H a B r' (x :: log)
          (some (st', (z p, p.2))) J z fun q hq => List.mem_cons_of_mem x (hinv q hq)
      · rw [cylinderAcc_split_coord _ z hp, cylinderAcc_split_coord _ z hp]
        refine Finset.sum_congr rfl fun y _ =>
          cylinderAcc_blindVrfLoop_eq spec k₀ H a B r' (x :: log)
            (some (st', (y, p.2))) (insert p J) (Function.update z p y) fun q hq => ?_
        rcases Finset.mem_insert.mp hq with rfl | hqJ
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hinv q hqJ)

private theorem blindVrf_real_eq_ideal
    [Fintype X] [DecidableEq X] [Fintype Proof] [DecidableEq Proof]
    [Fintype Out] [Nonempty Out]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K)
    (H : SaltedVRFDomain Salt K X Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) (q : ℕ) :
    ∑ f : X × Proof → Out, (uniformOracle (X × Proof) Out f).toReal *
        Pr[(blindVrfLoop spec k₀ true H a B q [] none).run fun p => pure (f p)] =
      ∑ f : X × Proof → Out, (uniformOracle (X × Proof) Out f).toReal *
        Pr[(blindVrfLoop spec k₀ false H a B q [] none).run fun p => pure (f p)] := by
  classical
  have h := cylinderAcc_blindVrfLoop_eq spec k₀ H a B q [] none ∅
    (fun _ => Classical.choice ‹Nonempty Out›) (fun _ hm => absurd hm (Finset.notMem_empty _))
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal] using h

private noncomputable def hitVrfChallenge
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) (log : List X) (xStar : X) (stStar : State) :
    ProbComp Bool :=
  if xStar ∈ log then pure false
  else if isReal then
    evalFlag H a k false (B (a, .inr (stStar, f (xStar, spec.prove k₀ xStar))))
      (fun _ => pure false)
  else
    ($ᵗ Out) >>= fun yStar =>
      evalFlag H a k false (B (a, .inr (stStar, yStar))) (fun _ => pure false)

private noncomputable def hitVrfLoop
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ℕ → List X → Option (State × (Out × Proof)) → ProbComp Bool
  | 0, log, st =>
    evalFlag H a k false (B (a, .inl st)) fun resp =>
      match resp with
      | .guess _ => pure false
      | .challenge xStar stStar => hitVrfChallenge spec k₀ isReal H f a k B log xStar stStar
      | .eval _ _ => pure false
  | r' + 1, log, st =>
    evalFlag H a k false (B (a, .inl st)) fun resp =>
      match resp with
      | .guess _ => pure false
      | .challenge xStar stStar => hitVrfChallenge spec k₀ isReal H f a k B log xStar stStar
      | .eval x st' =>
        let π := spec.prove k₀ x
        hitVrfLoop spec k₀ isReal H f a k B r' (x :: log) (some (st', (f (x, π), π)))

private theorem abs_saltedVrfDistinguish_plant_sub_le [DecidableEq Salt] [DecidableEq K]
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) (st : State) (y : Out) :
    |Pr[(saltedVrfDistinguish a B st y).run fun d => pure (plantOracle a k H f d)] -
      Pr[blindVrfDistinguish H a B st y]| ≤
      Pr[evalFlag H a k false (B (a, .inr (st, y))) (fun _ => pure false)] := by
  let c : SaltedVRFAction X State → ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out)
      Bool
    | .guess b => pure b
    | _ => pure false
  have h1 : saltedVrfDistinguish a B st y = B (a, .inr (st, y)) >>= c := by
    unfold saltedVrfDistinguish
    exact congrArg (_ >>= ·) (funext fun r => by cases r <;> rfl)
  rw [blindVrfDistinguish, h1]
  exact abs_plant_step_le H f a k c c _ fun resp => by cases resp <;> simp [c]

private noncomputable def vrfRealStep [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (isReal : Bool) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) (r : ℕ) (log : List X) :
    SaltedVRFAction X State →
      ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool
  | .guess b => pure b
  | .challenge xStar stStar => saltedVrfChallenge spec isReal a k B log xStar stStar
  | .eval x st' =>
    match r with
    | 0 => pure false
    | r' + 1 =>
      let π := spec.prove k x
      ProbOracleComp.query (a, k, (x, π)) >>= fun out =>
        saltedVrfLoop spec isReal a k B r' (x :: log) (some (st', (out, π)))

private noncomputable def vrfBlindStep [Fintype Out] [Nonempty Out] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt)
    (B : SaltedVRFOnline Salt K X Out Proof State) (r : ℕ) (log : List X) :
    SaltedVRFAction X State →
      ProbOracleComp (fun _ : SaltedVRFDomain Salt K X Proof => Out) Bool
  | .guess b => pure b
  | .challenge xStar stStar =>
    ProbOracleComp.sample ((blindVrfChallenge spec k₀ isReal H a B log xStar stStar).run
      fun p => pure (f p))
  | .eval x st' =>
    match r with
    | 0 => pure false
    | r' + 1 =>
      let π := spec.prove k₀ x
      ProbOracleComp.sample
        ((blindVrfLoop spec k₀ isReal H a B r' (x :: log) (some (st', (f (x, π), π)))).run
          fun p => pure (f p))

private theorem abs_saltedVrfChallenge_plant_sub_le
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) (log : List X) (xStar : X) (stStar : State) :
    |Pr[(saltedVrfChallenge spec isReal a k B log xStar stStar).run
          fun d => pure (plantOracle a k H f d)] -
      Pr[(blindVrfChallenge spec k₀ isReal H a B log xStar stStar).run fun p => pure (f p)]| ≤
      Pr[hitVrfChallenge spec k₀ isReal H f a k B log xStar stStar] := by
  unfold saltedVrfChallenge blindVrfChallenge hitVrfChallenge
  by_cases hmem : xStar ∈ log
  · simp [hmem]
  · cases isReal with
    | true =>
      have hπ : spec.prove k xStar = spec.prove k₀ xStar := spec.prove_eq k k₀ xStar
      simpa [hmem, hπ, plantOracle, run_bind, run_query, run_sample] using
        abs_saltedVrfDistinguish_plant_sub_le H f a k B stStar (f (xStar, spec.prove k₀ xStar))
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte, run_bind, run_sample,
        ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card Out : ℝ)⁻¹),
        ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun yStar _ =>
          abs_saltedVrfDistinguish_plant_sub_le H f a k B stStar yStar)) (by positivity)

private theorem abs_saltedVrfLoop_plant_sub_blind_le
    [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt) (k : K)
    (B : SaltedVRFOnline Salt K X Out Proof State) :
    ∀ (r : ℕ) (log : List X) (st : Option (State × (Out × Proof))),
      |Pr[(saltedVrfLoop spec isReal a k B r log st).run fun d => pure (plantOracle a k H f d)] -
        Pr[(blindVrfLoop spec k₀ isReal H a B r log st).run fun p => pure (f p)]| ≤
        Pr[hitVrfLoop spec k₀ isReal H f a k B r log st]
  | r, log, st => by
    have hreal : saltedVrfLoop spec isReal a k B r log st =
        B (a, .inl st) >>= vrfRealStep spec isReal a k B r log := by
      cases r <;> rw [saltedVrfLoop] <;>
        exact congrArg (_ >>= ·) (funext fun resp => by cases resp <;> rfl)
    have hblind : Pr[(blindVrfLoop spec k₀ isReal H a B r log st).run fun p => pure (f p)] =
        Pr[(B (a, .inl st) >>= vrfBlindStep spec k₀ isReal H f a B r log).run
          fun d => pure (H d)] := by
      cases r <;> rw [blindVrfLoop, run_bind, run_sample, run_bind] <;>
        exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by
          cases resp <;> simp [vrfBlindStep, run_bind, run_query, run_sample]))
    have hhit : hitVrfLoop spec k₀ isReal H f a k B r log st =
        evalFlag H a k false (B (a, .inl st)) fun resp =>
          match resp with
          | .guess _ => pure false
          | .challenge xStar stStar => hitVrfChallenge spec k₀ isReal H f a k B log xStar stStar
          | .eval x st' => match r with
            | 0 => pure false
            | r' + 1 =>
              let π := spec.prove k₀ x
              hitVrfLoop spec k₀ isReal H f a k B r' (x :: log) (some (st', (f (x, π), π))) := by
      cases r <;> rfl
    rw [hreal, hblind, hhit]
    refine abs_plant_step_le H f a k _ _ _ fun resp => ?_
    cases resp with
    | guess b => simp [vrfRealStep, vrfBlindStep]
    | eval x st' =>
      cases r with
      | zero => simp [vrfRealStep, vrfBlindStep]
      | succ r' =>
        have hπ : spec.prove k x = spec.prove k₀ x := spec.prove_eq k k₀ x
        simpa [vrfRealStep, vrfBlindStep, hπ, plantOracle, run_bind, run_query, run_sample] using
          abs_saltedVrfLoop_plant_sub_blind_le spec k₀ isReal H f a k B r' (x :: log)
            (some (st', (f (x, spec.prove k₀ x), spec.prove k₀ x)))
    | challenge xStar stStar =>
      simpa [vrfRealStep, vrfBlindStep, run_sample] using
        abs_saltedVrfChallenge_plant_sub_le spec k₀ isReal H f a k B log xStar stStar

private theorem sum_hitVrfChallenge_le
    [Fintype K] [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    {T : ℕ} (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T)
    (log : List X) (xStar : X) (stStar : State) :
    ∑ k : K, Pr[hitVrfChallenge spec k₀ isReal H f a k B log xStar stStar] ≤ (T : ℝ) := by
  unfold hitVrfChallenge
  by_cases hmem : xStar ∈ log
  · simp only [hmem, ↓reduceIte, ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false,
      ENNReal.toReal_zero, Finset.sum_const_zero]
    positivity
  · have hdist (yStar : Out) :
        ∑ k : K, Pr[evalFlag H a k false (B (a, .inr (stStar, yStar))) (fun _ => pure false)] ≤
          (T : ℝ) := by
      simpa using sum_evalFlag_le H a (hB (a, .inr (stStar, yStar))) (fun _ _ => pure false)
        (C := 0) (by simp)
    cases isReal with
    | true => simpa [hmem] using hdist (f (xStar, spec.prove k₀ xStar))
    | false =>
      simp only [hmem, Bool.false_eq_true, ↓reduceIte, ProbComp.probability_bind,
        ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div,
        div_eq_inv_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun yStar _ => hdist yStar)
        (by positivity)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := Out))]

private theorem sum_hitVrfLoop_le
    [Fintype K] [Fintype Out] [Nonempty Out] [DecidableEq Salt] [DecidableEq K] [DecidableEq X]
    {T : ℕ} (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (H : SaltedVRFDomain Salt K X Proof → Out) (f : X × Proof → Out) (a : Salt)
    {B : SaltedVRFOnline Salt K X Out Proof State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List X) (st : Option (State × (Out × Proof))),
      ∑ k : K, Pr[hitVrfLoop spec k₀ isReal H f a k B r log st] ≤ (((r + 2) * T : ℕ) : ℝ)
  | 0, log, st => by
    simp_rw [hitVrfLoop]
    have hsum : (T : ℝ) + (T : ℝ) = (((0 + 2) * T : ℕ) : ℝ) := by
      push_cast
      ring
    refine (sum_evalFlag_le H a (hB (a, .inl st)) _ (C := (T : ℝ)) fun resp => ?_).trans_eq hsum
    cases resp with
    | guess _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | eval _ _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | challenge xStar stStar =>
      exact sum_hitVrfChallenge_le spec k₀ isReal H f a hB log xStar stStar
  | r' + 1, log, st => by
    simp_rw [hitVrfLoop]
    have hsum : (((r' + 2) * T : ℕ) : ℝ) + (T : ℝ) = (((r' + 1 + 2) * T : ℕ) : ℝ) := by
      push_cast
      ring
    refine (sum_evalFlag_le H a (hB (a, .inl st)) _ (C := (((r' + 2) * T : ℕ) : ℝ))
      fun resp => ?_).trans_eq hsum
    cases resp with
    | guess _ =>
      simp only [ProbComp.eval_pure, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero, Finset.sum_const_zero]
      positivity
    | eval x st' =>
      exact sum_hitVrfLoop_le spec k₀ isReal H f a hB r' (x :: log) _
    | challenge xStar stStar =>
      exact (sum_hitVrfChallenge_le spec k₀ isReal H f a hB log xStar stStar).trans
        (by exact_mod_cast Nat.le_mul_of_pos_left T (Nat.succ_pos (r' + 1)))

private theorem bfrom_saltedVrf_slice_le
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X]
    [Fintype Out] [Nonempty Out]
    [Fintype Proof] [DecidableEq Proof]
    {P q T : ℕ} (spec : SaltedVRFSpec PK K X Proof) (k₀ : K) (isReal : Bool)
    (O : BitFixingOracle (SaltedVRFDomain Salt K X Proof) Out P)
    (B : SaltedVRFOnline Salt K X Out Proof State) (hB : ∀ c, (B c).IsQueryBounded T) :
    let blindAvg (a : Salt) (H : SaltedVRFDomain Salt K X Proof → Out) : ℝ :=
      ∑ f : X × Proof → Out, (uniformOracle (X × Proof) Out f).toReal *
        Pr[(blindVrfLoop spec k₀ true H a B q [] none).run fun p => pure (f p)]
    |Pr[bfromGame O (saltedVrfExp spec isReal q) B] -
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal * blindAvg a H| ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  intro blindAvg
  have hK : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  have hdiff : Pr[bfromGame O (saltedVrfExp spec isReal q) B] -
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal * blindAvg a H =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
        ∑ H, (O.toPMF H).toReal *
          (Pr[(saltedVrfLoop spec isReal a k B q [] none).run fun d => pure (H d)] -
            blindAvg a H) := by
    have hr : Pr[bfromGame O (saltedVrfExp spec isReal q) B] =
        (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          ∑ H, (O.toPMF H).toReal *
            Pr[(saltedVrfLoop spec isReal a k B q [] none).run fun d => pure (H d)] := by
      rw [bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
      simp_rw [run_saltedVrfExp, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [hr, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hkconst : ∑ H, (O.toPMF H).toReal * blindAvg a H =
        (Fintype.card K : ℝ)⁻¹ * ∑ _k : K, ∑ H, (O.toPMF H).toReal * blindAvg a H := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hK]
    rw [hkconst, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
  rw [hdiff]
  have hblind_bounds (a : Salt) (H : SaltedVRFDomain Salt K X Proof → Out) :
      0 ≤ blindAvg a H ∧ blindAvg a H ≤ 1 :=
    ⟨Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      (Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
        (Probability.PMF.toReal_apply_le_one _ _)).trans_eq
        (Probability.PMF.sum_toReal (uniformOracle (X × Proof) Out))⟩
  have hslice := bfrom_slice_avg_le O
    (fun a k H => Pr[(saltedVrfLoop spec isReal a k B q [] none).run fun d => pure (H d)])
    (fun a H f => Pr[(blindVrfLoop spec k₀ isReal H a B q [] none).run fun p => pure (f p)])
    (fun a k H f => Pr[hitVrfLoop spec k₀ isReal H f a k B q [] none])
    blindAvg
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    hblind_bounds
    (fun a k H f => abs_saltedVrfLoop_plant_sub_blind_le spec k₀ isReal H f a k B q [] none)
    (fun a H f => sum_hitVrfLoop_le spec k₀ isReal H f a hB q [] none)
    (err := 0)
    (fun a H => by
      cases isReal
      · rw [← blindVrf_real_eq_ideal spec k₀ H a B q, sub_self, abs_zero]
      · simp [blindAvg])
  linarith

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Adaptive Pseudorandomness Bounds -/

section MainBounds

variable {Salt PK K X Out Proof State : Type}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype X] [DecidableEq X]
  [Fintype Out] [Nonempty Out]
  [Fintype Proof] [DecidableEq Proof]

/-- **BF-ROM Salted VRF Adaptive Pseudorandomness Bound.** Against any `P`-bit-fixing oracle `O`
on `Salt x K x (X x Proof) -> Out`, every adaptive `q`-evaluation-query adversary making at most
`T` random-oracle queries per round distinguishes `saltedVrfRealExp` from `saltedVrfIdealExp` with
advantage at most `2 * P / (|Salt| * |K|) + 2 * (q + 2) * T / |K|`. Valid at all boundaries
`P = 0, q = 0, T = 0`. -/
public theorem bfrom_saltedVrf_le {P q T : ℕ}
    (spec : SaltedVRFSpec PK K X Proof)
    (O : BitFixingOracle (SaltedVRFDomain Salt K X Proof) Out P)
    (B : SaltedVRFOnline Salt K X Out Proof State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedVrfRealExp spec q) B)
      (bfromGame O (saltedVrfIdealExp spec q) B) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  let k₀ : K := Classical.choice ‹Nonempty K›
  have hR := bfrom_saltedVrf_slice_le (q := q) spec k₀ true O B hB
  have hI := bfrom_saltedVrf_slice_le (q := q) spec k₀ false O B hB
  dsimp only at hR hI
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
  let m : ℝ := (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, ∑ H, (O.toPMF H).toReal *
    ∑ f : X × Proof → Out, (uniformOracle (X × Proof) Out f).toReal *
      Pr[(blindVrfLoop spec k₀ true H a B q [] none).run fun p => pure (f p)]
  have htri : |Pr[bfromGame O (saltedVrfExp spec true q) B] -
      Pr[bfromGame O (saltedVrfExp spec false q) B]| ≤
      |Pr[bfromGame O (saltedVrfExp spec true q) B] - m| +
      |Pr[bfromGame O (saltedVrfExp spec false q) B] - m| := by
    rw [abs_sub_comm (Pr[bfromGame O (saltedVrfExp spec false q) B]) m]
    exact abs_sub_le _ m _
  change |Pr[bfromGame O (saltedVrfExp spec true q) B] -
    Pr[bfromGame O (saltedVrfExp spec false q) B]| ≤ _
  exact htri.trans ((add_le_add hR hI).trans_eq (by ring))

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound (Linear Form).** Lifts `bfrom_saltedVrf_le`
via `airom_to_bfrom_distinguish_of_le` for any `1 <= P` and `0 < slack`. -/
public theorem airom_saltedVrf_le {S q T P : ℕ}
    (spec : SaltedVRFSpec PK K X Proof)
    (A : SaltedVRFAdversary Salt K X Out Proof State S)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedVrfRealGame spec q A) (saltedVrfIdealGame spec q A) : ℝ) ≤
      2 * (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        2 * (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        2 * Real.log 2 * ((S : ℝ) + slack) * (((q + 2) * T + (q + 1) : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedVrfRealExp spec q) (saltedVrfIdealExp spec q)
    (fun _ hB => isQueryBounded_saltedVrfRealExp spec hB)
    (fun _ hB => isQueryBounded_saltedVrfIdealExp spec hB)
    A hA hP hslack fun O σ => bfrom_saltedVrf_le spec O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted VRF Adaptive Pseudorandomness Bound (Balanced Square-Root Form).** Balances
`P = max 1 (ceil (sqrt ((S + slack) * T_exp * |Salt| * |K|)))` in `airom_saltedVrf_le`. -/
public theorem airom_saltedVrf_le_sqrt {S q T : ℕ}
    (spec : SaltedVRFSpec PK K X Proof)
    (A : SaltedVRFAdversary Salt K X Out Proof State S)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    let T_exp : ℝ := (((q + 2) * T + (q + 1) : ℕ) : ℝ)
    let SK : ℝ := (Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)
    (Game.advantage (saltedVrfRealGame spec q A) (saltedVrfIdealGame spec q A) : ℝ) ≤
      2 * (1 + Real.log 2) * Real.sqrt (((S : ℝ) + slack) * T_exp / SK) +
        2 / SK + 2 * (((q + 2) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + (2 : ℝ) ^ (-slack) := by
  intro T_exp SK
  set num : ℝ := ((S : ℝ) + slack) * T_exp
  set P : ℕ := max 1 (Nat.ceil (Real.sqrt (num * SK)))
  have hSK_pos : 0 < SK := by
    have : 0 < Fintype.card Salt := Fintype.card_pos
    have : 0 < Fintype.card K := Fintype.card_pos
    positivity
  have hnum_pos : 0 < num := by
    have hT : (0 : ℝ) < T_exp := by
      dsimp [T_exp]
      positivity
    exact mul_pos (by positivity) hT
  have hb := airom_saltedVrf_le (q := q) (P := P) spec A hA (le_max_left _ _) hslack
  have hP_ge : Real.sqrt (num * SK) ≤ (P : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hP_le : (P : ℝ) ≤ Real.sqrt (num * SK) + 1 := by
    have hcast : (P : ℝ) = max (1 : ℝ) (Nat.ceil (Real.sqrt (num * SK)) : ℝ) := by simp [P]
    rw [hcast]
    exact max_le (by linarith [Real.sqrt_nonneg (num * SK)])
      (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have ht1 : 2 * (P : ℝ) / SK ≤ 2 * Real.sqrt (num / SK) + 2 / SK := by
    have hs : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    refine (div_le_div_of_nonneg_right (by linarith : 2 * (P : ℝ) ≤ 2 * Real.sqrt (num * SK) + 2)
      hSK_pos.le).trans_eq ?_
    rw [add_div, Real.sqrt_div hnum_pos.le, Real.sqrt_mul hnum_pos.le]
    field_simp [hs.ne', hSK_pos.ne']
    calc Real.sqrt SK * (Real.sqrt num * Real.sqrt SK + 1)
        = Real.sqrt num * (Real.sqrt SK * Real.sqrt SK) + Real.sqrt SK := by ring
      _ = Real.sqrt num * SK + Real.sqrt SK := by rw [Real.mul_self_sqrt hSK_pos.le]
  have ht2 : 2 * Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ) ≤
      2 * Real.log 2 * Real.sqrt (num / SK) := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hs1 : 0 < Real.sqrt num := Real.sqrt_pos.mpr hnum_pos
    have hs2 : 0 < Real.sqrt SK := Real.sqrt_pos.mpr hSK_pos
    have hdiv : num / (P : ℝ) ≤ Real.sqrt (num / SK) :=
      (div_le_div_of_nonneg_left hnum_pos.le (Real.sqrt_pos.mpr (mul_pos hnum_pos hSK_pos))
        hP_ge).trans_eq <| by
        rw [Real.sqrt_mul hnum_pos.le, Real.sqrt_div hnum_pos.le]
        field_simp [hs1.ne', hs2.ne']
        rw [Real.sq_sqrt hnum_pos.le]
    calc 2 * Real.log 2 * ((S : ℝ) + slack) * T_exp / (P : ℝ)
        = 2 * Real.log 2 * (num / (P : ℝ)) := by
          dsimp only [num]
          ring
      _ ≤ 2 * Real.log 2 * Real.sqrt (num / SK) := by gcongr
  linarith

end MainBounds

/-! ### Asymptotic `AI-ROM` Security -/

/-- **Asymptotic `AI-ROM` Salted VRF Adaptive Pseudorandomness.** For polynomially bounded `(q, T)`,
eventually `2 ^ n <= |K n|`, and `S n / (|Salt n| * |K n|)` negligible, every eventually
`T n`-query-bounded `(S n, T n)`-`AI-ROM` adversary family has negligible distinguishing advantage.
No lower bound on `|Salt n|` beyond `[Nonempty (Salt n)]` is required. -/
public theorem negligible_airom_saltedVrf
    {Salt PK K X Out Proof State : ℕ → Type} {S q T : ℕ → ℕ}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    [∀ n, Fintype (Proof n)] [∀ n, DecidableEq (Proof n)]
    (spec : ∀ n, SaltedVRFSpec (PK n) (K n) (X n) (Proof n))
    (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) : ℝ≥0) * (Fintype.card (K n) : ℝ≥0))))
    (hK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (A : ∀ n, SaltedVRFAdversary (Salt n) (K n) (X n) (Out n) (Proof n) (State n) (S n))
    (hA : ∀ᶠ n in Filter.atTop, (A n).IsQueryBounded (T n)) :
    Negligible (fun n =>
      Game.advantage (saltedVrfRealGame (spec n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (q n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => (q n + 2) * T n + (q n + 1)
  let poly2 : ℕ → ℕ := fun n => 2 + 2 * ((q n + 2) * T n)
  have hpoly1 : PolynomiallyBounded poly1 := by fun_prop
  have hpoly2 : PolynomiallyBounded poly2 := by fun_prop
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedVrfRealGame (spec n) (q n) (A n))
        (saltedVrfIdealGame (spec n) (q n) (A n)) : ℝ) ≤
        4 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
            ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) +
          (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hK, hA] with n hKn hAn
    have hsqrt := airom_saltedVrf_le_sqrt (q := q n) (spec n) (A n) hAn
      (slack := ((n + 1 : ℕ) : ℝ)) (by positivity)
    dsimp only at hsqrt
    have hSK_ge : (2 : ℝ) ^ n ≤ (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by
      exact_mod_cast hKn.trans (Nat.le_mul_of_pos_left _ (Fintype.card_pos (α := Salt n)))
    have hlog : 2 * (1 + Real.log 2) ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hrad : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (poly1 n : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        ((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ) := by
      rw [add_mul, add_div, mul_div_right_comm, mul_div_right_comm, ← add_mul]
      gcongr
    have hts : 2 * (1 + Real.log 2) * Real.sqrt (((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (poly1 n : ℝ) /
        ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ))) ≤
        4 * Real.sqrt (((S n : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) +
          ((n + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) * (poly1 n : ℝ)) :=
      mul_le_mul hlog (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg _) (by norm_num)
    have ht2 : 2 / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤ 2 / (2 : ℝ) ^ n := by
      gcongr
    have ht3 : 2 * (((q n + 2) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        2 * (((q n + 2) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      gcongr
      exact_mod_cast hKn
    have hpoly2_eq : 2 / (2 : ℝ) ^ n + 2 * (((q n + 2) * T n : ℕ) : ℝ) / (2 : ℝ) ^ n =
        (poly2 n : ℝ) / (2 : ℝ) ^ n := by
      simp only [poly2]
      push_cast
      ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hsqrt
    linarith
  have hSK' : Negligible (fun n => (S n : ℝ≥0) /
      ((Fintype.card (Salt n) * Fintype.card (K n) : ℕ) : ℝ≥0)) := by
    simpa only [Nat.cast_mul] using hSK
  negligible eventually hle

end Cslib.Crypto.AIROM
