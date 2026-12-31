/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle MAC Unforgeability in `BF-ROM` and `AI-ROM`

This module formalizes existential/strong unforgeability under adaptive chosen-message attacks
(EUF-CMA, coinciding with SUF-CMA for deterministic MACs) for the salted random-oracle MAC
`H(a, k, m)` in the bit-fixing random oracle model (`BF-ROM`) and the auxiliary-input random
oracle model (`AI-ROM`), reusing the presampling engine of `CslibFrontier.Crypto.Models.AIROM.Core`.
It also gives a zero-online-query preprocessing attack on the unsalted MAC (`Salt = Unit`) and a
concrete separation witness showing that salting is necessary against large advice.

## Main definitions

* `Cslib.Crypto.AIROM.saltedMacLoop`: adaptive `r`-signing-query interaction loop against
  `H(a, k, m)` with arbitrary adversary state `State`.
* `Cslib.Crypto.AIROM.saltedMacExp`, `Cslib.Crypto.AIROM.saltedMacGame`: the salted MAC
  chosen-message forgery experiment and its `AI-ROM` game.
* `Cslib.Crypto.AIROM.unsaltedTableAdversary`: zero-RO-query, one-signing-query preprocessing
  adversary storing a tag-to-tag lookup table for the unsalted MAC `H((), k, m)`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedMac_le`: concrete `(P, T)`-`BF-ROM` forgery upper bound
  `P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|`.
* `Cslib.Crypto.AIROM.airom_saltedMac_le`, `Cslib.Crypto.AIROM.airom_saltedMac_le_two`: concrete
  `(S, T)`-`AI-ROM` forgery upper bounds obtained via `airom_to_bfrom_search_of_le`.
* `Cslib.Crypto.AIROM.negligible_airom_saltedMac`: asymptotic unforgeability for polynomially
  bounded `(q, T)` and arbitrary advice `S` satisfying
  `(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|`.
* `Cslib.Crypto.AIROM.succProbability_unsaltedTableAdversary_ge`: lower bound on the unsalted
  zero-RO-query table attack probability.
* `Cslib.Crypto.AIROM.salted_vs_unsalted_mac_separation`: concrete separation witness on
  `K = R = BitString 3`, `M = Bool`, `S = 24`, `q = 1`, `T = 0` (`>= 1/2` unsalted vs `< 1/2`
  for `Salt = BitString 30`).
-/

public section

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salted Random-Oracle MAC Experiment -/

/-- Adaptive `r`-signing-query loop for the salted random-oracle MAC `H(a, k, m)`.
At each round, `B (a, st)` either requests a signature `Sum.inl (m, st')` (answered with
`H(a, k, m)` while prepending `m` to `log`) or submits a forgery `Sum.inr (m, t)` (accepted iff
`m not in log` and `H(a, k, m) = t`). If all `r` signing queries are spent and `B` requests another
signature, the experiment rejects with `false`. -/
@[expose] noncomputable def saltedMacLoop {Salt K M R State : Type}
    [DecidableEq M] [DecidableEq R] (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → List M → Option (State × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
  | r, log, st => do
    let resp ← B (a, st)
    match resp with
    | Sum.inr (m, t) =>
      let t' ← ProbOracleComp.query (a, k, m)
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query (a, k, m)
        saltedMacLoop a k B r' (m :: log) (some (st', t))

/-- Salted random-oracle MAC EUF-CMA experiment with `q` signing queries: sample a public salt
`a` uniform in `Salt` and secret key `k` uniform in `K`, then run
`saltedMacLoop a k B q [] none`. -/
@[expose] noncomputable def saltedMacExp {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq R] (q : ℕ)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ProbOracleComp (fun _ : Salt × K × M => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedMacLoop a k B q [] none

/-- The `AI-ROM` EUF-CMA game for the salted random-oracle MAC `H(a, k, m)`. -/
@[expose] noncomputable def saltedMacGame {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R))) :
    Game :=
  airomGame (saltedMacExp q) A

private theorem isQueryBounded_saltedMacLoop {Salt K M R State : Type}
    [DecidableEq M] [DecidableEq R] {T : ℕ} (a : Salt) (k : K)
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)),
      (saltedMacLoop a k B r log st).IsQueryBounded ((r + 1) * (T + 1))
  | 0, log, st => by
    unfold saltedMacLoop
    refine ((hB (a, st)).bind (m := 1) fun resp => ?_).mono (by simp)
    cases resp with
    | inr p => exact (IsQueryBounded.query (a, k, p.1)).bind fun _ => .pure _ 0
    | inl _ => exact .pure false 1
  | r' + 1, log, st => by
    unfold saltedMacLoop
    have heq : T + (1 + (r' + 1) * (T + 1)) = (r' + 2) * (T + 1) := by ring
    refine ((hB (a, st)).bind fun resp => ?_).mono heq.le
    cases resp with
    | inr p =>
      exact ((IsQueryBounded.query (a, k, p.1)).bind fun _ => .pure _ 0).mono (by omega)
    | inl p =>
      exact (IsQueryBounded.query (a, k, p.1)).bind fun t =>
        isQueryBounded_saltedMacLoop a k hB r' (p.1 :: log) (some (p.2, t))

/-- `saltedMacExp q` lifts a per-round `T`-query adversary to a `((q + 1) * (T + 1))`-query
experiment. -/
theorem isQueryBounded_saltedMacExp {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq R] {q T : ℕ}
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedMacExp q B).IsQueryBounded ((q + 1) * (T + 1)) := by
  unfold saltedMacExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_saltedMacLoop a k hB q [] none

/-! ### Private Slice-Planting and Blind Simulation Helpers -/

section Helpers

variable {Salt K M R State : Type}

private def plantSlice [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (s : Finset M) [DecidablePred (· ∈ s)]
    (H : Salt × K × M → R) (f : M → R) : Salt × K × M → R :=
  fun x => if x.1 = a ∧ x.2.1 = k ∧ x.2.2 ∈ s then f x.2.2 else H x

private def plantOracle [DecidableEq Salt] [DecidableEq K]
    (a : Salt) (k : K) (H : Salt × K × M → R) (f : M → R) : Salt × K × M → R :=
  fun x => if x.1 = a ∧ x.2.1 = k then f x.2.2 else H x

private theorem zeroBF_toPMF_eq_uniformOracle
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] :
    (⟨∅, Nat.zero_le 0, fun _ => Classical.choice ‹Nonempty R›⟩ :
      BitFixingOracle M R 0).toPMF = uniformOracle M R := by
  classical
  let O₀ : BitFixingOracle M R 0 := ⟨∅, Nat.zero_le 0, fun _ => Classical.choice ‹Nonempty R›⟩
  ext f
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have hcyl := O₀.toPMF_cylinder_toReal (J := Finset.univ) (Finset.disjoint_empty_right _) f
  have hset : {g : M → R | ∀ x ∈ (Finset.univ : Finset M), g x = f x} = {f} := by
    ext g; simp [funext_iff]
  rw [hset, Probability.PMF.toOuterMeasure_apply_toReal] at hcyl
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.card_univ] at hcyl
  simpa [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun] using hcyl

private theorem uniformOracle_bind_update_uniform
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] (m : M) :
    ((uniformOracle M R).bind fun f => (PMF.uniformOfFintype R).map fun y =>
      Function.update f m y) = uniformOracle M R := by
  classical
  rw [← zeroBF_toPMF_eq_uniformOracle (M := M) (R := R)]
  exact BitFixingOracle.toPMF_bind_update_uniform _ (Finset.notMem_empty m)

private theorem toPMF_bind_plantSlice
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × M) R P) (a : Salt) (k : K) :
    ∀ (s : Finset M), (∀ m ∈ s, (a, k, m) ∉ O.fixed) →
      (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantSlice a k s H f) = O.toPMF := by
  intro s
  induction s using Finset.induction with
  | empty =>
    intro _
    have h0 (H : Salt × K × M → R) :
        ((uniformOracle M R).map fun f => plantSlice a k ∅ H f) = PMF.pure H := by
      ext y
      have heq (f : M → R) : plantSlice a k ∅ H f = H := funext fun _ => by simp [plantSlice]
      simp only [PMF.map_apply, heq, PMF.pure_apply, tsum_fintype]
      by_cases hy : y = H
      · simp only [hy, ↓reduceIte]
        exact (tsum_fintype (uniformOracle M R)).symm.trans (PMF.tsum_coe _)
      · simp [hy]
    exact (congrArg (O.toPMF.bind ·) (funext h0)).trans (PMF.bind_pure _)
  | @insert m s hms ih =>
    intro hdisj
    have hm : (a, k, m) ∉ O.fixed := hdisj m (Finset.mem_insert_self m s)
    have hcomm (H : Salt × K × M → R) (f : M → R) (y : R) :
        plantSlice a k (insert m s) H (Function.update f m y) =
          plantSlice a k s (Function.update H (a, k, m) y) f := by
      funext ⟨a', k', m'⟩
      by_cases h0 : (a', k', m') = (a, k, m)
      · rcases Prod.mk.inj h0 with ⟨rfl, hkm⟩; rcases Prod.mk.inj hkm with ⟨rfl, rfl⟩
        simp [plantSlice, hms]
      · simp only [plantSlice, Finset.mem_insert, Function.update_of_ne h0]
        by_cases h2 : a' = a ∧ k' = k ∧ m' ∈ s
        · have hm' : m' ≠ m := fun h => hms (h ▸ h2.2.2)
          simp [h2, Function.update_of_ne hm']
        · have h1 : ¬ (a' = a ∧ k' = k ∧ (m' = m ∨ m' ∈ s)) := by
            rintro ⟨rfl, rfl, rfl | hms'⟩ <;> [exact h0 rfl; exact h2 ⟨rfl, rfl, hms'⟩]
          simp [h2, h1]
    have hstep (H : Salt × K × M → R) :
        ((uniformOracle M R).map fun f => plantSlice a k (insert m s) H f) =
          (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle M R).map fun f =>
              plantSlice a k s (Function.update H (a, k, m) y) f := by
      conv_lhs => rw [← uniformOracle_bind_update_uniform (M := M) (R := R) m]
      simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, hcomm]
      rw [PMF.bind_comm]
    calc (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantSlice a k (insert m s) H f)
        = (O.toPMF.bind fun H => (PMF.uniformOfFintype R).bind fun y =>
            (uniformOracle M R).map fun f => plantSlice a k s (Function.update H (a, k, m) y) f) :=
          congrArg (O.toPMF.bind ·) (funext hstep)
      _ = ((O.toPMF.bind fun H => (PMF.uniformOfFintype R).map fun y =>
            Function.update H (a, k, m) y).bind fun H =>
              (uniformOracle M R).map fun f => plantSlice a k s H f) := by
          simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
      _ = O.toPMF := by
          rw [O.toPMF_bind_update_uniform hm,
            ih fun m' hm' => hdisj m' (Finset.mem_insert_of_mem hm')]

private theorem toPMF_bind_plantOracle
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R]
    {P : ℕ} (O : BitFixingOracle (Salt × K × M) R P) (a : Salt) (k : K)
    (hfree : ∀ m : M, (a, k, m) ∉ O.fixed) :
    (O.toPMF.bind fun H => (uniformOracle M R).map fun f => plantOracle a k H f) = O.toPMF := by
  have heq : (fun (H : Salt × K × M → R) (f : M → R) => plantSlice a k Finset.univ H f) =
      plantOracle a k := by funext H f x; simp [plantSlice, plantOracle]
  simpa only [heq] using toPMF_bind_plantSlice O a k Finset.univ fun m _ => hfree m

private theorem sum_mul_scalar_sum_comm_local {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (c : ℝ) (f : ι → κ → ℝ) :
    (∑ i : ι, a i * (c * ∑ j : κ, f i j)) = c * ∑ j : κ, ∑ i : ι, a i * f i j := by
  trans ∑ i : ι, ∑ j : κ, c * (a i * f i j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

private theorem inv_mul_sum_fin_le_local (m : ℕ) (f : Fin (m + 1) → ℝ) {B : ℝ}
    (h : ∀ a, f a ≤ B) :
    ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ a : Fin (m + 1), f a ≤ B :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h a) (by positivity)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (by positivity), one_mul]

private noncomputable def blindCall {α : Type} (H : Salt × K × M → R)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) :
    ProbOracleComp (fun _ : M => R) α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun m => OracleComp.query (Sum.inl m)) (fun x => pure (H x))) p

private theorem isQueryBounded_blindCall_zero {α : Type} (H : Salt × K × M → R)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) :
    (blindCall H p).IsQueryBounded 0 := by
  induction p using OracleComp.induction with
  | pure a => exact .pure a 0
  | query_bind q cont ih =>
    unfold blindCall at ih ⊢
    change ProbOracleComp.IsQueryBounded
      (OracleComp.interpret _ (OracleComp.query q >>= cont)) 0
    rw [OracleComp.interpret_bind, OracleComp.interpret_query]
    cases q with
    | inl m =>
      simpa [OracleComp.sumHandler] using
        (OracleComp.IsCostBounded.query (cost := Sum.elim (fun _ => 0) (fun _ => 1))
          (Sum.inl m)).bind ih
    | inr x =>
      simpa [OracleComp.sumHandler] using (OracleComp.IsCostBounded.pure (H x) 0).bind ih

private theorem run_blindCall {α : Type} (H : Salt × K × M → R) (f : M → R)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) :
    ProbOracleComp.run (blindCall H p) (fun m => pure (f m)) =
      ProbOracleComp.run p (fun x => pure (H x)) := by
  induction p using OracleComp.induction with
  | pure a => rfl
  | query_bind q cont ih =>
    unfold blindCall at ih ⊢
    change ProbOracleComp.run (OracleComp.interpret _ (OracleComp.query q >>= cont)) _ =
      ProbOracleComp.run (OracleComp.query q >>= cont) _
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, run_bind, run_bind]
    cases q with
    | inl m =>
      simp only [OracleComp.sumHandler, ih]; rfl
    | inr x =>
      simp only [OracleComp.sumHandler, run_pure, pure_bind, ih]; rfl

private noncomputable def blindMacLoop [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (a : Salt)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → List M → Option (State × R) → ProbOracleComp (fun _ : M => R) Bool
  | r, log, st => do
    let resp ← blindCall H (B (a, st))
    match resp with
    | Sum.inr (m, t) =>
      let t' ← ProbOracleComp.query m
      return decide (m ∉ log ∧ t' = t)
    | Sum.inl (m, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let t ← ProbOracleComp.query m
        blindMacLoop H a B r' (m :: log) (some (st', t))

private theorem cylinderAcc_bind_of_isQueryBounded_zero {α : Type}
    [Fintype M] [DecidableEq M] [Fintype R] [DecidableEq R]
    (μ : PMF (M → R)) (J : Finset M) (z : M → R)
    {p : ProbOracleComp (fun _ : M => R) α} (hp : p.IsQueryBounded 0)
    (cont : α → ProbOracleComp (fun _ : M => R) Bool) {C : ℝ}
    (hcont : ∀ v, cylinderAcc μ J z (cont v) ≤ C) :
    cylinderAcc μ J z (p >>= cont) ≤ C := by
  generalize hk : (0 : ℕ) = k at hp
  induction hp with
  | pure v _ => simpa only [pure_bind] using hcont v
  | liftBind q next _ _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero] at hk
      rw [bind_assoc, cylinderAcc_query_inl]
      exact inv_mul_sum_fin_le_local m _ fun c => ih c hk
    | inr _ => simp at hk

private theorem cylinderAcc_verify_le
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (log : List M) (z : M → R) (m : M) (t : R) :
    cylinderAcc (uniformOracle M R) log.toFinset z
      (ProbOracleComp.query m >>= fun t' => pure (decide (m ∉ log ∧ t' = t))) ≤
      (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hcyl_unif (J : Finset M) (w : M → R) :
      Pr[uniformOracle M R, {f | ∀ x ∈ J, f x = w x}] = 1 / (Fintype.card R : ℝ) ^ J.card := by
    rw [← zeroBF_toPMF_eq_uniformOracle (M := M) (R := R)]
    exact BitFixingOracle.toPMF_cylinder_toReal _ (Finset.disjoint_empty_right J) w
  by_cases hm : m ∈ log.toFinset
  · have hml : m ∈ log := List.mem_toFinset.mp hm
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_query_inr_mem _ z hm]
    simp only [hml, not_true_eq_false, false_and, decide_false, cylinderAcc_pure_false]
    positivity
  · have hml : m ∉ log := fun h => hm (List.mem_toFinset.mpr h)
    change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
    rw [cylinderAcc_split_coord _ z hm, Finset.sum_eq_single t]
    · simp only [hml, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
        hcyl_unif, Finset.card_insert_of_notMem hm, pow_succ]
      have : (1 : ℝ) / ((Fintype.card R : ℝ) ^ log.toFinset.card * (Fintype.card R : ℝ)) =
          1 / (Fintype.card R : ℝ) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
        field_simp [hR_pos.ne']
      exact this.le
    · intro y _ hne; simp [hne, cylinderAcc_pure_false]
    · intro h; exact absurd (Finset.mem_univ _) h

private theorem cylinderAcc_blindMacLoop_le
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    (H : Salt × K × M → R) (a : Salt)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)) (z : M → R),
      cylinderAcc (uniformOracle M R) log.toFinset z (blindMacLoop H a B r log st) ≤
        (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card)
  | 0, log, st, z => by
    unfold blindMacLoop
    refine cylinderAcc_bind_of_isQueryBounded_zero _ _ _ (isQueryBounded_blindCall_zero H _) _ ?_
    rintro (p | p)
    · rw [cylinderAcc_pure_false]; positivity
    · exact cylinderAcc_verify_le log z p.1 p.2
  | r' + 1, log, st, z => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    unfold blindMacLoop
    refine cylinderAcc_bind_of_isQueryBounded_zero _ _ _ (isQueryBounded_blindCall_zero H _) _ ?_
    rintro (⟨m, st'⟩ | ⟨m, t⟩)
    · change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) ≤ _
      by_cases hm : m ∈ log.toFinset
      · have hfin : (m :: log).toFinset = log.toFinset := by
          ext x; simp only [List.toFinset_cons, Finset.mem_insert, or_iff_right_iff_imp]
          exact fun h => h ▸ hm
        rw [cylinderAcc_query_inr_mem _ z hm]
        simpa only [hfin] using cylinderAcc_blindMacLoop_le H a B r' (m :: log) (some (st', z m)) z
      · rw [cylinderAcc_split_coord _ z hm]
        calc ∑ y : R, cylinderAcc (uniformOracle M R) (insert m log.toFinset)
                (Function.update z m y) (blindMacLoop H a B r' (m :: log) (some (st', y)))
            ≤ ∑ _y : R, (1 / (Fintype.card R : ℝ)) *
                (1 / (Fintype.card R : ℝ) ^ (log.toFinset.card + 1)) := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hstep := cylinderAcc_blindMacLoop_le H a B r' (m :: log) (some (st', y))
                (Function.update z m y)
              rwa [List.toFinset_cons, Finset.card_insert_of_notMem hm] at hstep
          _ = (1 / (Fintype.card R : ℝ)) * (1 / (Fintype.card R : ℝ) ^ log.toFinset.card) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
              field_simp [hR_pos.ne']
    · exact cylinderAcc_verify_le log z m t

private def flagKeyOracle [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) :
    (Salt × K × M) → StateT Bool ProbComp R :=
  fun q s => pure (H q, s || decide (q.1 = a ∧ q.2.1 = k))

private noncomputable def hitMacLoop
    [DecidableEq Salt] [DecidableEq K] [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ℕ → Option (State × R) → ProbComp Bool
  | r, st => do
    let (resp, hit) ← (ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false
    if hit then return true
    else match resp with
      | Sum.inr _ => return false
      | Sum.inl (m, st') =>
        match r with
        | 0 => return false
        | r' + 1 => hitMacLoop H f a k B r' (some (st', f m))

private def evalFlag {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (s : Bool)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) (next : α → ProbComp Bool) :
    ProbComp Bool :=
  (ProbOracleComp.runState p (flagKeyOracle H a k)).run s >>=
    fun vh => if vh.2 then pure true else next vh.1

private theorem evalFlag_true {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K)
    (p : ProbOracleComp (fun _ : Salt × K × M => R) α) (next : α → ProbComp Bool) :
    Pr[evalFlag H a k true p next] = 1 := by
  induction p using OracleComp.induction with
  | pure v => simp [evalFlag, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      have heq : evalFlag H a k true (PFunctor.FreeM.bind (OracleComp.query (Sum.inl m)) cont)
          next = ProbComp.unifFin m >>= fun c => evalFlag H a k true (cont c) next := by
        change evalFlag H a k true (OracleComp.query (Sum.inl m) >>= cont) next = _
        simp only [evalFlag, runState_bind]; rfl
      rw [heq, ProbComp.probability_bind]
      simp_rw [ih]
      simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal,
        Fintype.card_fin, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (by positivity)
    | inr q =>
      have heq : evalFlag H a k true (PFunctor.FreeM.bind (OracleComp.query (Sum.inr q)) cont)
          next = evalFlag H a k true (cont (H q)) next := by
        change evalFlag H a k true (ProbOracleComp.query q >>= cont) next = _
        rw [evalFlag, runState_bind, runState_query, evalFlag]
        have hst : (flagKeyOracle H a k q >>=
            fun x => ProbOracleComp.runState (cont x) (flagKeyOracle H a k)) true =
            ProbOracleComp.runState (cont (H q)) (flagKeyOracle H a k) true := by
          simp only [Bind.bind, StateT.bind, flagKeyOracle, Bool.true_or]; rfl
        exact congrArg (· >>= fun vh => if vh.2 then pure true else next vh.1) hst
      rw [heq, ih (H q)]

private theorem prob_evalFlag_inl {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : Salt × K × M => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inl m) >>= cont) next] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalFlag H a k false (cont c) next] := by
  have heq : evalFlag H a k false (OracleComp.query (Sum.inl m) >>= cont) next =
      ProbComp.unifFin m >>= fun c => evalFlag H a k false (cont c) next := by
    simp only [evalFlag, runState_bind]; rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalFlag_inr {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt) (k : K) (q : Salt × K × M)
    (cont : R → ProbOracleComp (fun _ : Salt × K × M => R) α)
    (next : α → ProbComp Bool) :
    Pr[evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next] =
      if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) next] := by
  have heq : evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) next =
      evalFlag H a k (decide (q.1 = a ∧ q.2.1 = k)) (cont (H q)) next := by
    change evalFlag H a k false (ProbOracleComp.query q >>= cont) next = _
    rw [evalFlag, runState_bind, runState_query, evalFlag]
    have hst : (flagKeyOracle H a k q >>=
        fun x => ProbOracleComp.runState (cont x) (flagKeyOracle H a k)) false =
        ProbOracleComp.runState (cont (H q)) (flagKeyOracle H a k)
          (decide (q.1 = a ∧ q.2.1 = k)) := by
      simp only [Bind.bind, StateT.bind, flagKeyOracle, Bool.false_or]; rfl
    exact congrArg (· >>= fun vh => if vh.2 then pure true else next vh.1) hst
  rw [heq]
  by_cases h : q.1 = a ∧ q.2.1 = k <;> simp [h, evalFlag_true]

private theorem plant_step_le_blind_add_hit {α : Type} [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    {p : ProbOracleComp (fun _ : Salt × K × M => R) α}
    (c₁ c₂ : α → ProbOracleComp (fun _ : Salt × K × M => R) Bool) (h : α → ProbComp Bool)
    (hbase : ∀ v, Pr[(c₁ v).run fun x => pure (plantOracle a k H f x)] ≤
      Pr[(c₂ v).run fun x => pure (H x)] + Pr[h v]) :
    Pr[(p >>= c₁).run fun x => pure (plantOracle a k H f x)] ≤
      Pr[(p >>= c₂).run fun x => pure (H x)] + Pr[evalFlag H a k false p h] := by
  induction p using OracleComp.induction with
  | pure v => simpa [evalFlag, runState_pure, pure_bind] using hbase v
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= c₁) _] ≤
        Pr[ProbOracleComp.run ((OracleComp.query (Sum.inl m) >>= cont) >>= c₂) _] +
          Pr[evalFlag H a k false (OracleComp.query (Sum.inl m) >>= cont) h]
      rw [bind_assoc, prob_run_query_inl, bind_assoc, prob_run_query_inl, prob_evalFlag_inl]
      calc ((m + 1 : ℕ) : ℝ)⁻¹ *
            ∑ c, Pr[ProbOracleComp.run (cont c >>= c₁) fun x => pure (plantOracle a k H f x)]
          ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c,
              (Pr[ProbOracleComp.run (cont c >>= c₂) fun x => pure (H x)] +
                Pr[evalFlag H a k false (cont c) h]) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, mul_add]
    | inr q =>
      change Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr q) >>= cont) >>= c₁) _] ≤
        Pr[ProbOracleComp.run ((OracleComp.query (Sum.inr q) >>= cont) >>= c₂) _] +
          Pr[evalFlag H a k false (OracleComp.query (Sum.inr q) >>= cont) h]
      rw [bind_assoc, prob_run_query_inr, bind_assoc, prob_run_query_inr, prob_evalFlag_inr]
      by_cases hqk : q.1 = a ∧ q.2.1 = k
      · rw [ite_eq_left hqk]
        have h1 : Pr[ProbOracleComp.run (cont (plantOracle a k H f q) >>= c₁)
            fun x => pure (plantOracle a k H f x)] ≤ 1 := Probability.PMF.toReal_apply_le_one _ _
        have h2 : 0 ≤ Pr[ProbOracleComp.run (cont (H q) >>= c₂) fun x => pure (H x)] :=
          ENNReal.toReal_nonneg
        linarith
      · rw [ite_eq_right hqk, show plantOracle a k H f q = H q by simp [plantOracle, hqk]]
        exact ih (H q)

private theorem sum_evalFlag_le {α : Type} [Fintype K] [DecidableEq Salt] [DecidableEq K]
    (H : Salt × K × M → R) (a : Salt)
    {p : ProbOracleComp (fun _ : Salt × K × M => R) α} {n : ℕ}
    (hp : p.IsQueryBounded n) (next : K → α → ProbComp Bool) {C : ℝ}
    (hnext : ∀ v, ∑ k : K, Pr[next k v] ≤ C) :
    ∑ k : K, Pr[evalFlag H a k false p (next k)] ≤ C + (n : ℝ) := by
  induction hp with
  | pure v m =>
    have h := hnext v
    have hrew (k : K) : Pr[evalFlag H a k false (pure v) (next k)] = Pr[next k v] := by
      simp [evalFlag, runState_pure, pure_bind]
    simp_rw [hrew]; linarith [Nat.cast_nonneg (α := ℝ) m]
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inl d) cont) (next k)] =
            ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)] :=
        prob_evalFlag_inl H a k d cont (next k)
      trans ∑ k : K, ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, Pr[evalFlag H a k false (cont c) (next k)]
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · rw [← Finset.mul_sum, Finset.sum_comm]; exact inv_mul_sum_fin_le_local d _ ih
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (k : K) :
          Pr[evalFlag H a k false (PFunctor.FreeM.liftBind (Sum.inr q) cont) (next k)] =
            if q.1 = a ∧ q.2.1 = k then 1 else Pr[evalFlag H a k false (cont (H q)) (next k)] :=
        prob_evalFlag_inr H a k q cont (next k)
      trans ∑ k : K, (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
          Pr[evalFlag H a k false (cont (H q)) (next k)])
      · exact le_of_eq (Finset.sum_congr rfl fun k _ => hrew k)
      · by_cases ha : q.1 = a
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2.1), ite_eq_left ⟨ha, rfl⟩]
          have hrest : ∑ k ∈ Finset.univ.erase q.2.1,
              (if q.1 = a ∧ q.2.1 = k then (1 : ℝ) else
                Pr[evalFlag H a k false (cont (H q)) (next k)]) ≤ C + (m : ℝ) :=
            calc _ = ∑ k ∈ Finset.univ.erase q.2.1,
                  Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_congr rfl fun k hk => by simp [Ne.symm (Finset.ne_of_mem_erase hk)]
              _ ≤ ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
              _ ≤ C + (m : ℝ) := ih (H q)
          push_cast; linarith
        · calc _ = ∑ k : K, Pr[evalFlag H a k false (cont (H q)) (next k)] :=
                Finset.sum_congr rfl fun k _ => by simp [ha]
            _ ≤ C + (m : ℝ) := ih (H q)
            _ ≤ C + ((m + 1 : ℕ) : ℝ) := by push_cast; linarith

private theorem saltedMacLoop_plant_le_blind_add_hit
    [DecidableEq Salt] [DecidableEq K] [DecidableEq M] [DecidableEq R]
    (H : Salt × K × M → R) (f : M → R) (a : Salt) (k : K)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))) :
    ∀ (r : ℕ) (log : List M) (st : Option (State × R)),
      Pr[(saltedMacLoop a k B r log st).run fun x => pure (plantOracle a k H f x)] ≤
        Pr[(blindMacLoop H a B r log st).run fun m => pure (f m)] +
          Pr[hitMacLoop H f a k B r st]
  | 0, log, st => by
    let c₁ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) =>
          ProbOracleComp.query (a, k, m) >>= fun t' => pure (decide (m ∉ log ∧ t' = t))
      | .inl _ => pure false
    let c₂ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) => ProbOracleComp.sample (pure (decide (m ∉ log ∧ f m = t)))
      | .inl _ => pure false
    have hblind : Pr[(blindMacLoop H a B 0 log st).run fun m => pure (f m)] =
        Pr[(B (a, st) >>= c₂).run fun x => pure (H x)] := by
      unfold blindMacLoop; dsimp only; rw [run_bind, run_blindCall, run_bind]
      exact congrArg (Pr[·]) <| congrArg
        (ProbOracleComp.run (B (a, st)) (fun x => pure (H x)) >>= ·) <| funext fun resp => by
          cases resp <;> simp [c₂, run_query, run_pure]
    have hreal : saltedMacLoop a k B 0 log st = (B (a, st) >>= c₁) := by
      rw [saltedMacLoop]; congr 1; funext resp; cases resp <;> rfl
    have hhit : Pr[hitMacLoop H f a k B 0 st] =
        Pr[evalFlag H a k false (B (a, st)) (fun _ => pure false)] := by
      unfold hitMacLoop evalFlag
      exact congrArg (Pr[·]) <| congrArg
        ((ProbOracleComp.runState (B (a, st)) (flagKeyOracle H a k)).run false >>= ·) <|
        funext fun ⟨resp, hit⟩ => by cases hit <;> cases resp <;> rfl
    rw [hreal, hhit, hblind]
    exact plant_step_le_blind_add_hit H f a k c₁ c₂ _ fun resp => by
      cases resp <;> simp [c₁, c₂, plantOracle, run_query, run_pure]
  | r' + 1, log, st => by
    let c₁ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) =>
          ProbOracleComp.query (a, k, m) >>= fun t' => pure (decide (m ∉ log ∧ t' = t))
      | .inl (m, st') => ProbOracleComp.query (a, k, m) >>= fun t =>
          saltedMacLoop a k B r' (m :: log) (some (st', t))
    let c₂ : (M × State) ⊕ (M × R) → ProbOracleComp (fun _ : Salt × K × M => R) Bool
      | .inr (m, t) => ProbOracleComp.sample (pure (decide (m ∉ log ∧ f m = t)))
      | .inl (m, st') => ProbOracleComp.sample
          ((blindMacLoop H a B r' (m :: log) (some (st', f m))).run fun m => pure (f m))
    have hblind : Pr[(blindMacLoop H a B (r' + 1) log st).run fun m => pure (f m)] =
        Pr[(B (a, st) >>= c₂).run fun x => pure (H x)] := by
      unfold blindMacLoop; dsimp only; rw [run_bind, run_blindCall, run_bind]
      exact congrArg (Pr[·]) <| congrArg
        (ProbOracleComp.run (B (a, st)) (fun x => pure (H x)) >>= ·) <| funext fun resp => by
          cases resp <;> simp [c₂, run_bind, run_query, run_pure, run_sample]
    have hreal : saltedMacLoop a k B (r' + 1) log st = (B (a, st) >>= c₁) := by rw [saltedMacLoop]
    have hhit : Pr[hitMacLoop H f a k B (r' + 1) st] =
        Pr[evalFlag H a k false (B (a, st)) (fun resp => match resp with
          | .inr _ => pure false
          | .inl (m, st') => hitMacLoop H f a k B r' (some (st', f m)))] := by rw [hitMacLoop]; rfl
    rw [hreal, hhit, hblind]
    exact plant_step_le_blind_add_hit H f a k c₁ c₂ _ fun resp => by
      cases resp with
      | inr p => simp [c₁, c₂, plantOracle, run_query, run_pure]
      | inl p =>
        simpa [c₁, c₂, plantOracle, run_bind, run_query, run_sample] using
          saltedMacLoop_plant_le_blind_add_hit H f a k B r' (p.1 :: log) (some (p.2, f p.1))

private theorem sum_hitMacLoop_le
    [Fintype K] [DecidableEq Salt] [DecidableEq K] [DecidableEq M] [DecidableEq R]
    {T : ℕ} (H : Salt × K × M → R) (f : M → R) (a : Salt)
    {B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R))}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × R)),
      ∑ k : K, Pr[hitMacLoop H f a k B r st] ≤ (((r + 1) * T : ℕ) : ℝ)
  | 0, st => by
    have heq (k : K) : hitMacLoop H f a k B 0 st =
        evalFlag H a k false (B (a, st)) (fun _ => pure false) := by
      unfold hitMacLoop evalFlag; congr 1; funext ⟨resp, hit⟩; cases hit <;> cases resp <;> rfl
    simp_rw [heq]
    simpa using sum_evalFlag_le H a (hB (a, st)) (fun _ _ => pure false) (C := 0) (by simp)
  | r' + 1, st => by
    unfold hitMacLoop
    refine (sum_evalFlag_le H a (hB (a, st))
      (fun k resp => match resp with
        | .inr _ => pure false
        | .inl (m, st') => hitMacLoop H f a k B r' (some (st', f m)))
      (C := (((r' + 1) * T : ℕ) : ℝ)) fun resp => ?_).trans_eq (by push_cast; ring)
    cases resp with
    | inr _ =>
      have : (0 : ℝ) ≤ ((r' + 1) * T : ℕ) := Nat.cast_nonneg _
      simpa using this
    | inl p => exact sum_hitMacLoop_le H f a hB r' (some (p.2, f p.1))

private theorem bfrom_saltedMac_key_term_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (a : Salt) (k : K) :
    (∑ H : Salt × K × M → R, (O.toPMF H).toReal *
      Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)]) ≤
      (if k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1 then (1 : ℝ) else 0) +
        ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
          ∑ f : M → R, (uniformOracle M R f).toReal *
            (Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)] +
              Pr[hitMacLoop H f a k B q none]) := by
  by_cases hk : k ∈ (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  · rw [ite_eq_left hk]
    have hle1 : (∑ H : Salt × K × M → R, (O.toPMF H).toReal *
        Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)]) ≤ 1 :=
      (Finset.sum_le_sum fun H _ =>
        mul_le_mul_of_nonneg_left (Probability.PMF.toReal_apply_le_one _ _)
          ENNReal.toReal_nonneg).trans_eq (by simp [Probability.PMF.sum_toReal])
    have hnn : 0 ≤ ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
        ∑ f : M → R, (uniformOracle M R f).toReal *
          (Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)] +
            Pr[hitMacLoop H f a k B q none]) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
        Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg <|
          add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  · have hfree : ∀ m : M, (a, k, m) ∉ O.fixed := fun m hmem =>
      hk (Finset.mem_image.mpr ⟨(a, k, m), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
    have hplant := congrArg (fun ν : PMF (Salt × K × M → R) =>
      Pr[ν.bind fun H => ProbComp.eval ((saltedMacLoop a k B q [] none).run fun x => pure (H x))])
      (toPMF_bind_plantOracle O a k hfree).symm
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def,
      Probability.PMF.bind_apply_toReal] at hplant
    rw [ite_eq_right hk, zero_add, hplant]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    refine Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact saltedMacLoop_plant_le_blind_add_hit H f a k B q [] none

private theorem bfrom_saltedMac_key_avg_le
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q T : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
      ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
        Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] ≤
      (((O.fixed.filter fun x => x.1 = a).image fun x => x.2.1).card : ℝ) / (Fintype.card K : ℝ) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (Fintype.card R : ℝ) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let badKeys : Finset K := (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  let bTerm (H : Salt × K × M → R) : ℝ :=
    ∑ f : M → R, (uniformOracle M R f).toReal *
      Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)]
  let hTerm (k : K) (H : Salt × K × M → R) : ℝ :=
    ∑ f : M → R, (uniformOracle M R f).toReal * Pr[hitMacLoop H f a k B q none]
  have hblind : ∑ H, (O.toPMF H).toReal * bTerm H ≤ 1 / (Fintype.card R : ℝ) :=
    (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (by
      simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
        List.toFinset_nil, Finset.card_empty, pow_zero, div_one, mul_one] using
        cylinderAcc_blindMacLoop_le H a B q [] none (fun _ => Classical.choice ‹Nonempty R›))
      ENNReal.toReal_nonneg).trans_eq <| by
        rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have hhit : (Fintype.card K : ℝ)⁻¹ * ∑ k : K, ∑ H, (O.toPMF H).toReal * hTerm k H ≤
      (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
    have hsum_h : ∑ H, (O.toPMF H).toReal * ∑ k : K, hTerm k H ≤ (((q + 1) * T : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum fun H _ =>
        mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
      rw [Finset.sum_comm]
      have hrew : ∑ f : M → R, ∑ k : K, (uniformOracle M R f).toReal *
          Pr[hitMacLoop H f a k B q none] =
          ∑ f : M → R, (uniformOracle M R f).toReal *
            ∑ k : K, Pr[hitMacLoop H f a k B q none] :=
        Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      exact (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
        (sum_hitMacLoop_le H f a hB q none) ENNReal.toReal_nonneg).trans_eq
        (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
    rw [Finset.sum_comm, ← inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm).trans_le hsum_h)
      (by positivity)
  have hsum_le : ∑ k : K, ∑ H, (O.toPMF H).toReal *
      Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] ≤
      (badKeys.card : ℝ) + (Fintype.card K : ℝ) * (∑ H, (O.toPMF H).toReal * bTerm H) +
        ∑ k : K, ∑ H, (O.toPMF H).toReal * hTerm k H := by
    refine (Finset.sum_le_sum fun k _ => ?_ : _ ≤ ∑ k : K,
      ((if k ∈ badKeys then (1 : ℝ) else 0) + (∑ H, (O.toPMF H).toReal * bTerm H) +
        ∑ H, (O.toPMF H).toReal * hTerm k H)).trans_eq (by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])
    have hk := bfrom_saltedMac_key_term_le (q := q) O B a k
    have hsp : (∑ H, (O.toPMF H).toReal * ∑ f : M → R, (uniformOracle M R f).toReal *
        (Pr[(blindMacLoop H a B q [] none).run fun m => pure (f m)] +
          Pr[hitMacLoop H f a k B q none])) =
        (∑ H, (O.toPMF H).toReal * bTerm H) + ∑ H, (O.toPMF H).toReal * hTerm k H := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_add _ _ _)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (Fintype.card K : ℝ)⁻¹ by positivity)
  rw [mul_add, mul_add, show (Fintype.card K : ℝ)⁻¹ * ((Fintype.card K : ℝ) *
      ∑ H, (O.toPMF H).toReal * bTerm H) = ∑ H, (O.toPMF H).toReal * bTerm H by
    field_simp [hK_pos.ne']] at hmul
  rw [inv_mul_eq_div] at hmul
  linarith [show (∑ k : K, ∑ H, (O.toPMF H).toReal *
      Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)]) / (Fintype.card K : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ k : K, ∑ H, (O.toPMF H).toReal *
        Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] by ring,
    show (Fintype.card K : ℝ)⁻¹ * (badKeys.card : ℝ) =
      (badKeys.card : ℝ) / (Fintype.card K : ℝ) by ring]

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Security Bounds -/

/-- **BF-ROM Salted MAC Unforgeability Bound.** Against any `P`-bit-fixing oracle `O` on
`Salt x K x M -> R`, every adaptive `q`-signing-query adversary making at most `T` random-oracle
queries per round forges a fresh message-tag pair in `saltedMacExp q` with probability at most
`P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|`. -/
theorem bfrom_saltedMac_le {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {P q T : ℕ} (O : BitFixingOracle (Salt × K × M) R P)
    (B : Salt × Option (State × R) →
      ProbOracleComp (fun _ : Salt × K × M => R) ((M × State) ⊕ (M × R)))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMacExp q) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
        (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
        1 / (Fintype.card R : ℝ) := by
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  let badKeys (a : Salt) : Finset K :=
    (O.fixed.filter fun x => x.1 = a).image fun x => x.2.1
  have hbad_sum : ∑ a : Salt, (badKeys a).card ≤ P := by
    calc ∑ a : Salt, (badKeys a).card
        ≤ ∑ a : Salt, (O.fixed.filter fun x => x.1 = a).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = O.fixed.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext x; simp
          · intro a _ b _ hab
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hxa hxb
            exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
      _ ≤ P := O.card_le
  have hsplit : (Game.succProbability (bfromGame O (saltedMacExp q) B) : ℝ) =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          ∑ H : Salt × K × M → R, (O.toPMF H).toReal *
            Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    have hrun (H : Salt × K × M → R) :
        Pr[(saltedMacExp q B).run fun x => pure (H x)] =
          (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
            (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
              Pr[(saltedMacLoop a k B q [] none).run fun x => pure (H x)] := by
      unfold saltedMacExp
      simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.uniformOfFintype_apply_toReal]
      simp_rw [← Finset.mul_sum]
    simp_rw [hrun]
    rw [sum_mul_scalar_sum_comm_local (fun H => (O.toPMF H).toReal) (Fintype.card Salt : ℝ)⁻¹]
    congr 1
    exact Finset.sum_congr rfl fun a _ =>
      sum_mul_scalar_sum_comm_local (fun H => (O.toPMF H).toReal) (Fintype.card K : ℝ)⁻¹ _
  rw [hsplit]
  calc _ ≤ (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
          (((badKeys a).card : ℝ) / (Fintype.card K : ℝ) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (Fintype.card R : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => bfrom_saltedMac_key_avg_le O B hB a) (by positivity)
    _ = ((∑ a : Salt, (badKeys a).card : ℕ) : ℝ) /
          ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (Fintype.card R : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
          Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul,
          mul_add, mul_add]
        push_cast; field_simp [hS_pos.ne', hK_pos.ne']
    _ ≤ (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
          (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) + 1 / (Fintype.card R : ℝ) := by
        gcongr

/-- **AI-ROM Salted MAC Unforgeability Bound.** Every `(S, T)`-`AI-ROM` adversary making at most
`q` signing queries and `T` random-oracle queries per round forges in `saltedMacGame q` with
probability at most
`exp(log 2 * (S + slack) * (q + 1) * (T + 1) / P) *
  (P / (|Salt| * |K|) + (q + 1) * T / |K| + 1 / |R|) + 2 ^ (-slack)`. -/
theorem airom_saltedMac_le {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R)))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMacGame q A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedMacExp q) (fun _ hB => isQueryBounded_saltedMacExp hB)
    A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMac_le O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted MAC Unforgeability Bound in the Standard Regime
`(S + slack) * (q + 1) * (T + 1) <= P`.** -/
theorem airom_saltedMac_le_two {Salt K M R State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {S q T P : ℕ}
    (A : AIROMAdversary (Salt × K × M) R S (Salt × Option (State × R)) ((M × State) ⊕ (M × R)))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMacGame q A) : ℝ) ≤
      2 * ((P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card K : ℝ)) +
            (((q + 1) * T : ℕ) : ℝ) / (Fintype.card K : ℝ) +
            1 / (Fintype.card R : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  have hT_pos : (0 : ℝ) < (((q + 1) * (T + 1) : ℕ) : ℝ) := by positivity
  have hP_pos : (0 : ℝ) < (P : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) hT_pos) hregime
  have hP : 1 ≤ P := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP_pos
  have hexp_le :
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ)) ≤ 2 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.exp (Real.log 2 * ((S : ℝ) + slack) * (((q + 1) * (T + 1) : ℕ) : ℝ) / (P : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr ((div_le_iff₀ hP_pos).mpr (by nlinarith))
      _ = 2 := Real.exp_log two_pos
  exact (airom_saltedMac_le A hA hP hslack).trans
    (add_le_add (mul_le_mul_of_nonneg_right hexp_le (by positivity)) le_rfl)

/-- **Asymptotic `AI-ROM` Salted MAC Unforgeability.** For polynomially bounded signing queries `q`
and per-round random-oracle queries `T`, and any advice schedule `S` satisfying
`(S n + n + 1) * 2 ^ n <= |Salt n| * |K n|` together with `2 ^ n <= |K n|` and `2 ^ n <= |R n|`,
every `(S n, T n)`-`AI-ROM` adversary family has negligible forgery probability. -/
theorem negligible_airom_saltedMac
    {Salt K M R State : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S q T : ℕ → ℕ} (hq : PolynomiallyBounded q) (hT : PolynomiallyBounded T)
    (hSK : ∀ n, (S n + n + 1) * 2 ^ n ≤ Fintype.card (Salt n) * Fintype.card (K n))
    (hK : ∀ n, 2 ^ n ≤ Fintype.card (K n))
    (hR : ∀ n, 2 ^ n ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (Salt n × K n × M n) (R n) (S n)
      (Salt n × Option (State n × R n)) ((M n × State n) ⊕ (M n × R n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMacGame (q n) (A n))) := by
  let poly : ℕ → ℕ := fun n => 2 * (2 * ((q n + 1) * (T n + 1)) + 1)
  have hpoly : PolynomiallyBounded poly :=
    (PolynomiallyBounded.const 2).mul
      (((PolynomiallyBounded.const 2).mul ((hq.add (.const 1)).mul (hT.add (.const 1)))).add
        (.const 1))
  have hle : ∀ n, Game.succProbability (saltedMacGame (q n) (A n)) ≤
      (poly n : ℝ≥0) / ((2 : ℝ≥0) ^ n) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ := fun n => by
    rw [← NNReal.coe_le_coe]
    set P : ℕ := (S n + (n + 1)) * ((q n + 1) * (T n + 1))
    have hslack : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hregime : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * (((q n + 1) * (T n + 1) : ℕ) : ℝ) ≤
        (P : ℝ) := by dsimp only [P]; push_cast; linarith
    have hb := airom_saltedMac_le_two (A n) (hA n) hslack hregime
    have hSK' : ((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ) := by
      have h := hSK n; rw [add_assoc] at h; exact_mod_cast h
    have hK' : (2 : ℝ) ^ n ≤ (Fintype.card (K n) : ℝ) := by exact_mod_cast hK n
    have hR' : (2 : ℝ) ^ n ≤ (Fintype.card (R n) : ℝ) := by exact_mod_cast hR n
    have ht1 : (P : ℝ) / ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) ≤
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (P : ℝ) * (2 : ℝ) ^ n
          = (((q n + 1) * (T n + 1) : ℕ) : ℝ) * (((S n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            dsimp only [P]; push_cast; ring
        _ ≤ (((q n + 1) * (T n + 1) : ℕ) : ℝ) *
              ((Fintype.card (Salt n) : ℝ) * (Fintype.card (K n) : ℝ)) := by gcongr
    have ht2 : (((q n + 1) * T n : ℕ) : ℝ) / (Fintype.card (K n) : ℝ) ≤
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      (by gcongr; omega : _ ≤ (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (Fintype.card (K n) : ℝ)).trans
        (by gcongr)
    have ht3 : 1 / (Fintype.card (R n) : ℝ) ≤ 1 / (2 : ℝ) ^ n := by gcongr
    have hrhs : 2 * ((((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n +
        (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) =
        (poly n : ℝ) / (2 : ℝ) ^ n := by dsimp only [poly]; push_cast; ring
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    calc (Game.succProbability (saltedMacGame (q n) (A n)) : ℝ)
        ≤ 2 * ((((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n +
            (((q n + 1) * (T n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n) +
          ((2 : ℝ) ^ (n + 1))⁻¹ := by linarith
      _ = (poly n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by rw [hrhs]
      _ = (((poly n : ℝ≥0) / ((2 : ℝ≥0) ^ n) + ((2 : ℝ≥0) ^ (n + 1))⁻¹ : ℝ≥0) : ℝ) := by
          push_cast; rfl
  negligible using hle

/-! ### Unsalted Fixed-Advice Zero-RO-Query Separation Witness -/

/-- Zero-RO-query, one-signing-query preprocessing adversary against the unsalted MAC
`H((), k, m)`: when `|R -> R| <= 2 ^ S`, `preprocess H` records a table mapping each tag `t` in the
image of `k |-> H((), k, m0)` to `H((), k, m1)` for a chosen preimage `k`. Online, the adversary
requests a signature on `m0` and outputs `(m1, table t0)` with zero random-oracle queries. -/
noncomputable def unsaltedTableAdversary {K M R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    AIROMAdversary (Unit × K × M) R S (Unit × Option (Unit × R)) ((M × Unit) ⊕ (M × R)) :=
  open scoped Classical in
  let hcard : Fintype.card (R → R) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → R) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let dec : BitString S → (R → R) := Function.invFun emb
  let tbl (H : Unit × K × M → R) : R → R :=
    Function.extend (fun k : K => H ((), k, m0)) (fun k => H ((), k, m1))
      fun _ => Classical.choice ‹Nonempty R›
  { preprocess := fun H => emb (tbl H)
    online := fun σ c =>
      match c.2 with
      | none => pure (Sum.inl (m0, ()))
      | some (_, t0) => pure (Sum.inr (m1, dec σ t0)) }

/-- `unsaltedTableAdversary` makes zero online random-oracle queries. -/
@[simp]
theorem unsaltedTableAdversary_isQueryBounded {K M R : Type}
    [Fintype R] [Nonempty R] [DecidableEq R]
    (m0 m1 : M) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    (unsaltedTableAdversary (K := K) m0 m1 hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedTableAdversary]
    split <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem prob_miss_tag_eq {K M R : Type}
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R] [DecidableEq R] (m0 : M) (t : R) :
    ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
      (if ∀ k : K, H ((), k, m0) ≠ t then (1 : ℝ) else 0) =
      (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hmiss : ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
      (if ∀ k : K, H ((), k, m0) ≠ t then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun H : Unit × K × M → R =>
        ∀ k : K, H ((), k, m0) ≠ t).card : ℝ) / (Fintype.card (Unit × K × M → R) : ℝ) := by
    simp only [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, mul_ite, mul_one,
      mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv, mul_comm]
  let S_m0 : Finset (Unit × K × M) := Finset.univ.image fun k : K => ((), k, m0)
  have hS_card : S_m0.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_univ]
  let e : {H : Unit × K × M → R // ∀ k : K, H ((), k, m0) ≠ t} ≃
      (K → {r : R // r ≠ t}) × ({x : Unit × K × M // x ∉ S_m0} → R) :=
    { toFun := fun H => (fun k => ⟨H.val ((), k, m0), H.property k⟩, fun x => H.val x.val)
      invFun := fun p =>
        ⟨fun x => if hx : x.2.2 = m0 then (p.1 x.2.1).val
          else p.2 ⟨x, fun h => by
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
            exact hx (congrArg (fun y => y.2.2) hk).symm⟩,
         fun k => by simp [(p.1 k).property]⟩
      left_inv := fun ⟨_, _⟩ => Subtype.ext <| funext fun ⟨⟨⟩, _, m⟩ => by
        by_cases hm : m = m0 <;> simp [hm]
      right_inv := fun ⟨_, _⟩ => by
        ext x
        · simp
        · have hne' : x.val.2.2 ≠ m0 := fun hm =>
            x.property (Finset.mem_image.mpr ⟨x.val.2.1, Finset.mem_univ _, by
              rcases x with ⟨⟨⟨⟩, _, _⟩, _⟩; simpa using hm.symm⟩)
          simp [hne'] }
  have hcard_miss :
      (Finset.univ.filter fun H : Unit × K × M → R => ∀ k : K, H ((), k, m0) ≠ t).card =
        (Fintype.card R - 1) ^ Fintype.card K *
          Fintype.card R ^ (Fintype.card (Unit × K × M) - Fintype.card K) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun]
    have h1 : Fintype.card {r : R // r ≠ t} = Fintype.card R - 1 := by
      have ht : Fintype.card {r : R // r = t} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, ht]
    have h2 : Fintype.card {x : Unit × K × M // x ∉ S_m0} =
        Fintype.card (Unit × K × M) - Fintype.card K := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hS_card]
    rw [h1, h2]
  rw [hmiss, hcard_miss, Fintype.card_fun]
  have hle_dom : Fintype.card K ≤ Fintype.card (Unit × K × M) :=
    hS_card ▸ Finset.card_le_univ S_m0
  have hR_ge : 1 ≤ Fintype.card R := Fintype.card_pos
  have hsub : Fintype.card (Unit × K × M) =
      Fintype.card K + (Fintype.card (Unit × K × M) - Fintype.card K) := by omega
  push_cast
  rw [Nat.cast_sub hR_ge, Nat.cast_one]
  conv_lhs => rhs; rw [hsub, pow_add]
  rw [mul_div_mul_right _ _ (by positivity), ← div_pow]
  congr 1; field_simp [hR_pos.ne']

private theorem expected_image_card_eq {K M R : Type}
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]
    [Fintype R] [Nonempty R] [DecidableEq R] (m0 : M) :
    ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) =
      (Fintype.card R : ℝ) * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) := by
  have hind (H : Unit × K × M → R) :
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) =
        ∑ t : R, (1 - if ∀ k : K, H ((), k, m0) ≠ t then (1 : ℝ) else 0) := by
    calc _ = ∑ t : R,
          if t ∈ Finset.univ.image (fun k : K => H ((), k, m0)) then (1 : ℝ) else 0 := by simp
      _ = ∑ t : R, (1 - if ∀ k : K, H ((), k, m0) ≠ t then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun t _ => by
            by_cases ht : t ∈ Finset.univ.image (fun k : K => H ((), k, m0))
            · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp ht
              simp only [ht, show ¬ ∀ k : K, H ((), k, m0) ≠ t from fun h => h k hk,
                ↓reduceIte, sub_zero]
            · have hall : ∀ k : K, H ((), k, m0) ≠ t := fun k hk =>
                ht (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
              rw [ite_eq_right ht, ite_eq_left hall, sub_self]
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ _t : R, (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) :=
        Finset.sum_congr rfl fun t _ => by
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Probability.PMF.sum_toReal]
          rw [prob_miss_tag_eq m0 t]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Unsalted MAC Fixed-Advice Break.** Whenever `m0 != m1` and `|R -> R| <= 2 ^ S`, the
zero-RO-query, one-signing-query `unsaltedTableAdversary` breaks the unsalted (`Salt = Unit`) MAC
with probability at least `(|R| / |K|) * (1 - (1 - 1 / |R|) ^ |K|)`. -/
theorem succProbability_unsaltedTableAdversary_ge {K M R : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] [Fintype R] [Nonempty R] [DecidableEq R]
    {m0 m1 : M} (hne : m0 ≠ m1) {S : ℕ} (hS : Fintype.card (R → R) ≤ 2 ^ S) :
    ((Fintype.card R : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedMacGame (Salt := Unit) 1
        (unsaltedTableAdversary (K := K) m0 m1 hS)) : ℝ) := by
  classical
  have hcard : Fintype.card (R → R) ≤ Fintype.card (BitString S) := by
    simpa [Fintype.card_fun] using hS
  let emb : (R → R) ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let tbl (H : Unit × K × M → R) : R → R :=
    Function.extend (fun k : K => H ((), k, m0)) (fun k => H ((), k, m1))
      fun _ => Classical.choice ‹Nonempty R›
  have hwin_eq (H : Unit × K × M → R) :
      Pr[(saltedMacExp 1 ((unsaltedTableAdversary (K := K) m0 m1 hS).online
        ((unsaltedTableAdversary (K := K) m0 m1 hS).preprocess H))).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ * ∑ k : K,
          if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0 := by
    have hrun_unit (k : K) :
        Pr[(saltedMacLoop () k ((unsaltedTableAdversary (K := K) m0 m1 hS).online
          ((unsaltedTableAdversary (K := K) m0 m1 hS).preprocess H)) 1 [] none).run
          fun x => pure (H x)] =
          if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0 := by
      unfold saltedMacLoop unsaltedTableAdversary; dsimp only
      simp only [run_bind, run_query, pure_bind]
      unfold saltedMacLoop
      simp only [run_bind, run_query, pure_bind, List.mem_cons, List.not_mem_nil, or_false,
        hne.symm, not_false_eq_true, true_and, run_pure, ProbComp.eval_pure, PMF.pure_apply]
      rw [Function.leftInverse_invFun emb.injective (tbl H)]
      by_cases h : H ((), k, m1) = tbl H (H ((), k, m0)) <;> simp [h]
    unfold saltedMacExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hrun_unit]
    rw [← Finset.mul_sum]
  have himg_le (H : Unit × K × M → R) :
      ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) ≤
        ∑ k : K, if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0 := by
    let img := Finset.univ.image fun k : K => H ((), k, m0)
    have hsum_eq : ∑ t ∈ img, ∑ k ∈ Finset.univ.filter (fun k : K => H ((), k, m0) = t),
        (if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0) =
        ∑ k : K, if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp [img]
      · intro t1 _ t2 _ hne'; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact hne' ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
    rw [← hsum_eq]
    calc (img.card : ℝ) = ∑ _t ∈ img, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun t ht => by
          obtain ⟨k0, _, hk0⟩ := Finset.mem_image.mp ht
          have hex : ∃ k : K, H ((), k, m0) = t := ⟨k0, hk0⟩
          have hmem : Classical.choose hex ∈ Finset.univ.filter (fun k : K => H ((), k, m0) = t) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩
          have hsingle := Finset.single_le_sum
            (f := fun k : K => if H ((), k, m1) = tbl H (H ((), k, m0)) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hmem
          simpa only [Classical.choose_spec hex, tbl, Function.extend_def, dite_eq_left hex,
            ↓reduceIte] using hsingle
  rw [Game.coe_succProbability, saltedMacGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hwin_eq]
  have hlhs : ((Fintype.card R : ℝ) / (Fintype.card K : ℝ)) *
      (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K) =
      ∑ H : Unit × K × M → R, (uniformOracle (Unit × K × M) R H).toReal *
        ((Fintype.card K : ℝ)⁻¹ * ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ)) := by
    calc _ = (Fintype.card K : ℝ)⁻¹ *
            ((Fintype.card R : ℝ) * (1 - (1 - 1 / (Fintype.card R : ℝ)) ^ Fintype.card K)) := by
          ring
      _ = (Fintype.card K : ℝ)⁻¹ * ∑ H : Unit × K × M → R,
            (uniformOracle (Unit × K × M) R H).toReal *
              ((Finset.univ.image fun k : K => H ((), k, m0)).card : ℝ) := by
          rw [expected_image_card_eq m0]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hlhs]
  exact Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (himg_le H) (by positivity)) ENNReal.toReal_nonneg

/-- **Salted vs. Unsalted Separation Witness.** On `K = R = BitString 3`, `M = Bool`, `S = 24`,
`q = 1`, and `T = 0` online random-oracle queries: the unsalted (`Salt = Unit`) MAC is broken with
probability at least `1 / 2` by `unsaltedTableAdversary false true`, whereas every
`(24, 0)`-`AI-ROM` adversary against the salted MAC with `Salt = BitString 30` has forgery
probability strictly below `1 / 2`. -/
theorem salted_vs_unsalted_mac_separation :
    (∃ (hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24),
      (unsaltedTableAdversary (K := BitString 3) false true hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedMacGame (Salt := Unit) 1
        (unsaltedTableAdversary (K := BitString 3) false true hS)) : ℝ)) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (BitString 30 × BitString 3 × Bool) (BitString 3) 24
        (BitString 30 × Option (State × BitString 3))
        ((Bool × State) ⊕ (Bool × BitString 3))),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedMacGame 1 A) : ℝ) < 1 / 2) := by
  constructor
  · have hS : Fintype.card (BitString 3 → BitString 3) ≤ 2 ^ 24 := by simp [BitString]
    refine ⟨hS, unsaltedTableAdversary_isQueryBounded false true hS, ?_⟩
    have h := succProbability_unsaltedTableAdversary_ge (K := BitString 3)
      (m0 := false) (m1 := true) Bool.false_ne_true hS
    have hcard : Fintype.card (BitString 3) = 8 := by simp [BitString]
    rw [hcard] at h
    exact le_trans (by norm_num) h
  · intro State A hA
    have h := airom_saltedMac_le_two (q := 1) (T := 0) (P := 56) (slack := 4)
      A hA (by norm_num) (by norm_num)
    have hS_card : Fintype.card (BitString 30) = 2 ^ 30 := by simp [BitString]
    have hK_card : Fintype.card (BitString 3) = 8 := by simp [BitString]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]; norm_num
    rw [hS_card, hK_card, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

end Cslib.Crypto.AIROM
