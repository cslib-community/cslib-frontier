/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle DRBG Forward Security in `BF-ROM` and `AI-ROM`

This module formalizes an iterated forward-secure state-refreshing Deterministic Random Bit
Generator (DRBG) built from a salted random oracle `H : K x S -> S x Out`: given public salt
`a : K` and state `st_i : S`, each step computes `(st_{i+1}, out_i) = H (a, st_i)`. Iterating
for `L` steps from a uniform seed `st_0` produces the final state `st_L : S` together with `L`
output blocks `outs : Fin L -> Out`.

Forward-secure `L`-block pseudorandomness exposes `(a, st_L, outs)` to the distinguisher (modeling
state compromise after step `L`) and compares against `(a, st_L', outs')` with independent uniform
`st_L'` and `outs'`. State-hidden PRG security follows immediately by ignoring `st_L`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedDrbgStep`, `Cslib.Crypto.AIROM.saltedDrbg`,
  `Cslib.Crypto.AIROM.saltedDrbgM`: single-step transition, `L`-block iteration, and its monadic
  oracle program.
* `Cslib.Crypto.AIROM.saltedDrbgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgIdealExp`,
  `Cslib.Crypto.AIROM.saltedDrbgRealGame`, `Cslib.Crypto.AIROM.saltedDrbgIdealGame`: forward-secure
  `L`-block pseudorandomness experiments and their `AI-ROM` games.
* `Cslib.Crypto.AIROM.saltedDrbgPrgRealExp`, `Cslib.Crypto.AIROM.saltedDrbgPrgIdealExp`:
  state-hidden `L`-block PRG experiments obtained by discarding `st_L`.
* `Cslib.Crypto.AIROM.unsaltedDrbgAdversary`: zero-RO-query preprocessing distinguisher for the
  unsalted (`K = Unit`) DRBG when `|S -> S x Out| <= 2 ^ S_adv`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgM`, `Cslib.Crypto.AIROM.run_saltedDrbgM`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedDrbgIdealExp`: query bounds and deterministic-oracle
  semantics of the DRBG experiments.
* `Cslib.Crypto.AIROM.bfrom_saltedDrbg_le`: sharp concrete `(P, T)`-`BF-ROM` distinguishing bound
  `L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S|` with zero `1 / |Out|` loss.
* `Cslib.Crypto.AIROM.airom_saltedDrbg_le`, `Cslib.Crypto.AIROM.airom_saltedDrbg_le_sqrt`:
  concrete `(S_adv, T)`-`AI-ROM` distinguishing bounds lifted via presampling (with no positivity
  assumption on `slack` in the square-root form).
* `Cslib.Crypto.AIROM.negligible_airom_saltedDrbg`: asymptotic `Negligible` forward-secure
  pseudorandomness for polynomially bounded `(L, T)` and any advice schedule `S_adv` eventually
  satisfying `(S_adv n + n + 1) * 2 ^ n <= |K n| * |S n|` and `2 ^ n <= |S n|`.
* `Cslib.Crypto.AIROM.bfrom_saltedDrbg_prg_le`,
  `Cslib.Crypto.AIROM.airom_saltedDrbg_prg_le_sqrt`: state-hidden PRG corollaries.
* `Cslib.Crypto.AIROM.advantage_unsaltedDrbgAdversary_ge`,
  `Cslib.Crypto.AIROM.salted_vs_unsalted_drbg_separation`: unsalted zero-query break and concrete
  separation witness (`>= 1 / 2` unsalted vs `< 1 / 4` salted).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Salted Random-Oracle DRBG and Forward-Security Games -/

/-- Single state-refreshing step of the salted random-oracle DRBG: returns `(st', out)`. -/
@[expose] public def saltedDrbgStep {K S Out : Type}
    (H : K × S → S × Out) (a : K) (st : S) : S × Out :=
  H (a, st)

/-- Iterate `saltedDrbgStep` for `L` blocks from state `st`, returning `(st_L, outs)`. -/
@[expose] public def saltedDrbg {K S Out : Type}
    (H : K × S → S × Out) (a : K) : (L : ℕ) → S → S × (Fin L → Out)
  | 0, st => (st, Fin.elim0)
  | L + 1, st =>
    let p := saltedDrbgStep H a st
    let rest := saltedDrbg H a L p.1
    (rest.1, Fin.cons p.2 rest.2)

/-- Monadic `L`-block salted random-oracle DRBG making `L` oracle queries. -/
@[expose] public noncomputable def saltedDrbgM {K S Out : Type}
    (a : K) : (L : ℕ) → S → ProbOracleComp (fun _ : K × S => S × Out) (S × (Fin L → Out))
  | 0, st => pure (st, Fin.elim0)
  | L + 1, st => do
    let p ← ProbOracleComp.query (a, st)
    let rest ← saltedDrbgM a L p.1
    return (rest.1, Fin.cons p.2 rest.2)

/-- `saltedDrbgM a L st` makes at most `L` random-oracle queries on every path. -/
public theorem isQueryBounded_saltedDrbgM {K S Out : Type} (a : K) (L : ℕ) (st : S) :
    (saltedDrbgM (Out := Out) a L st).IsQueryBounded L := by
  induction L generalizing st with
  | zero => exact .pure _ 0
  | succ L ih =>
    unfold saltedDrbgM
    exact ((IsQueryBounded.query (a, st)).bind fun p =>
      (ih p.1).bind (m := 0) fun rest => .pure _ 0).mono (by rw [add_zero, add_comm])

/-- Running `saltedDrbgM` against a deterministic oracle `H` returns `saltedDrbg H a L st`. -/
@[simp] public theorem run_saltedDrbgM {K S Out : Type}
    (H : K × S → S × Out) (a : K) (L : ℕ) (st : S) :
    (saltedDrbgM a L st).run (fun x => pure (H x)) = pure (saltedDrbg H a L st) := by
  induction L generalizing st with
  | zero => rfl
  | succ L ih =>
    simp only [saltedDrbgM, saltedDrbg, saltedDrbgStep, run_bind, run_query, run_pure, pure_bind,
      ih]

/-- Forward-secure `L`-block DRBG real experiment: samples uniform salt `a` and initial seed
`st_0`, runs `saltedDrbgM a L st_0`, and exposes `(a, st_L, outs)` to `B`. -/
@[expose] public noncomputable def saltedDrbgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (L : ℕ)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let st₀ ← ProbOracleComp.sample ($ᵗ S)
  let res ← saltedDrbgM a L st₀
  B (a, res.1, res.2)

/-- Forward-secure `L`-block DRBG ideal experiment: samples uniform salt `a`, independent uniform
final state `st_L`, and independent uniform outputs `outs`, and exposes `(a, st_L, outs)`. -/
@[expose] public noncomputable def saltedDrbgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] (L : ℕ)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  let stL ← ProbOracleComp.sample ($ᵗ S)
  let outs ← ProbOracleComp.sample ($ᵗ (Fin L → Out))
  B (a, stL, outs)

/-- The `AI-ROM` real game for forward-secure `L`-block salted DRBG pseudorandomness. -/
@[expose] public noncomputable def saltedDrbgRealGame {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool) : Game :=
  airomGame (saltedDrbgRealExp L) A

/-- The `AI-ROM` ideal game for forward-secure `L`-block salted DRBG pseudorandomness. -/
@[expose] public noncomputable def saltedDrbgIdealGame {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ} (L : ℕ)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool) : Game :=
  airomGame (saltedDrbgIdealExp L) A

/-- `saltedDrbgRealExp L` lifts a `T`-query adversary to an `(L + T)`-query experiment. -/
public theorem isQueryBounded_saltedDrbgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] {L T : ℕ}
    {B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDrbgRealExp L B).IsQueryBounded (L + T) := by
  unfold saltedDrbgRealExp
  exact ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ S)).bind fun st₀ =>
      (isQueryBounded_saltedDrbgM a L st₀).bind fun res => hB (a, res.1, res.2)).mono (by omega)

/-- `saltedDrbgIdealExp L` lifts a `T`-query adversary to an `(L + T)`-query experiment. -/
public theorem isQueryBounded_saltedDrbgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] {L T : ℕ}
    {B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedDrbgIdealExp L B).IsQueryBounded (L + T) := by
  unfold saltedDrbgIdealExp
  exact ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ S)).bind fun stL =>
      (IsQueryBounded.sample ($ᵗ (Fin L → Out))).bind fun outs =>
        hB (a, stL, outs)).mono (by omega)

/-- State-hidden `L`-block PRG real experiment: discards the final state `st_L`. -/
@[expose] public noncomputable def saltedDrbgPrgRealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] (L : ℕ)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool :=
  saltedDrbgRealExp L fun (a, _, outs) => B (a, outs)

/-- State-hidden `L`-block PRG ideal experiment: discards the independent uniform final state. -/
@[expose] public noncomputable def saltedDrbgPrgIdealExp {K S Out : Type}
    [Fintype K] [Nonempty K] [Fintype S] [Nonempty S] [Fintype Out] [Nonempty Out] (L : ℕ)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    ProbOracleComp (fun _ : K × S => S × Out) Bool :=
  saltedDrbgIdealExp L fun (a, _, outs) => B (a, outs)

/-! ### Private Trace-Planting and Hitting Helpers -/

section Helpers

variable {K S Out : Type}

private theorem log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])

private theorem card_bitString (n : ℕ) : Fintype.card (BitString n) = 2 ^ n := by
  simp [BitString]

private noncomputable abbrev drbgWt (S Out : Type) [Fintype S] [Fintype Out] (L : ℕ) : ℝ :=
  ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ((Fintype.card Out : ℝ) ^ L)⁻¹

private def drbgTrace (H : K × S → S × Out) (a : K) : (L : ℕ) → S → Fin (L + 1) → S
  | 0, st => fun _ => st
  | L + 1, st => Fin.cons st (drbgTrace H a L (H (a, st)).1)

private theorem drbgTrace_zero (H : K × S → S × Out) (a : K) (L : ℕ) (st : S) :
    drbgTrace H a L st 0 = st := by cases L <;> simp [drbgTrace]

private theorem drbgTrace_last (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (st : S), drbgTrace H a L st (Fin.last L) = (saltedDrbg H a L st).1
  | 0, _ => rfl
  | L + 1, st => drbgTrace_last H a L (H (a, st)).1

private theorem drbgTrace_step (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (st : S) (i : Fin L),
      H (a, drbgTrace H a L st i.castSucc) = (drbgTrace H a L st i.succ, (saltedDrbg H a L st).2 i)
  | 0, _, i => i.elim0
  | L + 1, st, i =>
    Fin.cases (by
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, drbgTrace, Fin.cons_zero, saltedDrbg,
        saltedDrbgStep]
      change H (a, st) = (drbgTrace H a L (H (a, st)).1 0, (H (a, st)).2)
      rw [drbgTrace_zero]) (fun j => by
      simpa only [Fin.castSucc_succ, drbgTrace, Fin.cons_succ, saltedDrbg, saltedDrbgStep] using
        drbgTrace_step H a L (H (a, st)).1 j) i

private theorem eq_drbgTrace_and_outs_iff (H : K × S → S × Out) (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out),
      (∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i)) ↔
        xs = drbgTrace H a L (xs 0) ∧ outs = (saltedDrbg H a L (xs 0)).2
  | 0, xs, outs =>
    ⟨fun _ => ⟨funext fun i => by
        fin_cases i
        rfl, Subsingleton.elim _ _⟩, fun _ i => i.elim0⟩
  | L + 1, xs, outs => by
    constructor
    · intro h
      have h0 : H (a, xs 0) = (xs 1, outs 0) := h 0
      have hih := (eq_drbgTrace_and_outs_iff H a L (Fin.tail xs) (Fin.tail outs)).mp
        (fun i => h i.succ)
      have hst1 : Fin.tail xs 0 = (H (a, xs 0)).1 := by
        change xs 1 = (H (a, xs 0)).1
        rw [h0]
      rw [hst1] at hih
      refine ⟨funext fun i => Fin.cases rfl (fun j => ?_) i,
        funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · simpa only [Fin.tail, drbgTrace, Fin.cons_succ] using congrFun hih.1 j
      · simp only [saltedDrbg, saltedDrbgStep, Fin.cons_zero, h0]
      · simpa only [Fin.tail, saltedDrbg, saltedDrbgStep, Fin.cons_succ] using congrFun hih.2 j
    · rintro ⟨hxs, houts⟩ i
      have hstep := drbgTrace_step H a (L + 1) (xs 0) i
      rw [← hxs, ← houts] at hstep
      exact hstep

private def plantDrbg [DecidableEq K] [DecidableEq S] (a : K) :
    (L : ℕ) → (Fin (L + 1) → S) → (Fin L → Out) →
    (K × S → S × Out) → (K × S → S × Out)
  | 0, _, _, H => H
  | L + 1, xs, outs, H =>
    Function.update (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) (a, xs 0) (xs 1, outs 0)

private abbrev GoodTrace (a : K) (fixed : Finset (K × S)) {L : ℕ}
    (xs : Fin (L + 1) → S) : Prop :=
  Function.Injective xs ∧ ∀ i : Fin L, (a, xs i.castSucc) ∉ fixed

private theorem goodTrace_tail {a : K} {fixed : Finset (K × S)} {L : ℕ}
    {xs : Fin (L + 2) → S} (h : GoodTrace a fixed xs) : GoodTrace a fixed (Fin.tail xs) :=
  ⟨fun _ _ hij => Fin.succ_injective _ (h.1 hij), fun i => h.2 i.succ⟩

private theorem plantDrbg_eq_of_notMem [DecidableEq K] [DecidableEq S] (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (H : K × S → S × Out) (q : K × S),
      (∀ i : Fin L, q ≠ (a, xs i.castSucc)) → plantDrbg a L xs outs H q = H q
  | 0, _, _, _, _, _ => rfl
  | L + 1, xs, outs, H, q, hne => by
    have h0 : q ≠ (a, xs 0) := hne 0
    rw [plantDrbg, Function.update_of_ne h0]
    exact plantDrbg_eq_of_notMem a L (Fin.tail xs) (Fin.tail outs) H q fun i => hne i.succ

private theorem plantDrbg_update_comm [DecidableEq K] [DecidableEq S] (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (H : K × S → S × Out)
      (x : K × S) (y : S × Out), (∀ i : Fin L, x ≠ (a, xs i.castSucc)) →
      plantDrbg a L xs outs (Function.update H x y) =
        Function.update (plantDrbg a L xs outs H) x y
  | 0, _, _, _, _, _, _ => rfl
  | L + 1, xs, outs, H, x, y, hne => by
    have h0 : x ≠ (a, xs 0) := hne 0
    rw [plantDrbg, plantDrbg_update_comm a L _ _ H x y (fun i => hne i.succ), plantDrbg,
      Function.update_comm h0]

private theorem sum_toPMF_update_eq {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] [DecidableEq R]
    {P : ℕ} (O : BitFixingOracle D R P) {x : D} (hx : x ∉ O.fixed) (y : R) (g : (D → R) → ℝ) :
    ∑ H : D → R, (O.toPMF H).toReal * g (Function.update H x y) =
      (Fintype.card R : ℝ) * ∑ H : D → R, (O.toPMF H).toReal * (if H x = y then g H else 0) := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  have hbind := congrArg (fun μ : PMF (D → R) =>
      ∑ H : D → R, (μ H).toReal * (if H x = y then g H else 0))
    (O.toPMF_bind_update_uniform hx)
  have hinner (H' : D → R) :
      ∑ H : D → R, (O.toPMF H').toReal *
        ((∑ r : R, if H = Function.update H' x r then (Fintype.card R : ℝ≥0∞)⁻¹ else 0).toReal) *
        (if H x = y then g H else 0) =
      (Fintype.card R : ℝ)⁻¹ * ((O.toPMF H').toReal * g (Function.update H' x y)) := by
    rw [Finset.sum_eq_single (Function.update H' x y)]
    · rw [Finset.sum_eq_single y]
      · simp [Function.update_self]
        ring
      · intro r _ hr
        have hne : Function.update H' x y ≠ Function.update H' x r := fun h =>
          hr (by simpa [Function.update_self] using (congrFun h x).symm)
        simp [hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro H _ hH
      by_cases hHx : H x = y
      · rw [Finset.sum_eq_zero fun r _ => by
            split_ifs with heq
            · exact absurd ((by simpa [heq, Function.update_self] using hHx) ▸ heq) hH
            · rfl]
        simp
      · simp [hHx]
    · exact fun h => absurd (Finset.mem_univ _) h
  simp_rw [Probability.PMF.bind_apply_toReal, Finset.sum_mul, PMF.map_apply, tsum_fintype,
    PMF.uniformOfFintype_apply] at hbind
  rw [Finset.sum_comm] at hbind
  simp_rw [hinner, ← Finset.mul_sum] at hbind
  rw [← hbind, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

private theorem sum_toPMF_plantDrbg [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K) :
    ∀ (L : ℕ) (xs : Fin (L + 1) → S) (outs : Fin L → Out) (f : (K × S → S × Out) → ℝ),
      GoodTrace a O.fixed xs →
      ∑ H, (O.toPMF H).toReal * f (plantDrbg a L xs outs H) =
        (Fintype.card (S × Out) : ℝ) ^ L * ∑ H, (O.toPMF H).toReal *
          (if ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then f H else 0)
  | 0, _, _, f, _ => by simp [plantDrbg]
  | L + 1, xs, outs, f, hgood => by
    have hdisj : ∀ i : Fin L, (a, xs 0) ≠ (a, Fin.tail xs i.castSucc) := fun i h =>
      Fin.succ_ne_zero i.castSucc (hgood.1 (congrArg Prod.snd h)).symm
    have h0_fx : (a, xs 0) ∉ O.fixed := by simpa only [Fin.castSucc_zero] using hgood.2 0
    have hs1 : ∑ H, (O.toPMF H).toReal * f (plantDrbg a (L + 1) xs outs H) =
        ∑ H, (O.toPMF H).toReal *
          f (plantDrbg a L (Fin.tail xs) (Fin.tail outs)
            (Function.update H (a, xs 0) (xs 1, outs 0))) :=
      Finset.sum_congr rfl fun H _ => by
        rw [plantDrbg, plantDrbg_update_comm a L _ _ H _ _ hdisj]
    rw [hs1, sum_toPMF_update_eq O h0_fx (xs 1, outs 0)
      (fun H => f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H))]
    have hs2 : ∑ H, (O.toPMF H).toReal *
          (if H (a, xs 0) = (xs 1, outs 0) then
            f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) else 0) =
        ∑ H, (O.toPMF H).toReal *
          (if plantDrbg a L (Fin.tail xs) (Fin.tail outs) H (a, xs 0) = (xs 1, outs 0) then
            f (plantDrbg a L (Fin.tail xs) (Fin.tail outs) H) else 0) :=
      Finset.sum_congr rfl fun H _ => by rw [plantDrbg_eq_of_notMem a L _ _ H _ hdisj]
    rw [hs2, sum_toPMF_plantDrbg O a L (Fin.tail xs) (Fin.tail outs)
      (fun H => if H (a, xs 0) = (xs 1, outs 0) then f H else 0) (goodTrace_tail hgood),
      ← mul_assoc, ← pow_succ']
    refine congrArg _ (Finset.sum_congr rfl fun H _ => congrArg _ ?_)
    have hiff : (∀ i : Fin (L + 1), H (a, xs i.castSucc) = (xs i.succ, outs i)) ↔
        (∀ i : Fin L, H (a, Fin.tail xs i.castSucc) = (Fin.tail xs i.succ, Fin.tail outs i)) ∧
          H (a, xs 0) = (xs 1, outs 0) :=
      ⟨fun h => ⟨fun i => h i.succ, h 0⟩, fun ⟨ht, h0⟩ i => Fin.cases h0 ht i⟩
    by_cases h0 : H (a, xs 0) = (xs 1, outs 0)
    · by_cases ht : ∀ i : Fin L,
        H (a, Fin.tail xs i.castSucc) = (Fin.tail xs i.succ, Fin.tail outs i)
      · rw [ite_eq_left ht, ite_eq_left h0, ite_eq_left (hiff.mpr ⟨ht, h0⟩)]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht (hiff.mp h).1)]
    · rw [ite_eq_right (fun h => h0 (hiff.mp h).2)]
      by_cases ht : ∀ i : Fin L,
        H (a, Fin.tail xs i.castSucc) = (Fin.tail xs i.succ, Fin.tail outs i)
      · rw [ite_eq_left ht, ite_eq_right h0]
      · rw [ite_eq_right ht]

private theorem avg_good_planted_eq_real [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K)
    (φ : (K × S → S × Out) → (Fin (L + 1) → S) → (Fin L → Out) → ℝ) :
    drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then φ (plantDrbg a L xs outs H) xs outs else 0) =
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        φ H (drbgTrace H a L st₀) (saltedDrbg H a L st₀).2 else 0) := by
  classical
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hcoef : drbgWt S Out L * (Fintype.card (S × Out) : ℝ) ^ L = (Fintype.card S : ℝ)⁻¹ := by
    simp only [drbgWt, Fintype.card_prod, Nat.cast_mul, mul_pow, pow_succ]
    field_simp [hS.ne', hO.ne']
  have hplant (xs : Fin (L + 1) → S) (outs : Fin L → Out) :
      ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then φ (plantDrbg a L xs outs H) xs outs else 0) =
      (Fintype.card (S × Out) : ℝ) ^ L * ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then
          φ H xs outs else 0) := by
    by_cases hg : GoodTrace a O.fixed xs
    · simp_rw [ite_eq_left hg]
      rw [sum_toPMF_plantDrbg O a L xs outs (fun H => φ H xs outs) hg]
      exact congrArg _ (Finset.sum_congr rfl fun H _ =>
        congrArg _ (if_congr (and_iff_right hg).symm rfl rfl))
    · simp [hg]
  simp_rw [hplant, ← Finset.mul_sum]
  rw [← mul_assoc, hcoef]
  refine congrArg _ ?_
  rw [Finset.sum_comm, show (∑ outs, ∑ xs, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed xs ∧ ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i)
        then φ H xs outs else 0)) = _ from
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))]
  have hinner (H : K × S → S × Out) :
      ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then
          φ H xs outs else 0) =
      ∑ st₀ : S, if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        φ H (drbgTrace H a L st₀) (saltedDrbg H a L st₀).2 else 0 := by
    have hcol (xs : Fin (L + 1) → S) :
        ∑ outs : Fin L → Out, (if GoodTrace a O.fixed xs ∧
            ∀ i : Fin L, H (a, xs i.castSucc) = (xs i.succ, outs i) then φ H xs outs else 0) =
        if xs = drbgTrace H a L (xs 0) then
          (if GoodTrace a O.fixed xs then φ H xs (saltedDrbg H a L (xs 0)).2 else 0) else 0 := by
      rw [Finset.sum_eq_single (saltedDrbg H a L (xs 0)).2]
      · by_cases hx : xs = drbgTrace H a L (xs 0)
        · by_cases hg : GoodTrace a O.fixed xs
          · rw [ite_eq_left ⟨hg, (eq_drbgTrace_and_outs_iff H a L xs _).mpr ⟨hx, rfl⟩⟩,
              ite_eq_left hx, ite_eq_left hg]
          · rw [ite_eq_right (fun h => hg h.1), ite_eq_left hx, ite_eq_right hg]
        · rw [ite_eq_right (fun h => hx ((eq_drbgTrace_and_outs_iff H a L xs _).mp h.2).1),
            ite_eq_right hx]
      · exact fun outs _ hne => ite_eq_right fun h =>
          hne ((eq_drbgTrace_and_outs_iff H a L xs outs).mp h.2).2
      · exact fun h => absurd (Finset.mem_univ _) h
    simp_rw [hcol]
    rw [← Finset.sum_filter (p := fun xs => xs = drbgTrace H a L (xs 0))]
    symm
    exact Finset.sum_bij (fun st₀ _ => drbgTrace H a L st₀)
      (fun st₀ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [drbgTrace_zero]⟩)
      (fun _ _ _ _ h => by simpa only [drbgTrace_zero] using congrFun h 0)
      (fun xs hxs => ⟨xs 0, Finset.mem_univ _, (Finset.mem_filter.mp hxs).2.symm⟩)
      (fun st₀ _ => by simp [drbgTrace_zero])
  simp_rw [← Finset.mul_sum, hinner, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_uniform_map {α β : Type} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β]
    (f : α → β) (hf : (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β) (g : β → ℝ) :
    (Fintype.card α : ℝ)⁻¹ * ∑ a : α, g (f a) = (Fintype.card β : ℝ)⁻¹ * ∑ b : β, g b := by
  classical
  have h := congrArg (fun μ : PMF β => ∑ b : β, (μ b).toReal * g b) hf
  have hpull (b : β) : (((PMF.uniformOfFintype α).map f) b).toReal * g b =
      ∑ a : α, if b = f a then (Fintype.card α : ℝ)⁻¹ * g (f a) else 0 := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp),
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases hab : b = f a
      · subst hab
        simp
      · simp [hab]
  simp_rw [hpull, Probability.PMF.uniformOfFintype_apply_toReal] at h
  rw [Finset.sum_comm] at h
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum] using h

private theorem sum_uniform_coord_eval [Fintype S] [Nonempty S] {L : ℕ}
    (i : Fin (L + 1)) (g : S → ℝ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, g (xs i) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S, g s := by
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    sum_uniform_map (fun xs : Fin (L + 1) → S => xs i)
      (Probability.PMF.uniformOfFintype_pi_map_eval i) g

private theorem sum_uniform_pair_eval [Fintype S] [Nonempty S] {L : ℕ}
    {i j : Fin (L + 1)} (hij : i ≠ j) (g : S → S → ℝ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, g (xs i) (xs j) =
      ((Fintype.card S : ℝ) ^ 2)⁻¹ * ∑ s₁ : S, ∑ s₂ : S, g s₁ s₂ := by
  let e : Fin 2 ↪ Fin (L + 1) :=
    ⟨fun k => if k = 0 then i else j, fun a b hab => by
      fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  have h := sum_uniform_map (fun xs : Fin (L + 1) → S => fun k => xs (e k))
    (Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α := S) e) (fun v => g (v 0) (v 1))
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  simp only [he0, he1, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  rw [h, ← Fintype.sum_prod_type']
  exact congrArg _ (Fintype.sum_equiv (finTwoArrowEquiv S) _ _ fun _ => rfl)

private theorem card_lt_pairs (n : ℕ) :
    ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card : ℝ) =
      (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  have h1 : (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card =
      ∑ j : Fin (n + 1), j.val := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) => i < j).card =
        (Finset.range j.val).card :=
      Finset.card_bij (fun i _ => i.val)
        (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, lt_trans (Finset.mem_range.mp hk) j.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
    rw [hcard, Finset.card_range]
  have h2 : (∑ j : Fin (n + 1), j.val) * 2 = n * (n + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id_mul_two]
    simp [Nat.mul_comm]
  have hr : ((Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2).card : ℝ) * 2 =
      (n : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast h1 ▸ h2
  linarith

private theorem badTrace_indicator_le [DecidableEq K] [DecidableEq S]
    (a : K) (fixed : Finset (K × S)) {L : ℕ} (xs : Fin (L + 1) → S) :
    (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      (∑ i : Fin L,
        if xs i.castSucc ∈ (fixed.filter fun x => x.1 = a).image Prod.snd then (1 : ℝ) else 0) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2),
        if xs p.1 = xs p.2 then (1 : ℝ) else 0 := by
  let Fa : Finset S := (fixed.filter fun x => x.1 = a).image Prod.snd
  let pairs := Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2
  have hnn1 : 0 ≤ ∑ i : Fin L, if xs i.castSucc ∈ Fa then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hnn2 : 0 ≤ ∑ p ∈ pairs, if xs p.1 = xs p.2 then (1 : ℝ) else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  by_cases hg : GoodTrace a fixed xs
  · rw [ite_eq_left hg]
    exact add_nonneg hnn1 hnn2
  · rw [ite_eq_right hg]
    by_cases hinj : Function.Injective xs
    · simp only [GoodTrace, hinj, true_and, not_forall, not_not] at hg
      obtain ⟨i, hi⟩ := hg
      have hm : xs i.castSucc ∈ Fa :=
        Finset.mem_image.mpr ⟨(a, xs i.castSucc), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩
      have hs := Finset.single_le_sum
        (f := fun j : Fin L => if xs j.castSucc ∈ Fa then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      rw [ite_eq_left hm] at hs
      exact le_add_of_le_of_nonneg hs hnn2
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨i, j, hij, hne⟩ := hinj
      have hex : ∃ p ∈ pairs, xs p.1 = xs p.2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hij⟩
        · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hij.symm⟩
      obtain ⟨p, hp, hpeq⟩ := hex
      have hs := Finset.single_le_sum
        (f := fun q : Fin (L + 1) × Fin (L + 1) => if xs q.1 = xs q.2 then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hp
      rw [ite_eq_left hpeq] at hs
      exact le_add_of_nonneg_of_le hnn1 hs

private theorem avg_bad_trace_le [Fintype S] [Nonempty S] [DecidableEq K] [DecidableEq S]
    (a : K) (fixed : Finset (K × S)) (L : ℕ) :
    ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, (if GoodTrace a fixed xs then (0 : ℝ) else 1) ≤
      ((L : ℝ) * (((fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  let Fa : Finset S := (fixed.filter fun x => x.1 = a).image Prod.snd
  let pairs := Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) => p.1 < p.2
  have h1 : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, ∑ i : Fin L, (if xs i.castSucc ∈ Fa then (1 : ℝ) else 0) =
      (L : ℝ) * (Fa.card : ℝ) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have ht (i : Fin L) : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
        ∑ xs : Fin (L + 1) → S, (if xs i.castSucc ∈ Fa then (1 : ℝ) else 0) =
        (Fa.card : ℝ) / (Fintype.card S : ℝ) := by
      rw [sum_uniform_coord_eval i.castSucc (fun s => if s ∈ Fa then (1 : ℝ) else 0),
        Fintype.sum_ite_mem_const Fa (1 : ℝ) 0]
      ring
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, ∑ p ∈ pairs, (if xs p.1 = xs p.2 then (1 : ℝ) else 0) =
      ((L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have ht (p : Fin (L + 1) × Fin (L + 1)) (hp : p ∈ pairs) :
        ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
          ∑ xs : Fin (L + 1) → S, (if xs p.1 = xs p.2 then (1 : ℝ) else 0) =
        (Fintype.card S : ℝ)⁻¹ := by
      rw [sum_uniform_pair_eval (ne_of_lt (Finset.mem_filter.mp hp).2)
        (fun s₁ s₂ => if s₁ = s₂ then (1 : ℝ) else 0)]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp [hS.ne']
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, card_lt_pairs]
    ring
  exact (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun xs _ => badTrace_indicator_le a fixed xs) (by positivity)).trans_eq
    (by rw [Finset.sum_add_distrib, mul_add, h1, h2, add_div])

private def evalHit [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool)
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) : ProbComp Bool :=
  (ProbOracleComp.runState p (fun q st => pure (H q, st || decide (q ∈ bad)))).run s >>=
    fun vh => pure vh.2

private theorem evalHit_query_inr [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool)
    (q : K × S) (cont : S × Out → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    evalHit H bad s (OracleComp.query (Sum.inr q) >>= cont) =
      evalHit H bad (s || decide (q ∈ bad)) (cont (H q)) := by
  change evalHit H bad s (ProbOracleComp.query q >>= cont) = _
  rw [evalHit, runState_bind, runState_query, evalHit]
  rfl

private theorem prob_evalHit_inl [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S)) (s : Bool) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    Pr[evalHit H bad s (OracleComp.query (Sum.inl m) >>= cont)] =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), Pr[evalHit H bad s (cont c)] := by
  have heq : evalHit H bad s (OracleComp.query (Sum.inl m) >>= cont) =
      ProbComp.unifFin m >>= fun c => evalHit H bad s (cont c) := by
    simp only [evalHit, runState_bind]
    rfl
  rw [heq, ProbComp.probability_bind]
  simp only [ProbComp.eval_unifFin, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fin]
  rw [← Finset.mul_sum]

private theorem prob_evalHit_true [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S))
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) : Pr[evalHit H bad true p] = 1 := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q cont ih =>
    cases q with
    | inl m =>
      change Pr[evalHit H bad true (OracleComp.query (Sum.inl m) >>= cont)] = 1
      rw [prob_evalHit_inl]
      simp_rw [ih]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (by positivity)
    | inr q =>
      change Pr[evalHit H bad true (OracleComp.query (Sum.inr q) >>= cont)] = 1
      rw [evalHit_query_inr, Bool.true_or]
      exact ih (H q)

private theorem abs_prob_sub_le_one (p q : ProbComp Bool) : |Pr[p] - Pr[q]| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval p true),
      Probability.PMF.toReal_apply_le_one (ProbComp.eval q) true],
    by linarith [ENNReal.toReal_nonneg (a := ProbComp.eval q true),
      Probability.PMF.toReal_apply_le_one (ProbComp.eval p) true]⟩

private theorem abs_prob_run_sub_le_evalHit [DecidableEq K] [DecidableEq S]
    (H H' : K × S → S × Out) (bad : Finset (K × S))
    (hag : ∀ q, q ∉ bad → H' q = H q) (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    |Pr[ProbOracleComp.run p fun q => pure (H' q)] -
      Pr[ProbOracleComp.run p fun q => pure (H q)]| ≤ Pr[evalHit H bad false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q cont ih =>
    change |Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _] -
      Pr[ProbOracleComp.run (OracleComp.query q >>= cont) _]| ≤
      Pr[evalHit H bad false (OracleComp.query q >>= cont)]
    cases q with
    | inl m =>
      rw [prob_run_query_inl, prob_run_query_inl, prob_evalHit_inl, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ih c))
        (by positivity)
    | inr q =>
      rw [prob_run_query_inr, prob_run_query_inr, evalHit_query_inr, Bool.false_or]
      by_cases hq : q ∈ bad
      · rw [decide_eq_true hq, prob_evalHit_true]
        exact abs_prob_sub_le_one _ _
      · rw [decide_eq_false hq, hag q hq]
        exact ih (H q)

private theorem prob_evalHit_le_sum_singleton [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (bad : Finset (K × S))
    (p : ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    Pr[evalHit H bad false p] ≤ ∑ q ∈ bad, Pr[evalHit H {q} false p] := by
  induction p using OracleComp.induction with
  | pure _ => simp [evalHit, runState_pure]
  | query_bind q₀ cont ih =>
    change Pr[evalHit H bad false (OracleComp.query q₀ >>= cont)] ≤
      ∑ q ∈ bad, Pr[evalHit H {q} false (OracleComp.query q₀ >>= cont)]
    cases q₀ with
    | inl m =>
      rw [prob_evalHit_inl H bad false m cont]
      have hsum : ∑ q ∈ bad, Pr[evalHit H {q} false (OracleComp.query (Sum.inl m) >>= cont)] =
          ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin (m + 1), ∑ q ∈ bad, Pr[evalHit H {q} false (cont c)] := by
        simp_rw [prob_evalHit_inl H _ false m cont]
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hsum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
    | inr q₀ =>
      rw [evalHit_query_inr, Bool.false_or]
      by_cases hq : q₀ ∈ bad
      · rw [decide_eq_true hq, prob_evalHit_true]
        have hterm : Pr[evalHit H {q₀} false (OracleComp.query (Sum.inr q₀) >>= cont)] = 1 := by
          rw [evalHit_query_inr, Bool.false_or, decide_eq_true (Finset.mem_singleton_self q₀),
            prob_evalHit_true]
        have hs := Finset.single_le_sum
          (f := fun q => Pr[evalHit H {q} false (OracleComp.query (Sum.inr q₀) >>= cont)])
          (fun _ _ => ENNReal.toReal_nonneg) hq
        linarith
      · rw [decide_eq_false hq]
        refine (ih (H q₀)).trans_eq (Finset.sum_congr rfl fun q hq' => ?_)
        have hnot : q₀ ∉ ({q} : Finset (K × S)) := by
          rw [Finset.mem_singleton]
          exact fun h => hq (h ▸ hq')
        rw [evalHit_query_inr, Bool.false_or, decide_eq_false hnot]

private theorem sum_prob_evalHit_singleton_le [Fintype S] [DecidableEq K] [DecidableEq S]
    (H : K × S → S × Out) (a : K)
    {p : ProbOracleComp (fun _ : K × S => S × Out) Bool} {n : ℕ} (hp : p.IsQueryBounded n) :
    ∑ s : S, Pr[evalHit H {(a, s)} false p] ≤ (n : ℝ) := by
  induction hp with
  | pure b m =>
    have h0 (s : S) : Pr[evalHit H {(a, s)} false (pure b)] = 0 := by
      simp [evalHit, runState_pure]
    simp_rw [h0, Finset.sum_const_zero]
    exact Nat.cast_nonneg m
  | liftBind q cont m _ ih =>
    cases q with
    | inl d =>
      simp only [Sum.elim_inl, add_zero]
      calc ∑ s : S, Pr[evalHit H {(a, s)} false (PFunctor.FreeM.liftBind (Sum.inl d) cont)]
          = ∑ s : S, ((d + 1 : ℕ) : ℝ)⁻¹ *
              ∑ c : Fin (d + 1), Pr[evalHit H {(a, s)} false (cont c)] :=
            Finset.sum_congr rfl fun s _ => prob_evalHit_inl H {(a, s)} false d cont
        _ = ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ c, ∑ s : S, Pr[evalHit H {(a, s)} false (cont c)] := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ ((d + 1 : ℕ) : ℝ)⁻¹ * ∑ _c : Fin (d + 1), (m : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ih c) (by positivity)
        _ = (m : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ (by positivity), one_mul]
    | inr q =>
      simp only [Sum.elim_inr]
      have hrew (s : S) :
          Pr[evalHit H {(a, s)} false (OracleComp.query (Sum.inr q) >>= cont)] =
            if q = (a, s) then 1 else Pr[evalHit H {(a, s)} false (cont (H q))] := by
        rw [evalHit_query_inr, Bool.false_or]
        by_cases h : q = (a, s)
        · rw [decide_eq_true (Finset.mem_singleton.mpr h), ite_eq_left h, prob_evalHit_true]
        · rw [decide_eq_false (by rwa [Finset.mem_singleton]), ite_eq_right h]
      rw [Finset.sum_congr rfl fun s _ => hrew s, Nat.cast_add, Nat.cast_one]
      by_cases ha : q.1 = a
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q.2),
          ite_eq_left (Prod.ext ha rfl : q = (a, q.2))]
        have hrest : ∑ s ∈ Finset.univ.erase q.2,
            (if q = (a, s) then (1 : ℝ) else Pr[evalHit H {(a, s)} false (cont (H q))]) ≤ m := by
          calc _ = ∑ s ∈ Finset.univ.erase q.2, Pr[evalHit H {(a, s)} false (cont (H q))] :=
                Finset.sum_congr rfl fun s hs => ite_eq_right fun h =>
                  Finset.ne_of_mem_erase hs (congrArg Prod.snd h).symm
            _ ≤ ∑ s : S, Pr[evalHit H {(a, s)} false (cont (H q))] :=
                Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
            _ ≤ m := ih (H q)
        linarith
      · rw [Finset.sum_congr rfl fun s _ => ite_eq_right (show q ≠ (a, s) from fun h =>
            ha (congrArg Prod.fst h))]
        linarith [ih (H q)]

private theorem avg_planted_sub_ideal_le [Fintype S] [Nonempty S] [DecidableEq K] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {L T : ℕ} (H : K × S → S × Out) (a : K)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    drbgWt S Out L * |∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])| ≤
      (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hpt (xs : Fin (L + 1) → S) (outs : Fin L → Out) :
      |Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]| ≤
      ∑ i : Fin L, Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))] := by
    let bad := Finset.univ.image fun i : Fin L => (a, xs i.castSucc)
    have hag : ∀ q, q ∉ bad → plantDrbg a L xs outs H q = H q := fun q hq =>
      plantDrbg_eq_of_notMem a L xs outs H q fun i hi =>
        hq (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩)
    exact (abs_prob_run_sub_le_evalHit H _ bad hag _).trans <|
      (prob_evalHit_le_sum_singleton H bad _).trans <|
        Finset.sum_image_le_of_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hhit (outs : Fin L → Out) :
      ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, ∑ i : Fin L,
        Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))] ≤
      (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc])
    rw [sum_uniform_pair_eval (Fin.castSucc_lt_last i).ne
      (fun s stL => Pr[evalHit H {(a, s)} false (B (a, stL, outs))]), Finset.sum_comm]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun stL _ =>
      sum_prob_evalHit_singleton_le H a (hB (a, stL, outs))) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hS.ne'])
  calc drbgWt S Out L * |∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
          (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|
      ≤ drbgWt S Out L * ∑ xs, ∑ outs,
          |Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]| :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ ≤ ((Fintype.card Out : ℝ) ^ L)⁻¹ * ∑ outs : Fin L → Out,
          (((Fintype.card S : ℝ) ^ (L + 1))⁻¹ * ∑ xs : Fin (L + 1) → S, ∑ i : Fin L,
            Pr[evalHit H {(a, xs i.castSucc)} false (B (a, xs (Fin.last L), outs))]) := by
        rw [drbgWt, mul_comm ((Fintype.card S : ℝ) ^ (L + 1))⁻¹, mul_assoc, Finset.sum_comm,
          Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun outs _ =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => hpt xs outs) (by positivity))
          (by positivity)
    _ ≤ ((Fintype.card Out : ℝ) ^ L)⁻¹ *
          ∑ _outs : Fin L → Out, (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun outs _ => hhit outs) (by positivity)
    _ = (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem real_prob_bad_eq_planted [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P) (a : K) :
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then (0 : ℝ) else 1) =
    drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out, ∑ H,
      (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) := by
  classical
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hsub := avg_good_planted_eq_real O a (L := L) (fun _ _ _ => (1 : ℝ))
  have hRtot : (Fintype.card S : ℝ)⁻¹ * ∑ _st₀ : S, ∑ H, (O.toPMF H).toReal * (1 : ℝ) = 1 := by
    simp [Probability.PMF.sum_toReal]
  have hPtot : drbgWt S Out L * ∑ _xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out,
      ∑ H, (O.toPMF H).toReal * (1 : ℝ) = 1 := by
    simp only [mul_one, Probability.PMF.sum_toReal, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, drbgWt]
    field_simp [hS.ne', hO.ne']
  have hsumR : (Fintype.card S : ℝ)⁻¹ * ∑ st₀, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then (0 : ℝ) else 1) =
      1 - (Fintype.card S : ℝ)⁻¹ * ∑ st₀, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then (1 : ℝ) else 0) := by
    conv_rhs =>
      arg 1
      rw [← hRtot]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun st₀ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← mul_sub]
    by_cases hg : GoodTrace a O.fixed (drbgTrace H a L st₀)
    · rw [ite_eq_left hg, ite_eq_left hg]
      ring
    · rw [ite_eq_right hg, ite_eq_right hg]
      ring
  have hsumP : drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out, ∑ H,
      (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) =
      1 - drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out, ∑ H,
      (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (1 : ℝ) else 0) := by
    conv_rhs =>
      arg 1
      rw [← hPtot]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun xs _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← mul_sub]
    by_cases hg : GoodTrace a O.fixed xs
    · rw [ite_eq_left hg, ite_eq_left hg]
      ring
    · rw [ite_eq_right hg, ite_eq_right hg]
      ring
  linarith

private theorem split_good_bad_real [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out] {P L : ℕ}
    (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) (a : K) :
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)] =
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then
        Pr[(B (a, drbgTrace H a L st₀ (Fin.last L), (saltedDrbg H a L st₀).2)).run
          fun x => pure (H x)] else 0) +
    (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
      (if GoodTrace a O.fixed (drbgTrace H a L st₀) then 0 else
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) := by
  classical
  simp_rw [drbgTrace_last, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun st₀ _ => Finset.sum_congr rfl fun H _ => ?_)
  by_cases hg : GoodTrace a O.fixed (drbgTrace H a L st₀)
  · rw [ite_eq_left hg, ite_eq_left hg]
    ring
  · rw [ite_eq_right hg, ite_eq_right hg]
    ring

private theorem bfrom_saltedDrbg_real_planted_le [Fintype K] [DecidableEq K] [Fintype S]
    [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) (a : K) :
    |((Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) -
      (drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)])| ≤
      ((L : ℝ) * (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2) / (Fintype.card S : ℝ) := by
  classical
  let realV (H : K × S → S × Out) (xs : Fin (L + 1) → S) (outs : Fin L → Out) : ℝ :=
    Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]
  let badR : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ st₀, ∑ H, (O.toPMF H).toReal *
    (if GoodTrace a O.fixed (drbgTrace H a L st₀) then 0 else
      Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)])
  let badP : ℝ := drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
    (if GoodTrace a O.fixed xs then 0 else
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)])
  let pBad : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ _outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal * (if GoodTrace a O.fixed xs then (0 : ℝ) else 1)
  have hgoodEq := avg_good_planted_eq_real O a realV
  have hP : drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] =
      drbgWt S Out L * ∑ xs, ∑ outs, ∑ H, (O.toPMF H).toReal *
        (if GoodTrace a O.fixed xs then realV (plantDrbg a L xs outs H) xs outs else 0) +
      badP := by
    simp only [badP, realV, ← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun outs _ =>
      Finset.sum_congr rfl fun H _ => ?_)
    by_cases hg : GoodTrace a O.fixed xs
    · rw [ite_eq_left hg, ite_eq_left hg]
      ring
    · rw [ite_eq_right hg, ite_eq_right hg]
      ring
  have hR := split_good_bad_real O B a
  have hbadR_nn : 0 ≤ badR := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
  have hbadP_nn : 0 ≤ badP := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> positivity))
  have hbadR_le : badR ≤ pBad := by
    rw [show pBad = _ from (real_prob_bad_eq_planted O a).symm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (by
        split_ifs
        · exact le_rfl
        · exact Probability.PMF.toReal_apply_le_one _ _) ENNReal.toReal_nonneg) (by positivity)
  have hbadP_le : badP ≤ pBad := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (by
      split_ifs
      · exact le_rfl
      · exact Probability.PMF.toReal_apply_le_one _ _) ENNReal.toReal_nonneg) (by positivity)
  have hpBad_eq : pBad = ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
      ∑ xs : Fin (L + 1) → S, (if GoodTrace a O.fixed xs then (0 : ℝ) else 1) := by
    simp only [pBad, drbgWt, ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, ← Finset.mul_sum]
    field_simp [(by exact_mod_cast Fintype.card_pos (α := Out) : (0 : ℝ) < Fintype.card Out).ne']
  have habs : |badR - badP| ≤ pBad := by
    rw [abs_le]
    constructor <;> linarith
  rw [hR, hP, show _ - _ = badR - badP by linarith]
  exact habs.trans (hpBad_eq ▸ avg_bad_trace_le a O.fixed L)

private theorem bfrom_saltedDrbg_salt_le [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S]
    [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) (a : K) :
    |((Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]) -
      (drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
        Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])| ≤
      ((L : ℝ) * (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ) +
        (L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
  let realAvg : ℝ := (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S, ∑ H, (O.toPMF H).toReal *
    Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)]
  let plantedAvg : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)]
  let idealAvg : ℝ := drbgWt S Out L * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
    ∑ H, (O.toPMF H).toReal *
      Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]
  have h1 := bfrom_saltedDrbg_real_planted_le O B a
  have h2 : |plantedAvg - idealAvg| ≤ (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    have hrew : plantedAvg - idealAvg = drbgWt S Out L * ∑ H, (O.toPMF H).toReal *
        ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
        (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)]) := by
      simp only [plantedAvg, idealAvg, ← mul_sub]
      refine congrArg _ ?_
      rw [← Finset.sum_sub_distrib]
      trans ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
          (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
            Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])
      · refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
      · calc ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H, _
            = ∑ outs, ∑ xs, ∑ H, _ := Finset.sum_comm
          _ = ∑ outs, ∑ H, ∑ xs, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ H, ∑ outs, ∑ xs, _ := Finset.sum_comm
          _ = ∑ H, ∑ xs, ∑ outs, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => by simp only [Finset.mul_sum]
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    calc drbgWt S Out L * |∑ H, (O.toPMF H).toReal * ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out,
            (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
              Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|
        ≤ ∑ H, (O.toPMF H).toReal * (drbgWt S Out L * |∑ xs, ∑ outs,
            (Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (plantDrbg a L xs outs H x)] -
              Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])|) :=
          (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq (by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              ring)
      _ ≤ ∑ H, (O.toPMF H).toReal * ((L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ)) :=
          Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left
            (avg_planted_sub_ideal_le H a B hB) ENNReal.toReal_nonneg
      _ = (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
          rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  have htri : |realAvg - idealAvg| ≤ |realAvg - plantedAvg| + |plantedAvg - idealAvg| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (realAvg - plantedAvg) (plantedAvg - idealAvg)
  rw [add_div]
  linarith

private theorem bfrom_real_eq_avg [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    (Game.succProbability (bfromGame O (saltedDrbgRealExp L) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, (Fintype.card S : ℝ)⁻¹ * ∑ st₀ : S,
        ∑ H, (O.toPMF H).toReal * Pr[(B (a, saltedDrbg H a L st₀)).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedDrbgRealExp, run_bind, run_sample, run_saltedDrbgM, pure_bind,
    ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem bfrom_ideal_eq_avg [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out]
    {P L : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
    (Game.succProbability (bfromGame O (saltedDrbgIdealExp L) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ * ∑ a : K, drbgWt S Out L * ∑ xs : Fin (L + 1) → S,
        ∑ outs : Fin L → Out, ∑ H, (O.toPMF H).toReal *
          Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  simp_rw [saltedDrbgIdealExp, run_bind, run_sample, ProbComp.probability_bind,
    ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hlast (outs : Fin L → Out) (H : K × S → S × Out) :
      ((Fintype.card S : ℝ) ^ (L + 1))⁻¹ *
        ∑ xs : Fin (L + 1) → S, Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)] =
      (Fintype.card S : ℝ)⁻¹ *
        ∑ stL : S, Pr[(B (a, stL, outs)).run fun x => pure (H x)] :=
    sum_uniform_coord_eval (Fin.last L)
      (fun stL => Pr[(B (a, stL, outs)).run fun x => pure (H x)])
  rw [Finset.sum_comm]
  calc ∑ stL : S, ∑ H, ∑ outs : Fin L → Out,
        (O.toPMF H).toReal * ((Fintype.card K : ℝ)⁻¹ * ((Fintype.card S : ℝ)⁻¹ *
          (((Fintype.card Out : ℝ) ^ L)⁻¹ * Pr[(B (a, stL, outs)).run fun x => pure (H x)])))
      = ∑ H, ∑ outs : Fin L → Out, (Fintype.card K : ℝ)⁻¹ * (((Fintype.card Out : ℝ) ^ L)⁻¹ *
          ((O.toPMF H).toReal * ((Fintype.card S : ℝ)⁻¹ *
            ∑ stL : S, Pr[(B (a, stL, outs)).run fun x => pure (H x)]))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun outs _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ xs : Fin (L + 1) → S, ∑ outs : Fin L → Out, ∑ H,
          (Fintype.card K : ℝ)⁻¹ * (drbgWt S Out L *
            ((O.toPMF H).toReal * Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])) := by
        have hstep (outs : Fin L → Out) (H : K × S → S × Out) :
            (Fintype.card K : ℝ)⁻¹ * (((Fintype.card Out : ℝ) ^ L)⁻¹ *
              ((O.toPMF H).toReal * ((Fintype.card S : ℝ)⁻¹ *
                ∑ stL : S, Pr[(B (a, stL, outs)).run fun x => pure (H x)]))) =
            ∑ xs : Fin (L + 1) → S, (Fintype.card K : ℝ)⁻¹ * (drbgWt S Out L *
              ((O.toPMF H).toReal *
                Pr[(B (a, xs (Fin.last L), outs)).run fun x => pure (H x)])) := by
          rw [← hlast outs H]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        simp_rw [hstep]
        calc ∑ H, ∑ outs, ∑ xs, _
            = ∑ outs, ∑ H, ∑ xs, _ := Finset.sum_comm
          _ = ∑ outs, ∑ xs, ∑ H, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ xs, ∑ outs, ∑ H, _ := Finset.sum_comm

end Helpers

/-! ### Main `BF-ROM` and `AI-ROM` Forward-Security Bounds -/

/-- **BF-ROM Salted DRBG Forward-Security Bound.** Against any `P`-bit-fixing oracle `O` on
`K x S -> S x Out`, every `T`-query adversary given `(a, st_L, outs)` distinguishes `L` blocks of
the salted DRBG from independent uniform `(st_L', outs')` with advantage at most
`L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S|`. -/
public theorem bfrom_saltedDrbg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × S × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDrbgRealExp L) B)
      (bfromGame O (saltedDrbgIdealExp L) B) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
  classical
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hbad_sum : ∑ a : K, ((O.fixed.filter fun x => x.1 = a).image Prod.snd).card ≤ P :=
    (Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm |>.trans O.card_le
  rw [Game.coe_advantage, bfrom_real_eq_avg, bfrom_ideal_eq_avg, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => bfrom_saltedDrbg_salt_le O B hB a)) (by positivity)).trans ?_
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add]
  have hterm1 : (Fintype.card K : ℝ)⁻¹ *
      ((L : ℝ) * (∑ a : K, (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ)) /
        (Fintype.card S : ℝ)) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) := by
    have hcast : (∑ a : K, (((O.fixed.filter fun x => x.1 = a).image Prod.snd).card : ℝ)) ≤ P := by
      exact_mod_cast hbad_sum
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (by positivity)).trans_eq
      (by rw [inv_mul_eq_div, div_div, mul_comm (Fintype.card S : ℝ)])
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hrest : (Fintype.card K : ℝ)⁻¹ *
      (((L : ℝ) * ((Fintype.card K : ℝ) * (L : ℝ)) + (L : ℝ) * ((Fintype.card K : ℝ) * 1)) / 2 /
        (Fintype.card S : ℝ)) +
      (Fintype.card K : ℝ)⁻¹ * ((L : ℝ) * ((Fintype.card K : ℝ) * (T : ℝ)) /
        (Fintype.card S : ℝ)) =
      ((L : ℝ) * (L : ℝ) + (L : ℝ) * 1) / 2 / (Fintype.card S : ℝ) +
        (L : ℝ) * (T : ℝ) / (Fintype.card S : ℝ) := by
    field_simp [hK.ne', hS.ne']
  linarith

/-- **AI-ROM Salted DRBG Forward-Security Bound.** Every `(S_adv, T)`-`AI-ROM` adversary
distinguishes `L` blocks of the salted DRBG (with final state `st_L` exposed) from independent
uniform `(st_L', outs')` with advantage at most
`L * P / (|K| * |S|) + (L * (L + 1) / 2 + L * T) / |S| +
  2 * log 2 * (S_adv + slack) * (L + T) / P + 2 ^ (-slack)`
for every `P >= 1` and `slack > 0`. -/
public theorem airom_saltedDrbg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T P : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le (saltedDrbgRealExp L) (saltedDrbgIdealExp L)
    (fun _ hB => isQueryBounded_saltedDrbgRealExp hB)
    (fun _ hB => isQueryBounded_saltedDrbgIdealExp hB)
    A hA hP hslack fun O σ => bfrom_saltedDrbg_le O (A.online σ) (hA.online_bounded σ)

private theorem saltedDrbg_zero_games_eq {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out] {S_adv : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin 0 → Out)) Bool) :
    saltedDrbgRealGame 0 A = saltedDrbgIdealGame 0 A := by
  unfold saltedDrbgRealGame saltedDrbgIdealGame airomGame saltedDrbgRealExp saltedDrbgIdealExp
    saltedDrbgM
  refine congrArg ((uniformOracle (K × S) (S × Out)).bind ·) (funext fun H => ?_)
  simp only [run_bind, run_sample, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg ((PMF.uniformOfFintype K).bind ·) (funext fun a =>
    congrArg ((PMF.uniformOfFintype S).bind ·) (funext fun st₀ => ?_))
  have hconst : (PMF.uniformOfFintype (Fin 0 → Out)).bind (fun outs =>
      ProbComp.eval ((A.online (A.preprocess H) (a, st₀, outs)).run fun x => pure (H x))) =
      ProbComp.eval ((A.online (A.preprocess H) (a, st₀, Fin.elim0)).run fun x => pure (H x)) := by
    have heq : (fun outs : Fin 0 → Out =>
        ProbComp.eval ((A.online (A.preprocess H) (a, st₀, outs)).run fun x => pure (H x))) =
        fun _ => ProbComp.eval ((A.online (A.preprocess H) (a, st₀, Fin.elim0)).run
          fun x => pure (H x)) :=
      funext fun outs => by rw [show outs = Fin.elim0 from Subsingleton.elim _ _]
    rw [heq]
    exact PMF.bind_const _ _
  exact hconst.symm

private theorem empty_bfrom_eq_uniform {D R : Type} [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (O₀ : BitFixingOracle D R 0) (he : O₀.fixed = ∅) :
    O₀.toPMF = uniformOracle D R := by
  classical
  ext H
  have hcyl := O₀.toPMF_cylinder_toReal (J := Finset.univ) (by simp [he]) H
  have hset : {H' : D → R | ∀ x ∈ Finset.univ, H' x = H x} = {H} :=
    Set.ext fun H' => ⟨fun h => funext fun x => h x (Finset.mem_univ x),
      fun h x _ => congrFun (Set.mem_singleton_iff.mp h) x⟩
  rw [hset, PMF.toOuterMeasure_apply_singleton, Finset.card_univ, one_div] at hcyl
  have hrhs : (uniformOracle D R H).toReal = ((Fintype.card R : ℝ) ^ Fintype.card D)⁻¹ := by
    rw [uniformOracle, Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_fun,
      Nat.cast_pow]
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    (hcyl.trans hrhs.symm)

private theorem airom_saltedDrbg_le_sqrt_pos {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ} (hL : L ≠ 0) (hSadv : S_adv ≠ 0)
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hL_ge : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hSadv_ge : (1 : ℝ) ≤ (S_adv : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hSadv
  set a : ℝ := (L : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))
  set b : ℝ := ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ)
  have ha_pos : 0 < a := by positivity
  have hLT : (1 : ℝ) ≤ ((L + T : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right_of_le (Nat.pos_of_ne_zero hL)
  have hb_gt : 1 < b := by nlinarith
  set x : ℝ := Real.sqrt (b / a)
  by_cases hx : x < 1
  · have hba : b / a < 1 := by
      nlinarith [Real.sqrt_nonneg (b / a), Real.sq_sqrt (show 0 ≤ b / a by positivity)]
    have hK_ge : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    have ha_le :
        a ≤ ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) := by
      have h1 : a ≤ (L : ℝ) / (Fintype.card S : ℝ) := by
        simpa only [one_mul] using
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ L by positivity) hS_pos (by nlinarith)
      exact h1.trans (div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
        hS_pos.le)
    have hle1 := NNReal.coe_le_one.mpr
      (Game.advantage_le_one (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A))
    linarith [(div_lt_one ha_pos).mp hba,
      show 0 ≤ 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) by positivity,
      show 0 ≤ (2 : ℝ) ^ (-slack) by positivity]
  push Not at hx
  let P : ℕ := ⌈x⌉₊
  have hP_pos : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hx_le : x ≤ (P : ℝ) := Nat.le_ceil x
  have hP_le : (P : ℝ) ≤ 2 * x := by linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hax : a * x = Real.sqrt (a * b) := by
    rw [show a * x = Real.sqrt (a ^ 2) * Real.sqrt (b / a) from
        congrArg (· * x) (Real.sqrt_sq ha_pos.le).symm,
      ← Real.sqrt_mul (by positivity)]
    exact congrArg Real.sqrt (by field_simp [ha_pos.ne'])
  have hbx : b / x = Real.sqrt (a * b) := by
    rw [show b / x = Real.sqrt (b ^ 2) / Real.sqrt (b / a) from
        congrArg (· / x) (Real.sqrt_sq (by linarith : 0 ≤ b)).symm,
      ← Real.sqrt_div (by positivity)]
    exact congrArg Real.sqrt (by field_simp [ha_pos.ne', (show 0 < b by linarith).ne'])
  have ht1 : (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) ≤
      2 * Real.sqrt (a * b) := by
    rw [show (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) = a * P by ring,
      ← hax]
    nlinarith
  have ht3 : 2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) ≤
      2 * Real.sqrt (a * b) := by
    have := log_two_lt_one
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    rw [show 2 * Real.log 2 * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) / (P : ℝ) =
      2 * Real.log 2 * (b / P) by ring, ← hbx]
    exact (by gcongr : 2 * Real.log 2 * (b / P) ≤ 2 * 1 * (b / x)).trans_eq (by ring)
  have hsq_eq : 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
      ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) = 4 * Real.sqrt (a * b) :=
    congrArg (fun t => 4 * Real.sqrt t) (by ring)
  linarith [airom_saltedDrbg_le A hA hP_pos hslack]

/-- **AI-ROM Salted DRBG Square-Root Bound (Unconditional in `slack`).** Optimizing `P` balances
`L * P / (|K| * |S|)` against `2 * log 2 * (S_adv + slack) * (L + T) / P`, yielding advantage at
most `4 * sqrt (L * (S_adv + slack) * (L + T) / (|K| * |S|)) +
  (L * (L + 1) / 2 + L * T) / |S| + 2 ^ (-slack)` for every real `slack` (with no `0 < slack`
hypothesis). -/
public theorem airom_saltedDrbg_le_sqrt {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × S × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) := by
  set sqTerm : ℝ := 4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
    ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)))
  set bTerm : ℝ := ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ)
  have hsq_nn : 0 ≤ sqTerm := by positivity
  have hb_nn : 0 ≤ bTerm := by positivity
  have hsl_nn : 0 ≤ (2 : ℝ) ^ (-slack) := by positivity
  by_cases hslack : slack ≤ 0
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-slack) := Real.one_le_rpow (by norm_num) (by linarith)
    have hle1 : (Game.advantage (saltedDrbgRealGame L A) (saltedDrbgIdealGame L A) : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr (Game.advantage_le_one _ _)
    linarith
  push Not at hslack
  by_cases hL : L = 0
  · subst hL
    rw [saltedDrbg_zero_games_eq A, Game.advantage_self, NNReal.coe_zero]
    linarith
  by_cases hSadv : S_adv = 0
  · subst hSadv
    let σ₀ : BitString 0 := fun i => i.elim0
    let O₀ : BitFixingOracle (K × S) (S × Out) 0 :=
      ⟨∅, by simp, fun _ => (Classical.arbitrary S, Classical.arbitrary Out)⟩
    have hgame (exp : _ → ProbOracleComp (fun _ : K × S => S × Out) Bool) :
        airomGame exp A = bfromGame O₀ exp (A.online σ₀) := by
      unfold airomGame bfromGame evalAgainstOracle
      rw [empty_bfrom_eq_uniform O₀ rfl]
      exact congrArg ((uniformOracle (K × S) (S × Out)).bind ·) (funext fun H => by
        rw [show A.preprocess H = σ₀ from Subsingleton.elim _ _])
    have hbf := bfrom_saltedDrbg_le O₀ (A.online σ₀) (hA.online_bounded σ₀)
    rw [saltedDrbgRealGame, saltedDrbgIdealGame, hgame, hgame]
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_add] at hbf
    linarith
  exact airom_saltedDrbg_le_sqrt_pos hL hSadv A hA hslack

/-- **Asymptotic `AI-ROM` Salted DRBG Forward Security.** For polynomially bounded block count `L`
and online query budget `T`, and any advice schedule `S_adv` eventually satisfying
`(S_adv n + n + 1) * 2 ^ n <= |K n| * |S n|` together with `2 ^ n <= |S n|`, every
`(S_adv n, T n)`-`AI-ROM` adversary family has negligible forward-secure distinguishing
advantage. -/
public theorem negligible_airom_saltedDrbg
    {K S Out : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)] [∀ n, DecidableEq (S n)]
    [∀ n, Fintype (Out n)] [∀ n, Nonempty (Out n)]
    {S_adv L T : ℕ → ℕ} (hL : PolynomiallyBounded L) (hT : PolynomiallyBounded T)
    (hKS : ∀ᶠ n in Filter.atTop,
      (S_adv n + n + 1) * 2 ^ n ≤ Fintype.card (K n) * Fintype.card (S n))
    (hS : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (S n))
    (A : ∀ n, AIROMAdversary (K n × S n) (S n × Out n) (S_adv n)
      (K n × S n × (Fin (L n) → Out n)) Bool)
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.advantage (saltedDrbgRealGame (L n) (A n))
      (saltedDrbgIdealGame (L n) (A n))) := by
  let poly1 : ℕ → ℕ := fun n => L n * (L n + T n)
  let poly2 : ℕ → ℕ := fun n => L n * (L n + 1) + L n * T n
  have hpoly1 : PolynomiallyBounded poly1 := hL.mul (hL.add hT)
  have hpoly2 : PolynomiallyBounded poly2 := (hL.mul (hL.add (.const 1))).add (hL.mul hT)
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.advantage (saltedDrbgRealGame (L n) (A n))
        (saltedDrbgIdealGame (L n) (A n)) : ℝ) ≤
        4 * Real.sqrt ((poly1 n : ℝ) / (2 : ℝ) ^ n) +
          (poly2 n : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hKS, hS] with n hKSn hSn
    have hb := airom_saltedDrbg_le_sqrt (A n) (hA n) ((n + 1 : ℕ) : ℝ)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hKS' : ((S_adv n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        (Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ) := by
      rw [add_assoc] at hKSn
      exact_mod_cast hKSn
    have hS' : (2 : ℝ) ^ n ≤ (Fintype.card (S n) : ℝ) := by exact_mod_cast hSn
    have ht1 : (L n : ℝ) * ((S_adv n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((L n + T n : ℕ) : ℝ) /
        ((Fintype.card (K n) : ℝ) * (Fintype.card (S n) : ℝ)) ≤
        (poly1 n : ℝ) / (2 : ℝ) ^ n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = (poly1 n : ℝ) * (((S_adv n + (n + 1) : ℕ) : ℝ) * (2 : ℝ) ^ n) := by
            simp only [poly1]
            push_cast
            ring
        _ ≤ _ := by gcongr
    have hnum : (L n : ℝ) * ((L n : ℝ) + 1) / 2 + (L n : ℝ) * (T n : ℝ) ≤ (poly2 n : ℝ) := by
      have hp2 : (poly2 n : ℝ) = (L n : ℝ) * ((L n : ℝ) + 1) + (L n : ℝ) * (T n : ℝ) := by
        simp [poly2]
      rw [hp2]
      nlinarith [Nat.cast_nonneg (α := ℝ) (L n)]
    have ht2 : ((L n : ℝ) * ((L n : ℝ) + 1) / 2 + (L n : ℝ) * (T n : ℝ)) /
        (Fintype.card (S n) : ℝ) ≤ (poly2 n : ℝ) / (2 : ℝ) ^ n :=
      (div_le_div_of_nonneg_right hnum (by positivity)).trans (by gcongr)
    linarith [Real.sqrt_le_sqrt ht1]
  negligible eventually hle

/-- **State-Hidden PRG Corollary (`BF-ROM`).** Follows immediately from `bfrom_saltedDrbg_le` by
ignoring the exposed final state `st_L`. -/
public theorem bfrom_saltedDrbg_prg_le {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {P L T : ℕ} (O : BitFixingOracle (K × S) (S × Out) P)
    (B : K × (Fin L → Out) → ProbOracleComp (fun _ : K × S => S × Out) Bool)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedDrbgPrgRealExp L) B)
      (bfromGame O (saltedDrbgPrgIdealExp L) B) : ℝ) ≤
      (L : ℝ) * (P : ℝ) / ((Fintype.card K : ℝ) * (Fintype.card S : ℝ)) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) :=
  bfrom_saltedDrbg_le O (fun c => B (c.1, c.2.2)) fun c => hB (c.1, c.2.2)

/-- **State-Hidden PRG Corollary (`AI-ROM` Square-Root Form).** Follows immediately from
`airom_saltedDrbg_le_sqrt` by ignoring the exposed final state `st_L`. -/
public theorem airom_saltedDrbg_prg_le_sqrt {K S Out : Type}
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype S] [Nonempty S] [DecidableEq S]
    [Fintype Out] [Nonempty Out]
    {S_adv L T : ℕ}
    (A : AIROMAdversary (K × S) (S × Out) S_adv (K × (Fin L → Out)) Bool)
    (hA : A.IsQueryBounded T) (slack : ℝ) :
    (Game.advantage (airomGame (saltedDrbgPrgRealExp L) A)
      (airomGame (saltedDrbgPrgIdealExp L) A) : ℝ) ≤
      4 * Real.sqrt ((L : ℝ) * ((S_adv : ℝ) + slack) * ((L + T : ℕ) : ℝ) /
        ((Fintype.card K : ℝ) * (Fintype.card S : ℝ))) +
        ((L : ℝ) * ((L : ℝ) + 1) / 2 + (L : ℝ) * (T : ℝ)) / (Fintype.card S : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_saltedDrbg_le_sqrt
    ⟨A.preprocess, fun σ c => A.online σ (c.1, c.2.2)⟩
    (AIROMAdversary.isQueryBounded_of_forall fun σ c => hA.online_bounded σ (c.1, c.2.2))
    slack

/-! ### Unsalted Zero-Query Preprocessing Break and Separation Witness -/

private noncomputable def unsaltedDrbgEmb {S Out : Type}
    [Fintype S] [DecidableEq S] [Fintype Out]
    {S_adv : ℕ} (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (S → S × Out) ↪ BitString S_adv :=
  Classical.choice
    (Function.Embedding.nonempty_of_card_le (hS.trans_eq (card_bitString S_adv).symm))

/-- Zero-RO-query preprocessing distinguisher for the unsalted (`K = Unit`) DRBG: when
`|S -> S x Out| <= 2 ^ S_adv`, `preprocess H` encodes `s |-> H ((), s)` into `S_adv` bits, and
`online` checks whether `(st_L, outs)` lies in the image of `st_0 |-> saltedDrbg H () L st_0`. -/
public noncomputable def unsaltedDrbgAdversary {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    AIROMAdversary (Unit × S) (S × Out) S_adv (Unit × S × (Fin L → Out)) Bool where
  preprocess H := unsaltedDrbgEmb hS (fun s => H ((), s))
  online σ := fun (_, stL, outs) =>
    let h := Function.invFun (unsaltedDrbgEmb hS) σ
    pure (decide (∃ st₀ : S, saltedDrbg (fun x => h x.2) () L st₀ = (stL, outs)))

/-- `unsaltedDrbgAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedDrbgAdversary_isQueryBounded {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (unsaltedDrbgAdversary L hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem unsaltedDrbg_ideal_le {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    (Game.succProbability (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)) : ℝ) ≤
      1 / (Fintype.card Out : ℝ) ^ L := by
  have hS_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  have hO_pos : (0 : ℝ) < Fintype.card Out := by exact_mod_cast Fintype.card_pos (α := Out)
  have hinv (H : Unit × S → S × Out) :
      (fun x : Unit × S =>
        Function.invFun (unsaltedDrbgEmb hS) (unsaltedDrbgEmb hS (fun s => H ((), s))) x.2) =
      H := by
    funext ⟨⟨⟩, s⟩
    exact congrFun
      (Function.leftInverse_invFun (unsaltedDrbgEmb hS).injective (fun s => H ((), s))) s
  rw [Game.coe_succProbability, saltedDrbgIdealGame, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  let img : Finset (S × (Fin L → Out)) := Finset.univ.image fun st₀ => saltedDrbg H () L st₀
  have himg_card : (img.card : ℝ) ≤ Fintype.card S := by exact_mod_cast Finset.card_image_le
  unfold saltedDrbgIdealExp unsaltedDrbgAdversary
  simp only [run_bind, run_sample, run_pure, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
    one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    ProbComp.eval_pure, PMF.pure_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  calc _ = ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L)⁻¹ *
          ∑ p : S × (Fin L → Out), if p ∈ img then (1 : ℝ) else 0 := by
        simp_rw [← Finset.mul_sum, ← mul_assoc, mul_inv]
        refine congrArg _ (Fintype.sum_prod_type _ |>.trans (Finset.sum_congr rfl fun stL _ =>
          Finset.sum_congr rfl fun outs _ => ?_)).symm
        rw [hinv H]
        by_cases hm : (stL, outs) ∈ img
        · obtain ⟨st₀, _, hst₀⟩ := Finset.mem_image.mp hm
          rw [ite_eq_left hm, ite_eq_left (decide_eq_true ⟨st₀, hst₀⟩).symm, ENNReal.toReal_one]
        · have hno : ¬ ∃ st₀ : S, saltedDrbg H () L st₀ = (stL, outs) :=
            fun ⟨st₀, hst₀⟩ => hm (Finset.mem_image.mpr ⟨st₀, Finset.mem_univ _, hst₀⟩)
          have hne : true ≠ decide (∃ st₀ : S, saltedDrbg H () L st₀ = (stL, outs)) := by
            rw [decide_eq_false hno]
            exact Bool.false_ne_true.symm
          rw [ite_eq_right hm, ite_eq_right hne, ENNReal.toReal_zero]
    _ = (img.card : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L) := by
        rw [Fintype.sum_ite_mem_const img (1 : ℝ) 0]
        ring
    _ ≤ (Fintype.card S : ℝ) / ((Fintype.card S : ℝ) * (Fintype.card Out : ℝ) ^ L) := by gcongr
    _ = 1 / (Fintype.card Out : ℝ) ^ L := by field_simp [hS_pos.ne', hO_pos.ne']

/-- **Unsalted DRBG Preprocessing Break.** Whenever `|S -> S x Out| <= 2 ^ S_adv`, the zero-query
`unsaltedDrbgAdversary L hS` distinguishes the unsalted (`K = Unit`) `L`-block DRBG from uniform
with advantage at least `1 - 1 / |Out| ^ L`. -/
public theorem advantage_unsaltedDrbgAdversary_ge {S Out : Type}
    [Fintype S] [Nonempty S] [DecidableEq S] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {S_adv : ℕ} (L : ℕ) (hS : Fintype.card (S → S × Out) ≤ 2 ^ S_adv) :
    1 - 1 / (Fintype.card Out : ℝ) ^ L ≤
      (Game.advantage (saltedDrbgRealGame L (unsaltedDrbgAdversary L hS))
        (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)) : ℝ) := by
  have hinv (H : Unit × S → S × Out) :
      (fun x : Unit × S =>
        Function.invFun (unsaltedDrbgEmb hS) (unsaltedDrbgEmb hS (fun s => H ((), s))) x.2) =
      H := by
    funext ⟨⟨⟩, s⟩
    exact congrFun
      (Function.leftInverse_invFun (unsaltedDrbgEmb hS).injective (fun s => H ((), s))) s
  have hreal_game : saltedDrbgRealGame L (unsaltedDrbgAdversary L hS) = PMF.pure true := by
    unfold saltedDrbgRealGame airomGame saltedDrbgRealExp unsaltedDrbgAdversary
    simp only [run_bind, run_sample, run_saltedDrbgM, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    exact (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨⟩ _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun st₀ _ => by
          rw [hinv H]
          simp).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  have hreal_one : (Game.succProbability
      (saltedDrbgRealGame L (unsaltedDrbgAdversary L hS)) : ℝ) = 1 := by
    rw [hreal_game]
    simp [Game.succProbability]
  rw [Game.coe_advantage, hreal_one, abs_of_nonneg (by
    linarith [NNReal.coe_le_one.mpr (Game.succProbability_le_one
      (saltedDrbgIdealGame L (unsaltedDrbgAdversary L hS)))])]
  linarith [unsaltedDrbg_ideal_le L hS]

/-- **Salted vs. Unsalted DRBG Separation Witness.** On `S = BitString 4`, `Out = Bool`, `L = 1`,
`S_adv = 80`, and `T = 0`: the unsalted (`K = Unit`) DRBG is distinguished with advantage at least
`1 / 2` by `unsaltedDrbgAdversary 1`, whereas every `(80, 0)`-`AI-ROM` adversary against the salted
DRBG with `K = BitString 16` has advantage strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_drbg_separation :
    (∃ (hS : Fintype.card (BitString 4 → BitString 4 × Bool) ≤ 2 ^ 80),
      (unsaltedDrbgAdversary 1 hS).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.advantage (saltedDrbgRealGame 1 (unsaltedDrbgAdversary 1 hS))
        (saltedDrbgIdealGame 1 (unsaltedDrbgAdversary 1 hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 16 × BitString 4) (BitString 4 × Bool) 80
        (BitString 16 × BitString 4 × (Fin 1 → Bool)) Bool),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedDrbgRealGame 1 A) (saltedDrbgIdealGame 1 A) : ℝ) < 1 / 4) := by
  constructor
  · have hS : Fintype.card (BitString 4 → BitString 4 × Bool) ≤ 2 ^ 80 := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, card_bitString]
      norm_num
    refine ⟨hS, unsaltedDrbgAdversary_isQueryBounded 1 hS, ?_⟩
    have h := advantage_unsaltedDrbgAdversary_ge (S := BitString 4) (Out := Bool) 1 hS
    simp only [Fintype.card_bool, Nat.cast_ofNat, pow_one] at h
    linarith
  · intro A hA
    have h := airom_saltedDrbg_le (P := 2048) (slack := 4) A hA (by norm_num) (by norm_num)
    have hlog := log_two_lt_one
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    rw [card_bitString, card_bitString, h2pow] at h
    nlinarith

/-! ### Non-vacuity witnesses -/

private example :
    (Game.advantage
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, false) } :
          BitFixingOracle (Fin 4 × Fin 16) (Fin 16 × Bool) 2)
        (saltedDrbgRealExp 1) fun _ => pure true)
      (bfromGame
        ({ fixed := ∅, card_le := by simp, vals := fun _ => (0, false) } :
          BitFixingOracle (Fin 4 × Fin 16) (Fin 16 × Bool) 2)
        (saltedDrbgIdealExp 1) fun _ => pure true) : ℝ) ≤ 1 / 4 :=
  (bfrom_saltedDrbg_le _ _ fun _ => .pure _ 1).trans (by
    simp
    norm_num)

private example :
    ∃ (hS : Fintype.card (BitString 3 → BitString 3 × BitString 2) ≤ 2 ^ 40),
    (3 / 4 : ℝ) ≤ (Game.advantage
      (saltedDrbgRealGame 1 (unsaltedDrbgAdversary 1 hS))
      (saltedDrbgIdealGame 1 (unsaltedDrbgAdversary 1 hS)) : ℝ) := by
  have hS : Fintype.card (BitString 3 → BitString 3 × BitString 2) ≤ 2 ^ 40 := by
    rw [Fintype.card_fun, Fintype.card_prod, card_bitString 3, card_bitString 2]
    norm_num
  refine ⟨hS, ?_⟩
  have h := advantage_unsaltedDrbgAdversary_ge (S := BitString 3) (Out := BitString 2) 1 hS
  rw [card_bitString 2] at h
  norm_num at h
  exact h

end Cslib.Crypto.AIROM
