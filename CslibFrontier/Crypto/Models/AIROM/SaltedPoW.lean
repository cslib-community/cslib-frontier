/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Salted Random-Oracle Partial-Preimage and Threshold Proof-of-Work in `BF-ROM` and `AI-ROM`

A salted random oracle `H : K x X -> R` is queried on a uniform public salt `a <- K`, with target
set `Target : Finset R` of density `p = |Target| / |R|`. In the `k`-solution threshold puzzle, the
adversary must output `k` pairwise-distinct inputs hashing into `Target` under salt `a`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPoW.binomTail`: upper-tail probability `Pr[Bin(m, p) >= r]`.
* `Cslib.Crypto.AIROM.SaltedPoW.powCheck`, `Cslib.Crypto.AIROM.SaltedPoW.saltedPoWExp`,
  `Cslib.Crypto.AIROM.SaltedPoW.saltedPoWGame`: single-solution PoW checker, experiment, and game.
* `Cslib.Crypto.AIROM.SaltedPoW.checkTargets`, `Cslib.Crypto.AIROM.SaltedPoW.powCheckK`,
  `Cslib.Crypto.AIROM.SaltedPoW.saltedPoWKExp`, `Cslib.Crypto.AIROM.SaltedPoW.saltedPoWKGame`:
  `k`-distinct-solution PoW checker, experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPoW.unsaltedPoWKAdversary`: zero-query unsalted (`K = Unit`) adversary.

## Main results

* `Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_saltedPoWExp`,
  `Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_saltedPoWKExp`: add `1` and `k` queries.
* `Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_binom_le`,
  `Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_le`,
  `Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoWK_sharp_le`,
  `Cslib.Crypto.AIROM.SaltedPoW.bfrom_saltedPoW_le`: concrete `(P, T)`-`BF-ROM` bounds.
* `Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoWK_le`,
  `Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoWK_le_two`,
  `Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoW_le`,
  `Cslib.Crypto.AIROM.SaltedPoW.airom_saltedPoW_le_two`: concrete `(S, T)`-`AI-ROM` lifts.
* `Cslib.Crypto.AIROM.SaltedPoW.negligible_airom_saltedPoWK`,
  `Cslib.Crypto.AIROM.SaltedPoW.negligible_airom_saltedPoW`: asymptotic `Negligible` bounds.
* `Cslib.Crypto.AIROM.SaltedPoW.isQueryBounded_unsaltedPoWKAdversary`,
  `Cslib.Crypto.AIROM.SaltedPoW.succProbability_unsaltedPoWK_eq`,
  `Cslib.Crypto.AIROM.SaltedPoW.salted_vs_unsalted_pow_separation`: unsalted break (`binomTail`)
  and concrete separation (`>= 3/4` unsalted vs `< 1/4` salted at `k = 2`, `S = 10`, `T = 0`).

## References

* [S. Coretti, Y. Dodis, S. Guo, J. P. Steinberger, *Random Oracles and
  Non-Uniformity*][CorettiDodisGuoSteinberger2018] (presampling engine in `Core.lean`).
-/

namespace Cslib.Crypto.AIROM.SaltedPoW

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Binomial Upper Tail -/

/-- Upper-tail probability `Pr[Bin(m, p) >= r]`, defined by the Pascal recurrence. -/
@[expose] public def binomTail (p : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, r + 1 => p * binomTail p m r + (1 - p) * binomTail p m (r + 1)

private theorem binomTail_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ, 0 ≤ binomTail p m r
  | _, 0 => by simp [binomTail]
  | 0, _ + 1 => by simp [binomTail]
  | m + 1, r + 1 => by
    rw [binomTail]
    nlinarith [binomTail_nonneg hp0 hp1 m r, binomTail_nonneg hp0 hp1 m (r + 1)]

private theorem binomTail_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ, binomTail p m r ≤ 1
  | _, 0 => by simp [binomTail]
  | 0, _ + 1 => by simp [binomTail]
  | m + 1, r + 1 => by
    rw [binomTail]
    nlinarith [binomTail_le_one hp0 hp1 m r, binomTail_le_one hp0 hp1 m (r + 1)]

private theorem binomTail_succ_right_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ, binomTail p m (r + 1) ≤ binomTail p m r
  | m, 0 => by simpa [binomTail] using binomTail_le_one hp0 hp1 m 1
  | 0, _ + 1 => by simp [binomTail]
  | m + 1, r + 1 => by
    rw [binomTail, binomTail]
    nlinarith [binomTail_succ_right_le hp0 hp1 m r, binomTail_succ_right_le hp0 hp1 m (r + 1)]

private theorem binomTail_antitone_right {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : binomTail p m r₂ ≤ binomTail p m r₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (binomTail_succ_right_le hp0 hp1 m _).trans ih

private theorem pow_le_binomTail {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ {m r : ℕ}, r ≤ m → p ^ r ≤ binomTail p m r
  | _, 0, _ => by simp [binomTail]
  | 0, _ + 1, h => by omega
  | m + 1, r + 1, h => by
    rw [pow_succ', binomTail]
    have h1 := pow_le_binomTail hp0 hp1 (Nat.le_of_succ_le_succ h)
    have h2 := binomTail_nonneg hp0 hp1 m (r + 1)
    nlinarith

private theorem binomTail_mono_left {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m₁ m₂ : ℕ} (r : ℕ) (h : m₁ ≤ m₂) : binomTail p m₁ r ≤ binomTail p m₂ r := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    cases r with
    | zero => simp [binomTail]
    | succ r' => rw [binomTail]; nlinarith [binomTail_succ_right_le hp0 hp1 m r']

private theorem binomTail_le_choose_mul_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m r : ℕ, binomTail p m r ≤ (m.choose r : ℝ) * p ^ r
  | _, 0 => by simp [binomTail]
  | 0, _ + 1 => by simp [binomTail]
  | m + 1, r + 1 => by
    rw [binomTail, Nat.choose_succ_succ, Nat.cast_add, add_mul, pow_succ']
    calc p * binomTail p m r + (1 - p) * binomTail p m (r + 1)
        ≤ p * ((m.choose r : ℝ) * p ^ r) + 1 * ((m.choose (r + 1) : ℝ) * p ^ (r + 1)) := by
          nlinarith [binomTail_le_choose_mul_pow hp0 hp1 m r,
            binomTail_le_choose_mul_pow hp0 hp1 m (r + 1),
            binomTail_nonneg hp0 hp1 m (r + 1)]
      _ = (m.choose r : ℝ) * (p * p ^ r) + (m.choose (r + 1) : ℝ) * (p * p ^ r) := by
          rw [pow_succ']; ring

private theorem choose_mul_pow_le_pow {p : ℝ} (hp0 : 0 ≤ p) (m r : ℕ) :
    (m.choose r : ℝ) * p ^ r ≤ ((m : ℝ) * p) ^ r := by
  have hdesc : m.choose r * r.factorial ≤ m ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow m r
  have h1 : (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast hdesc
  have hfac_ge : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) (m.choose r)])
    (pow_nonneg hp0 r)

private theorem binomTail_one (p : ℝ) : ∀ n : ℕ, binomTail p n 1 = 1 - (1 - p) ^ n
  | 0 => by simp [binomTail]
  | n + 1 => by rw [binomTail, binomTail, binomTail_one p n]; ring

private theorem binomTail_two (p : ℝ) :
    ∀ n : ℕ, binomTail p n 2 = 1 - (1 - p) ^ n - (n : ℝ) * p * (1 - p) ^ (n - 1)
  | 0 => by simp [binomTail]
  | 1 => by simp [binomTail]
  | n + 2 => by
    rw [binomTail, binomTail_one, binomTail_two p (n + 1), Nat.add_sub_cancel]; push_cast; ring

private theorem sum_ite_mem_const {R : Type} [Fintype R] [DecidableEq R]
    (Target : Finset R) (a b : ℝ) :
    ∑ r : R, (if r ∈ Target then a else b) =
      (Target.card : ℝ) * a + ((Fintype.card R : ℝ) - (Target.card : ℝ)) * b := by
  have hc : (Finset.univ.filter fun r : R => r ∉ Target) = Targetᶜ := by ext r; simp
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc, Finset.card_compl,
    Nat.cast_sub (Finset.card_le_univ Target)]

private theorem sum_binomTail_step {R : Type} [Fintype R] [Nonempty R] [DecidableEq R]
    (Target : Finset R) (m k h : ℕ) :
    ∑ r : R, binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) m
        (k - (h + if r ∈ Target then 1 else 0)) =
      (Fintype.card R : ℝ) *
        binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (m + 1) (k - h) := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  cases hd : k - h with
  | zero =>
    have heq (r : R) : k - (h + if r ∈ Target then 1 else 0) = 0 := by omega
    simp_rw [heq, binomTail, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  | succ t =>
    have hrew (r : R) : binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) m
        (k - (h + if r ∈ Target then 1 else 0)) =
        if r ∈ Target then binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) m t
        else binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) m (t + 1) := by
      by_cases hr : r ∈ Target
      · rw [ite_eq_left hr, ite_eq_left hr]; congr 1; omega
      · rw [ite_eq_right hr, ite_eq_right hr, add_zero, hd]
    simp_rw [hrew]; rw [sum_ite_mem_const, binomTail]; field_simp [hR_pos.ne']

/-! ### Single-Solution and `k`-Solution Salted PoW Experiments -/

variable {K X R : Type}

/-- Check a list of candidate PoW solutions for salt `a`: query each `H (a, x)` in order and
accept iff every answer lies in `Target`. -/
@[expose] public noncomputable def checkTargets [DecidableEq R] (Target : Finset R) (a : K) :
    List X → ProbOracleComp (fun _ : K × X => R) Bool
  | [] => return true
  | x :: xs => do
    let y ← ProbOracleComp.query (a, x)
    if y ∈ Target then checkTargets Target a xs else return false

/-- Check `k` distinct PoW solutions for salt `a`: run `p` to obtain `xs : Fin k -> X`, reject if
`List.ofFn xs` has duplicates (equivalently, if `xs` is not injective), and otherwise query
`H (a, xs i)` for each `i` and accept iff all answers lie in `Target`. -/
@[expose] public noncomputable def powCheckK [DecidableEq X] [DecidableEq R] (k : ℕ)
    (Target : Finset R) (a : K) (p : ProbOracleComp (fun _ : K × X => R) (Fin k → X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let xs ← p
  if (List.ofFn xs).Nodup then checkTargets Target a (List.ofFn xs) else return false

/-- Salted `k`-distinct-solution threshold PoW experiment: sample a uniform salt `a <- K`, run
`B a`, and accept iff it outputs `k` pairwise-distinct inputs hashing into `Target` under `a`. -/
@[expose] public noncomputable def saltedPoWKExp [Fintype K] [Nonempty K] [DecidableEq X]
    [DecidableEq R] (k : ℕ) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X)) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  powCheckK k Target a (B a)

/-- The `AI-ROM` salted `k`-distinct-solution threshold PoW game. -/
@[expose] public noncomputable def saltedPoWKGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (k : ℕ) (Target : Finset R) (A : AIROMAdversary (K × X) R S K (Fin k → X)) : Game :=
  airomGame (saltedPoWKExp k Target) A

/-- Check a single PoW solution for salt `a`: run `p`, query `H (a, x)`, and accept iff the answer
lies in `Target`. -/
@[expose] public noncomputable def powCheck [DecidableEq R] (Target : Finset R) (a : K)
    (p : ProbOracleComp (fun _ : K × X => R) X) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let x ← p
  let y ← ProbOracleComp.query (a, x)
  if y ∈ Target then return true else return false

/-- Salted partial-preimage / PoW experiment: sample a uniform salt `a <- K`, run `B a`, and accept
iff the output hashes into `Target` under salt `a`. -/
@[expose] public noncomputable def saltedPoWExp [Fintype K] [Nonempty K] [DecidableEq R]
    (Target : Finset R) (B : K → ProbOracleComp (fun _ : K × X => R) X) :
    ProbOracleComp (fun _ : K × X => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ K)
  powCheck Target a (B a)

/-- The `AI-ROM` salted partial-preimage / PoW game. -/
@[expose] public noncomputable def saltedPoWGame [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R] {S : ℕ}
    (Target : Finset R) (A : AIROMAdversary (K × X) R S K X) : Game :=
  airomGame (saltedPoWExp Target) A

private theorem isQueryBounded_checkTargets [DecidableEq R] (Target : Finset R) (a : K) :
    ∀ l : List X, (checkTargets Target a l).IsQueryBounded l.length
  | [] => .pure true 0
  | x :: xs => by
    unfold checkTargets
    refine ((IsQueryBounded.query (a, x)).bind (m := xs.length) fun y => ?_).mono
      (by simp [add_comm])
    by_cases hy : y ∈ Target
    · simpa [hy] using isQueryBounded_checkTargets Target a xs
    · simpa [hy] using OracleComp.IsCostBounded.pure false xs.length

/-- `saltedPoWKExp k Target` turns a `T`-query adversary into a `(T + k)`-query experiment. -/
public theorem isQueryBounded_saltedPoWKExp [Fintype K] [Nonempty K] [DecidableEq X]
    [DecidableEq R] (k : ℕ) (Target : Finset R) {T : ℕ}
    {B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedPoWKExp k Target B).IsQueryBounded (T + k) := by
  unfold saltedPoWKExp powCheckK
  refine ((IsQueryBounded.sample ($ᵗ K)).bind fun a =>
    (hB a).bind (m := k) fun xs => ?_).mono (by omega)
  by_cases hnd : (List.ofFn xs).Nodup
  · rw [ite_eq_left hnd]
    simpa only [List.length_ofFn] using isQueryBounded_checkTargets Target a (List.ofFn xs)
  · rw [ite_eq_right hnd]
    exact .pure false k

private def liftSingle (B : K → ProbOracleComp (fun _ : K × X => R) X) :
    K → ProbOracleComp (fun _ : K × X => R) (Fin 1 → X) :=
  fun a => B a >>= fun x => pure fun _ => x

private theorem saltedPoWExp_eq_one [Fintype K] [Nonempty K] [DecidableEq X] [DecidableEq R]
    (Target : Finset R) (B : K → ProbOracleComp (fun _ : K × X => R) X) :
    saltedPoWExp Target B = saltedPoWKExp 1 Target (liftSingle B) := by
  unfold saltedPoWExp saltedPoWKExp powCheck powCheckK liftSingle
  congr 1; funext a
  simp only [bind_assoc, pure_bind, List.ofFn_succ, List.ofFn_zero, List.nodup_singleton,
    ↓reduceIte, checkTargets]

private theorem isQueryBounded_liftSingle {T : ℕ}
    {B : K → ProbOracleComp (fun _ : K × X => R) X} (hB : ∀ a, (B a).IsQueryBounded T) :
    ∀ a, (liftSingle B a).IsQueryBounded T := fun a =>
  ((hB a).bind fun _ => .pure _ 0).mono (by omega)

/-- `saltedPoWExp Target` turns a `T`-query adversary into a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedPoWExp [Fintype K] [Nonempty K] [DecidableEq R]
    (Target : Finset R) {T : ℕ} {B : K → ProbOracleComp (fun _ : K × X => R) X}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedPoWExp Target B).IsQueryBounded (T + 1) := by
  classical
  rw [saltedPoWExp_eq_one]
  exact isQueryBounded_saltedPoWKExp 1 Target (isQueryBounded_liftSingle hB)

/-! ### `BF-ROM` Bounds -/

section BFROM

private def fixedHits [DecidableEq K] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (K × X) R P) (a : K) (Target : Finset R) : Finset (K × X) :=
  O.fixed.filter fun u => u.1 = a ∧ O.vals u ∈ Target

private def knownVal [DecidableEq K] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (K × X) R P) (z : K × X → R) (u : K × X) : R :=
  if u ∈ O.fixed then O.vals u else z u

private def knownHits [DecidableEq K] [DecidableEq X] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (K × X) R P) (a : K) (Target : Finset R)
    (J : Finset (K × X)) (z : K × X → R) : Finset (K × X) :=
  (O.fixed ∪ J).filter fun u => u.1 = a ∧ knownVal O z u ∈ Target

private theorem card_filter_insert_update {D : Type} [DecidableEq D]
    {s : Finset D} {d : D} (hds : d ∉ s) (P : D → R → Prop) [∀ x y, Decidable (P x y)]
    (H : D → R) (y : R) :
    ((insert d s).filter fun x => P x (Function.update H d y x)).card =
      (if P d y then 1 else 0) + (s.filter fun x => P x (H x)).card := by
  have hf : (insert d s).filter (fun x => P x (Function.update H d y x)) =
      if P d y then insert d (s.filter fun x => P x (H x))
      else s.filter fun x => P x (H x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hx : x = d
    · subst hx
      by_cases hy : P x y <;> simp [hy, hds]
    · by_cases hy : P d y <;> simp [hy, hx]
  have hd_not : d ∉ s.filter fun x => P x (H x) := fun h => hds (Finset.mem_filter.mp h).1
  rw [hf]
  by_cases hy : P d y <;> simp [hy, Finset.card_insert_of_notMem hd_not, add_comm]

private theorem knownHits_insert_update [DecidableEq K] [DecidableEq X] [DecidableEq R] {P : ℕ}
    (O : BitFixingOracle (K × X) R P) (a : K) (Target : Finset R) {J : Finset (K × X)}
    (z : K × X → R) {q : K × X} (hq : q ∉ O.fixed ∪ J) (r : R) :
    (knownHits O a Target (insert q J) (Function.update z q r)).card =
      (if q.1 = a ∧ r ∈ Target then 1 else 0) + (knownHits O a Target J z).card := by
  have hval : knownVal O (Function.update z q r) = Function.update (knownVal O z) q r := by
    funext u
    by_cases hu : u = q
    · subst hu
      simp [knownVal, show u ∉ O.fixed from fun h => hq (Finset.mem_union_left _ h)]
    · simp [knownVal, hu]
  rw [knownHits, Finset.union_insert, hval]
  exact card_filter_insert_update hq (fun u y => u.1 = a ∧ y ∈ Target) (knownVal O z) r

private theorem density_mem_Icc [Fintype R] [Nonempty R] (Target : Finset R) :
    0 ≤ (Target.card : ℝ) / (Fintype.card R : ℝ) ∧
      (Target.card : ℝ) / (Fintype.card R : ℝ) ≤ 1 := by
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  exact ⟨by positivity, (div_le_one hR_pos).mpr (by exact_mod_cast Finset.card_le_univ Target)⟩

variable [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R]
  [DecidableEq R]

private theorem cylinderAcc_query_inr_known {P : ℕ} (O : BitFixingOracle (K × X) R P)
    {J : Finset (K × X)} (z : K × X → R) {q : K × X} (hq : q ∈ O.fixed ∪ J)
    (cont : R → ProbOracleComp (fun _ : K × X => R) Bool) :
    cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= cont) =
      cylinderAcc O.toPMF J z (cont (knownVal O z q)) := by
  by_cases hqI : q ∈ O.fixed
  · rw [cylinderAcc_query_inr_fixed O.toPMF J z
      (fun H hH => (O.mem_support_toPMF_iff H).mp hH) hqI]
    simp [knownVal, hqI]
  · have hqJ : q ∈ J := (Finset.mem_union.mp hq).resolve_left hqI
    rw [cylinderAcc_query_inr_mem O.toPMF z hqJ]
    simp [knownVal, hqI]

private theorem cylinderAcc_checkTargets_le {P : ℕ} (O : BitFixingOracle (K × X) R P) (a : K)
    (Target : Finset R) :
    ∀ (l : List X) (J : Finset (K × X)) (z : K × X → R), l.Nodup → Disjoint J O.fixed →
      cylinderAcc O.toPMF J z (checkTargets Target a l) ≤
        if ∀ x ∈ l, (a, x) ∈ O.fixed ∪ J → knownVal O z (a, x) ∈ Target then
          ((Target.card : ℝ) / (Fintype.card R : ℝ)) ^
            (l.filter fun x => decide ((a, x) ∉ O.fixed ∪ J)).length /
            (Fintype.card R : ℝ) ^ J.card
        else 0
  | [], J, z, _, hJI => by
    rw [checkTargets, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJI z]; simp
  | x :: xs, J, z, hnd, hJI => by
    obtain ⟨hx_xs, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    set p := (Target.card : ℝ) / (Fintype.card R : ℝ)
    change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr (a, x)) >>= _) ≤ _
    by_cases hq : (a, x) ∈ O.fixed ∪ J
    · rw [cylinderAcc_query_inr_known O z hq]
      by_cases hy : knownVal O z (a, x) ∈ Target
      · have hiff : (∀ y ∈ x :: xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target) ↔
            (∀ y ∈ xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target) := by
          simp only [List.mem_cons, forall_eq_or_imp, hq, hy, forall_const, true_and]
        have hf : ((x :: xs).filter fun y => decide ((a, y) ∉ O.fixed ∪ J)) =
            xs.filter fun y => decide ((a, y) ∉ O.fixed ∪ J) :=
          List.filter_cons_of_neg (by simp [hq])
        rw [ite_eq_left hy]
        have ih := cylinderAcc_checkTargets_le O a Target xs J z hxs_nd hJI
        simpa only [hiff, hf] using ih
      · have hnot : ¬ ∀ y ∈ x :: xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target :=
          fun h => hy (h x List.mem_cons_self hq)
        rw [ite_eq_right hy, ite_eq_right hnot, cylinderAcc_pure_false]
    · have hqI : (a, x) ∉ O.fixed := fun h => hq (Finset.mem_union_left _ h)
      have hqJ : (a, x) ∉ J := fun h => hq (Finset.mem_union_right _ h)
      have hJI' : Disjoint (insert (a, x) J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
      have hne (y : X) (hy : y ∈ xs) : (a, y) ≠ (a, x) := fun e => hx_xs ((Prod.mk.inj e).2 ▸ hy)
      rw [cylinderAcc_split_coord O.toPMF z hqJ]
      have hstep (r : R) :
          cylinderAcc O.toPMF (insert (a, x) J) (Function.update z (a, x) r)
            (if r ∈ Target then checkTargets Target a xs else pure false) ≤
          if r ∈ Target ∧ ∀ y ∈ xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target then
            p ^ (xs.filter fun y => decide ((a, y) ∉ O.fixed ∪ J)).length /
              (Fintype.card R : ℝ) ^ (J.card + 1)
          else 0 := by
        by_cases hr : r ∈ Target
        · have hVeq : (∀ y ∈ xs, (a, y) ∈ O.fixed ∪ insert (a, x) J →
              knownVal O (Function.update z (a, x) r) (a, y) ∈ Target) ↔
              (∀ y ∈ xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target) :=
            forall₂_congr fun y hy => by simp [knownVal, hne y hy]
          have hf : (xs.filter fun y => decide ((a, y) ∉ O.fixed ∪ insert (a, x) J)) =
              xs.filter fun y => decide ((a, y) ∉ O.fixed ∪ J) :=
            List.filter_congr fun y hy => by simp [hne y hy]
          rw [ite_eq_left hr]
          have ih := cylinderAcc_checkTargets_le O a Target xs (insert (a, x) J)
            (Function.update z (a, x) r) hxs_nd hJI'
          rw [Finset.card_insert_of_notMem hqJ] at ih
          simpa only [hr, true_and, hVeq, hf, p] using ih
        · simp [hr, cylinderAcc_pure_false]
      refine (Finset.sum_le_sum fun r _ => hstep r).trans_eq ?_
      by_cases hV : ∀ y ∈ xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target
      · have hV' : ∀ y ∈ x :: xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target := by
          simp only [List.mem_cons, forall_eq_or_imp, hq, IsEmpty.forall_iff, true_and]; exact hV
        rw [ite_eq_left hV']
        simp_rw [and_iff_left hV]
        rw [sum_ite_mem_const, mul_zero, add_zero,
          List.filter_cons_of_pos (by simp [hq]), List.length_cons, pow_succ, pow_succ]
        dsimp only [p]; field_simp [hR_pos.ne']
      · have hnot : ¬ ∀ y ∈ x :: xs, (a, y) ∈ O.fixed ∪ J → knownVal O z (a, y) ∈ Target :=
          fun h => hV fun y hy => h y (List.mem_cons_of_mem x hy)
        rw [ite_eq_right hnot]
        exact Finset.sum_eq_zero fun r _ => by simp only [hV, and_false, ↓reduceIte]

private theorem cylinderAcc_powCheckK_pure_le {P k : ℕ} (O : BitFixingOracle (K × X) R P) (a : K)
    (Target : Finset R) (xs : Fin k → X) (J : Finset (K × X)) (z : K × X → R)
    (hJI : Disjoint J O.fixed) :
    cylinderAcc O.toPMF J z (powCheckK k Target a (pure xs)) ≤
      binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) k
          (k - (knownHits O a Target J z).card) / (Fintype.card R : ℝ) ^ J.card := by
  obtain ⟨hp0, hp1⟩ := density_mem_Icc Target
  simp only [powCheckK, pure_bind]
  by_cases hnd : (List.ofFn xs).Nodup
  · rw [ite_eq_left hnd]
    refine (cylinderAcc_checkTargets_le O a Target (List.ofFn xs) J z hnd hJI).trans ?_
    by_cases hV : ∀ x ∈ List.ofFn xs, (a, x) ∈ O.fixed ∪ J → knownVal O z (a, x) ∈ Target
    · rw [ite_eq_left hV]
      set f := ((List.ofFn xs).filter fun x => decide ((a, x) ∉ O.fixed ∪ J)).length
      have hsub_le : k - (knownHits O a Target J z).card ≤ f := by
        let known := (List.ofFn xs).toFinset.filter fun x => (a, x) ∈ O.fixed ∪ J
        have hknown_le : known.card ≤ (knownHits O a Target J z).card := by
          have hc : (known.image fun x => (a, x)).card = known.card :=
            Finset.card_image_of_injective known fun _ _ h => (Prod.mk.inj h).2
          rw [← hc]
          refine Finset.card_le_card fun _ hu => ?_
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hxl, hm⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hm, rfl, hV x (List.mem_toFinset.mp hxl) hm⟩
        have hfc : f = ((List.ofFn xs).toFinset \ known).card := by
          dsimp only [f]
          rw [← List.toFinset_card_of_nodup (hnd.filter _)]
          congr 1
          ext x
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_sdiff,
            Finset.mem_filter, known]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => h2 h3⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩⟩
        have hpart : ((List.ofFn xs).toFinset \ known).card + known.card = k := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _),
            List.toFinset_card_of_nodup hnd, List.length_ofFn]
        omega
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (pow_le_pow_of_le_one hp0 hp1 hsub_le).trans (pow_le_binomTail hp0 hp1 (Nat.sub_le k _))
    · rw [ite_eq_right hV]; exact div_nonneg (binomTail_nonneg hp0 hp1 _ _) (by positivity)
  · rw [ite_eq_right hnd, cylinderAcc_pure_false]
    exact div_nonneg (binomTail_nonneg hp0 hp1 _ _) (by positivity)

private theorem cylinderAcc_powCheckK_le {P k : ℕ} (O : BitFixingOracle (K × X) R P) (a : K)
    (Target : Finset R) {p : ProbOracleComp (fun _ : K × X => R) (Fin k → X)} {m : ℕ}
    (hp : p.IsQueryBounded m) :
    ∀ (J : Finset (K × X)), Disjoint J O.fixed → ∀ (z : K × X → R),
      cylinderAcc O.toPMF J z (powCheckK k Target a p) ≤
        binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (m + k)
            (k - (knownHits O a Target J z).card) / (Fintype.card R : ℝ) ^ J.card := by
  obtain ⟨hp0, hp1⟩ := density_mem_Icc Target
  have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
  induction hp with
  | pure xs n =>
    intro J hJI z
    exact (cylinderAcc_powCheckK_pure_le O a Target xs J z hJI).trans
      (div_le_div_of_nonneg_right (binomTail_mono_left hp0 hp1 _ (Nat.le_add_left k n))
        (by positivity))
  | liftBind q cont n _ ih =>
    intro J hJI z
    simp only [powCheckK, bind_assoc]
    cases q with
    | inl d =>
      rw [cylinderAcc_query_inl]; simp only [Sum.elim_inl, add_zero]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ih i J hJI z)
        (by positivity)).trans_eq (by simp; field_simp)
    | inr q =>
      simp only [Sum.elim_inr]
      have hmono := div_le_div_of_nonneg_right
        (binomTail_mono_left hp0 hp1 (k - (knownHits O a Target J z).card)
          (show n + k ≤ n + 1 + k by omega))
        (by positivity : (0 : ℝ) ≤ (Fintype.card R : ℝ) ^ J.card)
      by_cases hq : q ∈ O.fixed ∪ J
      · rw [cylinderAcc_query_inr_known O z hq]
        exact (ih (knownVal O z q) J hJI z).trans hmono
      · have hqI : q ∉ O.fixed := fun h => hq (Finset.mem_union_left _ h)
        have hqJ : q ∉ J := fun h => hq (Finset.mem_union_right _ h)
        have hJI' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hqI, hJI⟩
        rw [cylinderAcc_split_coord O.toPMF z hqJ]
        have hupd (r : R) := knownHits_insert_update O a Target z hq r
        by_cases hqa : q.1 = a
        · calc ∑ r : R, cylinderAcc O.toPMF (insert q J) (Function.update z q r)
                  (powCheckK k Target a (cont r))
              ≤ ∑ r : R, binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (n + k)
                  (k - ((knownHits O a Target J z).card + if r ∈ Target then 1 else 0)) /
                  (Fintype.card R : ℝ) ^ (J.card + 1) :=
                Finset.sum_le_sum fun r _ => by
                  simpa only [hupd r, Finset.card_insert_of_notMem hqJ, hqa, true_and,
                    add_comm (if r ∈ Target then 1 else 0)] using
                    ih r (insert q J) hJI' (Function.update z q r)
            _ = _ := by
                rw [← Finset.sum_div, show n + 1 + k = n + k + 1 by omega,
                  sum_binomTail_step Target (n + k) k _, pow_succ]; field_simp [hR_pos.ne']
        · calc ∑ r : R, cylinderAcc O.toPMF (insert q J) (Function.update z q r)
                  (powCheckK k Target a (cont r))
              ≤ ∑ _r : R, binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (n + k)
                  (k - (knownHits O a Target J z).card) / (Fintype.card R : ℝ) ^ (J.card + 1) :=
                Finset.sum_le_sum fun r _ => by
                  simpa only [hupd r, Finset.card_insert_of_notMem hqJ, hqa, false_and, ↓reduceIte,
                    zero_add] using ih r (insert q J) hJI' (Function.update z q r)
            _ ≤ _ := (le_of_eq (by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
                field_simp [hR_pos.ne'])).trans hmono

private theorem bfrom_saltedPoWK_eq_avg [Nonempty K] {P k : ℕ}
    (O : BitFixingOracle (K × X) R P) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X)) :
    (Game.succProbability (bfromGame O (saltedPoWKExp k Target) B) : ℝ) =
      (Fintype.card K : ℝ)⁻¹ *
        ∑ a : K, Pr[evalAgainstOracle O.toPMF (powCheckK k Target a (B a))] := by
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
  have hrun (H : K × X → R) :
      Pr[(saltedPoWKExp k Target B).run fun x => pure (H x)] =
        (Fintype.card K : ℝ)⁻¹ *
          ∑ a : K, Pr[(powCheckK k Target a (B a)).run fun x => pure (H x)] := by
    unfold saltedPoWKExp
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, ← Finset.mul_sum]
  simp_rw [hrun, evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype X] [DecidableEq X] [Fintype R] [Nonempty R] in
private theorem sum_card_fixedHits_le {P : ℕ} (O : BitFixingOracle (K × X) R P)
    (Target : Finset R) : ∑ a : K, (fixedHits O a Target).card ≤ P := by
  have h1 : ∑ a : K, (fixedHits O a Target).card ≤
      ∑ a : K, (O.fixed.filter fun u => u.1 = a).card :=
    Finset.sum_le_sum fun a _ => Finset.card_le_card fun u hu => by
      simp only [fixedHits, Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
  have h2 : ∑ a : K, (O.fixed.filter fun u => u.1 = a).card = O.fixed.card := by
    simpa only [Finset.mem_univ, Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter O.fixed Finset.univ Prod.fst
  exact h1.trans (h2.le.trans O.card_le)

private theorem bfrom_saltedPoWK_per_salt_le {P k T : ℕ} (O : BitFixingOracle (K × X) R P)
    (Target : Finset R) (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X))
    (hB : ∀ a, (B a).IsQueryBounded T) (a : K) :
    Pr[evalAgainstOracle O.toPMF (powCheckK k Target a (B a))] ≤
      binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (T + k)
        (k - (fixedHits O a Target).card) := by
  have h0 := cylinderAcc_powCheckK_le O a Target (hB a) ∅ (Finset.disjoint_empty_left _) O.vals
  have hkh : knownHits O a Target ∅ O.vals = fixedHits O a Target := by
    ext u; simp only [knownHits, fixedHits, Finset.union_empty, Finset.mem_filter, knownVal]
    exact and_congr_right fun hu => by simp [hu]
  simpa only [cylinderAcc_empty, hkh, Finset.card_empty, pow_zero, div_one] using h0

/-- **BF-ROM Salted `k`-Solution PoW Bound (binomial-tail form).** Against any `P`-bit-fixing
oracle `O`, every `T`-query algorithm given a uniform salt `a <- K` finds `k` pairwise-distinct
inputs hashing into `Target` under salt `a` with probability at most
`P / |K| + binomTail (|Target| / |R|) (T + k) k`. -/
public theorem bfrom_saltedPoWK_binom_le [Nonempty K] {P k T : ℕ}
    (O : BitFixingOracle (K × X) R P) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPoWKExp k Target) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (T + k) k := by
  obtain ⟨hp0, hp1⟩ := density_mem_Icc Target
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  set p := (Target.card : ℝ) / (Fintype.card R : ℝ)
  rw [bfrom_saltedPoWK_eq_avg]
  calc (Fintype.card K : ℝ)⁻¹ * ∑ a : K, Pr[evalAgainstOracle O.toPMF (powCheckK k Target a (B a))]
      ≤ (Fintype.card K : ℝ)⁻¹ *
          ∑ a : K, (((fixedHits O a Target).card : ℝ) + binomTail p (T + k) k) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        refine (bfrom_saltedPoWK_per_salt_le O Target B hB a).trans ?_
        by_cases ha : (fixedHits O a Target).card = 0
        · simp [ha, p]
        · have h1 : (1 : ℝ) ≤ (fixedHits O a Target).card := by
            exact_mod_cast Nat.pos_of_ne_zero ha
          linarith [binomTail_le_one hp0 hp1 (T + k) (k - (fixedHits O a Target).card),
            binomTail_nonneg hp0 hp1 (T + k) k]
    _ = ((∑ a : K, (fixedHits O a Target).card : ℕ) : ℝ) / (Fintype.card K : ℝ) +
          binomTail p (T + k) k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Nat.cast_sum]
        field_simp [hK_pos.ne']
    _ ≤ (P : ℝ) / (Fintype.card K : ℝ) + binomTail p (T + k) k := by
        gcongr; exact_mod_cast sum_card_fixedHits_le O Target

/-- **BF-ROM Salted `k`-Solution PoW Bound (closed binomial form).** Bounds the binomial tail in
`bfrom_saltedPoWK_binom_le` by `((T + k).choose k) * (|Target| / |R|) ^ k`. -/
public theorem bfrom_saltedPoWK_le [Nonempty K] {P k T : ℕ}
    (O : BitFixingOracle (K × X) R P) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPoWKExp k Target) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + k).choose k : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ)) ^ k := by
  obtain ⟨hp0, hp1⟩ := density_mem_Icc Target
  exact (bfrom_saltedPoWK_binom_le O Target B hB).trans
    (add_le_add le_rfl (binomTail_le_choose_mul_pow hp0 hp1 (T + k) k))

/-- **Sharpened BF-ROM Salted `k`-Solution PoW Bound.** When `1 <= k`, splitting salts with at
least `k` fixed target hits (charged `P / (k * |K|)`) from those with `1 <= j < k` fixed hits
(charged `binomTail p (T + k) 1 <= (T + k) * p`) gives a factor-`k` improvement on the dominant
salt term when `(T + k) * p` is small. -/
public theorem bfrom_saltedPoWK_sharp_le [Nonempty K] {P k T : ℕ} (hk : 1 ≤ k)
    (O : BitFixingOracle (K × X) R P) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) (Fin k → X))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPoWKExp k Target) B) : ℝ) ≤
      (P : ℝ) / ((k : ℝ) * (Fintype.card K : ℝ)) +
        (P : ℝ) * (((T + k : ℕ) : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ))) /
          (Fintype.card K : ℝ) +
        ((T + k).choose k : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ)) ^ k := by
  obtain ⟨hp0, hp1⟩ := density_mem_Icc Target
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  set p := (Target.card : ℝ) / (Fintype.card R : ℝ)
  have hbt1 : binomTail p (T + k) 1 ≤ ((T + k : ℕ) : ℝ) * p := by
    simpa only [Nat.choose_one_right, pow_one] using binomTail_le_choose_mul_pow hp0 hp1 (T + k) 1
  have hpt (a : K) : binomTail p (T + k) (k - (fixedHits O a Target).card) ≤
      ((fixedHits O a Target).card : ℝ) * (1 / (k : ℝ) + ((T + k : ℕ) : ℝ) * p) +
        binomTail p (T + k) k := by
    set j := (fixedHits O a Target).card
    have hbtk_nn := binomTail_nonneg hp0 hp1 (T + k) k
    rw [mul_add, mul_one_div]
    by_cases hjk : k ≤ j
    · linarith [(one_le_div hk_pos).mpr (by exact_mod_cast hjk : (k : ℝ) ≤ j),
        binomTail_le_one hp0 hp1 (T + k) (k - j),
        (by positivity : 0 ≤ (j : ℝ) * (((T + k : ℕ) : ℝ) * p))]
    · by_cases hj0 : j = 0
      · simp [hj0]
      · nlinarith [binomTail_antitone_right hp0 hp1 (T + k) (show 1 ≤ k - j by omega),
          (by exact_mod_cast Nat.pos_of_ne_zero hj0 : (1 : ℝ) ≤ j),
          (by positivity : 0 ≤ (j : ℝ) / (k : ℝ)),
          (by positivity : 0 ≤ ((T + k : ℕ) : ℝ) * p)]
  rw [bfrom_saltedPoWK_eq_avg]
  calc (Fintype.card K : ℝ)⁻¹ * ∑ a : K, Pr[evalAgainstOracle O.toPMF (powCheckK k Target a (B a))]
      ≤ (Fintype.card K : ℝ)⁻¹ * ∑ a : K,
          (((fixedHits O a Target).card : ℝ) * (1 / (k : ℝ) + ((T + k : ℕ) : ℝ) * p) +
            binomTail p (T + k) k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
          (bfrom_saltedPoWK_per_salt_le O Target B hB a).trans (hpt a)) (by positivity)
    _ = ((∑ a : K, (fixedHits O a Target).card : ℕ) : ℝ) / (Fintype.card K : ℝ) *
          (1 / (k : ℝ) + ((T + k : ℕ) : ℝ) * p) + binomTail p (T + k) k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Nat.cast_sum]
        field_simp [hK_pos.ne']
    _ ≤ (P : ℝ) / (Fintype.card K : ℝ) * (1 / (k : ℝ) + ((T + k : ℕ) : ℝ) * p) +
          ((T + k).choose k : ℝ) * p ^ k := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (binomTail_le_choose_mul_pow hp0 hp1 (T + k) k)
        exact div_le_div_of_nonneg_right (by exact_mod_cast sum_card_fixedHits_le O Target)
          hK_pos.le
    _ = _ := by field_simp [hK_pos.ne', hk_pos.ne']

/-- **BF-ROM Salted Single-Solution PoW Bound.** Against any `P`-bit-fixing oracle `O`, every
`T`-query algorithm given a uniform salt `a <- K` finds an input `x` with `H (a, x) in Target`
with probability at most `P / |K| + (T + 1) * |Target| / |R|`. -/
public theorem bfrom_saltedPoW_le [Nonempty K] {P T : ℕ}
    (O : BitFixingOracle (K × X) R P) (Target : Finset R)
    (B : K → ProbOracleComp (fun _ : K × X => R) X) (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedPoWExp Target) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card K : ℝ) +
        ((T + 1 : ℕ) : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ)) := by
  have heq : bfromGame O (saltedPoWExp Target) B =
      bfromGame O (saltedPoWKExp 1 Target) (liftSingle B) := by
    rw [bfromGame_eq, bfromGame_eq, saltedPoWExp_eq_one]
  rw [heq]
  simpa only [Nat.choose_one_right, pow_one] using
    bfrom_saltedPoWK_le O Target (liftSingle B) (isQueryBounded_liftSingle hB)

end BFROM

/-! ### `AI-ROM` Presampling Lifts -/

section AIROM

variable [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [DecidableEq X] [Fintype R]
  [Nonempty R] [DecidableEq R]

/-- **AI-ROM Salted `k`-Solution PoW Bound.** Every `(S, T)`-`AI-ROM` adversary wins the salted
`k`-distinct-solution PoW game with probability at most
`exp(log 2 * (S + slack) * (T + k) / P) * (P / |K| + ((T + k).choose k) * (|Target| / |R|)^k) +
2 ^ (-slack)`. -/
public theorem airom_saltedPoWK_le {S k T P : ℕ} (Target : Finset R)
    (A : AIROMAdversary (K × X) R S K (Fin k → X)) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPoWKGame k Target A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + k : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + k).choose k : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ)) ^ k) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedPoWKExp k Target)
    (fun _ hB => isQueryBounded_saltedPoWKExp k Target hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedPoWK_le O Target (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted `k`-Solution PoW Bound in the Standard Regime `(S + slack) * (T + k) <= P`.** -/
public theorem airom_saltedPoWK_le_two {S k T P : ℕ} (Target : Finset R)
    (A : AIROMAdversary (K × X) R S K (Fin k → X)) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + k : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPoWKGame k Target A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + k).choose k : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ)) ^ k) +
        (2 : ℝ) ^ (-slack) := by
  let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card K : ℝ≥0) +
    ((T + k).choose k : ℝ≥0) * ((Target.card : ℝ≥0) / (Fintype.card R : ℝ≥0)) ^ k
  have hbf : bfromMaxSucc (K × X) R P T (saltedPoWKExp k Target) ≤ bound :=
    bfromMaxSucc_le fun O B hB => by
      rw [← NNReal.coe_le_coe]
      simpa [bound] using bfrom_saltedPoWK_le O Target B hB
  unfold saltedPoWKGame
  exact (airom_to_bfrom_search_two (saltedPoWKExp k Target)
    (fun _ hB => isQueryBounded_saltedPoWKExp k Target hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left (by simpa [bound] using NNReal.coe_le_coe.mpr hbf)
      zero_le_two) le_rfl)

private def liftSingleAdv {S : ℕ} (A : AIROMAdversary (K × X) R S K X) :
    AIROMAdversary (K × X) R S K (Fin 1 → X) where
  preprocess := A.preprocess
  online σ := liftSingle (A.online σ)

omit [Fintype K] [Nonempty K] [DecidableEq K] [Fintype X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R] in
private theorem isQueryBounded_liftSingleAdv {S T : ℕ} {A : AIROMAdversary (K × X) R S K X}
    (hA : A.IsQueryBounded T) : (liftSingleAdv A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ =>
    isQueryBounded_liftSingle (hA.online_bounded σ)

private theorem saltedPoWGame_eq_one {S : ℕ} (Target : Finset R)
    (A : AIROMAdversary (K × X) R S K X) :
    saltedPoWGame Target A = saltedPoWKGame 1 Target (liftSingleAdv A) := by
  unfold saltedPoWGame saltedPoWKGame airomGame liftSingleAdv
  simp_rw [saltedPoWExp_eq_one]

/-- **AI-ROM Salted Single-Solution PoW Bound.** Every `(S, T)`-`AI-ROM` adversary finds a valid
partial preimage under a uniform salt with probability at most
`exp(log 2 * (S + slack) * (T + 1) / P) * (P / |K| + (T + 1) * |Target| / |R|) + 2 ^ (-slack)`. -/
public theorem airom_saltedPoW_le {S T P : ℕ} (Target : Finset R)
    (A : AIROMAdversary (K × X) R S K X) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedPoWGame Target A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedPoWGame_eq_one]
  simpa only [Nat.choose_one_right, pow_one] using
    airom_saltedPoWK_le Target (liftSingleAdv A) (isQueryBounded_liftSingleAdv hA) hP hslack

/-- **AI-ROM Salted Single-Solution PoW Bound in the Standard Regime
`(S + slack) * (T + 1) <= P`.** -/
public theorem airom_saltedPoW_le_two {S T P : ℕ} (Target : Finset R)
    (A : AIROMAdversary (K × X) R S K X) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 1 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedPoWGame Target A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card K : ℝ) +
            ((T + 1 : ℕ) : ℝ) * ((Target.card : ℝ) / (Fintype.card R : ℝ))) +
        (2 : ℝ) ^ (-slack) := by
  rw [saltedPoWGame_eq_one]
  simpa only [Nat.choose_one_right, pow_one] using
    airom_saltedPoWK_le_two Target (liftSingleAdv A) (isQueryBounded_liftSingleAdv hA) hslack
      hregime

end AIROM

/-! ### Asymptotic `AI-ROM` Hardness -/

/-- **Asymptotic `AI-ROM` Salted `k`-Solution PoW Hardness.** For polynomially bounded advice `S`,
online queries `T`, and threshold `k` (eventually `>= 1`), every adversary family has negligible
success probability whenever eventually `2 ^ n <= |K n|` and `2 ^ n * |Target n| <= |R n|`. -/
public theorem negligible_airom_saltedPoWK {K X R : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T k : ℕ → ℕ} (Target : ∀ n, Finset (R n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T) (hk : PolynomiallyBounded k)
    (hk_pos : ∀ᶠ n in Filter.atTop, 1 ≤ k n)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hTarget : ∀ᶠ n in Filter.atTop, 2 ^ n * (Target n).card ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n) (Fin (k n) → X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedPoWKGame (k n) (Target n) (A n))) := by
  let Q : ℕ → ℕ := fun n => (S n + (n + 1)) * (T n + k n) + (T n + k n)
  have hQ : PolynomiallyBounded Q :=
    ((hS.add (PolynomiallyBounded.id.add (.const 1))).mul (hT.add hk)).add (hT.add hk)
  have hTk_ev : ∀ᶠ n in Filter.atTop, T n + k n ≤ 2 ^ n := by
    have hneg : Negligible (fun n => (((T n + k n : ℕ) : ℝ≥0) / ((2 : ℝ≥0) ^ n))) := by negligible
    filter_upwards [(hneg 1).eventually_lt_const zero_lt_one, Filter.eventually_ge_atTop 1]
      with n hn hn1
    have hle1 : ((T n + k n : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n ≤ 1 :=
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn1 : (1 : ℝ≥0) ≤ n)).trans
        (by simpa [pow_one] using hn.le)
    exact_mod_cast (div_le_one (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)).mp hle1
  have hle : ∀ᶠ n in Filter.atTop,
      (Game.succProbability (saltedPoWKGame (k n) (Target n) (A n)) : ℝ) ≤
        2 * ((Q n : ℕ) : ℝ) / (2 : ℝ) ^ n + ((2 : ℝ) ^ (n + 1))⁻¹ := by
    filter_upwards [hk_pos, hcardK, hTarget, hTk_ev] with n hkn hKn hTn hTkn
    have hb := airom_saltedPoWK_le_two (Target n) (A n) (hA n)
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))
      (by push_cast; exact le_rfl : ((S n : ℝ) + ((n + 1 : ℕ) : ℝ)) * ((T n + k n : ℕ) : ℝ) ≤
        (((S n + (n + 1)) * (T n + k n) : ℕ) : ℝ))
    set P : ℕ := (S n + (n + 1)) * (T n + k n)
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hR_pos : (0 : ℝ) < Fintype.card (R n) := by exact_mod_cast Fintype.card_pos (α := R n)
    have hp_le : ((Target n).card : ℝ) / (Fintype.card (R n) : ℝ) ≤ 1 / (2 : ℝ) ^ n :=
      (div_le_div_iff₀ hR_pos (by positivity)).mpr
        (by exact_mod_cast (by simpa [mul_comm] using hTn))
    have hprod_le : ((T n + k n : ℕ) : ℝ) * (((Target n).card : ℝ) / (Fintype.card (R n) : ℝ)) ≤
        ((T n + k n : ℕ) : ℝ) / (2 : ℝ) ^ n :=
      (mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)).trans_eq (by ring)
    have hprod_one : ((T n + k n : ℕ) : ℝ) * (((Target n).card : ℝ) / (Fintype.card (R n) : ℝ)) ≤
        1 := hprod_le.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast hTkn))
    have hch_le : ((T n + k n).choose (k n) : ℝ) *
        (((Target n).card : ℝ) / (Fintype.card (R n) : ℝ)) ^ k n ≤
        ((T n + k n : ℕ) : ℝ) / (2 : ℝ) ^ n := by
      have hp1 : (((T n + k n : ℕ) : ℝ) *
          (((Target n).card : ℝ) / (Fintype.card (R n) : ℝ))) ^ k n ≤
          ((T n + k n : ℕ) : ℝ) * (((Target n).card : ℝ) / (Fintype.card (R n) : ℝ)) := by
        simpa only [pow_one] using pow_le_pow_of_le_one (by positivity) hprod_one hkn
      exact (choose_mul_pow_le_pow (by positivity) (T n + k n) (k n)).trans (hp1.trans hprod_le)
    have hPK : (P : ℝ) / (Fintype.card (K n) : ℝ) ≤ (P : ℝ) / (2 : ℝ) ^ n := by
      gcongr; exact_mod_cast hKn
    have hsum := (add_le_add hPK hch_le).trans_eq
      (show (P : ℝ) / (2 : ℝ) ^ n + ((T n + k n : ℕ) : ℝ) / (2 : ℝ) ^ n =
        ((Q n : ℕ) : ℝ) / (2 : ℝ) ^ n by rw [← add_div]; simp only [Q, P]; push_cast; ring)
    linarith [mul_div_assoc (2 : ℝ) ((Q n : ℕ) : ℝ) ((2 : ℝ) ^ n)]
  negligible eventually hle

/-- **Asymptotic `AI-ROM` Salted Single-Solution PoW Hardness.** For polynomially bounded `(S, T)`,
every adversary family has negligible success probability whenever eventually `2 ^ n <= |K n|` and
`2 ^ n * |Target n| <= |R n|` (e.g., at least `n` leading zero bits). -/
public theorem negligible_airom_saltedPoW {K X R : ℕ → Type}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
    [∀ n, Fintype (R n)] [∀ n, Nonempty (R n)] [∀ n, DecidableEq (R n)]
    {S T : ℕ → ℕ} (Target : ∀ n, Finset (R n))
    (hS : PolynomiallyBounded S) (hT : PolynomiallyBounded T)
    (hcardK : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (K n))
    (hTarget : ∀ᶠ n in Filter.atTop, 2 ^ n * (Target n).card ≤ Fintype.card (R n))
    (A : ∀ n, AIROMAdversary (K n × X n) (R n) (S n) (K n) (X n))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedPoWGame (Target n) (A n))) := by
  have heq : (fun n => Game.succProbability (saltedPoWGame (Target n) (A n))) =
      fun n => Game.succProbability (saltedPoWKGame 1 (Target n) (liftSingleAdv (A n))) :=
    funext fun n => congrArg Game.succProbability (saltedPoWGame_eq_one (Target n) (A n))
  rw [heq]
  exact negligible_airom_saltedPoWK Target hS hT (.const 1)
    (Filter.Eventually.of_forall fun _ => le_rfl) hcardK hTarget
    (fun n => liftSingleAdv (A n)) (fun n => isQueryBounded_liftSingleAdv (hA n))

/-! ### Unsalted Fixed-Advice Separation -/

private theorem uniform_expect_update_coord {D : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] (d : D) (pred : (D → R) → Bool) :
    (∑ H : D → R, (uniformOracle D R H).toReal * if pred H then (1 : ℝ) else 0) =
      ∑ H : D → R, (uniformOracle D R H).toReal * ((Fintype.card R : ℝ)⁻¹ *
        ∑ y : R, if pred (Function.update H d y) then (1 : ℝ) else 0) := by
  have hpure (b : Bool) : Pr[PMF.pure b] = if b then (1 : ℝ) else 0 := by cases b <;> simp
  have hpmf := congrArg (fun μ : PMF (D → R) => Pr[μ.bind fun H => PMF.pure (pred H)])
    (Probability.PMF.uniformOfFintype_update (ι := D) (γ := R) d).symm
  have hlhs : Pr[(uniformOracle D R).bind fun H => PMF.pure (pred H)] =
      ∑ H : D → R, (uniformOracle D R H).toReal * if pred H then (1 : ℝ) else 0 := by
    rw [Probability.PMF.bind_apply_toReal]; simp_rw [hpure]
  have hrhs : Pr[((PMF.uniformOfFintype R).bind fun y =>
        (PMF.uniformOfFintype (D → R)).map fun H => Function.update H d y).bind
        fun H => PMF.pure (pred H)] =
      ∑ H : D → R, (uniformOracle D R H).toReal * ((Fintype.card R : ℝ)⁻¹ *
        ∑ y : R, if pred (Function.update H d y) then (1 : ℝ) else 0) := by
    simp only [PMF.bind_bind, PMF.map, Function.comp_def, PMF.pure_bind,
      Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal,
      ← Finset.mul_sum, uniformOracle, hpure]
    rw [Finset.sum_comm]; ring
  exact hlhs.symm.trans (hpmf.trans hrhs)

private theorem prob_uniform_card_filter_ge_eq_binomTail {D : Type}
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] [DecidableEq R]
    (Target : Finset R) :
    ∀ (s : Finset D) (k : ℕ),
      (∑ H : D → R, (uniformOracle D R H).toReal *
        if k ≤ (s.filter fun d => H d ∈ Target).card then (1 : ℝ) else 0) =
      binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) s.card k
  | s, 0 => by simp only [Nat.zero_le, ↓reduceIte, mul_one, Probability.PMF.sum_toReal, binomTail]
  | s, r + 1 => by
    induction s using Finset.induction with
    | empty => simp [binomTail]
    | @insert d s hds ih =>
      have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
      set p := (Target.card : ℝ) / (Fintype.card R : ℝ)
      have havg (H : D → R) :
          (Fintype.card R : ℝ)⁻¹ * ∑ y : R,
            (if r + 1 ≤ ((insert d s).filter fun x => Function.update H d y x ∈ Target).card
             then (1 : ℝ) else 0) =
          p * (if r ≤ (s.filter fun x => H x ∈ Target).card then (1 : ℝ) else 0) +
          (1 - p) * (if r + 1 ≤ (s.filter fun x => H x ∈ Target).card then (1 : ℝ) else 0) := by
        simp_rw [card_filter_insert_update hds (fun _ y => y ∈ Target) H]
        have hrew (y : R) :
            (if r + 1 ≤ (if y ∈ Target then 1 else 0) + (s.filter fun x => H x ∈ Target).card
             then (1 : ℝ) else 0) =
            if y ∈ Target then if r ≤ (s.filter fun x => H x ∈ Target).card then 1 else 0
            else if r + 1 ≤ (s.filter fun x => H x ∈ Target).card then 1 else 0 := by
          by_cases hy : y ∈ Target
          · simp only [hy, ↓reduceIte, add_comm 1, Nat.add_le_add_iff_right]
          · simp [hy]
        simp_rw [hrew]; rw [sum_ite_mem_const]; dsimp only [p]; field_simp [hR_pos.ne']
      rw [show (∑ H : D → R, (uniformOracle D R H).toReal *
            if r + 1 ≤ ((insert d s).filter fun x => H x ∈ Target).card then (1 : ℝ) else 0) = _
          from by
            simpa only [decide_eq_true_eq] using uniform_expect_update_coord d fun H =>
              decide (r + 1 ≤ ((insert d s).filter fun x => H x ∈ Target).card)]
      simp_rw [havg, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ p,
        mul_comm _ (1 - p), mul_assoc, ← Finset.mul_sum]
      rw [Finset.card_insert_of_notMem hds, binomTail, ih,
        prob_uniform_card_filter_ge_eq_binomTail Target s r]

/-- Zero-query unsalted `k`-solution PoW adversary (salt space `Unit`): when
`|Fin k -> X| <= 2 ^ S`, the advice stores `k` pairwise-distinct elements of `X` hashing into
`Target` under `H ((), _)` whenever such a tuple exists, and the online stage outputs it with zero
oracle queries. -/
@[expose] public noncomputable def unsaltedPoWKAdversary [Fintype X] [Nonempty X]
    (k : ℕ) (Target : Finset R) {S : ℕ} (hS : Fintype.card (Fin k → X) ≤ 2 ^ S) :
    AIROMAdversary (Unit × X) R S Unit (Fin k → X) :=
  open scoped Classical in
  let hcard : Fintype.card (Fin k → X) ≤ Fintype.card (BitString S) := by simpa using hS
  let emb : (Fin k → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let witness (H : Unit × X → R) : Fin k → X :=
    if h : ∃ xs : Fin k → X, (List.ofFn xs).Nodup ∧ ∀ i, H ((), xs i) ∈ Target then
      Classical.choose h
    else fun _ => Classical.arbitrary X
  { preprocess := fun H => emb (witness H)
    online := fun σ _ => pure (Function.invFun emb σ) }

/-- `unsaltedPoWKAdversary` makes zero online oracle queries. -/
public theorem isQueryBounded_unsaltedPoWKAdversary [Fintype X] [Nonempty X]
    (k : ℕ) (Target : Finset R) {S : ℕ} (hS : Fintype.card (Fin k → X) ≤ 2 ^ S) :
    (unsaltedPoWKAdversary k Target hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

private theorem prob_run_checkTargets [DecidableEq R] (Target : Finset R) (a : K)
    (H : K × X → R) :
    ∀ l : List X,
      Pr[(checkTargets Target a l).run fun x => pure (H x)] =
        if ∀ x ∈ l, H (a, x) ∈ Target then (1 : ℝ) else 0
  | [] => by simp [checkTargets, run_pure]
  | x :: xs => by
    unfold checkTargets
    rw [run_bind, run_query, pure_bind]
    by_cases hx : H (a, x) ∈ Target
    · simp only [hx, ↓reduceIte, List.mem_cons, forall_eq_or_imp, true_and]
      exact prob_run_checkTargets Target a H xs
    · simp [hx, run_pure]

private theorem exists_nodup_target_iff [Fintype X] [DecidableEq R]
    (k : ℕ) (Target : Finset R) (H : Unit × X → R) :
    (∃ xs : Fin k → X, (List.ofFn xs).Nodup ∧ ∀ i, H ((), xs i) ∈ Target) ↔
      k ≤ (Finset.univ.filter fun x : X => H ((), x) ∈ Target).card := by
  classical
  constructor
  · rintro ⟨xs, hnd, hmem⟩
    have hcard := Finset.card_le_card (s := Finset.univ.image xs)
      (t := Finset.univ.filter fun x : X => H ((), x) ∈ Target) fun _ hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem i⟩
    rwa [Finset.card_image_of_injective _ (List.nodup_ofFn.mp hnd),
      Finset.card_univ, Fintype.card_fin] at hcard
  · intro hle
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hle
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs_card)).symm
    exact ⟨fun i => (e i).val, List.nodup_ofFn.mpr fun _ _ h => e.injective (Subtype.ext h),
      fun i => (Finset.mem_filter.mp (hs_sub (e i).property)).2⟩

/-- **Unsalted `k`-Solution PoW Exact Break Probability.** Without salt (`K = Unit`), when
`|Fin k -> X| <= 2 ^ S`, the zero-query `unsaltedPoWKAdversary` succeeds deterministically on every
oracle having at least `k` valid solutions in `X`, and therefore achieves exact success probability
`binomTail (|Target| / |R|) |X| k` against a uniform random oracle. -/
public theorem succProbability_unsaltedPoWK_eq [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (k : ℕ) (Target : Finset R) {S : ℕ} (hS : Fintype.card (Fin k → X) ≤ 2 ^ S) :
    (Game.succProbability (saltedPoWKGame k Target (unsaltedPoWKAdversary k Target hS)) : ℝ) =
      binomTail ((Target.card : ℝ) / (Fintype.card R : ℝ)) (Fintype.card X) k := by
  classical
  let emb : (Fin k → X) ↪ BitString S :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hS))
  have hrun (H : Unit × X → R) :
      Pr[(saltedPoWKExp k Target ((unsaltedPoWKAdversary k Target hS).online
        ((unsaltedPoWKAdversary k Target hS).preprocess H))).run fun x => pure (H x)] =
        if k ≤ (Finset.univ.filter fun u : Unit × X => H u ∈ Target).card then (1 : ℝ) else 0 := by
    have hfilt : (Finset.univ.filter fun u : Unit × X => H u ∈ Target).card =
        (Finset.univ.filter fun x : X => H ((), x) ∈ Target).card :=
      Finset.card_bij (fun u _ => u.2)
        (fun ⟨⟨⟩, _⟩ hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun ⟨⟨⟩, _⟩ _ ⟨⟨⟩, _⟩ _ h => Prod.ext rfl h)
        (fun x hx => ⟨((), x),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
    rw [hfilt]; unfold saltedPoWKExp powCheckK unsaltedPoWKAdversary
    simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one, inv_one,
      one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, pure_bind]
    rw [Function.leftInverse_invFun emb.injective]
    by_cases hex : ∃ xs : Fin k → X, (List.ofFn xs).Nodup ∧ ∀ i, H ((), xs i) ∈ Target
    · obtain ⟨hnd, hmem⟩ := Classical.choose_spec hex
      rw [dite_eq_left hex, ite_eq_left hnd, prob_run_checkTargets,
        ite_eq_left (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hmem i),
        ite_eq_left ((exists_nodup_target_iff k Target H).mp hex)]
    · rw [dite_eq_right hex, ite_eq_right (mt (exists_nodup_target_iff k Target H).mpr hex)]
      by_cases hnd : (List.ofFn (fun _ : Fin k => Classical.arbitrary X)).Nodup
      · rw [ite_eq_left hnd, prob_run_checkTargets,
          ite_eq_right fun h => hex ⟨_, hnd, fun i => h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩]
      · rw [ite_eq_right hnd, run_pure]; simp
  rw [Game.coe_succProbability, saltedPoWKGame, airomGame, Probability.PMF.bind_apply_toReal]
  simp_rw [hrun]
  simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_unique, one_mul] using
    prob_uniform_card_filter_ge_eq_binomTail Target (Finset.univ : Finset (Unit × X)) k

/-- **Salted vs. Unsalted PoW Separation Witness.** For `k = 2`, `R = BitString 2`,
`Target = {0}`, `X = Fin 32`, `S = 10`, and `T = 0` online oracle queries: the zero-query
`unsaltedPoWKAdversary` wins the unsalted (`K = Unit`) game with probability at least `3 / 4`,
whereas every `(10, 0)`-`AI-ROM` adversary against the salted game with `K = BitString 12` wins
with probability strictly below `1 / 4`. -/
public theorem salted_vs_unsalted_pow_separation :
    let Target : Finset (BitString 2) := {fun _ => false}
    (∃ (hS : Fintype.card (Fin 2 → Fin 32) ≤ 2 ^ 10),
      (unsaltedPoWKAdversary 2 Target hS).IsQueryBounded 0 ∧
      (3 / 4 : ℝ) ≤ (Game.succProbability
        (saltedPoWKGame 2 Target (unsaltedPoWKAdversary 2 Target hS)) : ℝ)) ∧
    (∀ (A : AIROMAdversary (BitString 12 × Fin 32) (BitString 2) 10 (BitString 12)
        (Fin 2 → Fin 32)),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedPoWKGame 2 Target A) : ℝ) < 1 / 4) := by
  intro Target
  have hTcard : Target.card = 1 := by simp [Target]
  have hRcard : Fintype.card (BitString 2) = 4 := by simp [BitString]
  constructor
  · have hS : Fintype.card (Fin 2 → Fin 32) ≤ 2 ^ 10 := by simp
    refine ⟨hS, isQueryBounded_unsaltedPoWKAdversary 2 Target hS, ?_⟩
    have h := succProbability_unsaltedPoWK_eq 2 Target hS
    rw [hTcard, hRcard, Fintype.card_fin, binomTail_two] at h
    rw [h]; norm_num
  · intro A hA
    have h := airom_saltedPoWK_le_two (P := 30) (slack := 5) Target A hA
      (by norm_num) (by norm_num)
    have h2pow : (2 : ℝ) ^ (-(5 : ℝ)) = 1 / 32 := by rw [Real.rpow_neg zero_le_two]; norm_num
    rw [show Fintype.card (BitString 12) = 2 ^ 12 by simp [BitString], hTcard, hRcard, h2pow] at h
    exact lt_of_le_of_lt h (by norm_num)

/-! ### Non-vacuity Witnesses -/

private example : (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ _ => false } :
        BitFixingOracle (Fin 8 × Fin 4) (BitString 3) 2)
      (saltedPoWExp ({fun _ => false} : Finset (BitString 3))) fun _ => pure 0) : ℝ) ≤ 3 / 8 :=
  (bfrom_saltedPoW_le _ _ _ fun _ => .pure _ 0).trans_eq (by simp [BitString]; norm_num)

private example : (Game.succProbability (bfromGame
      ({ fixed := ∅, card_le := by simp, vals := fun _ _ => false } :
        BitFixingOracle (Fin 16 × Fin 8) (BitString 2) 2)
      (saltedPoWKExp 2 ({fun _ => false} : Finset (BitString 2)))
      fun _ => pure fun i => ⟨i.val, by omega⟩) : ℝ) ≤ 3 / 16 :=
  (bfrom_saltedPoWK_sharp_le (by omega) _ _ _ fun _ => .pure _ 0).trans_eq
    (by simp [BitString]; norm_num)

end Cslib.Crypto.AIROM.SaltedPoW
