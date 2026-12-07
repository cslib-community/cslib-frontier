/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Foundations.Data.BitString.WordCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Direct CNF arithmetization and sum-check over small primes

Elementary sum-check infrastructure over prime fields `ZMod p`, motivated by interactive-proof
verification of `#SAT` and `PP` circuit-complexity arguments [LundFortnowKarloffNisan1992],
[Vinodchandran2005]:

* **Prime supply** (`primeList`): trial division up to `primeSearchBound B k = 4 * (B + k + 46) ^ 2`
  yields at least `k` primes strictly above `B`, of which at most `m` divide any `0 < Δ ≤ 2 ^ m`.
* **Direct CNF arithmetization** (`cnfPoly`, `partialSum`, `partialSumPoly`): literal `(v, b)` maps
  to its falsification weight (`1 - x_v` or `x_v`), a clause `c` to `1 - ∏_{l ∈ c} falsLit l`, and
  `φ` to the product over clauses. Summing over `{0, 1} ^ φ.numVars` yields `SharpSAT φ`, while
  Boolean suffixes keep every univariate round polynomial of degree at most `φ.vars.length`.
* **Totalized modular arithmetic** (`evalMod`, `lagrangeEvalMod`): unary polynomial-time evaluation
  and node-`0..D` Lagrange interpolation modulo `max p 1` (avoiding zero-modulus edge cases inside
  folds), agreeing with `cnfPoly` and `Lagrange.interpolate` in `ZMod p` for prime `p > D`.
* **Fixed-prime `m`-round verifier** (`sumCheckVerify`): accepts honest `partialSum` oracles on all
  challenge tuples, rejects any stateless cheating oracle on all but at most `2 * m * D / p` of the
  `(m * W)`-bit challenge strings (factor `2` from `W`-bit modular reduction bias), and runs in
  polynomial time.

## Main definitions

* `Cslib.Complexity.SumCheck.primeSearchBound`, `Cslib.Complexity.SumCheck.primeList`.
* `Cslib.Complexity.SumCheck.cnfPoly`, `Cslib.Complexity.SumCheck.partialSum`,
  `Cslib.Complexity.SumCheck.partialSumPoly`.
* `Cslib.Complexity.SumCheck.evalMod`, `Cslib.Complexity.SumCheck.lagrangeEvalMod`.
* `Cslib.Complexity.SumCheck.SumCheckState`, `Cslib.Complexity.SumCheck.sumCheckVerify`.

## Main results

* `Cslib.Complexity.SumCheck.le_length_primeList`,
  `Cslib.Complexity.SumCheck.card_prime_dvd_le_of_le_two_pow`.
* `Cslib.Complexity.SumCheck.partialSum_nil`,
  `Cslib.Complexity.SumCheck.natDegree_partialSumPoly_le`,
  `Cslib.Complexity.SumCheck.eval_partialSumPoly`,
  `Cslib.Complexity.SumCheck.eval_zero_add_eval_one_partialSumPoly`.
* `Cslib.Complexity.SumCheck.natCast_evalMod`, `Cslib.Complexity.SumCheck.natCast_lagrangeEvalMod`.
* `Cslib.Complexity.SumCheck.sumCheckVerify_complete`,
  `Cslib.Complexity.SumCheck.sumCheckVerify_sound`,
  `Cslib.Complexity.SumCheck.computableInPolyTime_sumCheckVerify`.

## References

* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [N. V. Vinodchandran, *A note on the circuit complexity of PP*][Vinodchandran2005]
-/

public section

namespace Cslib.Complexity.SumCheck

open Cslib.Logic.PL Finset Polynomial Turing.MultiTapeTM

/-! ### Small primes above a bound -/

/-- Upper search bound guaranteed to contain at least `k` primes strictly above `B`. -/
@[expose] def primeSearchBound (B k : ℕ) : ℕ :=
  4 * (B + k + 46) ^ 2

/-- All primes `p` with `B < p < primeSearchBound B k`, in increasing order. -/
def primeList (B k : ℕ) : List ℕ :=
  (List.range (primeSearchBound B k)).filter fun p => decide (B < p) && decide p.Prime

private theorem nine_mul_sq_le_two_pow_pred {s : ℕ} (hs : 12 ≤ s) :
    9 * s ^ 2 ≤ 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hn2 := Nat.mul_le_mul_right n (by omega : 3 ≤ n)
    have h1 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    have h2 : n ^ 2 = n * n := sq n
    have hpow : 2 ^ (n + 1 - 1) = 2 * 2 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ']
    rw [hpow]
    exact (by omega : 9 * (n + 1) ^ 2 ≤ 2 * (9 * n ^ 2)).trans (Nat.mul_le_mul_left 2 ih)

/-- `primeList B k` has no duplicate entries. -/
theorem nodup_primeList (B k : ℕ) : (primeList B k).Nodup :=
  List.nodup_range.filter _

/-- Membership in `primeList B k`. -/
theorem mem_primeList {B k p : ℕ} :
    p ∈ primeList B k ↔ p.Prime ∧ B < p ∧ p < primeSearchBound B k := by
  simp only [primeList, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- `primeList B k` contains at least `k` primes strictly above `B`. -/
theorem le_length_primeList (B k : ℕ) : k ≤ (primeList B k).length := by
  set M := (B + k + 46) ^ 2
  set s := Nat.log 2 M + 2
  have hM2048 : 2 ^ 11 ≤ M :=
    le_trans (by decide) (Nat.pow_le_pow_left (by omega : 46 ≤ B + k + 46) 2)
  have hlog : 11 ≤ Nat.log 2 M := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 hM2048
  have hMlt : M < 2 ^ (s - 1) := by
    simpa only [s, show Nat.log 2 M + 2 - 1 = Nat.log 2 M + 1 by omega] using
      Nat.lt_pow_succ_log_self one_lt_two M
  have h2sle : 2 ^ s ≤ primeSearchBound B k := by
    have hpow : 2 ^ s = 4 * 2 ^ Nat.log 2 M := by
      rw [pow_add, mul_comm]
      rfl
    rw [hpow, primeSearchBound]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega))
  have hsq : (3 * s * k) ^ 2 ≤ (2 ^ (s - 1)) ^ 2 :=
    calc (3 * s * k) ^ 2 = (9 * s ^ 2) * k ^ 2 := by ring
      _ ≤ 2 ^ (s - 1) * 2 ^ (s - 1) := Nat.mul_le_mul (nine_mul_sq_le_two_pow_pred (by omega))
          ((Nat.pow_le_pow_left (by omega : k ≤ B + k + 46) 2).trans hMlt.le)
      _ = (2 ^ (s - 1)) ^ 2 := by ring
  have h3sk : 3 * s * k ≤ 2 ^ (s - 1) := (Nat.pow_le_pow_iff_left two_ne_zero).1 hsq
  have hkcard : k ≤ ((Finset.Ico (2 ^ (s - 1)) (2 ^ s)).filter Nat.Prime).card :=
    Nat.le_of_mul_le_mul_left
      (h3sk.trans (Nat.two_pow_sub_one_le_three_mul_card_primes (by omega))) (by omega)
  rw [← List.toFinset_card_of_nodup (nodup_primeList B k)]
  refine hkcard.trans (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, mem_primeList] at hp ⊢
  have hBM : B < M := (by omega : B < B + k + 46).trans_le (Nat.le_self_pow two_ne_zero _)
  exact ⟨hp.2, hBM.trans (hMlt.trans_le hp.1.1), hp.1.2.trans_le h2sle⟩

/-- At most `m` distinct primes from a duplicate-free list divide `0 < Δ ≤ 2 ^ m`. -/
theorem card_prime_dvd_le_of_le_two_pow {ps : List ℕ} (hnd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) {k m Δ : ℕ} (hk : k ≤ ps.length) (hΔ0 : 0 < Δ)
    (hΔ : Δ ≤ 2 ^ m) :
    (Finset.univ.filter fun i : Fin k => ps.getD i.val 0 ∣ Δ).card ≤ m := by
  let f : Fin k → ℕ := fun i => ps.getD i.val 0
  have hf (i : Fin k) : f i = ps[i.val]'(i.isLt.trans_le hk) :=
    List.getD_eq_getElem _ _ (i.isLt.trans_le hk)
  have hfinj : Function.Injective f := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (by simpa only [hf] using hij))
  let S := (Finset.univ.filter fun i : Fin k => f i ∣ Δ).image f
  have hS : ∀ p ∈ S, p.Prime ∧ p ∣ Δ := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨hf i ▸ hprime _ (List.getElem_mem _), (Finset.mem_filter.1 hi).2⟩
  have hpow : 2 ^ S.card ≤ 2 ^ m :=
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (hS p hp).1.two_le
      _ ≤ Δ := Nat.le_of_dvd hΔ0 (Finset.prod_primes_dvd Δ (fun p hp => (hS p hp).1.prime)
          fun p hp => (hS p hp).2)
      _ ≤ 2 ^ m := hΔ
  simpa only [S, Finset.card_image_of_injective _ hfinj] using
    (Nat.pow_le_pow_iff_right one_lt_two).1 hpow

/-- Computing `primeSearchBound` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_primeSearchBound {γ : Type} {encIn : γ ↪ List Bool}
    {B k : γ → ℕ} (hB : ComputableInPolyTime B encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => primeSearchBound (B x) (k x)) encIn encUnary := by
  unfold primeSearchBound
  exact ComputableInPolyTime.unary_mul' (.const 4)
    ((ComputableInPolyTime.unary_pow 2).comp ((hB.unary_add' hk).unary_add' (.const 46)))

/-- Computing `primeList` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_primeList {γ : Type} {encIn : γ ↪ List Bool}
    {B k : γ → ℕ} (hB : ComputableInPolyTime B encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => primeList (B x) (k x)) encIn (encList encUnary) := by
  unfold primeList
  exact ComputableInPolyTime.filterWithInput
    (test := fun x p => decide (B x < p) && decide p.Prime)
    (ComputableInPolyTime.range.comp' (computableInPolyTime_primeSearchBound hB hk))
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.unary_lt' (hB.comp' (.fst _ _)) (.snd _ _))
      (ComputableInPolyTime.unary_decide_prime.comp' (.snd _ _)))

/-! ### Direct CNF arithmetization -/

section Arithmetization

variable {R : Type*} [CommRing R]

/-- Arithmetization of literal falsification: `1 - x_v` for `(v, true)` and `x_v` for `(v, false)`,
where `x` is indexed by position in the variable list `vs`. -/
private def falsLitPoly (vs : List ℕ) (x : ℕ → R) (l : Literal ℕ) : R :=
  if l.2 then 1 - x (vs.idxOf l.1) else x (vs.idxOf l.1)

/-- Arithmetization of a clause `c`: `1 - ∏_{l ∈ c} falsLitPoly vs x l`. -/
private def clausePoly (vs : List ℕ) (x : ℕ → R) (c : Clause ℕ) : R :=
  1 - (c.map (falsLitPoly vs x)).prod

/-- Direct arithmetization of a CNF formula `φ`: `∏_{c ∈ φ} clausePoly vs x c`. -/
def cnfPoly (vs : List ℕ) (x : ℕ → R) (φ : CNF ℕ) : R :=
  (φ.map (clausePoly vs x)).prod

/-- Definitional unfolding of `cnfPoly`. -/
theorem cnfPoly_eq (vs : List ℕ) (x : ℕ → R) (φ : CNF ℕ) :
    cnfPoly vs x φ =
      (φ.map fun c =>
        1 - (c.map fun l => if l.2 then 1 - x (vs.idxOf l.1) else x (vs.idxOf l.1)).prod).prod := by
  unfold cnfPoly clausePoly falsLitPoly
  rfl

private theorem falsLitPoly_congr {vs : List ℕ} {x y : ℕ → R} {l : Literal ℕ}
    (h : x (vs.idxOf l.1) = y (vs.idxOf l.1)) :
    falsLitPoly vs x l = falsLitPoly vs y l := by
  simp only [falsLitPoly, h]

private theorem clausePoly_congr {vs : List ℕ} {x y : ℕ → R} {c : Clause ℕ}
    (h : ∀ l ∈ c, x (vs.idxOf l.1) = y (vs.idxOf l.1)) :
    clausePoly vs x c = clausePoly vs y c :=
  congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l hl => falsLitPoly_congr (h l hl)))

/-- `cnfPoly` depends only on the positions of the variables occurring in `φ`. -/
theorem cnfPoly_congr {vs : List ℕ} {x y : ℕ → R} {φ : CNF ℕ}
    (h : ∀ v ∈ φ.vars, x (vs.idxOf v) = y (vs.idxOf v)) :
    cnfPoly vs x φ = cnfPoly vs y φ :=
  congrArg List.prod (List.map_congr_left fun c hc =>
    clausePoly_congr fun l hl => h l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩))

/-- Ring homomorphisms commute with `cnfPoly`. -/
theorem map_cnfPoly {S : Type*} [CommRing S] (f : R →+* S) (vs : List ℕ) (x : ℕ → R)
    (φ : CNF ℕ) :
    f (cnfPoly vs x φ) = cnfPoly vs (f ∘ x) φ := by
  simp only [cnfPoly, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp_apply, clausePoly, map_sub, map_one, map_list_prod, List.map_map]
  refine congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l _ => ?_))
  cases h : l.2 <;> simp [falsLitPoly, h]

/-- On `{0, 1}`-valued inputs, `cnfPoly` agrees with Boolean evaluation `CNF.eval`. -/
theorem cnfPoly_bool (vs : List ℕ) (b : ℕ → Bool) (φ : CNF ℕ) :
    cnfPoly vs (fun i => if b i then (1 : R) else 0) φ =
      if φ.eval (fun v => b (vs.idxOf v)) = true then 1 else 0 := by
  have hlit (l : Literal ℕ) :
      falsLitPoly vs (fun i => if b i then (1 : R) else 0) l =
        if Literal.eval (fun v => b (vs.idxOf v)) l = true then 0 else 1 := by
    rcases l with ⟨v, _ | _⟩ <;> cases hb : b (vs.idxOf v) <;> simp [falsLitPoly, Literal.eval, hb]
  have hclause (c : Clause ℕ) :
      clausePoly vs (fun i => if b i then (1 : R) else 0) c =
        if Clause.eval (fun v => b (vs.idxOf v)) c = true then 1 else 0 := by
    have hprod : (c.map (falsLitPoly vs fun i => if b i then (1 : R) else 0)).prod =
        if Clause.eval (fun v => b (vs.idxOf v)) c = true then 0 else 1 := by
      induction c with
      | nil => simp [Clause.eval]
      | cons l c ih =>
        rw [List.map_cons, List.prod_cons, hlit, ih, Clause.eval_cons]
        cases Literal.eval (fun v => b (vs.idxOf v)) l <;>
          cases Clause.eval (fun v => b (vs.idxOf v)) c <;> simp
    rw [clausePoly, hprod]
    cases Clause.eval (fun v => b (vs.idxOf v)) c <;> simp
  induction φ with
  | nil => simp [cnfPoly]
  | cons c φ ih =>
    rw [cnfPoly, List.map_cons, List.prod_cons, ← cnfPoly, hclause, ih, CNF.eval_cons]
    cases Clause.eval (fun v => b (vs.idxOf v)) c <;>
      cases CNF.eval (fun v => b (vs.idxOf v)) φ <;> simp

/-- Point extending a prefix `r : List R` by a Boolean suffix `b : List Bool` (`0`/`1`-valued). -/
private def pointOfPrefix (r : List R) (b : List Bool) (i : ℕ) : R :=
  if i < r.length then r.getD i 0
  else if b.getD (i - r.length) false then 1 else 0

/-- Partial sum of `cnfPoly` over Boolean assignments to variables after prefix `r`. -/
def partialSum (φ : CNF ℕ) (r : List R) : R :=
  ∑ b : Fin (φ.numVars - r.length) → Bool,
    cnfPoly φ.distinctVars (pointOfPrefix r (List.ofFn b)) φ

/-- Definitional unfolding of `partialSum`. -/
theorem partialSum_eq (φ : CNF ℕ) (r : List R) :
    partialSum φ r =
      ∑ b : Fin (φ.numVars - r.length) → Bool,
        cnfPoly φ.distinctVars
          (fun i =>
            if i < r.length then r.getD i 0
            else if (List.ofFn b).getD (i - r.length) false then 1 else 0) φ := by
  unfold partialSum pointOfPrefix
  rfl

/-- Substituting `Polynomial.X` at position `j` and constants `pt i` elsewhere. -/
private noncomputable def ptPoly (j : ℕ) (pt : ℕ → R) (i : ℕ) : Polynomial R :=
  if i = j then Polynomial.X else Polynomial.C (pt i)

/-- Univariate sum-check polynomial in variable `r.length`, summing over Boolean suffixes. -/
noncomputable def partialSumPoly (φ : CNF ℕ) (r : List R) : Polynomial R :=
  ∑ b : Fin (φ.numVars - 1 - r.length) → Bool,
    cnfPoly φ.distinctVars
      (ptPoly r.length (pointOfPrefix (r ++ [0]) (List.ofFn b))) φ

/-- With an empty prefix, `partialSum` equals `SharpSAT φ` cast into `R`. -/
theorem partialSum_nil (φ : CNF ℕ) : partialSum φ ([] : List R) = (SharpSAT φ : R) := by
  set vs := φ.distinctVars
  set m := φ.numVars
  have hlen : vs.length = m := CNF.length_distinctVars φ
  have hnd : vs.Nodup := CNF.nodup_distinctVars φ
  let σOf (b : Fin m → Bool) (v : ℕ) : Bool := (List.ofFn b).getD (vs.idxOf v) false
  have hv_lt {v : ℕ} (hv : v ∈ φ.vars) : vs.idxOf v < vs.length :=
    List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)
  have hsharp :
      SharpSAT φ = (Finset.univ.filter fun b : Fin m → Bool => φ.eval (σOf b) = true).card := by
    rw [SharpSAT]
    refine CNF.modelCount_eq_card_filter
      (fun σ (j : Fin m) => σ (vs[j.val]'(hlen.symm ▸ j.isLt)))
      (fun b => φ.eval (σOf b) = true) (fun σ τ _ _ => ⟨fun h v hv => ?_, fun h => funext fun j =>
        h _ (CNF.mem_distinctVars.1 (List.getElem_mem (hlen.symm ▸ j.isLt)))⟩)
      (fun b => ⟨fun hb => ⟨σOf b, hb, funext fun j => ?_⟩, ?_⟩)
    · simpa only [List.getElem_idxOf (hv_lt hv)] using congrFun h ⟨vs.idxOf v, hlen ▸ hv_lt hv⟩
    · simp only [σOf, List.Nodup.idxOf_getElem hnd j.val (hlen.symm ▸ j.isLt)]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt), List.getElem_ofFn]
    · rintro ⟨σ, hσ, rfl⟩
      refine (CNF.eval_congr fun v hv => ?_).trans hσ
      dsimp only [σOf]
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hlen ▸ hv_lt hv),
        List.getElem_ofFn, List.getElem_idxOf (hv_lt hv)]
  have hpt (b : Fin m → Bool) : pointOfPrefix ([] : List R) (List.ofFn b) =
      fun i => if (List.ofFn b).getD i false then (1 : R) else 0 :=
    funext fun _ => by simp [pointOfPrefix]
  simp only [partialSum, List.length_nil, Nat.sub_zero, m, hpt, cnfPoly_bool,
    Finset.sum_boole, hsharp]
  rfl

/-- When all `φ.numVars` variables are fixed, `partialSum` evaluates `cnfPoly` directly. -/
theorem partialSum_of_length_eq (φ : CNF ℕ) {r : List R} (hr : r.length = φ.numVars) :
    partialSum φ r = cnfPoly φ.distinctVars (fun i => r.getD i 0) φ := by
  rw [partialSum, show φ.numVars - r.length = 0 by omega, Fintype.sum_unique]
  simp only [List.ofFn_zero]
  refine cnfPoly_congr fun v hv => ?_
  have hlt : φ.distinctVars.idxOf v < r.length :=
    hr ▸ CNF.length_distinctVars φ ▸ List.idxOf_lt_length_iff.2 (CNF.mem_distinctVars.2 hv)
  simp only [pointOfPrefix, hlt, ↓reduceIte]

/-- Each summand of `partialSumPoly` has degree at most `φ.vars.length`. -/
private theorem natDegree_cnfPoly_ptPoly_le (vs : List ℕ) (j : ℕ) (pt : ℕ → R) (φ : CNF ℕ) :
    (cnfPoly vs (ptPoly j pt) φ).natDegree ≤ φ.vars.length := by
  have hlit (l : Literal ℕ) : (falsLitPoly vs (ptPoly j pt) l).natDegree ≤ 1 := by
    unfold falsLitPoly ptPoly
    split_ifs
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    · exact Polynomial.natDegree_X_le
    · simp
  rw [cnfPoly, CNF.length_vars]
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  rw [List.map_map]
  refine List.sum_le_sum fun c _ => (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_one, zero_le, max_eq_right]
  refine (Polynomial.natDegree_list_prod_le _).trans ?_
  simpa only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
    mul_one] using List.sum_le_sum fun l (_ : l ∈ c) => hlit l

/-- Every round polynomial `partialSumPoly φ r` has degree at most `φ.vars.length`. -/
theorem natDegree_partialSumPoly_le (φ : CNF ℕ) (r : List R) :
    (partialSumPoly φ r).natDegree ≤ φ.vars.length :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_cnfPoly_ptPoly_le _ _ _ _

/-- Evaluating `partialSumPoly φ r` at `u` gives `partialSum φ (r ++ [u])`. -/
theorem eval_partialSumPoly (φ : CNF ℕ) (r : List R) (u : R) :
    (partialSumPoly φ r).eval u = partialSum φ (r ++ [u]) := by
  have hsub : φ.numVars - 1 - r.length = φ.numVars - (r ++ [u]).length := by
    simp only [List.length_append, List.length_singleton]
    omega
  rw [partialSumPoly, ← Polynomial.coe_evalRingHom, map_sum, partialSum, hsub]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_cnfPoly]
  refine cnfPoly_congr fun v _ => ?_
  set i := φ.distinctVars.idxOf v
  change (ptPoly r.length (pointOfPrefix (r ++ [0]) (List.ofFn b)) i).eval u =
    pointOfPrefix (r ++ [u]) (List.ofFn b) i
  unfold ptPoly pointOfPrefix
  simp only [List.length_append, List.length_singleton]
  by_cases hi : i = r.length
  · have hrlt : r.length < (r ++ [u]).length := by
      simp
    simp only [hi, ↓reduceIte, Polynomial.eval_X, lt_add_iff_pos_right, zero_lt_one,
      List.getD_eq_getElem _ _ hrlt, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton]
  · simp only [hi, ↓reduceIte, Polynomial.eval_C]
    by_cases hlt : i < r.length
    · have hi0 : i < (r ++ [0]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      have hiu : i < (r ++ [u]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [show i < r.length + 1 by omega, ↓reduceIte,
        List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hiu, List.getElem_append_left hlt]
    · simp only [show ¬i < r.length + 1 by omega, ↓reduceIte]

/-- Sum-check recursion: summing `partialSumPoly φ r` over `0` and `1` gives `partialSum φ r`. -/
theorem eval_zero_add_eval_one_partialSumPoly (φ : CNF ℕ) {r : List R} (hr : r.length < φ.numVars) :
    (partialSumPoly φ r).eval 0 + (partialSumPoly φ r).eval 1 = partialSum φ r := by
  set k := φ.numVars - (r.length + 1)
  have hk (u : R) : φ.numVars - (r ++ [u]).length = k := by simp [k]
  have hpt (a : Bool) (b : Fin k → Bool) (i : ℕ) :
      pointOfPrefix (r ++ [if a then (1 : R) else 0]) (List.ofFn b) i =
        pointOfPrefix r (a :: List.ofFn b) i := by
    unfold pointOfPrefix
    simp only [List.length_append, List.length_singleton]
    by_cases hlt : i < r.length
    · have hia : i < (r ++ [if a then (1 : R) else 0]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      simp only [hlt, show i < r.length + 1 by omega, ↓reduceIte,
        List.getD_eq_getElem _ _ hia, List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
    · by_cases heq : i = r.length
      · have hra : r.length < (r ++ [if a then (1 : R) else 0]).length := by
          simp
        simp only [heq, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false,
          Nat.sub_self, List.getD_cons_zero, List.getD_eq_getElem _ _ hra,
          List.getElem_append_right le_rfl, List.getElem_singleton]
      · simp only [hlt, show ¬i < r.length + 1 by omega, ↓reduceIte,
          show i - r.length = (i - (r.length + 1)) + 1 by omega, List.getD_cons_succ]
  rw [eval_partialSumPoly, eval_partialSumPoly, partialSum, partialSum, partialSum,
    hk 0, hk 1, show φ.numVars - r.length = k + 1 by omega,
    ← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  conv_rhs => rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun b _ => ?_)
  · simpa only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      Bool.false_eq_true, ↓reduceIte] using cnfPoly_congr (φ := φ) fun v _ => hpt false b _
  · simpa only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte] using cnfPoly_congr (φ := φ) fun v _ => hpt true b _

end Arithmetization

/-! ### Executable modular arithmetic and Lagrange interpolation -/

/-- Positive normalized modulus `max p 1`, avoiding zero moduli inside unary folds. -/
private def posMod (p : ℕ) : ℕ := p - 1 + 1

private theorem posMod_pos (p : ℕ) : 0 < posMod p := by
  unfold posMod
  omega

private theorem posMod_eq {p : ℕ} (hp : p ≠ 0) : posMod p = p := by
  unfold posMod
  omega

private theorem posMod_le (p : ℕ) : posMod p ≤ p + 1 := by
  unfold posMod
  omega

/-- Modular subtraction `a - b` modulo `posMod p`. -/
private def subModPos (p a b : ℕ) : ℕ :=
  (a % posMod p + (posMod p - b % posMod p)) % posMod p

/-- Modular product of a list modulo `posMod p`. -/
private def listProdMod (p : ℕ) (ls : List ℕ) : ℕ :=
  ls.foldl (fun acc a => (acc * a) % posMod p) (1 % posMod p)

/-- Modular sum of a list modulo `posMod p`. -/
private def listSumMod (p : ℕ) (ls : List ℕ) : ℕ :=
  ls.foldl (fun acc a => (acc + a) % posMod p) 0

/-- Modular literal falsification value for `evalMod`. -/
private def falsLitMod (p : ℕ) (vs : List ℕ) (xs : List ℕ) (l : Literal ℕ) : ℕ :=
  if l.2 then subModPos p 1 (xs.getD (vs.idxOf l.1) 0) else xs.getD (vs.idxOf l.1) 0 % posMod p

/-- Modular clause value for `evalMod`. -/
private def clauseMod (p : ℕ) (vs : List ℕ) (xs : List ℕ) (c : Clause ℕ) : ℕ :=
  subModPos p 1 (listProdMod p (c.map (falsLitMod p vs xs)))

/-- Executable modular evaluation of the direct CNF arithmetization `cnfPoly` at `xs`. -/
def evalMod (p : ℕ) (φ : CNF ℕ) (xs : List ℕ) : ℕ :=
  listProdMod p (φ.map (clauseMod p φ.distinctVars xs))

/-- Modular inverse of `a` modulo `p` by unary search in `0, …, p - 1` (returns `0` if none). -/
private def invMod (p a : ℕ) : ℕ :=
  ((List.range p).find? fun k => decide ((a * k) % p = 1 % p)).elim 0 id

/-- `u`-th Lagrange basis value at `z` for nodes `0, …, D` modulo `posMod p`. -/
private def lagrangeBasisMod (p D u z : ℕ) : ℕ :=
  listProdMod p ((List.range (D + 1)).map fun v =>
    if v = u then 1 % posMod p
    else (subModPos p z v * invMod p (subModPos p u v)) % posMod p)

/-- Executable Lagrange interpolation of `(0, ys[0]), …, (D, ys[D])` evaluated at `z` modulo
`posMod p`. -/
def lagrangeEvalMod (p D z : ℕ) (ys : List ℕ) : ℕ :=
  listSumMod p ((List.range (D + 1)).map fun u =>
    (ys.getD u 0 * lagrangeBasisMod p D u z) % posMod p)

private theorem natCast_subModPos {p : ℕ} [NeZero p] (a b : ℕ) :
    ((subModPos p a b : ℕ) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  rw [subModPos, posMod_eq (NeZero.ne p), ZMod.natCast_mod, Nat.cast_add,
    ZMod.natCast_sub_mod_eq_neg, ZMod.natCast_mod]
  ring

private theorem natCast_listProdMod {p : ℕ} [NeZero p] (ls : List ℕ) :
    ((listProdMod p ls : ℕ) : ZMod p) = (ls.map Nat.cast).prod := by
  have h (acc : ℕ) (l : List ℕ) :
      ((l.foldl (fun a b => (a * b) % p) acc : ℕ) : ZMod p) =
        (acc : ZMod p) * (l.map Nat.cast).prod := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih, ZMod.natCast_mod, Nat.cast_mul, List.map_cons, List.prod_cons,
        mul_assoc]
  rw [listProdMod, posMod_eq (NeZero.ne p), h, ZMod.natCast_mod, Nat.cast_one, one_mul]

private theorem natCast_listSumMod {p : ℕ} [NeZero p] (ls : List ℕ) :
    ((listSumMod p ls : ℕ) : ZMod p) = (ls.map Nat.cast).sum := by
  have h (acc : ℕ) (l : List ℕ) :
      ((l.foldl (fun a b => (a + b) % p) acc : ℕ) : ZMod p) =
        (acc : ZMod p) + (l.map Nat.cast).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih, ZMod.natCast_mod, Nat.cast_add, List.map_cons, List.sum_cons,
        add_assoc]
  rw [listSumMod, posMod_eq (NeZero.ne p), h, Nat.cast_zero, zero_add]

private theorem listProdMod_lt (p : ℕ) (ls : List ℕ) : listProdMod p ls < posMod p := by
  have h (acc : ℕ) (hacc : acc < posMod p) (l : List ℕ) :
      l.foldl (fun a b => (a * b) % posMod p) acc < posMod p := by
    induction l generalizing acc with
    | nil => exact hacc
    | cons x l ih => exact ih _ (Nat.mod_lt _ (posMod_pos p))
  exact h _ (Nat.mod_lt _ (posMod_pos p)) ls

private theorem listSumMod_lt (p : ℕ) (ls : List ℕ) : listSumMod p ls < posMod p := by
  have h (acc : ℕ) (hacc : acc < posMod p) (l : List ℕ) :
      l.foldl (fun a b => (a + b) % posMod p) acc < posMod p := by
    induction l generalizing acc with
    | nil => exact hacc
    | cons x l ih => exact ih _ (Nat.mod_lt _ (posMod_pos p))
  exact h 0 (posMod_pos p) ls

/-- `evalMod p φ xs < p` whenever `0 < p`. -/
theorem evalMod_lt {p : ℕ} (hp : 0 < p) (φ : CNF ℕ) (xs : List ℕ) : evalMod p φ xs < p := by
  rw [evalMod]
  simpa only [posMod_eq hp.ne'] using listProdMod_lt p (φ.map (clauseMod p φ.distinctVars xs))

/-- `lagrangeEvalMod p D z ys < p` whenever `0 < p`. -/
theorem lagrangeEvalMod_lt {p : ℕ} (hp : 0 < p) (D z : ℕ) (ys : List ℕ) :
    lagrangeEvalMod p D z ys < p := by
  rw [lagrangeEvalMod]
  simpa only [posMod_eq hp.ne'] using listSumMod_lt p _

/-- Casting `evalMod p φ xs` into `ZMod p` equals `cnfPoly`. -/
theorem natCast_evalMod {p : ℕ} [NeZero p] (φ : CNF ℕ) (xs : List ℕ) :
    ((evalMod p φ xs : ℕ) : ZMod p) =
      cnfPoly φ.distinctVars (fun i => (xs.getD i 0 : ZMod p)) φ := by
  rw [evalMod, natCast_listProdMod, cnfPoly, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp_apply, clauseMod, natCast_subModPos, Nat.cast_one, natCast_listProdMod,
    clausePoly, List.map_map]
  refine congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l _ => ?_))
  cases h : l.2 <;> simp [falsLitMod, falsLitPoly, h, posMod_eq (NeZero.ne p), natCast_subModPos]

/-- Casting the sum of `evalMod p φ` over Boolean suffixes into `ZMod p` equals `partialSum`. -/
theorem natCast_sum_evalMod_eq_partialSum {p : ℕ} [NeZero p] (φ : CNF ℕ) (r : List ℕ) :
    ((∑ b : Fin (φ.numVars - r.length) → Bool,
        evalMod p φ (r ++ (List.ofFn b).map Bool.toNat) : ℕ) : ZMod p) =
      partialSum φ (r.map (Nat.cast : ℕ → ZMod p)) := by
  rw [partialSum, Nat.cast_sum, List.length_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [natCast_evalMod]
  refine cnfPoly_congr fun v _ => ?_
  set t := φ.distinctVars.idxOf v
  unfold pointOfPrefix
  rw [List.length_map]
  by_cases hlt : t < r.length
  · have hltApp : t < (r ++ (List.ofFn b).map Bool.toNat).length := by
      rw [List.length_append]
      omega
    have hltMap : t < (r.map (Nat.cast : ℕ → ZMod p)).length := by
      rw [List.length_map]
      exact hlt
    simp only [hlt, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ hltApp, List.getElem_append_left hlt,
      List.getD_eq_getElem _ _ hltMap, List.getElem_map]
  · simp only [hlt, ↓reduceIte]
    by_cases hlt2 : t - r.length < (List.ofFn b).length
    · have hltApp : t < (r ++ (List.ofFn b).map Bool.toNat).length := by
        rw [List.length_append, List.length_map]
        omega
      rw [List.getD_eq_getElem _ _ hltApp, List.getElem_append_right (Nat.not_lt.1 hlt),
        List.getElem_map, List.getD_eq_getElem _ _ hlt2]
      cases (List.ofFn b)[t - r.length] <;> simp
    · have hgeApp : (r ++ (List.ofFn b).map Bool.toNat).length ≤ t := by
        rw [List.length_append, List.length_map]
        omega
      rw [List.getD_eq_default _ _ hgeApp, List.getD_eq_default _ _ (Nat.not_lt.1 hlt2)]
      simp

/-- For prime `p` and `(a : ZMod p) ≠ 0`, `invMod p a` computes `(a : ZMod p)⁻¹`. -/
private theorem natCast_invMod {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    ((invMod p a : ℕ) : ZMod p) = (a : ZMod p)⁻¹ := by
  let pred (k : ℕ) : Bool := decide ((a * k) % p = 1 % p)
  have hk₀_ok : pred ((a : ZMod p)⁻¹).val = true := by
    rw [decide_eq_true_iff, ← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_one,
      ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨_, List.mem_range.2 (ZMod.val_lt _), hk₀_ok⟩)
  have hmul : (a : ZMod p) * (k : ZMod p) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact of_decide_eq_true (List.find?_some (p := pred) hk)
  rw [invMod, hk, Option.elim_some, id_eq]
  exact mul_left_cancel₀ ha (hmul.trans (mul_inv_cancel₀ ha).symm)

/-- Injectivity of `Nat.cast : ℕ → ZMod p` on `{0, …, D}` when `D < p`. -/
theorem natCast_injOn_range {p D : ℕ} (hD : D < p) :
    Set.InjOn (fun v : ℕ => (v : ZMod p)) (Finset.range (D + 1) : Set ℕ) := by
  intro u hu v hv huv
  simp only [Finset.coe_range, Set.mem_Iio] at hu hv
  simpa only [Nat.mod_eq_of_lt (by omega : u < p), Nat.mod_eq_of_lt (by omega : v < p)] using
    (ZMod.natCast_eq_natCast_iff' u v p).1 huv

/-- Casting `lagrangeEvalMod p D z ys` into `ZMod p` equals evaluating `Lagrange.interpolate`
on `0, …, D`. -/
theorem natCast_lagrangeEvalMod {p D : ℕ} [Fact p.Prime] (hD : D < p) (z : ℕ) (ys : List ℕ) :
    ((lagrangeEvalMod p D z ys : ℕ) : ZMod p) =
      (Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p))
        (fun u => (ys.getD u 0 : ZMod p))).eval (z : ZMod p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hinj := natCast_injOn_range hD
  rw [lagrangeEvalMod, natCast_listSumMod, List.map_map, Lagrange.interpolate_apply,
    ← Polynomial.coe_evalRingHom, map_sum, List.sum_map_range_eq_sum_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Function.comp_apply, posMod_eq hp.ne_zero, ZMod.natCast_mod, Nat.cast_mul,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
  refine congrArg (_ * ·) ?_
  rw [lagrangeBasisMod, natCast_listProdMod, List.map_map, List.prod_map_range,
    Fin.prod_univ_eq_prod_range, Lagrange.basis, Polynomial.eval_prod,
    ← Finset.mul_prod_erase _ _ hu]
  simp only [Function.comp_apply, ↓reduceIte, posMod_eq hp.ne_zero, ZMod.natCast_mod, Nat.cast_one,
    one_mul]
  refine Finset.prod_congr rfl fun v hv => ?_
  obtain ⟨hne, hvmem⟩ := Finset.mem_erase.1 hv
  have hsubne : ((subModPos p u v : ℕ) : ZMod p) ≠ 0 := by
    rw [natCast_subModPos]
    exact sub_ne_zero.2 fun h => hne (hinj hu hvmem h).symm
  simp only [hne, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, natCast_subModPos,
    natCast_invMod hsubne, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, mul_comm]

/-! ### Polynomial-time certificates for modular evaluation and interpolation -/

section PolyTimeMod

open ComputableInPolyTime

private lemma posMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary) :
    ComputableInPolyTime (fun x => posMod (p x)) encIn encUnary := by
  unfold posMod
  fun_prop

private lemma subModPos_pt {γ : Type} {encIn : γ ↪ List Bool} {p a b : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => subModPos (p x) (a x) (b x)) encIn encUnary := by
  have := posMod_pt hp
  unfold subModPos
  fun_prop

private lemma foldlMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p init : γ → ℕ} {ls : γ → List ℕ}
    {op : ℕ → ℕ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hinit : ComputableInPolyTime init encIn encUnary)
    (hls : ComputableInPolyTime ls encIn (encList encUnary))
    (hop : ComputableInPolyTime (fun q : ℕ × ℕ => op q.1 q.2)
      (encProd encUnary encUnary) encUnary) :
    ComputableInPolyTime
      (fun x => (ls x).foldl (fun acc a => op acc a % posMod (p x)) (init x))
      encIn encUnary := by
  have hpm := posMod_pt hp
  have hstep : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => op q.1.2 q.2 % posMod (p q.1.1))
      (encProd (encProd encIn encUnary) encUnary) encUnary :=
    unary_mod' (hop.comp ((fst _ _).snd'.prod (snd _ _))) (hpm.comp (fst _ _).fst')
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    hinit ⟨hls, hstep, inferInstance, inferInstance⟩
    (growth := fun x => p x + 1) ⟨(polyBounded hp).add (.const 1), fun x acc a _ => ?_⟩
  simp only [encUnary_apply, List.length_replicate]
  have hlt := Nat.mod_lt (op acc a) (posMod_pos (p x))
  have hle := posMod_le (p x)
  omega

private lemma listProdMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ} {ls : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hls : ComputableInPolyTime ls encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => listProdMod (p x) (ls x)) encIn encUnary := by
  have := posMod_pt hp
  exact foldlMod_pt (op := (· * ·)) hp (by fun_prop) hls (unary_mul' (fst _ _) (snd _ _))

private lemma listSumMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p : γ → ℕ} {ls : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hls : ComputableInPolyTime ls encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => listSumMod (p x) (ls x)) encIn encUnary :=
  foldlMod_pt (op := (· + ·)) hp (const 0) hls (unary_add' (fst _ _) (snd _ _))

attribute [local fun_prop] posMod_pt subModPos_pt listProdMod_pt listSumMod_pt

/-- Modular CNF evaluation `evalMod` is polynomial-time with `p` and `xs` in unary. -/
@[fun_prop]
theorem computableInPolyTime_evalMod {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {φ : γ → CNF ℕ} {xs : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => evalMod (p x) (φ x) (xs x)) encIn encUnary := by
  unfold evalMod clauseMod falsLitMod
  have hφ' : ComputableInPolyTime φ encIn (encList (encList (encProd encNat encBool))) := hφ
  fun_prop

private lemma invMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p a : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => invMod (p x) (a x)) encIn encUnary := by
  unfold invMod
  exact optionElimWithInput (findWithInput (range.comp hp) (by fun_prop)) (const 0) (by fun_prop)

attribute [local fun_prop] invMod_pt

/-- Modular Lagrange evaluation `lagrangeEvalMod` is polynomial-time in unary inputs. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeEvalMod {γ : Type} {encIn : γ ↪ List Bool}
    {p D z : γ → ℕ} {ys : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hz : ComputableInPolyTime z encIn encUnary)
    (hys : ComputableInPolyTime ys encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => lagrangeEvalMod (p x) (D x) (z x) (ys x)) encIn encUnary := by
  unfold lagrangeEvalMod lagrangeBasisMod
  fun_prop

end PolyTimeMod

/-! ### Fixed-prime `m`-round sum-check -/

/-- State of the `m`-round sum-check loop: assigned prefix values, current claim, and whether
every check so far passed. -/
structure SumCheckState where
  /-- Field values chosen in completed rounds, each reduced modulo `max p 1`. -/
  prefixVals : List ℕ
  /-- Current claimed partial sum modulo `max p 1`. -/
  claim : ℕ
  /-- Whether all round checks so far passed. -/
  passed : Bool
  deriving DecidableEq, Repr

/-- Encoding of `SumCheckState` as `encProd (encList encUnary) (encProd encUnary encBool)`:
unary-encoded `prefixVals`, followed by unary `claim` and single-bit `passed`. -/
enc_structure encSumCheckState : SumCheckState where
  prefixVals : (encList encUnary),
  claim : encUnary,
  passed : encBool

/-- One round of the sum-check verifier on challenge `z`, querying `oracle` at `0, …, D`. -/
def sumCheckStep (φ : CNF ℕ) (p : ℕ) (oracle : List ℕ → ℕ → ℕ)
    (st : SumCheckState) (z : ℕ) : SumCheckState :=
  if !st.passed then st
  else
    let D := φ.vars.length
    let q := posMod p
    let ys := (List.range (D + 1)).map fun u => oracle st.prefixVals u % q
    if (ys.getD 0 0 + ys.getD 1 0) % q = st.claim % q then
      let z' := z % q
      ⟨st.prefixVals ++ [z'], lagrangeEvalMod p D z' ys, true⟩
    else
      ⟨st.prefixVals, 0, false⟩

/-- Run the `m`-round sum-check verifier over the challenge list `zs` and perform the final
evaluation check against `evalMod p φ`. -/
def sumCheckVerify (φ : CNF ℕ) (p c₀ : ℕ) (oracle : List ℕ → ℕ → ℕ)
    (zs : List ℕ) : Bool :=
  let q := posMod p
  let final := zs.foldl (sumCheckStep φ p oracle) ⟨[], c₀ % q, true⟩
  final.passed && decide (final.claim % q = evalMod p φ final.prefixVals % q)

private lemma sumCheckStep_pt {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {p : γ → ℕ} {oracle : γ → List ℕ → ℕ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hp : ComputableInPolyTime p encIn encUnary)
    (horacle : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => oracle q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encUnary)) encUnary) encUnary) :
    ComputableInPolyTime
      (fun q : (γ × SumCheckState) × ℕ =>
        sumCheckStep (φ q.1.1) (p q.1.1) (oracle q.1.1) q.1.2 q.2)
      (encProd (encProd encIn encSumCheckState) encUnary) encSumCheckState := by
  open ComputableInPolyTime in
  have hpm := posMod_pt hp
  have hD : ComputableInPolyTime (fun x => (φ x).vars.length) encIn encUnary := by fun_prop
  let encStep := encProd (encProd encIn encSumCheckState) encUnary
  have hfst : ComputableInPolyTime (fun q : (γ × SumCheckState) × ℕ => q.1.1) encStep encIn :=
    (fst _ _).fst'
  have hst : ComputableInPolyTime (fun q : (γ × SumCheckState) × ℕ => q.1.2)
      encStep encSumCheckState := (fst _ _).snd'
  have hpmq := hpm.comp hfst
  have hpref := encSumCheckState_prefixVals_polyTime hst
  have hzmod := unary_mod' (snd _ _) hpmq
  unfold sumCheckStep
  have hys : ComputableInPolyTime
      (fun q : (γ × SumCheckState) × ℕ =>
        (List.range ((φ q.1.1).vars.length + 1)).map fun u =>
          oracle q.1.1 q.1.2.prefixVals u % posMod (p q.1.1))
      encStep (encList encUnary) :=
    mapWithInput (range.comp (unary_add' (hD.comp hfst) (const 1)))
      (unary_mod' (horacle.comp (((hfst.comp (fst _ _)).prod
        (hpref.comp (fst _ _))).prod (snd _ _))) (hpmq.comp (fst _ _)))
  have hlag := computableInPolyTime_lagrangeEvalMod (hp.comp hfst) (hD.comp hfst) hzmod hys
  have hcond := decide_eq'
    (unary_mod' (unary_add' (listGetDWithInput hys (const 0) 0)
      (listGetDWithInput hys (const 1) 0)) hpmq)
    (unary_mod' (encSumCheckState_claim_polyTime hst) hpmq)
  exact ite' (bool_not.comp (encSumCheckState_passed_polyTime hst)) hst
    (ite_decide hcond
      (encSumCheckState_mk_polyTime
        (listAppend' hpref (cons' hzmod (const []))) hlag (const true))
      (encSumCheckState_mk_polyTime hpref (const 0) (const false)))

private lemma sumCheckVerify_foldl_pt {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {p c₀ : γ → ℕ} {zs : γ → List ℕ} {oracle : γ → List ℕ → ℕ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hc₀ : ComputableInPolyTime c₀ encIn encUnary)
    (hzs : ComputableInPolyTime zs encIn (encList encUnary))
    (horacle : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => oracle q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encUnary)) encUnary) encUnary) :
    ComputableInPolyTime
      (fun x => (zs x).foldl (sumCheckStep (φ x) (p x) (oracle x)) ⟨[], c₀ x % posMod (p x), true⟩)
      encIn encSumCheckState := by
  open ComputableInPolyTime in
  have hpm := posMod_pt hp
  have hstep := sumCheckStep_pt hφ hp horacle
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encSumCheckState_mk_polyTime (const []) (unary_mod' hc₀ hpm) (const true))
    ⟨hzs, hstep, inferInstance, inferInstance⟩
    (growth := fun x => 6 * p x + 12)
    ⟨((PolyBounded.const 6).mul (polyBounded hp)).add (.const 12), fun x st z _ => ?_⟩
  unfold sumCheckStep
  dsimp only
  split_ifs
  · omega
  · have hzlt := Nat.mod_lt z (posMod_pos (p x))
    have hlaglt : lagrangeEvalMod (p x) (φ x).vars.length (z % posMod (p x))
        ((List.range ((φ x).vars.length + 1)).map fun u =>
          oracle x st.prefixVals u % posMod (p x)) < posMod (p x) := listSumMod_lt _ _
    have hple := posMod_le (p x)
    simp only [encSumCheckState_apply, encSumCheckStateFields, length_encProd, encUnary_apply,
      encBool_apply, List.length_replicate, List.length_singleton, encList_append, encList_cons,
      encList_nil, List.length_append, List.length_nil, length_delimit]
    omega
  · simp only [encSumCheckState_apply, encSumCheckStateFields, length_encProd, encUnary_apply,
      encBool_apply, List.length_replicate, List.length_singleton]
    omega

/-- Compositional polynomial-time certificate for `sumCheckVerify`. -/
theorem computableInPolyTime_sumCheckVerify {γ : Type} {encIn : γ ↪ List Bool}
    {φ : γ → CNF ℕ} {p c₀ : γ → ℕ} {zs : γ → List ℕ} {oracle : γ → List ℕ → ℕ → ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hp : ComputableInPolyTime p encIn encUnary)
    (hc₀ : ComputableInPolyTime c₀ encIn encUnary)
    (hzs : ComputableInPolyTime zs encIn (encList encUnary))
    (horacle : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => oracle q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encUnary)) encUnary) encUnary) :
    ComputableInPolyTime (fun x => sumCheckVerify (φ x) (p x) (c₀ x) (oracle x) (zs x))
      encIn encBool := by
  open ComputableInPolyTime in
  have hpm := posMod_pt hp
  have hfold := sumCheckVerify_foldl_pt hφ hp hc₀ hzs horacle
  unfold sumCheckVerify
  exact bool_and' (encSumCheckState_passed_polyTime hfold)
    (decide_eq' (unary_mod' (encSumCheckState_claim_polyTime hfold) hpm)
      (unary_mod' (computableInPolyTime_evalMod hp hφ (encSumCheckState_prefixVals_polyTime hfold))
        hpm))

/-- Unfolding equation for one active `sumCheckStep` at a nonzero modulus `p`. -/
theorem sumCheckStep_of_passed_true (φ : CNF ℕ) {p : ℕ} (hp : p ≠ 0) (oracle : List ℕ → ℕ → ℕ)
    (pref : List ℕ) (c z : ℕ) :
    sumCheckStep φ p oracle ⟨pref, c, true⟩ z =
      let D := φ.vars.length
      let ys := (List.range (D + 1)).map fun u => oracle pref u % p
      if (ys.getD 0 0 + ys.getD 1 0) % p = c % p then
        ⟨pref ++ [z % p], lagrangeEvalMod p D (z % p) ys, true⟩
      else
        ⟨pref, 0, false⟩ := by
  simp only [sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, posMod_eq hp]

/-- Unfolding equation for `sumCheckVerify` at a nonzero modulus `p`. -/
theorem sumCheckVerify_eq_foldl (φ : CNF ℕ) {p : ℕ} (hp : p ≠ 0) (c₀ : ℕ)
    (oracle : List ℕ → ℕ → ℕ) (zs : List ℕ) :
    sumCheckVerify φ p c₀ oracle zs =
      let final := zs.foldl (sumCheckStep φ p oracle) ⟨[], c₀ % p, true⟩
      final.passed && decide (final.claim % p = evalMod p φ final.prefixVals % p) := by
  simp only [sumCheckVerify, posMod_eq hp]

/-- Once `passed = false`, subsequent `sumCheckStep` rounds leave the state unchanged. -/
theorem foldl_sumCheckStep_of_passed_false (φ : CNF ℕ) (p : ℕ) (oracle : List ℕ → ℕ → ℕ)
    (st : SumCheckState) (h : st.passed = false) (zs : List ℕ) :
    zs.foldl (sumCheckStep φ p oracle) st = st := by
  induction zs with
  | nil => rfl
  | cons _ _ ih =>
    simpa only [List.foldl_cons, sumCheckStep, h, Bool.not_false, ↓reduceIte] using ih

/-- Completeness helper by induction on the remaining challenges. -/
private theorem foldl_sumCheckStep_complete (φ : CNF ℕ) {p : ℕ} [Fact p.Prime]
    (hD : φ.vars.length < p) (oracle : List ℕ → ℕ → ℕ)
    (honest : ∀ r : List ℕ, r.length < φ.numVars → (∀ a ∈ r, a < p) →
      ∀ u ≤ φ.vars.length,
        (oracle r u : ZMod p) = partialSum φ ((r ++ [u]).map (Nat.cast : ℕ → ZMod p))) :
    ∀ (zs r : List ℕ) (c : ℕ), r.length + zs.length = φ.numVars → (∀ a ∈ r, a < p) →
      (c : ZMod p) = partialSum φ (r.map (Nat.cast : ℕ → ZMod p)) →
      let final := zs.foldl (sumCheckStep φ p oracle) ⟨r, c, true⟩
      final.passed = true ∧ final.prefixVals.length = φ.numVars ∧
        (final.claim : ZMod p) =
          partialSum φ (final.prefixVals.map (Nat.cast : ℕ → ZMod p)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro zs
  induction zs with
  | nil => exact fun r c hlen _ hc => ⟨rfl, by simpa using hlen, hc⟩
  | cons z zs ih =>
    intro r c hlen hr hc
    have hrm : r.length < φ.numVars := by
      simp only [List.length_cons] at hlen
      omega
    have hD1 : 1 ≤ φ.vars.length :=
      (Nat.succ_le_of_lt (Nat.zero_le r.length |>.trans_lt hrm)).trans
        (CNF.numVars_le_length_vars φ)
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => oracle r u % p
    have hys_get (u : ℕ) (hu : u ≤ D) :
        (ys.getD u 0 : ZMod p) = (partialSumPoly φ (r.map Nat.cast)).eval (u : ZMod p) := by
      have hult : u < ys.length := by
        simp only [ys, List.length_map, List.length_range]
        omega
      rw [List.getD_eq_getElem _ _ hult]
      simp only [ys, List.getElem_map, List.getElem_range, ZMod.natCast_mod, honest r hrm hr u hu,
        eval_partialSumPoly, List.map_append, List.map_singleton]
    have hchk : (ys.getD 0 0 + ys.getD 1 0) % p = c % p :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (by
        rw [Nat.cast_add, hys_get 0 (Nat.zero_le D), hys_get 1 hD1, Nat.cast_zero, Nat.cast_one,
          eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm), hc])
    simp only [List.foldl_cons, sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      posMod_eq hp.ne_zero, D, ys, hchk]
    have hlen' : (r ++ [z % p]).length + zs.length = φ.numVars := by
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen ⊢
      omega
    refine ih (r ++ [z % p]) (lagrangeEvalMod p D (z % p) ys) hlen'
      (fun a ha => (List.mem_append.1 ha).elim (hr a) fun h =>
        List.mem_singleton.1 h ▸ Nat.mod_lt z hp.pos) ?_
    have hdeg : (partialSumPoly φ (r.map (Nat.cast : ℕ → ZMod p))).degree <
        (Finset.range (D + 1)).card := by
      rw [Finset.card_range]
      exact (Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.2 (natDegree_partialSumPoly_le φ _))).trans_lt
        (WithBot.coe_lt_coe.2 (Nat.lt_succ_self D))
    have hcongr : Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p))
          (fun u => (ys.getD u 0 : ZMod p)) =
        partialSumPoly φ (r.map Nat.cast) := by
      conv_rhs => rw [Lagrange.eq_interpolate (natCast_injOn_range hD) hdeg]
      simp only [Lagrange.interpolate_apply]
      exact Finset.sum_congr rfl fun u hu => by
        rw [hys_get u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu))]
    rw [natCast_lagrangeEvalMod hD, hcongr, eval_partialSumPoly, List.map_append,
      List.map_singleton, ZMod.natCast_mod]

/-- **Completeness of fixed-prime sum-check**: against an oracle answering `partialSum` modulo `p`
on all valid prefixes, `sumCheckVerify` accepts every challenge list of length `φ.numVars`. -/
theorem sumCheckVerify_complete (φ : CNF ℕ) {p : ℕ} [Fact p.Prime]
    (hD : φ.vars.length < p) (c₀ : ℕ) (hc₀ : (c₀ : ZMod p) = (SharpSAT φ : ZMod p))
    (oracle : List ℕ → ℕ → ℕ)
    (honest : ∀ r : List ℕ, r.length < φ.numVars → (∀ a ∈ r, a < p) →
      ∀ u ≤ φ.vars.length,
        (oracle r u : ZMod p) = partialSum φ ((r ++ [u]).map (Nat.cast : ℕ → ZMod p)))
    (zs : List ℕ) (hzs : zs.length = φ.numVars) :
    sumCheckVerify φ p c₀ oracle zs = true := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hrun := foldl_sumCheckStep_complete φ hD oracle honest zs [] (c₀ % p)
    (by simp [hzs]) (by simp) (by simp [partialSum_nil, hc₀])
  obtain ⟨hpass, hlen, hclaim⟩ := hrun
  unfold sumCheckVerify
  rw [posMod_eq hp.ne_zero]
  simp only [Bool.and_eq_true, decide_eq_true_eq, hpass, true_and]
  rw [← ZMod.natCast_eq_natCast_iff', hclaim,
    partialSum_of_length_eq φ (by simp [hlen]), natCast_evalMod]
  refine cnfPoly_congr fun v _ => ?_
  rw [← Nat.cast_zero (R := ZMod p), List.getD_map]

/-- At most `2 * 2 ^ W / p` binary words of width `W` have a given residue modulo `p ≤ 2 ^ W`. -/
theorem mul_card_filter_binaryValue_mod_le {W p : ℕ} (hp : 0 < p) (hpW : p ≤ 2 ^ W)
    (a : ZMod p) :
    p * (Finset.univ.filter fun u : Fin W → Bool =>
      ((BitString.binaryValue (List.ofFn u) : ℕ) : ZMod p) = a).card ≤ 2 * 2 ^ W := by
  have : NeZero p := ⟨hp.ne'⟩
  have hcard : (Finset.univ.filter fun u : Fin W → Bool =>
      ((BitString.binaryValue (List.ofFn u) : ℕ) : ZMod p) = a).card ≤ 2 ^ W / p + 1 := by
    rw [← Finset.card_range (2 ^ W / p + 1)]
    refine Finset.card_le_card_of_injOn (fun u => BitString.binaryValue (List.ofFn u) / p)
      (fun u _ => ?_) (fun u hu v hv huv => ?_)
    · have hlt : BitString.binaryValue (List.ofFn u) < 2 ^ W := by
        simpa only [List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)))
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hu hv
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ p).1 (hu.trans hv.symm)
      have heq : BitString.binaryValue (List.ofFn u) = BitString.binaryValue (List.ofFn v) := by
        rw [← Nat.div_add_mod (BitString.binaryValue (List.ofFn u)) p,
          ← Nat.div_add_mod (BitString.binaryValue (List.ofFn v)) p, show _ / p = _ / p from huv,
          hmod]
      exact List.ofFn_injective (BitString.binaryValue_injective_of_length_eq (by simp) heq)
  calc p * (Finset.univ.filter _).card ≤ p * (2 ^ W / p + 1) := Nat.mul_le_mul_left p hcard
    _ = 2 ^ W / p * p + p := by ring
    _ ≤ 2 ^ W + 2 ^ W := Nat.add_le_add (Nat.div_mul_le_self (2 ^ W) p) hpW
    _ = 2 * 2 ^ W := by ring

private theorem natDegree_lagrange_interpolate_le {p D : ℕ} [Fact p.Prime] (hD : D < p)
    (r : ℕ → ZMod p) :
    (Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p)) r).natDegree ≤ D := by
  have hlt := Lagrange.degree_interpolate_lt r (natCast_injOn_range hD)
  rw [Finset.card_range] at hlt
  by_cases h0 : Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p)) r = 0
  · simp [h0]
  · rw [Polynomial.degree_eq_natDegree h0] at hlt
    exact Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1 hlt)

/-- **Single-round sum-check soundness split**: when the prover's univariate evaluations `ys` pass
`(ys[0] + ys[1]) % p = c % p` against a false claim `c ≠ partialSum φ r`, there is a finite bad
challenge set `Bad ⊆ ZMod p` hit by at most `2 * D * 2 ^ W / p` of the `W`-bit challenge strings
such that every non-bad challenge preserves falsity of the updated Lagrange claim. -/
theorem exists_bad_challenges_of_claim_ne (φ : CNF ℕ) {p W : ℕ} [Fact p.Prime]
    (hD : φ.vars.length < p) (hpW : p ≤ 2 ^ W) {r : List ℕ} (hrm : r.length < φ.numVars)
    {c : ℕ} (hc : (c : ZMod p) ≠ partialSum φ (r.map (Nat.cast : ℕ → ZMod p)))
    {ys : List ℕ} (hchk : (ys.getD 0 0 + ys.getD 1 0) % p = c % p) :
    ∃ Bad : Finset (ZMod p),
      p * (Finset.univ.filter fun u₀ : Fin W → Bool =>
          ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) ∈ Bad).card ≤
        2 * φ.vars.length * 2 ^ W ∧
      ∀ u₀ : Fin W → Bool, ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) ∉ Bad →
        (lagrangeEvalMod p φ.vars.length (BitString.binaryValue (List.ofFn u₀) % p) ys : ZMod p) ≠
          partialSum φ
            ((r ++ [BitString.binaryValue (List.ofFn u₀) % p]).map (Nat.cast : ℕ → ZMod p)) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set D := φ.vars.length
  have hD1 : 1 ≤ D :=
    (Nat.succ_le_of_lt (Nat.zero_le r.length |>.trans_lt hrm)).trans (CNF.numVars_le_length_vars φ)
  let Q : Polynomial (ZMod p) :=
    Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p))
      (fun u => (ys.getD u 0 : ZMod p))
  let S : Polynomial (ZMod p) := partialSumPoly φ (r.map Nat.cast)
  have hQ_at (u : ℕ) (hu : u < D + 1) : Q.eval (u : ZMod p) = (ys.getD u 0 : ZMod p) :=
    Lagrange.eval_interpolate_at_node _ (natCast_injOn_range hD) (Finset.mem_range.2 hu)
  have hQS_ne : Q - S ≠ 0 := fun h0 => hc <| by
    have hsum : (c : ZMod p) = (ys.getD 0 0 : ZMod p) + (ys.getD 1 0 : ZMod p) := by
      rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
      exact hchk.symm
    have h0' : Q.eval 0 = (ys.getD 0 0 : ZMod p) := by simpa using hQ_at 0 (Nat.succ_pos D)
    have h1' : Q.eval 1 = (ys.getD 1 0 : ZMod p) := by simpa using hQ_at 1 (by omega)
    rw [hsum, ← h0', ← h1', sub_eq_zero.1 h0,
      eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm)]
  let Bad : Finset (ZMod p) := (Q - S).roots.toFinset
  have hBad_card : Bad.card ≤ D :=
    (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' _).trans <|
      (Polynomial.natDegree_sub_le Q S).trans
        (max_le (natDegree_lagrange_interpolate_le hD _) (natDegree_partialSumPoly_le φ _))
  refine ⟨Bad, ?_, fun u₀ hnot heq => ?_⟩
  · have hsub : (Finset.univ.filter fun u₀ : Fin W → Bool =>
        ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) ∈ Bad) ⊆
        Bad.biUnion fun a => Finset.univ.filter fun u₀ : Fin W → Bool =>
          ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) = a := fun u₀ hu₀ =>
      Finset.mem_biUnion.2 ⟨_, (Finset.mem_filter.1 hu₀).2, by simp⟩
    calc p * (Finset.univ.filter _).card
        ≤ ∑ a ∈ Bad, p * (Finset.univ.filter fun u₀ : Fin W → Bool =>
            ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) = a).card := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left p ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ Bad.card * (2 * 2 ^ W) :=
          Finset.sum_le_card_nsmul _ _ _ fun a _ =>
            mul_card_filter_binaryValue_mod_le hp.pos hpW a
      _ ≤ D * (2 * 2 ^ W) := Nat.mul_le_mul_right _ hBad_card
      _ = 2 * D * 2 ^ W := by ring
  · rw [natCast_lagrangeEvalMod hD, ZMod.natCast_mod, List.map_append,
      List.map_singleton, ZMod.natCast_mod, ← eval_partialSumPoly] at heq
    refine hnot <| Multiset.mem_toFinset.2 <| (Polynomial.mem_roots hQS_ne).2 ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact heq

/-- Union-bound combination of bad and good first-round challenges in the sum-check induction. -/
private theorem sumCheck_sound_union_step {p W D k : ℕ} {isBad : (Fin W → Bool) → Prop}
    [DecidablePred isBad] {accPred : (Fin W → Bool) → (Fin k → Fin W → Bool) → Prop}
    [∀ u₀, DecidablePred (accPred u₀)]
    (hbad : p * (Finset.univ.filter isBad).card ≤ 2 * D * 2 ^ W)
    (hgood : ∀ u₀, ¬isBad u₀ →
      p * (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
        2 * k * D * (2 ^ W) ^ k) :
    p * ∑ u₀ : Fin W → Bool,
        (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * (k + 1) * D * (2 ^ W) ^ (k + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) isBad, mul_add]
  have hbad_sum : p * ∑ u₀ ∈ Finset.univ.filter isBad,
      (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * D * (2 ^ W) ^ (k + 1) := by
    have hsum_le : ∑ u₀ ∈ Finset.univ.filter isBad,
        (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
        (Finset.univ.filter isBad).card * (2 ^ W) ^ k :=
      Finset.sum_le_card_nsmul _ _ _ fun u₀ _ => (Finset.card_filter_le _ _).trans_eq (by simp)
    calc p * ∑ u₀ ∈ Finset.univ.filter isBad, _
        ≤ (p * (Finset.univ.filter isBad).card) * (2 ^ W) ^ k := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left p hsum_le
      _ ≤ (2 * D * 2 ^ W) * (2 ^ W) ^ k := Nat.mul_le_mul_right _ hbad
      _ = 2 * D * (2 ^ W) ^ (k + 1) := by
          rw [pow_succ]
          ring
  have hgood_sum : p * ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
      (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * k * D * (2 ^ W) ^ (k + 1) := by
    rw [Finset.mul_sum]
    calc ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
          p * (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card
        ≤ (Finset.univ.filter (fun u₀ : Fin W → Bool => ¬isBad u₀)).card *
            (2 * k * D * (2 ^ W) ^ k) :=
          Finset.sum_le_card_nsmul _ _ _ fun u₀ hu₀ => hgood u₀ (Finset.mem_filter.1 hu₀).2
      _ ≤ 2 ^ W * (2 * k * D * (2 ^ W) ^ k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
      _ = 2 * k * D * (2 ^ W) ^ (k + 1) := by
          rw [pow_succ]
          ring
  exact (Nat.add_le_add hbad_sum hgood_sum).trans_eq (by ring)

private theorem sumCheck_sound_zero (φ : CNF ℕ) {p W : ℕ} [Fact p.Prime] (oracle : List ℕ → ℕ → ℕ)
    (r : List ℕ) (c : ℕ) (hlen : r.length + 0 = φ.numVars)
    (hc : (c : ZMod p) ≠ partialSum φ (r.map (Nat.cast : ℕ → ZMod p))) :
    p * (Finset.univ.filter fun u : Fin 0 → Fin W → Bool =>
      let zs := List.ofFn fun j : Fin 0 => BitString.binaryValue (List.ofFn (u j)) % p
      let final := zs.foldl (sumCheckStep φ p oracle) ⟨r, c, true⟩
      (final.passed &&
        decide (final.claim % p = evalMod p φ final.prefixVals % p)) = true).card ≤
      2 * 0 * φ.vars.length * (2 ^ W) ^ 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hrm : (r.map (Nat.cast : ℕ → ZMod p)).length = φ.numVars := by
    simp only [List.length_map]
    omega
  have hne : c % p ≠ evalMod p φ r % p := fun heq => hc <| by
    rw [partialSum_of_length_eq φ hrm,
      (ZMod.natCast_eq_natCast_iff' c (evalMod p φ r) p).2 heq, natCast_evalMod]
    exact cnfPoly_congr fun v _ => by rw [← Nat.cast_zero (R := ZMod p), List.getD_map]
  rw [Finset.filter_false_of_mem fun u _ => by simp [hne], Finset.card_empty, mul_zero]
  exact Nat.zero_le _

/-- Inductive soundness bound on the remaining `k` rounds of `sumCheckStep`. -/
private theorem sumCheck_sound_aux (φ : CNF ℕ) {p W : ℕ} [Fact p.Prime] (hD : φ.vars.length < p)
    (hpW : p ≤ 2 ^ W) (oracle : List ℕ → ℕ → ℕ) :
    ∀ (k : ℕ) (r : List ℕ) (c : ℕ), r.length + k = φ.numVars →
      (c : ZMod p) ≠ partialSum φ (r.map (Nat.cast : ℕ → ZMod p)) →
      p * (Finset.univ.filter fun u : Fin k → Fin W → Bool =>
        let zs := List.ofFn fun j : Fin k => BitString.binaryValue (List.ofFn (u j)) % p
        let final := zs.foldl (sumCheckStep φ p oracle) ⟨r, c, true⟩
        (final.passed &&
          decide (final.claim % p = evalMod p φ final.prefixVals % p)) = true).card ≤
        2 * k * φ.vars.length * (2 ^ W) ^ k := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro k
  induction k with
  | zero => exact sumCheck_sound_zero φ oracle
  | succ k ih =>
    intro r c hlen hc
    have hrm : r.length < φ.numVars := by omega
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => oracle r u % p
    by_cases hchk : (ys.getD 0 0 + ys.getD 1 0) % p = c % p
    · obtain ⟨Bad, hbad_u0, hgood_ne⟩ :=
        exists_bad_challenges_of_claim_ne φ hD hpW hrm hc hchk
      let accPred (u₀ : Fin W → Bool) (u' : Fin k → Fin W → Bool) : Prop :=
        let z := BitString.binaryValue (List.ofFn u₀) % p
        let zs := List.ofFn fun j : Fin k => BitString.binaryValue (List.ofFn (u' j)) % p
        let final := zs.foldl (sumCheckStep φ p oracle)
          ⟨r ++ [z], lagrangeEvalMod p D z ys, true⟩
        (final.passed &&
          decide (final.claim % p = evalMod p φ final.prefixVals % p)) = true
      classical
      have hsplit : (Finset.univ.filter fun u : Fin (k + 1) → Fin W → Bool =>
          let zs := List.ofFn fun j : Fin (k + 1) => BitString.binaryValue (List.ofFn (u j)) % p
          let final := zs.foldl (sumCheckStep φ p oracle) ⟨r, c, true⟩
          (final.passed &&
            decide (final.claim % p = evalMod p φ final.prefixVals % p)) = true).card =
          ∑ u₀ : Fin W → Bool, (Finset.univ.filter fun u' : Fin k → Fin W → Bool =>
            accPred u₀ u').card := by
        simp_rw [Finset.card_filter]
        rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin W → Bool).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u' _ => ?_
        have hstep : sumCheckStep φ p oracle ⟨r, c, true⟩
            (BitString.binaryValue (List.ofFn u₀) % p) =
            ⟨r ++ [BitString.binaryValue (List.ofFn u₀) % p],
              lagrangeEvalMod p D (BitString.binaryValue (List.ofFn u₀) % p) ys, true⟩ := by
          simp only [sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            posMod_eq hp.ne_zero, D, ys, hchk, Nat.mod_mod]
        simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
          List.foldl_cons, hstep, accPred]
      have hlen' (z : ℕ) : (r ++ [z]).length + k = φ.numVars := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hsplit]
      refine sumCheck_sound_union_step (D := D)
        (isBad := fun u₀ => ((BitString.binaryValue (List.ofFn u₀) : ℕ) : ZMod p) ∈ Bad)
        hbad_u0 fun u₀ hu₀ => ih (r ++ [BitString.binaryValue (List.ofFn u₀) % p])
          (lagrangeEvalMod p D (BitString.binaryValue (List.ofFn u₀) % p) ys)
          (hlen' _) (hgood_ne u₀ hu₀)
    · rw [Finset.filter_false_of_mem fun u _ => ?_, Finset.card_empty, mul_zero]
      · exact Nat.zero_le _
      · dsimp only
        rw [List.ofFn_succ, List.foldl_cons, show sumCheckStep φ p oracle ⟨r, c, true⟩
            (BitString.binaryValue (List.ofFn (u 0)) % p) = ⟨r, 0, false⟩ by
          simp only [sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            posMod_eq hp.ne_zero, D, ys, hchk],
          foldl_sumCheckStep_of_passed_false _ _ _ _ rfl]
        simp

/-- **Soundness of fixed-prime sum-check**: if `p > φ.vars.length` is prime, `p ≤ 2 ^ W`, and
`c₀ ≢ SharpSAT φ (mod p)`, then against every stateless oracle `oracle`, at most a
`2 * m * D / p` fraction of `(m * W)`-bit challenge strings are accepted. -/
theorem sumCheckVerify_sound (φ : CNF ℕ) {p W : ℕ} [Fact p.Prime] (hD : φ.vars.length < p)
    (hpW : p ≤ 2 ^ W) (c₀ : ℕ) (hc₀ : (c₀ : ZMod p) ≠ (SharpSAT φ : ZMod p))
    (oracle : List ℕ → ℕ → ℕ) :
    p * (Finset.univ.filter fun v : Fin (φ.numVars * W) → Bool =>
      sumCheckVerify φ p c₀ oracle
        ((BitString.listRows φ.numVars W (List.ofFn v)).map fun row =>
          BitString.binaryValue row % p) = true).card ≤
      2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * W) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmain := sumCheck_sound_aux φ hD hpW oracle φ.numVars [] (c₀ % p) (by simp)
    (by simp [partialSum_nil, hc₀])
  rw [← pow_mul, Nat.mul_comm W] at hmain
  refine (Nat.mul_le_mul_left p ?_).trans hmain
  refine le_of_eq (Finset.card_equiv BitString.blocksEquiv fun v => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sumCheckVerify, posMod_eq hp.ne_zero,
    BitString.listRows_eq_ofFn, BitString.ofList_ofFn, List.map_ofFn]
  rfl

end Cslib.Complexity.SumCheck
