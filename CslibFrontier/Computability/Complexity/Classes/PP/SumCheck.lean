/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import CslibFrontier.Computability.PolyTime.FieldOps
public import CslibFrontier.Foundations.Data.BitString.WordCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic

/-!
# Direct CNF arithmetization and executable sum-check

Elementary sum-check infrastructure over represented finite fields and prime fields `ZMod p`,
motivated by interactive-proof verification of `#SAT`, `PP`, and `ModP` circuit-complexity
arguments [LundFortnowKarloffNisan1992], [Vinodchandran2005]:

* **Prime supply** (`primeList`): trial division up to `primeSearchBound B k = 4 * (B + k + 46) ^ 2`
  yields at least `k` primes strictly above `B`, of which at most `m` divide any `0 < Δ ≤ 2 ^ m`.
* **Direct CNF arithmetization** (`cnfPoly`, `partialSum`, `partialSumPoly`): literal `(v, b)` maps
  to its falsification weight (`1 - x_v` or `x_v`), a clause `c` to `1 - ∏_{l ∈ c} falsLit l`, and
  `φ` to the product over clauses. Summing over `{0, 1} ^ φ.numVars` yields `SharpSAT φ`, while
  Boolean suffixes keep every univariate round polynomial of degree at most `φ.vars.length`.
* **Represented-field Lagrange sum-check** (`Cslib.FieldOps.evalCNF`, `Cslib.FieldOps.verify`):
  executable CNF evaluation and the `m`-round verifier over any `Cslib.FieldOps` representation,
  together with generic completeness, soundness (at most `2 * m * D / q` of the `(m * W)`-bit
  challenge strings), and polynomial-time certificates.
* **Fixed-prime instantiation** (`evalMod`, `lagrangeEvalMod`, `sumCheckVerify`): specialization to
  `Cslib.FieldOps.zmodOps p`, agreeing with `cnfPoly` and `Lagrange.interpolate` in `ZMod p` for
  prime `p > D`.

## Main definitions

* `Cslib.Complexity.SumCheck.primeSearchBound`, `Cslib.Complexity.SumCheck.primeList`.
* `Cslib.Complexity.SumCheck.cnfPoly`, `Cslib.Complexity.SumCheck.partialSum`,
  `Cslib.Complexity.SumCheck.partialSumPoly`.
* `Cslib.FieldOps.evalCNF`, `Cslib.FieldOps.verify`.
* `Cslib.Complexity.SumCheck.evalMod`, `Cslib.Complexity.SumCheck.lagrangeEvalMod`,
  `Cslib.Complexity.SumCheck.sumCheckVerify`.

## Main results

* `Cslib.Complexity.SumCheck.le_length_primeList`,
  `Cslib.Complexity.SumCheck.pairwise_lt_primeList`,
  `Cslib.Complexity.SumCheck.card_prime_dvd_le_of_le_two_pow`.
* `Cslib.Complexity.SumCheck.partialSum_nil`,
  `Cslib.Complexity.SumCheck.natDegree_partialSumPoly_le`,
  `Cslib.Complexity.SumCheck.eval_partialSumPoly`,
  `Cslib.Complexity.SumCheck.eval_zero_add_eval_one_partialSumPoly`.
* `Cslib.FieldOps.RingLawful.toRing_evalCNF`,
  `Cslib.FieldOps.Lawful.verify_complete`,
  `Cslib.FieldOps.Lawful.verify_sound`,
  `Cslib.FieldOps.IsPolyTime.evalCNF`,
  `Cslib.FieldOps.IsPolyTime.verify`.
* `Cslib.Complexity.SumCheck.natCast_evalMod`, `Cslib.Complexity.SumCheck.natCast_lagrangeEvalMod`,
  `Cslib.Complexity.SumCheck.sumCheckVerify_complete`,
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
@[expose] def primeList (B k : ℕ) : List ℕ :=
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

/-- `primeList B k` is strictly increasing. -/
theorem pairwise_lt_primeList (B k : ℕ) : (primeList B k).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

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
    (hprime : ∀ p ∈ ps, p.Prime) {k m Δ : ℕ} (hΔ0 : 0 < Δ) (hΔ : Δ ≤ 2 ^ m) :
    (Finset.univ.filter fun i : Fin k => ps.getD i.val 0 ∣ Δ).card ≤ m := by
  let S := (Finset.univ.filter fun i : Fin k => ps.getD i.val 0 ∣ Δ).image
    (fun i : Fin k => ps.getD i.val 0)
  have hi_lt {i : Fin k} (hi : ps.getD i.val 0 ∣ Δ) : i.val < ps.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge), zero_dvd_iff] at hi
    omega
  have hS : ∀ p ∈ S, p.Prime ∧ p ∣ Δ := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    have hdvd : ps.getD i.val 0 ∣ Δ := (Finset.mem_filter.1 hi).2
    have hlt := hi_lt hdvd
    exact ⟨List.getD_eq_getElem _ _ hlt ▸ hprime _ (List.getElem_mem hlt), hdvd⟩
  have hinj : Set.InjOn (fun i : Fin k => ps.getD i.val 0)
      (Finset.univ.filter fun i : Fin k => ps.getD i.val 0 ∣ Δ) := by
    intro i hi j hj hij
    have hlti := hi_lt (Finset.mem_filter.1 hi).2
    have hltj := hi_lt (Finset.mem_filter.1 hj).2
    dsimp only at hij
    rw [List.getD_eq_getElem _ _ hlti, List.getD_eq_getElem _ _ hltj] at hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hij)
  have hpow : 2 ^ S.card ≤ 2 ^ m :=
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod fun p hp => (hS p hp).1.two_le
      _ ≤ Δ := Nat.le_of_dvd hΔ0 (Finset.prod_primes_dvd Δ (fun p hp => (hS p hp).1.prime)
          fun p hp => (hS p hp).2)
      _ ≤ 2 ^ m := hΔ
  simpa only [S, Finset.card_image_of_injOn hinj] using
    (Nat.pow_le_pow_iff_right one_lt_two).1 hpow

/-- Computing `primeSearchBound` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_primeSearchBound {γ : Type} {encIn : γ ↪ List Bool}
    {B k : γ → ℕ} (hB : ComputableInPolyTime B encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => primeSearchBound (B x) (k x)) encIn encUnary := by
  polytime [primeSearchBound]

/-- Computing `primeList` in unary is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_primeList {γ : Type} {encIn : γ ↪ List Bool}
    {B k : γ → ℕ} (hB : ComputableInPolyTime B encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => primeList (B x) (k x)) encIn (encList encUnary) := by
  unfold primeList
  refine ComputableInPolyTime.filterWithInput (by polytime) ?_
  have : ComputableInPolyTime (fun q : γ × ℕ => decide q.2.Prime) (encProd encIn encUnary)
      encBool := ComputableInPolyTime.unary_decide_prime.comp (by polytime)
  polytime

/-! ### Direct CNF arithmetization -/

section Arithmetization

variable {R : Type*} [CommRing R]

/-- Arithmetization of literal falsification: `1 - x_v` for `(v, true)` and `x_v` for `(v, false)`,
where `x` is indexed by position in the variable list `vs`. -/
@[expose] def falsLitPoly (vs : List ℕ) (x : ℕ → R) (l : Literal ℕ) : R :=
  if l.2 then 1 - x (vs.idxOf l.1) else x (vs.idxOf l.1)

/-- Arithmetization of a clause `c`: `1 - ∏_{l ∈ c} falsLitPoly vs x l`. -/
@[expose] def clausePoly (vs : List ℕ) (x : ℕ → R) (c : Clause ℕ) : R :=
  1 - (c.map (falsLitPoly vs x)).prod

/-- Direct arithmetization of a CNF formula `φ`: `∏_{c ∈ φ} clausePoly vs x c`. -/
@[expose] def cnfPoly (vs : List ℕ) (x : ℕ → R) (φ : CNF ℕ) : R :=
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
@[expose] def pointOfPrefix (r : List R) (b : List Bool) (i : ℕ) : R :=
  if i < r.length then r.getD i 0
  else if b.getD (i - r.length) false then 1 else 0

/-- Partial sum of `cnfPoly` over Boolean assignments to variables after prefix `r`. -/
@[expose] def partialSum (φ : CNF ℕ) (r : List R) : R :=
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
@[expose] noncomputable def ptPoly (j : ℕ) (pt : ℕ → R) (i : ℕ) : Polynomial R :=
  if i = j then Polynomial.X else Polynomial.C (pt i)

/-- Univariate sum-check polynomial in variable `r.length`, summing over Boolean suffixes. -/
@[expose] noncomputable def partialSumPoly (φ : CNF ℕ) (r : List R) : Polynomial R :=
  ∑ b : Fin (φ.numVars - 1 - r.length) → Bool,
    cnfPoly φ.distinctVars
      (ptPoly r.length (pointOfPrefix (r ++ [0]) (List.ofFn b))) φ

/-- Definitional unfolding of `partialSumPoly`. -/
theorem partialSumPoly_eq (φ : CNF ℕ) (r : List R) :
    partialSumPoly φ r =
      ∑ b : Fin (φ.numVars - 1 - r.length) → Bool,
        cnfPoly φ.distinctVars
          (fun i =>
            if i = r.length then Polynomial.X
            else Polynomial.C (if i < (r ++ [0]).length then (r ++ [0]).getD i 0
              else if (List.ofFn b).getD (i - (r ++ [0]).length) false then 1 else 0)) φ := by
  unfold partialSumPoly ptPoly pointOfPrefix
  rfl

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
    split_ifs <;> nat_degree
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

end Cslib.Complexity.SumCheck

/-! ### Executable represented-field Lagrange sum-check -/

namespace Cslib.FieldOps

open Cslib.Complexity Cslib.Complexity.SumCheck Cslib.Logic.PL Finset Polynomial Turing.MultiTapeTM

section Ops

variable {α : Type}

/-- Literal falsification value over `ops`. -/
@[expose] def falsLit (ops : FieldOps α) (vs : List ℕ) (xs : List α) (l : Literal ℕ) : α :=
  if l.2 then ops.sub ops.one (xs.getD (vs.idxOf l.1) ops.zero)
  else ops.norm (xs.getD (vs.idxOf l.1) ops.zero)

/-- Clause evaluation over `ops`. -/
@[expose] def clause (ops : FieldOps α) (vs : List ℕ) (xs : List α) (c : Clause ℕ) : α :=
  ops.sub ops.one (ops.listProd (c.map (ops.falsLit vs xs)))

/-- Executable evaluation of the direct CNF arithmetization `cnfPoly` at `xs` using `ops`. -/
@[expose] def evalCNF (ops : FieldOps α) (φ : CNF ℕ) (xs : List α) : α :=
  ops.listProd (φ.map (ops.clause φ.distinctVars xs))

/-- State of the `m`-round sum-check loop: assigned prefix values, current claim, and whether
every check so far passed. -/
structure SumCheckState (α : Type) where
  /-- Normalized field values chosen in completed rounds. -/
  prefixVals : List α
  /-- Current claimed partial sum. -/
  claim : α
  /-- Whether all round checks so far passed. -/
  passed : Bool
  deriving DecidableEq, Repr

/-- Encoding of `SumCheckState α` as `encProd (encList encα) (encProd encα encBool)`: framed list
of `prefixVals`, framed `claim`, and unframed single-bit `passed`. -/
private enc_structure encState (α : Type) (encα : α ↪ List Bool) : SumCheckState α where
  prefixVals : (encList encα),
  claim : encα,
  passed : encBool

/-- One round of the sum-check verifier on challenge `z`, querying `oracle` at `0, …, D`. -/
@[expose] def sumCheckStep [DecidableEq α] (ops : FieldOps α) (φ : CNF ℕ)
    (oracle : List α → ℕ → α) (st : SumCheckState α) (z : α) : SumCheckState α :=
  if !st.passed then st
  else
    let D := φ.vars.length
    let ys := (List.range (D + 1)).map fun u => ops.norm (oracle st.prefixVals u)
    if ops.norm (ops.add (ys.getD 0 ops.zero) (ys.getD 1 ops.zero)) = ops.norm st.claim then
      let z' := ops.norm z
      ⟨st.prefixVals ++ [z'], ops.lagrangeEval D z' ys, true⟩
    else
      ⟨st.prefixVals, ops.zero, false⟩

/-- Run the `m`-round sum-check verifier over the challenge list `zs` and perform the final
evaluation check against `ops.evalCNF φ`. -/
@[expose] def verify [DecidableEq α] (ops : FieldOps α) (φ : CNF ℕ) (c₀ : α)
    (oracle : List α → ℕ → α) (zs : List α) : Bool :=
  let final := zs.foldl (ops.sumCheckStep φ oracle) ⟨[], ops.norm c₀, true⟩
  final.passed && decide (ops.norm final.claim = ops.norm (ops.evalCNF φ final.prefixVals))

/-- Any predicate satisfied by `ops.one` and every output of `ops.mul` holds on `ops.evalCNF`. -/
theorem evalCNF_closed (ops : FieldOps α) {P : α → Prop}
    (hone : P ops.one) (hmul : ∀ a b, P (ops.mul a b)) (φ : CNF ℕ) (xs : List α) :
    P (ops.evalCNF φ xs) :=
  foldl_closed hone hmul _

/-- Correctness of `FieldOps.evalCNF` into any commutative ring `R` via `RingLawful`. -/
theorem RingLawful.toRing_evalCNF {R : Type*} [CommRing R] {ops : FieldOps α} {toRing : α → R}
    (h : ops.RingLawful toRing) (φ : CNF ℕ) (xs : List α) :
    toRing (ops.evalCNF φ xs) =
      cnfPoly φ.distinctVars (fun i => toRing (xs.getD i ops.zero)) φ := by
  rw [evalCNF, h.map_listProd, cnfPoly, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp_apply, clause, h.toRing_sub, h.toRing_one, h.map_listProd,
    SumCheck.clausePoly, List.map_map]
  refine congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l _ => ?_))
  cases hl : l.2 <;> simp [falsLit, SumCheck.falsLitPoly, hl, h.toRing_norm, h.toRing_sub,
    h.toRing_one]

private theorem foldl_step_of_passed_false [DecidableEq α] (ops : FieldOps α) (φ : CNF ℕ)
    (oracle : List α → ℕ → α) (st : SumCheckState α) (h : st.passed = false) (zs : List α) :
    zs.foldl (ops.sumCheckStep φ oracle) st = st := by
  induction zs with
  | nil => rfl
  | cons _ _ ih =>
    simpa only [List.foldl_cons, sumCheckStep, h, Bool.not_false, ↓reduceIte] using ih

end Ops

namespace Lawful

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

private theorem foldl_step_complete [DecidableEq α] (h : ops.Lawful toField q) (φ : CNF ℕ)
    (hD : φ.vars.length < q) (oracle : List α → ℕ → α)
    (honest : ∀ r : List α, r.length < φ.numVars → (∀ a ∈ r, a ∈ Set.range ops.norm) →
      ∀ u ≤ φ.vars.length,
        toField (oracle r u) = partialSum φ ((r ++ [ops.node u]).map toField)) :
    ∀ (zs r : List α) (c : α), r.length + zs.length = φ.numVars →
      (∀ a ∈ r, a ∈ Set.range ops.norm) → toField c = partialSum φ (r.map toField) →
      let final := zs.foldl (ops.sumCheckStep φ oracle) ⟨r, c, true⟩
      final.passed = true ∧ final.prefixVals.length = φ.numVars ∧
        toField final.claim = partialSum φ (final.prefixVals.map toField) := by
  intro zs
  induction zs with
  | nil => exact fun r c hlen _ hc => ⟨rfl, by simpa using hlen, hc⟩
  | cons z zs ih =>
    intro r c hlen hr hc
    have hrm : r.length < φ.numVars := by
      simp only [List.length_cons] at hlen
      omega
    have hD1 : 1 ≤ φ.vars.length :=
      (Nat.succ_le_of_lt ((Nat.zero_le r.length).trans_lt hrm)).trans (CNF.numVars_le_length_vars φ)
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => ops.norm (oracle r u)
    have hys_get (u : ℕ) (hu : u ≤ D) :
        toField (ys.getD u ops.zero) =
          (partialSumPoly φ (r.map toField)).eval (toField (ops.node u)) := by
      have hult : u < ys.length := by
        simp only [ys, List.length_map, List.length_range]
        omega
      rw [List.getD_eq_getElem _ _ hult]
      simp only [ys, List.getElem_map, List.getElem_range, h.toRing_norm, honest r hrm hr u hu,
        eval_partialSumPoly, List.map_append, List.map_singleton]
    have hchk : ops.norm (ops.add (ys.getD 0 ops.zero) (ys.getD 1 ops.zero)) = ops.norm c :=
      (h.norm_eq_iff _ _).2 (by
        rw [h.toRing_add, hys_get 0 (Nat.zero_le D), hys_get 1 hD1, h.toField_node_zero,
          h.toField_node_one, eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm), hc])
    simp only [List.foldl_cons, sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, D, ys,
      hchk]
    have hlen' : (r ++ [ops.norm z]).length + zs.length = φ.numVars := by
      simp only [List.length_cons, List.length_nil, List.length_append] at hlen ⊢
      omega
    refine ih (r ++ [ops.norm z]) (ops.lagrangeEval D (ops.norm z) ys) hlen'
      (fun a ha => (List.mem_append.1 ha).elim (hr a) fun ha' =>
        List.mem_singleton.1 ha' ▸ ⟨z, rfl⟩) ?_
    have hdeg : (partialSumPoly φ (r.map toField)).degree < (Finset.range (D + 1)).card := by
      have := natDegree_partialSumPoly_le φ (r.map toField)
      nat_degree
    have hcongr : Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => toField (ops.node v))
          (fun u => toField (ys.getD u ops.zero)) =
        partialSumPoly φ (r.map toField) := by
      conv_rhs => rw [Lagrange.eq_interpolate (h.node_injOn_succ hD) hdeg]
      simp only [Lagrange.interpolate_apply]
      exact Finset.sum_congr rfl fun u hu => by
        rw [hys_get u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu))]
    rw [h.toField_lagrangeEval hD, hcongr, eval_partialSumPoly, List.map_append, List.map_singleton]

/-- **Completeness of represented-field sum-check**: against an oracle answering `partialSum` in
`F` on all normalized prefixes, `ops.verify` accepts every challenge list of length `φ.numVars`. -/
theorem verify_complete [DecidableEq α] (h : ops.Lawful toField q) (φ : CNF ℕ)
    (hD : φ.vars.length < q) (c₀ : α) (hc₀ : toField c₀ = (SharpSAT φ : F))
    (oracle : List α → ℕ → α)
    (honest : ∀ r : List α, r.length < φ.numVars → (∀ a ∈ r, a ∈ Set.range ops.norm) →
      ∀ u ≤ φ.vars.length,
        toField (oracle r u) = partialSum φ ((r ++ [ops.node u]).map toField))
    (zs : List α) (hzs : zs.length = φ.numVars) :
    ops.verify φ c₀ oracle zs = true := by
  obtain ⟨hpass, hlen, hclaim⟩ := h.foldl_step_complete φ hD oracle honest zs [] (ops.norm c₀)
    (by simp [hzs]) (by simp) (by rw [h.toRing_norm, hc₀, List.map_nil, partialSum_nil])
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, hpass, true_and, h.norm_eq_iff]
  rw [hclaim, partialSum_of_length_eq φ (by simp [hlen]), h.toRing_evalCNF]
  exact cnfPoly_congr fun v _ => by rw [← h.toRing_zero, List.getD_map]

private theorem mul_card_filter_node_mod_le [DecidableEq F] (h : ops.Lawful toField q)
    {W : ℕ} (hq : 0 < q) (hqW : q ≤ 2 ^ W) (a : F) :
    q * (Finset.univ.filter fun u : Fin W → Bool =>
      toField (ops.node (BitString.binaryValue (List.ofFn u) % q)) = a).card ≤ 2 * 2 ^ W := by
  have hcard : (Finset.univ.filter fun u : Fin W → Bool =>
      toField (ops.node (BitString.binaryValue (List.ofFn u) % q)) = a).card ≤ 2 ^ W / q + 1 := by
    rw [← Finset.card_range (2 ^ W / q + 1)]
    refine Finset.card_le_card_of_injOn (fun u => BitString.binaryValue (List.ofFn u) / q)
      (fun u _ => ?_) (fun u hu v hv huv => ?_)
    · have hlt : BitString.binaryValue (List.ofFn u) < 2 ^ W := by
        simpa only [List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
      exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)))
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hu hv
      have hmod : BitString.binaryValue (List.ofFn u) % q =
          BitString.binaryValue (List.ofFn v) % q :=
        h.node_injOn (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hq)))
          (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hq))) (hu.trans hv.symm)
      have heq : BitString.binaryValue (List.ofFn u) = BitString.binaryValue (List.ofFn v) := by
        rw [← Nat.div_add_mod (BitString.binaryValue (List.ofFn u)) q,
          ← Nat.div_add_mod (BitString.binaryValue (List.ofFn v)) q, show _ / q = _ / q from huv,
          hmod]
      exact List.ofFn_injective (BitString.binaryValue_injective_of_length_eq (by simp) heq)
  calc q * (Finset.univ.filter _).card ≤ q * (2 ^ W / q + 1) := Nat.mul_le_mul_left q hcard
    _ = 2 ^ W / q * q + q := by ring
    _ ≤ 2 ^ W + 2 ^ W := Nat.add_le_add (Nat.div_mul_le_self (2 ^ W) q) hqW
    _ = 2 * 2 ^ W := by ring

private theorem exists_bad_challenges_of_claim_ne [DecidableEq F] (h : ops.Lawful toField q)
    (φ : CNF ℕ) {W : ℕ} (hD : φ.vars.length < q) (hqW : q ≤ 2 ^ W)
    {r : List α} (hrm : r.length < φ.numVars)
    {c : α} (hc : toField c ≠ partialSum φ (r.map toField)) {ys : List α}
    (hchk : ops.norm (ops.add (ys.getD 0 ops.zero) (ys.getD 1 ops.zero)) = ops.norm c) :
    ∃ Bad : Finset F,
      q * (Finset.univ.filter fun u₀ : Fin W → Bool =>
          toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) ∈ Bad).card ≤
        2 * φ.vars.length * 2 ^ W ∧
      ∀ u₀ : Fin W → Bool,
        toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) ∉ Bad →
        let z' := ops.norm (ops.node (BitString.binaryValue (List.ofFn u₀) % q))
        toField (ops.lagrangeEval φ.vars.length z' ys) ≠
          partialSum φ ((r ++ [z']).map toField) := by
  set D := φ.vars.length
  have hD1 : 1 ≤ D :=
    (Nat.succ_le_of_lt ((Nat.zero_le r.length).trans_lt hrm)).trans (CNF.numVars_le_length_vars φ)
  have hinj := h.node_injOn_succ hD
  let Q : Polynomial F :=
    Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => toField (ops.node v))
      (fun u => toField (ys.getD u ops.zero))
  let S : Polynomial F := partialSumPoly φ (r.map toField)
  have hQ_at (u : ℕ) (hu : u < D + 1) :
      Q.eval (toField (ops.node u)) = toField (ys.getD u ops.zero) :=
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.2 hu)
  have hQS_ne : Q - S ≠ 0 := fun h0 => hc <| by
    have hsum : toField c = toField (ys.getD 0 ops.zero) + toField (ys.getD 1 ops.zero) := by
      rw [← h.toRing_add, ← h.norm_eq_iff]
      exact hchk.symm
    have h0' : Q.eval 0 = toField (ys.getD 0 ops.zero) :=
      h.toField_node_zero ▸ hQ_at 0 (Nat.succ_pos D)
    have h1' : Q.eval 1 = toField (ys.getD 1 ops.zero) :=
      h.toField_node_one ▸ hQ_at 1 (by omega)
    rw [hsum, ← h0', ← h1', sub_eq_zero.1 h0,
      eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm)]
  have hQdeg : Q.natDegree ≤ D := by
    have := Lagrange.degree_interpolate_lt (fun u => toField (ys.getD u ops.zero)) hinj
    nat_degree
  let Bad : Finset F := (Q - S).roots.toFinset
  have hBad_card : Bad.card ≤ D :=
    (Polynomial.card_roots_toFinset_le _).trans <|
      (Polynomial.natDegree_sub_le Q S).trans (max_le hQdeg (natDegree_partialSumPoly_le φ _))
  refine ⟨Bad, ?_, fun u₀ hnot heq => ?_⟩
  · have hsub : (Finset.univ.filter fun u₀ : Fin W → Bool =>
        toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) ∈ Bad) ⊆
        Bad.biUnion fun a => Finset.univ.filter fun u₀ : Fin W → Bool =>
          toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) = a := fun u₀ hu₀ =>
      Finset.mem_biUnion.2 ⟨_, (Finset.mem_filter.1 hu₀).2, by simp⟩
    calc q * (Finset.univ.filter _).card
        ≤ ∑ a ∈ Bad, q * (Finset.univ.filter fun u₀ : Fin W → Bool =>
            toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) = a).card := by
          rw [← Finset.mul_sum]
          exact Nat.mul_le_mul_left q ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ Bad.card * (2 * 2 ^ W) :=
          Finset.sum_le_card_nsmul _ _ _ fun a _ =>
            h.mul_card_filter_node_mod_le ((Nat.zero_le _).trans_lt hD) hqW a
      _ ≤ D * (2 * 2 ^ W) := Nat.mul_le_mul_right _ hBad_card
      _ = 2 * D * 2 ^ W := by ring
  · rw [h.toField_lagrangeEval hD, List.map_append, List.map_singleton, ← eval_partialSumPoly,
      h.toRing_norm] at heq
    refine hnot <| Multiset.mem_toFinset.2 <| (Polynomial.mem_roots hQS_ne).2 ?_
    rw [Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact heq

/-- Union-bound combination of bad and good first-round challenges in the sum-check induction. -/
private theorem sound_union_step {q W D k : ℕ} {isBad : (Fin W → Bool) → Prop}
    [DecidablePred isBad] {accPred : (Fin W → Bool) → (Fin k → Fin W → Bool) → Prop}
    [∀ u₀, DecidablePred (accPred u₀)]
    (hbad : q * (Finset.univ.filter isBad).card ≤ 2 * D * 2 ^ W)
    (hgood : ∀ u₀, ¬isBad u₀ →
      q * (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
        2 * k * D * (2 ^ W) ^ k) :
    q * ∑ u₀ : Fin W → Bool,
        (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * (k + 1) * D * (2 ^ W) ^ (k + 1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) isBad, mul_add]
  have hbad_sum : q * ∑ u₀ ∈ Finset.univ.filter isBad,
      (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * D * (2 ^ W) ^ (k + 1) := by
    have hsum_le : ∑ u₀ ∈ Finset.univ.filter isBad,
        (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
        (Finset.univ.filter isBad).card * (2 ^ W) ^ k :=
      Finset.sum_le_card_nsmul _ _ _ fun _ _ => (Finset.card_filter_le _ _).trans_eq (by simp)
    calc q * ∑ u₀ ∈ Finset.univ.filter isBad, _
        ≤ (q * (Finset.univ.filter isBad).card) * (2 ^ W) ^ k := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left q hsum_le
      _ ≤ (2 * D * 2 ^ W) * (2 ^ W) ^ k := Nat.mul_le_mul_right _ hbad
      _ = 2 * D * (2 ^ W) ^ (k + 1) := by
          rw [pow_succ]
          ring
  have hgood_sum : q * ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
      (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
      2 * k * D * (2 ^ W) ^ (k + 1) := by
    rw [Finset.mul_sum]
    calc ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
          q * (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card
        ≤ (Finset.univ.filter (fun u₀ => ¬isBad u₀)).card *
            (2 * k * D * (2 ^ W) ^ k) :=
          Finset.sum_le_card_nsmul _ _ _ fun u₀ hu₀ => hgood u₀ (Finset.mem_filter.1 hu₀).2
      _ ≤ 2 ^ W * (2 * k * D * (2 ^ W) ^ k) :=
          Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
      _ = 2 * k * D * (2 ^ W) ^ (k + 1) := by
          rw [pow_succ]
          ring
  exact (Nat.add_le_add hbad_sum hgood_sum).trans_eq (by ring)

private theorem sound_zero [DecidableEq α] (h : ops.Lawful toField q) (φ : CNF ℕ) {W : ℕ}
    (oracle : List α → ℕ → α) (r : List α) (c : α) (hlen : r.length + 0 = φ.numVars)
    (hc : toField c ≠ partialSum φ (r.map toField)) :
    q * (Finset.univ.filter fun u : Fin 0 → Fin W → Bool =>
      let zs := List.ofFn fun j : Fin 0 => ops.node (BitString.binaryValue (List.ofFn (u j)) % q)
      let final := zs.foldl (ops.sumCheckStep φ oracle) ⟨r, c, true⟩
      (final.passed &&
        decide (ops.norm final.claim = ops.norm (ops.evalCNF φ final.prefixVals))) = true).card ≤
      2 * 0 * φ.vars.length * (2 ^ W) ^ 0 := by
  have hne : ops.norm c ≠ ops.norm (ops.evalCNF φ r) := fun heq => hc <| by
    rw [partialSum_of_length_eq φ (by simpa [List.length_map] using hlen),
      (h.norm_eq_iff _ _).1 heq, h.toRing_evalCNF]
    exact cnfPoly_congr fun v _ => by rw [← h.toRing_zero, List.getD_map]
  rw [Finset.filter_false_of_mem fun u _ => by simp [hne], Finset.card_empty, mul_zero]
  exact Nat.zero_le _

private theorem sound_aux [DecidableEq α] (h : ops.Lawful toField q) (φ : CNF ℕ) {W : ℕ}
    (hD : φ.vars.length < q) (hqW : q ≤ 2 ^ W) (oracle : List α → ℕ → α) :
    ∀ (k : ℕ) (r : List α) (c : α), r.length + k = φ.numVars →
      toField c ≠ partialSum φ (r.map toField) →
      q * (Finset.univ.filter fun u : Fin k → Fin W → Bool =>
        let zs := List.ofFn fun j : Fin k => ops.node (BitString.binaryValue (List.ofFn (u j)) % q)
        let final := zs.foldl (ops.sumCheckStep φ oracle) ⟨r, c, true⟩
        (final.passed &&
          decide (ops.norm final.claim = ops.norm (ops.evalCNF φ final.prefixVals))) = true).card ≤
        2 * k * φ.vars.length * (2 ^ W) ^ k := by
  intro k
  induction k with
  | zero => exact h.sound_zero φ oracle
  | succ k ih =>
    intro r c hlen hc
    have hrm : r.length < φ.numVars := by omega
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => ops.norm (oracle r u)
    by_cases hchk : ops.norm (ops.add (ys.getD 0 ops.zero) (ys.getD 1 ops.zero)) = ops.norm c
    · let : DecidableEq F := Classical.decEq F
      obtain ⟨Bad, hbad_u0, hgood_ne⟩ :=
        h.exists_bad_challenges_of_claim_ne φ hD hqW hrm hc hchk
      let accPred (u₀ : Fin W → Bool) (u' : Fin k → Fin W → Bool) : Prop :=
        let z' := ops.norm (ops.node (BitString.binaryValue (List.ofFn u₀) % q))
        let zs := List.ofFn fun j : Fin k => ops.node (BitString.binaryValue (List.ofFn (u' j)) % q)
        let final := zs.foldl (ops.sumCheckStep φ oracle)
          ⟨r ++ [z'], ops.lagrangeEval D z' ys, true⟩
        (final.passed &&
          decide (ops.norm final.claim = ops.norm (ops.evalCNF φ final.prefixVals))) = true
      have hsplit : (Finset.univ.filter fun u : Fin (k + 1) → Fin W → Bool =>
          let zs := List.ofFn fun j : Fin (k + 1) =>
            ops.node (BitString.binaryValue (List.ofFn (u j)) % q)
          let final := zs.foldl (ops.sumCheckStep φ oracle) ⟨r, c, true⟩
          (final.passed && decide (ops.norm final.claim =
            ops.norm (ops.evalCNF φ final.prefixVals))) = true).card =
          ∑ u₀ : Fin W → Bool, (Finset.univ.filter fun u' : Fin k → Fin W → Bool =>
            accPred u₀ u').card := by
        simp_rw [Finset.card_filter]
        rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin W → Bool).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₀ _ => Finset.sum_congr rfl fun u' _ => ?_
        simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
          List.foldl_cons, sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, D, ys, hchk,
          accPred]
      have hlen' (z' : α) : (r ++ [z']).length + k = φ.numVars := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [hsplit]
      exact sound_union_step (D := D)
        (isBad := fun u₀ => toField (ops.node (BitString.binaryValue (List.ofFn u₀) % q)) ∈ Bad)
        hbad_u0 fun u₀ hu₀ => ih _ _ (hlen' _) (hgood_ne u₀ hu₀)
    · rw [Finset.filter_false_of_mem fun u _ => ?_, Finset.card_empty, mul_zero]
      · exact Nat.zero_le _
      · dsimp only
        rw [List.ofFn_succ, List.foldl_cons, show ops.sumCheckStep φ oracle ⟨r, c, true⟩
            (ops.node (BitString.binaryValue (List.ofFn (u 0)) % q)) = ⟨r, ops.zero, false⟩ by
          simp only [sumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, D, ys, hchk],
          foldl_step_of_passed_false _ _ _ _ rfl]
        simp

/-- **Soundness of represented-field sum-check**: if `φ.vars.length < q ≤ 2 ^ W` and
`toField c₀ ≠ SharpSAT φ`, then against every stateless oracle `oracle`, at most a
`2 * m * D / q` fraction of `(m * W)`-bit challenge strings are accepted. -/
theorem verify_sound [DecidableEq α] (h : ops.Lawful toField q) (φ : CNF ℕ) {W : ℕ}
    (hD : φ.vars.length < q) (hqW : q ≤ 2 ^ W) (c₀ : α) (hc₀ : toField c₀ ≠ (SharpSAT φ : F))
    (oracle : List α → ℕ → α) :
    q * (Finset.univ.filter fun v : Fin (φ.numVars * W) → Bool =>
      ops.verify φ c₀ oracle
        ((BitString.listRows φ.numVars W (List.ofFn v)).map fun row =>
          ops.node (BitString.binaryValue row % q)) = true).card ≤
      2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * W) := by
  have hmain := h.sound_aux φ hD hqW oracle φ.numVars [] (ops.norm c₀) (by simp)
    (by
      rw [h.toRing_norm, List.map_nil, partialSum_nil]
      exact hc₀)
  rw [← pow_mul, Nat.mul_comm W] at hmain
  refine (Nat.mul_le_mul_left q ?_).trans hmain
  refine le_of_eq (Finset.card_equiv BitString.blocksEquiv fun v => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, verify,
    BitString.listRows_eq_ofFn, BitString.ofList_ofFn, List.map_ofFn]
  rfl

end Lawful

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
  {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn listProd zero one norm add sub lagrangeEval
  encState_mk_polyTime encState_prefixVals_polyTime encState_claim_polyTime encState_passed_polyTime

/-- Compositional polynomial-time certificate for `FieldOps.evalCNF`. -/
theorem evalCNF (h : IsPolyTime ops encπ encα) {s : γ → π} {φ : γ → CNF ℕ} {xs : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hxs : ComputableInPolyTime xs encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).evalCNF (φ x) (xs x)) encIn encα := by
  have hφ' : ComputableInPolyTime φ encIn (encList (encList (encProd encNat encBool))) := hφ
  polytime [FieldOps.evalCNF, FieldOps.clause, FieldOps.falsLit]

attribute [local fun_prop] evalCNF

private lemma step [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {φ : γ → CNF ℕ} {oracle : γ → List α → ℕ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (horacle : ComputableInPolyTime (fun q : (γ × List α) × ℕ => oracle q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encα)) encUnary) encα) :
    ComputableInPolyTime
      (fun q : (γ × SumCheckState α) × α =>
        (ops (s q.1.1)).sumCheckStep (φ q.1.1) (oracle q.1.1) q.1.2 q.2)
      (encProd (encProd encIn (encState α encα)) encα) (encState α encα) := by
  unfold FieldOps.sumCheckStep
  exact ite' (by polytime) (by polytime) (ite_decide (by polytime)
    (encState_mk_polyTime α encα (by polytime)
      (h.lagrangeEval (by polytime) (by polytime) (by polytime) (by polytime)) (const true))
    (by polytime))

/-- Compositional polynomial-time certificate for `FieldOps.verify`. -/
theorem verify [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {φ : γ → CNF ℕ} {c₀ : γ → α} {zs : γ → List α} {oracle : γ → List α → ℕ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hc₀ : ComputableInPolyTime c₀ encIn encα)
    (hzs : ComputableInPolyTime zs encIn (encList encα))
    (horacle : ComputableInPolyTime (fun q : (γ × List α) × ℕ => oracle q.1.1 q.1.2 q.2)
      (encProd (encProd encIn (encList encα)) encUnary) encα) :
    ComputableInPolyTime (fun x => (ops (s x)).verify (φ x) (c₀ x) (oracle x) (zs x))
      encIn encBool := by
  obtain ⟨B, hB, hnorm_le, hadd_le, _, _⟩ := h.elemBound
  let B' (x : γ) : ℕ := B (s x) + (encα (ops (s x)).zero).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    (hB.comp hs.polyBounded_length).add (h.zero_pt.comp hs).polyBounded_length
  have hfold : ComputableInPolyTime
      (fun x => (zs x).foldl ((ops (s x)).sumCheckStep (φ x) (oracle x))
        ⟨[], (ops (s x)).norm (c₀ x), true⟩)
      encIn (encState α encα) := by
    refine foldlWithInput_of_bounded_growth (encA := encα) (encL := encList encα)
      (by polytime) ⟨hzs, h.step hs hφ horacle, inferInstance, inferInstance⟩
      (growth := fun x => 6 * B' x + 12) ⟨by growth_poly, fun x st z _ => ?_⟩
    unfold FieldOps.sumCheckStep
    dsimp only
    split_ifs
    · omega
    · have hz_le : (encα ((ops (s x)).norm z)).length ≤ B' x :=
        (hnorm_le (s x) z).trans (Nat.le_add_right _ _)
      have hlag_le : (encα ((ops (s x)).lagrangeEval (φ x).vars.length ((ops (s x)).norm z)
          ((List.range ((φ x).vars.length + 1)).map fun u =>
            (ops (s x)).norm (oracle x st.prefixVals u)))).length ≤ B' x :=
        (ops (s x)).lagrangeEval_closed (P := fun a => (encα a).length ≤ B' x)
          (Nat.le_add_left _ _) (fun a b => (hadd_le (s x) a b).trans (Nat.le_add_right _ _)) _ _ _
      enc_len [encState_apply, encStateFields, encList_append]
    · have hzero_le : (encα (ops (s x)).zero).length ≤ B' x := Nat.le_add_left _ _
      enc_len [encState_apply, encStateFields]
  polytime [FieldOps.verify]

end IsPolyTime

end Cslib.FieldOps

/-! ### Fixed-prime `ZMod p` instantiation -/

namespace Cslib.Complexity.SumCheck

open Cslib.Logic.PL Finset Polynomial Turing.MultiTapeTM

/-- Executable modular evaluation of the direct CNF arithmetization `cnfPoly` at `xs`. -/
@[expose] def evalMod (p : ℕ) (φ : CNF ℕ) (xs : List ℕ) : ℕ :=
  (FieldOps.zmodOps p).evalCNF φ xs

/-- Executable Lagrange interpolation of `(0, ys[0]), …, (D, ys[D])` evaluated at `z` modulo
`max p 1`. -/
@[expose] def lagrangeEvalMod (p D z : ℕ) (ys : List ℕ) : ℕ :=
  (FieldOps.zmodOps p).lagrangeEval D z ys

/-- Run the `m`-round sum-check verifier over the challenge list `zs` and perform the final
evaluation check against `evalMod p φ`. -/
@[expose] def sumCheckVerify (φ : CNF ℕ) (p c₀ : ℕ) (oracle : List ℕ → ℕ → ℕ)
    (zs : List ℕ) : Bool :=
  (FieldOps.zmodOps p).verify φ c₀ oracle zs

/-- `evalMod p φ xs < p` whenever `0 < p`. -/
theorem evalMod_lt {p : ℕ} (hp : 0 < p) (φ : CNF ℕ) (xs : List ℕ) : evalMod p φ xs < p :=
  (FieldOps.zmodOps p).evalCNF_closed (P := (· < p))
    (by simpa [FieldOps.zmodOps, Nat.sub_add_cancel hp] using Nat.mod_lt 1 hp)
    (fun a b => by simpa [FieldOps.zmodOps, Nat.sub_add_cancel hp] using Nat.mod_lt (a * b) hp) φ xs

/-- `lagrangeEvalMod p D z ys < p` whenever `0 < p`. -/
theorem lagrangeEvalMod_lt {p : ℕ} (hp : 0 < p) (D z : ℕ) (ys : List ℕ) :
    lagrangeEvalMod p D z ys < p :=
  (FieldOps.zmodOps p).lagrangeEval_closed (P := (· < p)) hp
    (fun a b => by simpa [FieldOps.zmodOps, Nat.sub_add_cancel hp] using Nat.mod_lt (a + b) hp)
    D z ys

/-- Casting `evalMod p φ xs` into `ZMod p` equals `cnfPoly`. -/
theorem natCast_evalMod {p : ℕ} [NeZero p] (φ : CNF ℕ) (xs : List ℕ) :
    ((evalMod p φ xs : ℕ) : ZMod p) =
      cnfPoly φ.distinctVars (fun i => (xs.getD i 0 : ZMod p)) φ :=
  FieldOps.zmodOps_ringLawful.toRing_evalCNF φ xs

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

/-- Casting `lagrangeEvalMod p D z ys` into `ZMod p` equals evaluating `Lagrange.interpolate`
on `0, …, D`. -/
theorem natCast_lagrangeEvalMod {p D : ℕ} [Fact p.Prime] (hD : D < p) (z : ℕ) (ys : List ℕ) :
    ((lagrangeEvalMod p D z ys : ℕ) : ZMod p) =
      (Lagrange.interpolate (Finset.range (D + 1)) (fun v : ℕ => (v : ZMod p))
        (fun u => (ys.getD u 0 : ZMod p))).eval (z : ZMod p) :=
  (FieldOps.zmodOps_lawful (p := p)).toField_lagrangeEval hD z ys

/-- Modular CNF evaluation `evalMod` is polynomial-time with `p` and `xs` in unary. -/
@[fun_prop]
theorem computableInPolyTime_evalMod {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {φ : γ → CNF ℕ} {xs : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hxs : ComputableInPolyTime xs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => evalMod (p x) (φ x) (xs x)) encIn encUnary :=
  FieldOps.zmodOps_isPolyTime.evalCNF hp hφ hxs

/-- Modular Lagrange evaluation `lagrangeEvalMod` is polynomial-time in unary inputs. -/
@[fun_prop]
theorem computableInPolyTime_lagrangeEvalMod {γ : Type} {encIn : γ ↪ List Bool}
    {p D z : γ → ℕ} {ys : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hz : ComputableInPolyTime z encIn encUnary)
    (hys : ComputableInPolyTime ys encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => lagrangeEvalMod (p x) (D x) (z x) (ys x)) encIn encUnary :=
  FieldOps.zmodOps_isPolyTime.lagrangeEval hp hD hz hys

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
      encIn encBool :=
  FieldOps.zmodOps_isPolyTime.verify hp hφ hc₀ hzs horacle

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
  exact (FieldOps.zmodOps_lawful (p := p)).verify_complete φ hD c₀ hc₀ oracle
    (fun r hr hnorm => honest r hr fun a ha => by
      obtain ⟨x, rfl⟩ := hnorm a ha
      simpa [FieldOps.zmodOps, Nat.sub_add_cancel hp.pos] using Nat.mod_lt x hp.pos) zs hzs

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
      2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * W) :=
  (FieldOps.zmodOps_lawful (p := p)).verify_sound φ hD hpW c₀ hc₀ oracle

end Cslib.Complexity.SumCheck
