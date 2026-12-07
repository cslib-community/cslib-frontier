/-
Copyright (c) 2026 Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp
public import CslibFrontier.Computability.Complexity.Classes.ModP
public import CslibFrontier.Computability.Complexity.Classes.ModP.Time
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Complexity.Problems.CountingSAT
public import CslibFrontier.Foundations.Data.BitString.List.Rows
public import CslibFrontier.Foundations.Data.BitString.WordCount
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.ModP.Composite
import CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import CslibFrontier.Computability.Complexity.Classes.SharpP.Combinators
import CslibFrontier.Computability.Complexity.Classes.SharpP.Machine
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Toda.Hierarchy
import CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LFKN sum-check collapses for `ModP p`, `ParityP`, `PH`, and `ModEXP` / `ParityEXP`

This module formalizes the non-relativizing Lund–Fortnow–Karloff–Nisan (LFKN) sum-check collapse
for modular counting classes over finite extension fields `𝔽_{p^w} = 𝔽_p[X] / (g(X))`
[LundFortnowKarloffNisan1992, Section 3], [BabaiFortnowNisanWigderson1993, Section 4],
[Toda1991, Section 2], [BeigelGill1992, Theorem 32]:

1. **Extension-field LFKN sum-check over `𝔽_{p^w}` for every prime `p`**:
   for a CNF formula `φ` with `m = φ.numVars` variables and `D = φ.vars.length` literal
   occurrences, choose `w = ⌈log_p (16 (m + 1) (D + 1) + 2)⌉` so that `p ^ w > 16 (m + 1) (D + 1)`
   while `p ^ w = O_p(n ^ 2)` stays polynomially bounded in unary. Using an explicit monic
   irreducible polynomial `g ∈ (ZMod p)[X]` of degree `w` found by bounded trial division over
   `[0, p ^ w)`, every element of `AdjoinRoot g ≅ 𝔽_{p^w}` is represented by its `w` coordinates
   in the power basis `1, α, …, α ^ (w - 1)`. Because addition in `𝔽_{p^w}` is coordinatewise
   modulo `p`, each coordinate of the direct CNF partial sum `ModSumCheck.partialSum φ r` is the
   residue modulo `p` of a `#P` sum (`honestCoordSum`). Under `ModP p ⊆ P/poly`, the residue
   decision predicate lies in `P/poly`, allowing Merlin to supply polynomial advice encoding the
   prover circuits while Arthur runs the `m`-round sum-check protocol with perfect completeness
   `1` and soundness error at most `2 m D / p ^ w ≤ 1 / 8`.
2. **Modular counting collapses for all moduli `k : ℕ`**:
   * `Cslib.Complexity.union_mem_MA`: `MA` is closed under finite union.
   * `Cslib.Complexity.ModP_subset_MA_of_ModP_subset_PPolyOn`: for every modulus `k : ℕ` (prime,
     prime-power, or composite via Hertrampf's prime-factorization union decomposition
     `mem_ModP_iff_primeFactors` [BeigelGill1992, Theorem 32]), `ModP k ⊆ P/poly → ModP k ⊆ MA`
     for every instance encoding.
   * `Cslib.Complexity.ModSAT_mem_MA_of_ModP_subset_PPolyOn`: `ModP k ⊆ P/poly → ModSAT k ∈ MA`.
   * `Cslib.Complexity.ParityP_subset_MA_of_ParityP_subset_PPolyOn`: `k = 2` specialization
     (`⊕P ⊆ P/poly → ⊕P ⊆ MA`).
3. **Toda + LFKN collapse of `PH` to `MA`**:
   * `Cslib.Complexity.PH_eq_MA_of_ParityP_subset_PPolyOn`: combining Toda's `PH ⊆ BP·⊕P` at
     error `1 / 8` (`Toda.exists_isRandomParityRep_alternation`, [Toda1991, Section 2]) with the
     length-uniform prover advice for `ParitySAT` collapses `PH = MA` under `⊕P ⊆ P/poly`.
4. **Exponential modular counting classes and padding**:
   * `Cslib.Complexity.ModEXP`, `Cslib.Complexity.ParityEXP`,
     `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModP_subset_MA`,
     `Cslib.Complexity.ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn`,
     `Cslib.Complexity.ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn` (reusing the shared
     exponential `MA` unpadding `ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA` in
     `CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Exp`).

## References

* [R. Beigel, J. Gill, *Counting classes: thresholds, parity, mods, and fewness*][BeigelGill1992]
* [C. Lund, L. Fortnow, H. Karloff, N. Nisan, *Algebraic methods for interactive proof
  systems*][LundFortnowKarloffNisan1992]
* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [S. Toda, *PP is as hard as the polynomial-time hierarchy*][Toda1991]
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean Cslib.Logic.PL Finset Polynomial Turing.MultiTapeTM

/-! ### 1. Executable Base-`p` Digits and Quotient-Ring Arithmetic in `(ZMod p)[X] / (g)` -/

namespace ModSumCheck

/-- Fixed-length `w` base-`p` little-endian digit expansion of `c`. -/
@[expose] def basePDigits (p w c : ℕ) : List ℕ :=
  ((List.range w).foldl (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, [])).2

/-- Minimal base-`p` digit list of `c` (up to `steps` digits), stopping once the quotient hits `0`.
-/
private def digitsP (p steps c : ℕ) : List ℕ :=
  ((List.range steps).foldl (fun (st : ℕ × List ℕ) _ =>
    if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p])) (c, [])).2

private theorem basePDigits_foldl (p w : ℕ) :
    ∀ (c : ℕ) (acc : List ℕ),
      (List.range w).foldl (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, acc) =
        (c / p ^ w, acc ++ basePDigits p w c) := by
  induction w with
  | zero =>
    intro c acc
    simp [basePDigits]
  | succ w ih =>
    intro c acc
    have h1 : (List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, acc) =
        (c / p ^ (w + 1), (acc ++ [c % p]) ++ basePDigits p w (c / p)) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      change (List.range w).foldl _ (c / p, acc ++ [c % p]) = _
      rw [ih (c / p) (acc ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
    have h0 : (List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, []) =
        (c / p ^ (w + 1), ([] ++ [c % p]) ++ basePDigits p w (c / p)) := by
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      change (List.range w).foldl _ (c / p, [] ++ [c % p]) = _
      rw [ih (c / p) ([] ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
    have hbase : basePDigits p (w + 1) c = (c % p) :: basePDigits p w (c / p) := by
      change ((List.range (w + 1)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c, [])).2 = _
      rw [h0]
      rfl
    rw [h1, hbase]
    simp [List.append_assoc]

private theorem basePDigits_zero (p c : ℕ) : basePDigits p 0 c = [] := rfl

private theorem basePDigits_succ (p w c : ℕ) :
    basePDigits p (w + 1) c = (c % p) :: basePDigits p w (c / p) := by
  have h := basePDigits_foldl p (w + 1) c []
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map, basePDigits_foldl] at h
  have h2 := congrArg Prod.snd h
  simpa only [List.nil_append, List.singleton_append] using h2.symm

private theorem length_basePDigits (p w c : ℕ) : (basePDigits p w c).length = w := by
  induction w generalizing c with
  | zero => rfl
  | succ w ih => simp [basePDigits_succ, ih]

private theorem mem_basePDigits_lt {p : ℕ} (hp : 0 < p) (w c : ℕ) :
    ∀ a ∈ basePDigits p w c, a < p := by
  induction w generalizing c with
  | zero => simp [basePDigits_zero]
  | succ w ih =>
    intro a ha
    rw [basePDigits_succ, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact Nat.mod_lt c hp
    · exact ih (c / p) a ha

private theorem basePDigits_zero_val (p w : ℕ) :
    basePDigits p w 0 = List.replicate w 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [basePDigits_succ, Nat.zero_mod, Nat.zero_div, ih, List.replicate_succ]

private theorem basePDigits_one_val {p w : ℕ} (hp : 1 < p) (hw : 1 ≤ w) :
    basePDigits p w 1 = 1 :: List.replicate (w - 1) 0 := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [basePDigits_succ, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp, basePDigits_zero_val]
  simp

private theorem evalCoeffList_lt_pow {p : ℕ} (ds : List ℕ) (hds : ∀ a ∈ ds, a < p) :
    Polynomial.evalCoeffList p ds < p ^ ds.length := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have ha : a < p := hds a (by simp)
    have hih : Polynomial.evalCoeffList p ds < p ^ ds.length :=
      ih fun b hb => hds b (by simp [hb])
    rw [Polynomial.evalCoeffList_cons, List.length_cons, pow_succ']
    have hmul : p * (Polynomial.evalCoeffList p ds + 1) ≤ p * p ^ ds.length :=
      Nat.mul_le_mul_left p hih
    nlinarith

private theorem evalCoeffList_basePDigits {p : ℕ} (hp : 0 < p) :
    ∀ (w c : ℕ), c < p ^ w → Polynomial.evalCoeffList p (basePDigits p w c) = c := by
  intro w
  induction w with
  | zero =>
    intro c hc
    simp only [pow_zero] at hc
    rw [basePDigits_zero, Polynomial.evalCoeffList_nil]
    omega
  | succ w ih =>
    intro c hc
    rw [basePDigits_succ, Polynomial.evalCoeffList_cons]
    have hdiv : c / p < p ^ w := by
      rw [Nat.div_lt_iff_lt_mul hp]
      simpa only [pow_succ, mul_comm] using hc
    rw [ih (c / p) hdiv]
    exact Nat.mod_add_div c p

private theorem basePDigits_evalCoeffList {p : ℕ} (hp : 0 < p) (ds : List ℕ)
    (hds : ∀ a ∈ ds, a < p) :
    basePDigits p ds.length (Polynomial.evalCoeffList p ds) = ds := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have ha : a < p := hds a (by simp)
    have htl : ∀ b ∈ ds, b < p := fun b hb => hds b (by simp [hb])
    rw [List.length_cons, basePDigits_succ, Polynomial.evalCoeffList_cons,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha, zero_add, ih htl]

private theorem digitsP_foldl_zero (p steps : ℕ) (acc : List ℕ) :
    (List.range steps).foldl
      (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
      (0, acc) = (0, acc) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
    simpa only [↓reduceIte] using ih

private theorem digitsP_foldl (p steps : ℕ) :
    ∀ (c : ℕ) (acc : List ℕ),
      (List.range steps).foldl
        (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
        (c, acc) = (c / p ^ steps, acc ++ digitsP p steps c) := by
  induction steps with
  | zero =>
    intro c acc
    simp [digitsP]
  | succ steps ih =>
    intro c acc
    by_cases hc : c = 0
    · subst hc
      have h0 : digitsP p (steps + 1) 0 = [] := by
        unfold digitsP
        rw [digitsP_foldl_zero]
      rw [digitsP_foldl_zero, h0, List.append_nil, Nat.zero_div]
    · have h1 : (List.range (steps + 1)).foldl
          (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
          (c, acc) =
          (c / p ^ (steps + 1), (acc ++ [c % p]) ++ digitsP p steps (c / p)) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        change (List.range steps).foldl _ (if c = 0 then (c, acc) else (c / p, acc ++ [c % p])) = _
        simp only [hc, ↓reduceIte]
        rw [ih (c / p) (acc ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
      have h0 : (List.range (steps + 1)).foldl
          (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
          (c, []) =
          (c / p ^ (steps + 1), ([] ++ [c % p]) ++ digitsP p steps (c / p)) := by
        rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
        change (List.range steps).foldl _ (if c = 0 then (c, []) else (c / p, [] ++ [c % p])) = _
        simp only [hc, ↓reduceIte]
        rw [ih (c / p) ([] ++ [c % p]), Nat.div_div_eq_div_mul, ← pow_succ']
      have hdig : digitsP p (steps + 1) c = (c % p) :: digitsP p steps (c / p) := by
        change ((List.range (steps + 1)).foldl
          (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
          (c, [])).2 = _
        rw [h0]
        rfl
      rw [h1, hdig]
      simp [List.append_assoc]

private theorem digitsP_succ_of_ne_zero {p steps c : ℕ} (hc : c ≠ 0) :
    digitsP p (steps + 1) c = (c % p) :: digitsP p steps (c / p) := by
  have h := digitsP_foldl p (steps + 1) c []
  rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map] at h
  simp only [hc, ↓reduceIte, digitsP_foldl, List.nil_append, List.singleton_append] at h
  exact (congrArg Prod.snd h).symm

private theorem digitsP_zero_val (p steps : ℕ) : digitsP p steps 0 = [] := by
  unfold digitsP
  rw [digitsP_foldl_zero]

private theorem evalCoeffList_append_one_pos {p : ℕ} (hp : 0 < p) (d : List ℕ) :
    0 < Polynomial.evalCoeffList p (d ++ [1]) := by
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [List.cons_append, Polynomial.evalCoeffList_cons]
    have : 0 < p * Polynomial.evalCoeffList p (d ++ [1]) := Nat.mul_pos hp ih
    omega

private theorem digitsP_evalCoeffList_append_one {p : ℕ} (hp : 1 < p) :
    ∀ (d : List ℕ) (w : ℕ), d.length + 1 ≤ w → (∀ a ∈ d, a < p) →
      digitsP p w (Polynomial.evalCoeffList p (d ++ [1])) = d ++ [1] := by
  intro d
  induction d with
  | nil =>
    intro w hw _
    obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le' hw
    change digitsP p (w' + 1) 1 = [1]
    rw [digitsP_succ_of_ne_zero one_ne_zero, Nat.mod_eq_of_lt hp, Nat.div_eq_of_lt hp,
      digitsP_zero_val]
  | cons a d ih =>
    intro w hw hds
    have ha : a < p := hds a (by simp)
    have htl : ∀ b ∈ d, b < p := fun b hb => hds b (by simp [hb])
    obtain ⟨w', rfl⟩ :=
      Nat.exists_eq_add_of_le' (by simp only [List.length_cons] at hw; omega : 1 ≤ w)
    have hpos : Polynomial.evalCoeffList p ((a :: d) ++ [1]) ≠ 0 :=
      (evalCoeffList_append_one_pos (by omega) (a :: d)).ne'
    rw [digitsP_succ_of_ne_zero hpos, List.cons_append, Polynomial.evalCoeffList_cons,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ (by omega : 0 < p), Nat.div_eq_of_lt ha, zero_add]
    congr 1
    exact ih w' (by simp only [List.length_cons] at hw; omega) htl

/-- Polynomial `∑_{i < ds.length} (ds[i] : ZMod p) X^i`. -/
private noncomputable def polyOfList (p : ℕ) (ds : List ℕ) : Polynomial (ZMod p) :=
  ∑ i : Fin ds.length, Polynomial.C ((ds[i] : ℕ) : ZMod p) * Polynomial.X ^ (i : ℕ)

/-- Monic polynomial `X^{g.length} + polyOfList p g`. -/
noncomputable def monicPoly (p : ℕ) (g : List ℕ) : Polynomial (ZMod p) :=
  Polynomial.X ^ g.length + polyOfList p g

private theorem polyOfList_nil (p : ℕ) : polyOfList p [] = 0 := by
  simp [polyOfList]

private theorem polyOfList_cons (p a : ℕ) (ds : List ℕ) :
    polyOfList p (a :: ds) = Polynomial.C (a : ZMod p) + Polynomial.X * polyOfList p ds := by
  unfold polyOfList
  change ∑ i : Fin (ds.length + 1),
      Polynomial.C (((a :: ds)[i] : ℕ) : ZMod p) * Polynomial.X ^ (i : ℕ) = _
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, pow_zero, mul_one,
    Fin.val_succ, List.getElem_cons_succ, pow_succ']
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private theorem polyOfList_append_singleton (p : ℕ) (ds : List ℕ) (a : ℕ) :
    polyOfList p (ds ++ [a]) =
      polyOfList p ds + Polynomial.C (a : ZMod p) * Polynomial.X ^ ds.length := by
  induction ds with
  | nil => simp [polyOfList_cons, polyOfList_nil]
  | cons b ds ih =>
    rw [List.cons_append, polyOfList_cons, polyOfList_cons, ih, List.length_cons, pow_succ']
    ring

private theorem polyOfList_append_one (p : ℕ) (g : List ℕ) :
    polyOfList p (g ++ [1]) = monicPoly p g := by
  rw [polyOfList_append_singleton, Nat.cast_one, map_one, one_mul, monicPoly, add_comm]

private theorem coeff_polyOfList (p : ℕ) (ds : List ℕ) (i : ℕ) :
    (polyOfList p ds).coeff i = ((ds.getD i 0 : ℕ) : ZMod p) := by
  induction ds generalizing i with
  | nil => simp [polyOfList_nil]
  | cons a ds ih =>
    cases i with
    | zero => simp [polyOfList_cons]
    | succ i => simp [polyOfList_cons, ih]

private theorem degree_polyOfList_lt_of_le {p : ℕ} {ds : List ℕ} {w : ℕ}
    (hlen : ds.length ≤ w) :
    (polyOfList p ds).degree < (w : WithBot ℕ) := by
  refine (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
  rw [coeff_polyOfList, List.getD_eq_default _ _ (by omega), Nat.cast_zero]

private theorem monic_monicPoly (p : ℕ) (g : List ℕ) : (monicPoly p g).Monic := by
  unfold monicPoly
  refine Polynomial.monic_X_pow_add ?_
  exact degree_polyOfList_lt_of_le le_rfl

private theorem natDegree_monicPoly {p : ℕ} [Fact p.Prime] (g : List ℕ) :
    (monicPoly p g).natDegree = g.length := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial p
  unfold monicPoly
  have hdeg : (polyOfList p g).degree < (Polynomial.X ^ g.length : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_polyOfList_lt_of_le le_rfl
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]

/-- Normalize a coefficient vector to length `w` modulo `p`. -/
private def extNorm (p w : ℕ) (a : List ℕ) : List ℕ :=
  (List.range w).map fun i => a.getD i 0 % p

/-- Canonical projection of a coefficient list `a` (normalized to degree `< g.length`) into
`AdjoinRoot (monicPoly p g)`. -/
noncomputable def mkElem (p : ℕ) (g a : List ℕ) : AdjoinRoot (monicPoly p g) :=
  AdjoinRoot.mk (monicPoly p g) (polyOfList p (extNorm p g.length a))

/-- The multiplicative identity `[1 % p, 0, …, 0]` of length `w`. -/
private def extOne (p w : ℕ) : List ℕ :=
  (List.range w).map fun i => if i = 0 then 1 % p else 0

/-- Constant `c % p` embedded into `(ZMod p)[X] / (g)` of degree `w`. -/
private def extConst (p w c : ℕ) : List ℕ :=
  (List.range w).map fun i => if i = 0 then c % p else 0

/-- Coordinatewise addition modulo `p` of length `w`. -/
private def extAdd (p w : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range w).map fun i => (a.getD i 0 + b.getD i 0) % p

/-- Coordinatewise subtraction modulo `p` of length `w`. -/
private def extSub (p w : ℕ) (a b : List ℕ) : List ℕ :=
  (List.range w).map fun i => (a.getD i 0 % p + (p - b.getD i 0 % p)) % p

/-- Multiply a degree-`< d.length` vector `r` by `X` modulo `monicPoly p d`. -/
private def mulXModP (p : ℕ) (d r : List ℕ) : List ℕ :=
  let k := d.length
  let top := r.getD (k - 1) 0
  (List.range k).map fun i =>
    let shifted := if i = 0 then 0 else r.getD (i - 1) 0
    (shifted % p + (p - (top * d.getD i 0) % p)) % p

/-- Remainder of polynomial `a` modulo `monicPoly p d` via Horner's rule. -/
private def polyModP (p : ℕ) (d a : List ℕ) : List ℕ :=
  a.reverse.foldl (fun acc c =>
    let shifted := mulXModP p d acc
    (List.range d.length).map fun i =>
      if i = 0 then (shifted.getD 0 0 + c) % p else shifted.getD i 0 % p)
    (List.replicate d.length 0)

/-- Multiplication in `(ZMod p)[X] / (monicPoly p g)` via Horner's rule. -/
private def extMul (p : ℕ) (g a b : List ℕ) : List ℕ :=
  (extNorm p g.length a).reverse.foldl (fun acc c =>
    let shifted := mulXModP p g acc
    (List.range g.length).map fun i =>
      (shifted.getD i 0 + c * b.getD i 0) % p)
    (List.replicate g.length 0)

/-- Product of a list of elements in `(ZMod p)[X] / (monicPoly p g)`. -/
private def extListProd (p : ℕ) (g : List ℕ) (ls : List (List ℕ)) : List ℕ :=
  ls.foldl (extMul p g) (extOne p g.length)

/-- Sum of a list of elements in `(ZMod p)[X] / (monicPoly p g)`. -/
private def extListSum (p w : ℕ) (ls : List (List ℕ)) : List ℕ :=
  ls.foldl (extAdd p w) (List.replicate w 0)

/-- Trial-division irreducibility test for `monicPoly p g` using unary search bound `q`. -/
def isIrreducibleMonicP (p q : ℕ) (g : List ℕ) : Bool :=
  let w := g.length
  decide (1 ≤ w) &&
    (List.range q).all fun c =>
      let ds := digitsP p w c
      if 2 ≤ ds.length && ds.length ≤ w && ds.getLastD 0 = 1 then
        let d := ds.dropLast
        decide (polyModP p d (g ++ [1]) ≠ List.replicate d.length 0)
      else true

/-- Deterministic search for the least code `< q` whose base-`p` monic polynomial of degree `w`
is irreducible over `ZMod p`. -/
def leastIrreducibleMonicP (p q w : ℕ) : List ℕ :=
  ((List.range q).find? fun c => isIrreducibleMonicP p q (basePDigits p w c)).elim
    (List.replicate w 0) (basePDigits p w)

/-- Multiplicative inverse in `AdjoinRoot (monicPoly p g)` by exhaustive search over `< q`. -/
private def extInv (p q : ℕ) (g a : List ℕ) : List ℕ :=
  ((List.range q).find? fun c =>
    decide (extMul p g a (basePDigits p g.length c) = extOne p g.length)).elim
    (List.replicate g.length 0) (basePDigits p g.length)

/-! #### Algebraic correctness of quotient-ring operations -/

private theorem length_extNorm (p w : ℕ) (a : List ℕ) : (extNorm p w a).length = w := by
  simp [extNorm]

private theorem length_extOne (p w : ℕ) : (extOne p w).length = w := by
  simp [extOne]

private theorem length_extConst (p w c : ℕ) : (extConst p w c).length = w := by
  simp [extConst]

private theorem length_extAdd (p w : ℕ) (a b : List ℕ) : (extAdd p w a b).length = w := by
  simp [extAdd]

private theorem length_extSub (p w : ℕ) (a b : List ℕ) : (extSub p w a b).length = w := by
  simp [extSub]

private theorem length_mulXModP (p : ℕ) (d r : List ℕ) : (mulXModP p d r).length = d.length := by
  simp [mulXModP]

private theorem mem_extNorm_lt {p : ℕ} (hp : 0 < p) (w : ℕ) (a : List ℕ) :
    ∀ x ∈ extNorm p w a, x < p := by
  intro x hx
  simp only [extNorm, List.mem_map, List.mem_range] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ hp

private theorem mem_extAdd_lt {p : ℕ} (hp : 0 < p) (w : ℕ) (a b : List ℕ) :
    ∀ x ∈ extAdd p w a b, x < p := by
  intro x hx
  simp only [extAdd, List.mem_map, List.mem_range] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ hp

private theorem mem_extSub_lt {p : ℕ} (hp : 0 < p) (w : ℕ) (a b : List ℕ) :
    ∀ x ∈ extSub p w a b, x < p := by
  intro x hx
  simp only [extSub, List.mem_map, List.mem_range] at hx
  obtain ⟨_, _, rfl⟩ := hx
  exact Nat.mod_lt _ hp

private theorem mem_extOne_lt {p : ℕ} (hp : 0 < p) (w : ℕ) :
    ∀ x ∈ extOne p w, x < p := by
  intro x hx
  simp only [extOne, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  split_ifs
  · exact Nat.mod_lt _ hp
  · exact hp

private theorem mem_extConst_lt {p : ℕ} (hp : 0 < p) (w c : ℕ) :
    ∀ x ∈ extConst p w c, x < p := by
  intro x hx
  simp only [extConst, List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  split_ifs
  · exact Nat.mod_lt _ hp
  · exact hp

private theorem length_and_mem_extMul {p : ℕ} (hp : 0 < p) (g a b : List ℕ) :
    (extMul p g a b).length = g.length ∧ ∀ x ∈ extMul p g a b, x < p := by
  have h (ls : List ℕ) (acc : List ℕ) (hlen : acc.length = g.length) (hlt : ∀ x ∈ acc, x < p) :
      let res := ls.foldl (fun acc c =>
        let shifted := mulXModP p g acc
        (List.range g.length).map fun i => (shifted.getD i 0 + c * b.getD i 0) % p) acc
      res.length = g.length ∧ ∀ x ∈ res, x < p := by
    induction ls generalizing acc with
    | nil => exact ⟨hlen, hlt⟩
    | cons c ls ih =>
      rw [List.foldl_cons]
      refine ih _ (by simp) fun x hx => ?_
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨_, _, rfl⟩ := hx
      exact Nat.mod_lt _ hp
  exact h _ _ List.length_replicate fun x hx => by
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ hp

private theorem length_and_mem_polyModP {p : ℕ} (hp : 0 < p) (d a : List ℕ) :
    (polyModP p d a).length = d.length ∧ ∀ x ∈ polyModP p d a, x < p := by
  have h (ls : List ℕ) (acc : List ℕ) (hlen : acc.length = d.length) (hlt : ∀ x ∈ acc, x < p) :
      let res := ls.foldl (fun acc c =>
        let shifted := mulXModP p d acc
        (List.range d.length).map fun i =>
          if i = 0 then (shifted.getD 0 0 + c) % p else shifted.getD i 0 % p) acc
      res.length = d.length ∧ ∀ x ∈ res, x < p := by
    induction ls generalizing acc with
    | nil => exact ⟨hlen, hlt⟩
    | cons c ls ih =>
      rw [List.foldl_cons]
      refine ih _ (by simp) fun x hx => ?_
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      split_ifs <;> exact Nat.mod_lt _ hp
  exact h _ _ List.length_replicate fun x hx => by
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ hp

private theorem length_and_mem_extListProd {p : ℕ} (hp : 0 < p) (g : List ℕ) (ls : List (List ℕ)) :
    (extListProd p g ls).length = g.length ∧ ∀ x ∈ extListProd p g ls, x < p := by
  have h (l : List (List ℕ)) (acc : List ℕ) (hlen : acc.length = g.length)
      (hlt : ∀ x ∈ acc, x < p) :
      (l.foldl (extMul p g) acc).length = g.length ∧
        ∀ x ∈ l.foldl (extMul p g) acc, x < p := by
    induction l generalizing acc with
    | nil => exact ⟨hlen, hlt⟩
    | cons x l ih =>
      rw [List.foldl_cons]
      obtain ⟨h1, h2⟩ := length_and_mem_extMul hp g acc x
      exact ih _ h1 h2
  exact h ls (extOne p g.length) (length_extOne p g.length) (mem_extOne_lt hp g.length)

private theorem length_and_mem_extListSum {p : ℕ} (hp : 0 < p) (w : ℕ) (ls : List (List ℕ)) :
    (extListSum p w ls).length = w ∧ ∀ x ∈ extListSum p w ls, x < p := by
  have h (l : List (List ℕ)) (acc : List ℕ) (hlen : acc.length = w) (hlt : ∀ x ∈ acc, x < p) :
      (l.foldl (extAdd p w) acc).length = w ∧ ∀ x ∈ l.foldl (extAdd p w) acc, x < p := by
    induction l generalizing acc with
    | nil => exact ⟨hlen, hlt⟩
    | cons x l ih =>
      rw [List.foldl_cons]
      exact ih _ (length_extAdd p w acc x) (mem_extAdd_lt hp w acc x)
  exact h ls (List.replicate w 0) List.length_replicate fun x hx => by
    rw [List.mem_replicate] at hx
    exact hx.2 ▸ hp

private theorem extNorm_eq_self {p w : ℕ} {a : List ℕ} (hlen : a.length = w)
    (hlt : ∀ x ∈ a, x < p) : extNorm p w a = a := by
  refine List.ext_getElem (by simp [extNorm, hlen]) fun i hi₁ hi₂ => ?_
  simp only [extNorm, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi₂]
  exact Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi₂))

private theorem extNorm_extNorm (p w : ℕ) (a : List ℕ) :
    extNorm p w (extNorm p w a) = extNorm p w a := by
  refine List.ext_getElem (by simp [extNorm]) fun i hi₁ hi₂ => ?_
  simp only [extNorm, List.length_map, List.length_range] at hi₁
  simp only [extNorm, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp [hi₁])]
  simp

private theorem polyOfList_extNorm_eq {p w : ℕ} {a : List ℕ} (ha : a.length ≤ w) :
    polyOfList p (extNorm p w a) = polyOfList p a := by
  ext i
  rw [coeff_polyOfList, coeff_polyOfList]
  by_cases hi : i < w
  · rw [List.getD_eq_getElem _ _ (by simp [extNorm, hi])]
    simp [extNorm]
  · rw [List.getD_eq_default _ _ (by simp [extNorm]; omega),
      List.getD_eq_default _ _ (by omega)]

private theorem polyOfList_replicate_zero (p w : ℕ) :
    polyOfList p (List.replicate w 0) = 0 := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_zero]
  by_cases hi : i < w
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate, Nat.cast_zero]
  · rw [List.getD_eq_default _ _ (by simp; omega), Nat.cast_zero]

private theorem polyOfList_extConst {p w c : ℕ} (hw : 1 ≤ w) :
    polyOfList p (extConst p w c) = Polynomial.C (c : ZMod p) := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_C]
  cases i with
  | zero =>
    rw [List.getD_eq_getElem _ _ (by simp [extConst]; omega)]
    simp [extConst]
  | succ i =>
    by_cases hi : i + 1 < w
    · rw [List.getD_eq_getElem _ _ (by simp [extConst, hi])]
      simp [extConst]
    · rw [List.getD_eq_default _ _ (by simp [extConst]; omega)]
      simp

private theorem polyOfList_extOne {p w : ℕ} (hw : 1 ≤ w) :
    polyOfList p (extOne p w) = 1 := by
  have h : extOne p w = extConst p w 1 := rfl
  rw [h, polyOfList_extConst hw, Nat.cast_one, map_one]

private theorem polyOfList_extAdd_norm (p w : ℕ) (a b : List ℕ) :
    polyOfList p (extAdd p w a b) =
      polyOfList p (extNorm p w a) + polyOfList p (extNorm p w b) := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_add, coeff_polyOfList, coeff_polyOfList]
  by_cases hi : i < w
  · rw [List.getD_eq_getElem _ _ (by simp [extAdd, hi]),
      List.getD_eq_getElem _ _ (by simp [extNorm, hi]),
      List.getD_eq_getElem _ _ (by simp [extNorm, hi])]
    simp [extAdd, extNorm]
  · rw [List.getD_eq_default _ _ (by simp [extAdd]; omega),
      List.getD_eq_default _ _ (by simp [extNorm]; omega),
      List.getD_eq_default _ _ (by simp [extNorm]; omega)]
    simp

private theorem polyOfList_extSub_norm {p : ℕ} [NeZero p] (w : ℕ) (a b : List ℕ) :
    polyOfList p (extSub p w a b) =
      polyOfList p (extNorm p w a) - polyOfList p (extNorm p w b) := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_sub, coeff_polyOfList, coeff_polyOfList]
  by_cases hi : i < w
  · rw [List.getD_eq_getElem _ _ (by simp [extSub, hi]),
      List.getD_eq_getElem _ _ (by simp [extNorm, hi]),
      List.getD_eq_getElem _ _ (by simp [extNorm, hi])]
    simp only [extSub, extNorm, List.getElem_map, List.getElem_range, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_sub_mod_eq_neg]
    ring
  · rw [List.getD_eq_default _ _ (by simp [extSub]; omega),
      List.getD_eq_default _ _ (by simp [extNorm]; omega),
      List.getD_eq_default _ _ (by simp [extNorm]; omega)]
    simp

private theorem polyOfList_mulXModP {p : ℕ} [NeZero p] {d r : List ℕ}
    (hd : 1 ≤ d.length) (hr : r.length ≤ d.length) :
    polyOfList p (mulXModP p d r) =
      Polynomial.X * polyOfList p r -
        Polynomial.C ((r.getD (d.length - 1) 0 : ℕ) : ZMod p) * monicPoly p d := by
  ext i
  rw [coeff_polyOfList, Polynomial.coeff_sub, Polynomial.coeff_C_mul, monicPoly,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_polyOfList]
  cases i with
  | zero =>
    have h0 : 0 < d.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [mulXModP, h0])]
    simp only [mulXModP, List.getElem_map, List.getElem_range, ↓reduceIte, Nat.zero_mod, zero_add,
      ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul, Polynomial.coeff_X_mul_zero]
    have hne : (0 : ℕ) ≠ d.length := by omega
    simp only [hne, ↓reduceIte, zero_add]
    ring
  | succ j =>
    rw [Polynomial.coeff_X_mul, coeff_polyOfList]
    by_cases hlt : j + 1 < d.length
    · rw [List.getD_eq_getElem _ _ (by simp [mulXModP, hlt])]
      simp only [mulXModP, List.getElem_map, List.getElem_range, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, Nat.add_sub_cancel, ZMod.natCast_mod, Nat.cast_add,
        ZMod.natCast_sub_mod_eq_neg, Nat.cast_mul]
      have hne : j + 1 ≠ d.length := by omega
      simp only [hne, ↓reduceIte, zero_add]
      ring
    · rw [List.getD_eq_default _ _ (by simp [mulXModP]; omega), Nat.cast_zero]
      by_cases heq : j + 1 = d.length
      · have hj : j = d.length - 1 := by omega
        rw [List.getD_eq_default d 0 (by omega), Nat.cast_zero, add_zero]
        rw [ite_eq_left heq, mul_one, hj, sub_self]
      · have hj : d.length ≤ j := by omega
        rw [List.getD_eq_default r 0 (by omega), List.getD_eq_default d 0 (by omega)]
        rw [ite_eq_right heq]
        simp

private theorem mk_polyOfList_mulXModP {p : ℕ} [NeZero p] {d r : List ℕ}
    (hd : 1 ≤ d.length) (hr : r.length ≤ d.length) :
    AdjoinRoot.mk (monicPoly p d) (polyOfList p (mulXModP p d r)) =
      AdjoinRoot.root (monicPoly p d) * AdjoinRoot.mk (monicPoly p d) (polyOfList p r) := by
  rw [polyOfList_mulXModP hd hr, map_sub, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero,
    sub_zero, AdjoinRoot.mk_X]

private theorem mk_polyOfList_polyModP {p : ℕ} [NeZero p] {d : List ℕ} (hd : 1 ≤ d.length)
    (a : List ℕ) :
    AdjoinRoot.mk (monicPoly p d) (polyOfList p (polyModP p d a)) =
      AdjoinRoot.mk (monicPoly p d) (polyOfList p a) := by
  have haux (l acc : List ℕ) (hacc : acc.length = d.length) :
      AdjoinRoot.mk (monicPoly p d)
        (polyOfList p (l.foldl (fun acc c =>
          let shifted := mulXModP p d acc
          (List.range d.length).map fun i =>
            if i = 0 then (shifted.getD 0 0 + c) % p else shifted.getD i 0 % p) acc)) =
      AdjoinRoot.root (monicPoly p d) ^ l.length *
          AdjoinRoot.mk (monicPoly p d) (polyOfList p acc) +
        AdjoinRoot.mk (monicPoly p d) (polyOfList p l.reverse) := by
    induction l generalizing acc with
    | nil => simp [List.reverse_nil, polyOfList_nil]
    | cons c l ih =>
      rw [List.foldl_cons]
      let next := (List.range d.length).map fun i =>
        if i = 0 then ((mulXModP p d acc).getD 0 0 + c) % p else (mulXModP p d acc).getD i 0 % p
      have hnext_poly : polyOfList p next =
          polyOfList p (mulXModP p d acc) + Polynomial.C (c : ZMod p) := by
        ext i
        rw [coeff_polyOfList, Polynomial.coeff_add, coeff_polyOfList, Polynomial.coeff_C]
        cases i with
        | zero =>
          rw [List.getD_eq_getElem _ _ (by simp [next]; omega)]
          simp [next]
        | succ i =>
          by_cases hi : i + 1 < d.length
          · rw [List.getD_eq_getElem _ _ (by simp [next, hi])]
            simp [next]
          · rw [List.getD_eq_default _ _ (by simp [next]; omega),
              List.getD_eq_default _ _ (by simp [mulXModP]; omega)]
            simp
      have hnext_mk : AdjoinRoot.mk (monicPoly p d) (polyOfList p next) =
          AdjoinRoot.root (monicPoly p d) * AdjoinRoot.mk (monicPoly p d) (polyOfList p acc) +
            AdjoinRoot.mk (monicPoly p d) (Polynomial.C (c : ZMod p)) := by
        rw [hnext_poly, map_add, mk_polyOfList_mulXModP hd hacc.le]
      rw [ih next (by simp [next]), hnext_mk, List.length_cons, List.reverse_cons,
        polyOfList_append_singleton, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
        List.length_reverse]
      ring
  unfold polyModP
  rw [haux a.reverse (List.replicate d.length 0) List.length_replicate,
    polyOfList_replicate_zero, map_zero, mul_zero, zero_add, List.reverse_reverse]

private theorem polyModP_eq_zero_iff_dvd {p : ℕ} [Fact p.Prime] {d : List ℕ} (hd : 1 ≤ d.length)
    (a : List ℕ) :
    polyModP p d a = List.replicate d.length 0 ↔ monicPoly p d ∣ polyOfList p a := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hlen, hlt⟩ := length_and_mem_polyModP hp.pos d a
  constructor
  · intro h
    have hmk := mk_polyOfList_polyModP (p := p) hd a
    rw [h, polyOfList_replicate_zero, map_zero] at hmk
    exact (AdjoinRoot.mk_eq_zero).1 hmk.symm
  · intro hdvd
    have hmk : AdjoinRoot.mk (monicPoly p d) (polyOfList p (polyModP p d a)) = 0 := by
      rw [mk_polyOfList_polyModP (p := p) hd a]
      exact (AdjoinRoot.mk_eq_zero).2 hdvd
    have hdvd' : monicPoly p d ∣ polyOfList p (polyModP p d a) := (AdjoinRoot.mk_eq_zero).1 hmk
    have hdeg : (polyOfList p (polyModP p d a)).degree < (monicPoly p d).degree := by
      rw [Polynomial.degree_eq_natDegree (monic_monicPoly p d).ne_zero, natDegree_monicPoly d]
      exact degree_polyOfList_lt_of_le hlen.le
    have hzero : polyOfList p (polyModP p d a) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd' hdeg
    refine List.ext_getElem (by rw [hlen, List.length_replicate]) fun i hi₁ hi₂ => ?_
    rw [List.getElem_replicate]
    have hci : ((polyModP p d a)[i] : ZMod p) = 0 := by
      have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) hzero
      rw [coeff_polyOfList, List.getD_eq_getElem _ _ hi₁, Polynomial.coeff_zero] at hc
      exact hc
    have hlt_i : (polyModP p d a)[i] < p := hlt _ (List.getElem_mem hi₁)
    have hdvd_i : p ∣ (polyModP p d a)[i] := (ZMod.natCast_eq_zero_iff _ _).1 hci
    exact Nat.eq_zero_of_dvd_of_lt hdvd_i hlt_i

private theorem mkElem_extNorm (p : ℕ) (g a : List ℕ) :
    mkElem p g (extNorm p g.length a) = mkElem p g a := by
  unfold mkElem
  rw [extNorm_extNorm]

private theorem mkElem_nil (p : ℕ) (g : List ℕ) : mkElem p g [] = 0 := by
  unfold mkElem
  have h : extNorm p g.length [] = List.replicate g.length 0 := by
    refine List.ext_getElem (by simp [extNorm]) fun i hi₁ hi₂ => ?_
    simp [extNorm]
  rw [h, polyOfList_replicate_zero, map_zero]

private theorem mkElem_extConst {p : ℕ} {g : List ℕ} (hg : 1 ≤ g.length) (c : ℕ) :
    mkElem p g (extConst p g.length c) = (c : AdjoinRoot (monicPoly p g)) := by
  unfold mkElem
  rw [polyOfList_extNorm_eq (length_extConst p g.length c).le, polyOfList_extConst hg]
  change AdjoinRoot.of (monicPoly p g) (c : ZMod p) = _
  rw [map_natCast]

private theorem mkElem_extOne {p : ℕ} {g : List ℕ} (hg : 1 ≤ g.length) :
    mkElem p g (extOne p g.length) = 1 := by
  have h : extOne p g.length = extConst p g.length 1 := rfl
  rw [h, mkElem_extConst hg, Nat.cast_one]

/-- `basePDigits p g.length 0` represents `0` in `AdjoinRoot (monicPoly p g)`. -/
theorem mkElem_basePDigits_zero (p : ℕ) (g : List ℕ) :
    mkElem p g (basePDigits p g.length 0) = 0 := by
  rw [basePDigits_zero_val, mkElem, polyOfList_extNorm_eq List.length_replicate.le,
    polyOfList_replicate_zero, map_zero]

/-- For `1 < p` and `1 ≤ g.length`, `basePDigits p g.length 1` represents `1` in
`AdjoinRoot (monicPoly p g)`. -/
theorem mkElem_basePDigits_one {p : ℕ} (hp : 1 < p) {g : List ℕ} (hg : 1 ≤ g.length) :
    mkElem p g (basePDigits p g.length 1) = 1 := by
  rw [basePDigits_one_val hp hg]
  have heq : 1 :: List.replicate (g.length - 1) 0 = extOne p g.length := by
    refine List.ext_getElem (by simp [extOne]; omega) fun i hi₁ hi₂ => ?_
    cases i with
    | zero => simp [extOne, Nat.mod_eq_of_lt hp]
    | succ i => simp [extOne]
  rw [heq, mkElem_extOne hg]

private theorem mkElem_extAdd {p : ℕ} (g a b : List ℕ) :
    mkElem p g (extAdd p g.length a b) = mkElem p g a + mkElem p g b := by
  unfold mkElem
  rw [polyOfList_extNorm_eq (length_extAdd p g.length a b).le, polyOfList_extAdd_norm, map_add]

private theorem mkElem_extSub {p : ℕ} [NeZero p] (g a b : List ℕ) :
    mkElem p g (extSub p g.length a b) = mkElem p g a - mkElem p g b := by
  unfold mkElem
  rw [polyOfList_extNorm_eq (length_extSub p g.length a b).le, polyOfList_extSub_norm, map_sub]

private theorem mkElem_extMul {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    (a b : List ℕ) :
    mkElem p g (extMul p g a b) = mkElem p g a * mkElem p g b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hmul_len, _⟩ := length_and_mem_extMul hp.pos g a b
  have haux (l acc : List ℕ) (hacc : acc.length = g.length) :
      AdjoinRoot.mk (monicPoly p g)
        (polyOfList p (l.foldl (fun acc c =>
          let shifted := mulXModP p g acc
          (List.range g.length).map fun i => (shifted.getD i 0 + c * b.getD i 0) % p) acc)) =
      AdjoinRoot.root (monicPoly p g) ^ l.length *
          AdjoinRoot.mk (monicPoly p g) (polyOfList p acc) +
        AdjoinRoot.mk (monicPoly p g) (polyOfList p l.reverse) * mkElem p g b := by
    induction l generalizing acc with
    | nil => simp [List.reverse_nil, polyOfList_nil]
    | cons c l ih =>
      rw [List.foldl_cons]
      let next := (List.range g.length).map fun i =>
        ((mulXModP p g acc).getD i 0 + c * b.getD i 0) % p
      have hnext_poly : polyOfList p next =
          polyOfList p (mulXModP p g acc) +
            Polynomial.C (c : ZMod p) * polyOfList p (extNorm p g.length b) := by
        ext i
        rw [coeff_polyOfList, Polynomial.coeff_add, coeff_polyOfList, Polynomial.coeff_C_mul,
          coeff_polyOfList]
        by_cases hi : i < g.length
        · rw [List.getD_eq_getElem next 0 (by simp [next, hi]),
            List.getD_eq_getElem (extNorm p g.length b) 0 (by simp [extNorm, hi])]
          simp [next, extNorm]
        · rw [List.getD_eq_default _ _ (by simp [next]; omega),
            List.getD_eq_default _ _ (by simp [mulXModP]; omega),
            List.getD_eq_default _ _ (by simp [extNorm]; omega)]
          simp
      have hnext_mk : AdjoinRoot.mk (monicPoly p g) (polyOfList p next) =
          AdjoinRoot.root (monicPoly p g) * AdjoinRoot.mk (monicPoly p g) (polyOfList p acc) +
            AdjoinRoot.mk (monicPoly p g) (Polynomial.C (c : ZMod p)) * mkElem p g b := by
        rw [hnext_poly, map_add, map_mul, mk_polyOfList_mulXModP hg hacc.le]
        rfl
      rw [ih next (by simp [next]), hnext_mk, List.length_cons, List.reverse_cons,
        polyOfList_append_singleton, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
        List.length_reverse]
      ring
  rw [mkElem, polyOfList_extNorm_eq hmul_len.le, extMul,
    haux (extNorm p g.length a).reverse (List.replicate g.length 0) List.length_replicate,
    polyOfList_replicate_zero, map_zero, mul_zero, zero_add, List.reverse_reverse]
  rfl

private theorem mkElem_extListProd {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    (ls : List (List ℕ)) :
    mkElem p g (extListProd p g ls) = (ls.map (mkElem p g)).prod := by
  have h (l : List (List ℕ)) (acc : List ℕ) :
      mkElem p g (l.foldl (extMul p g) acc) = mkElem p g acc * (l.map (mkElem p g)).prod := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih, mkElem_extMul hg, List.map_cons, List.prod_cons, mul_assoc]
  rw [extListProd, h, mkElem_extOne hg, one_mul]

private theorem mkElem_extListSum {p : ℕ} (g : List ℕ) (ls : List (List ℕ)) :
    mkElem p g (extListSum p g.length ls) = (ls.map (mkElem p g)).sum := by
  have h (l : List (List ℕ)) (acc : List ℕ) :
      mkElem p g (l.foldl (extAdd p g.length) acc) =
        mkElem p g acc + (l.map (mkElem p g)).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons, ih, mkElem_extAdd, List.map_cons, List.sum_cons, add_assoc]
  have hrep : mkElem p g (List.replicate g.length 0) = 0 := by
    unfold mkElem
    rw [polyOfList_extNorm_eq List.length_replicate.le, polyOfList_replicate_zero, map_zero]
  rw [extListSum, h, hrep, zero_add]

private theorem extNorm_eq_iff_mkElem_eq {p : ℕ} [Fact p.Prime] {g : List ℕ} (a b : List ℕ) :
    mkElem p g a = mkElem p g b ↔ extNorm p g.length a = extNorm p g.length b := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro heq
    have hmod := congrArg (AdjoinRoot.modByMonicHom (monic_monicPoly p g)) heq
    simp only [mkElem, AdjoinRoot.modByMonicHom_mk] at hmod
    have hdeg (x : List ℕ) :
        (polyOfList p (extNorm p g.length x)).degree < (monicPoly p g).degree := by
      rw [Polynomial.degree_eq_natDegree (monic_monicPoly p g).ne_zero, natDegree_monicPoly g]
      exact degree_polyOfList_lt_of_le (length_extNorm p g.length x).le
    rw [(Polynomial.modByMonic_eq_self_iff (monic_monicPoly p g)).2 (hdeg a),
      (Polynomial.modByMonic_eq_self_iff (monic_monicPoly p g)).2 (hdeg b)] at hmod
    refine List.ext_getElem (by simp [extNorm]) fun i hi₁ hi₂ => ?_
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff i) hmod
    rw [coeff_polyOfList, coeff_polyOfList, List.getD_eq_getElem _ _ hi₁,
      List.getD_eq_getElem _ _ hi₂] at hc
    have hmod' := (ZMod.natCast_eq_natCast_iff' _ _ p).1 hc
    have ha_lt := mem_extNorm_lt hp.pos g.length a _ (List.getElem_mem hi₁)
    have hb_lt := mem_extNorm_lt hp.pos g.length b _ (List.getElem_mem hi₂)
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod'
  · intro h
    unfold mkElem
    rw [h]

private theorem coeff_modByMonicHom_mkElem {p : ℕ} [Fact p.Prime] (g a : List ℕ) (j : ℕ)
    (hj : j < g.length) :
    (AdjoinRoot.modByMonicHom (monic_monicPoly p g) (mkElem p g a)).coeff j =
      ((a.getD j 0 : ℕ) : ZMod p) := by
  have hdeg : (polyOfList p (extNorm p g.length a)).degree < (monicPoly p g).degree := by
    rw [Polynomial.degree_eq_natDegree (monic_monicPoly p g).ne_zero, natDegree_monicPoly g]
    exact degree_polyOfList_lt_of_le (length_extNorm p g.length a).le
  rw [mkElem, AdjoinRoot.modByMonicHom_mk,
    (Polynomial.modByMonic_eq_self_iff (monic_monicPoly p g)).2 hdeg, coeff_polyOfList,
    List.getD_eq_getElem _ _ (by simp [extNorm, hj])]
  simp [extNorm]

/-! #### Irreducibility check and existence of irreducible monic polynomials -/

private theorem exists_irreducible_monic_natDegree_eq {p : ℕ} [Fact p.Prime] {w : ℕ}
    (hw : 1 ≤ w) :
    ∃ g : List ℕ, g.length = w ∧ (∀ a ∈ g, a < p) ∧ Irreducible (monicPoly p g) := by
  have hp : p.Prime := Fact.out
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) (GaloisField p w)
  have hint : IsIntegral (ZMod p) α := .of_finite _ α
  let f := minpoly (ZMod p) α
  have hmon : f.Monic := minpoly.monic hint
  have hirr : Irreducible f := minpoly.irreducible hint
  have hdeg : f.natDegree = w := by
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top',
      GaloisField.finrank p (by omega)]
  let g : List ℕ := (List.range w).map fun i => (f.coeff i).val
  have hglen : g.length = w := by simp [g]
  have hglt : ∀ a ∈ g, a < p := by
    intro a ha
    simp only [g, List.mem_map, List.mem_range] at ha
    obtain ⟨i, _, rfl⟩ := ha
    exact ZMod.val_lt _
  have hfg : monicPoly p g = f := by
    ext i
    rw [monicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_polyOfList, hglen]
    by_cases hi : i < w
    · have hne : i ≠ w := by omega
      rw [ite_eq_right hne, zero_add, List.getD_eq_getElem _ _ (by simp [g, hi])]
      simp [g]
    · by_cases heq : i = w
      · subst heq
        rw [ite_eq_left rfl, List.getD_eq_default _ _ (by simp [g]), Nat.cast_zero, add_zero,
          ← hdeg, hmon.coeff_natDegree]
      · rw [ite_eq_right heq, zero_add, List.getD_eq_default _ _ (by simp [g]; omega),
          Nat.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact ⟨g, hglen, hglt, hfg.symm ▸ hirr⟩

private theorem getLastD_append_singleton {α : Type*} (l : List α) (a d : α) :
    (l ++ [a]).getLastD d = a := by
  induction l with
  | nil => rfl
  | cons _ tl ih =>
    cases tl with
    | nil => rfl
    | cons _ _ => exact ih

/-- `monicPoly p g` is irreducible over `ZMod p` iff
`isIrreducibleMonicP p (p ^ g.length) g = true`. -/
theorem irreducible_monicPoly_iff_isIrreducibleMonicP {p : ℕ} [Fact p.Prime] {g : List ℕ}
    (hg : 1 ≤ g.length) :
    Irreducible (monicPoly p g) ↔ isIrreducibleMonicP p (p ^ g.length) g = true := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  have : NeZero p := ⟨hp.ne_zero⟩
  set w := g.length
  constructor
  · intro hirr
    unfold isIrreducibleMonicP
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨hg, fun c _ => ?_⟩
    set ds := digitsP p w c
    split_ifs with hcond
    · obtain ⟨⟨hds2, hdsw⟩, _⟩ := hcond
      set d := ds.dropLast
      have hd_len : d.length = ds.length - 1 := List.length_dropLast
      have hd1 : 1 ≤ d.length := by omega
      have hdw : d.length < w := by omega
      rw [decide_eq_true_eq, ne_eq, polyModP_eq_zero_iff_dvd hd1, polyOfList_append_one]
      rintro ⟨q, hq⟩
      rcases hirr.isUnit_or_isUnit hq with h1 | h2
      · have h0 := Polynomial.natDegree_eq_zero_of_isUnit h1
        rw [natDegree_monicPoly d] at h0
        omega
      · have hqne : q ≠ 0 := fun h0 => by
          have := (monic_monicPoly p g).ne_zero
          rw [h0, mul_zero] at hq
          exact this hq
        have hdeg_add : (monicPoly p g).natDegree = (monicPoly p d).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul (monic_monicPoly p d).ne_zero hqne]
        rw [natDegree_monicPoly g, natDegree_monicPoly d] at hdeg_add
        have hq0 := Polynomial.natDegree_eq_zero_of_isUnit h2
        omega
    · rfl
  · intro htest
    unfold isIrreducibleMonicP at htest
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at htest
    have hall := htest.2
    have hnotu : ¬ IsUnit (monicPoly p g) := fun hu => by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [natDegree_monicPoly g] at this
      omega
    refine ⟨hnotu, fun a b hab => ?_⟩
    by_contra hboth
    push Not at hboth
    obtain ⟨ha_nu, hb_nu⟩ := hboth
    have ha_ne : a ≠ 0 := fun h0 => by
      have := (monic_monicPoly p g).ne_zero
      rw [h0, zero_mul] at hab
      exact this hab
    have hb_ne : b ≠ 0 := fun h0 => by
      have := (monic_monicPoly p g).ne_zero
      rw [h0, mul_zero] at hab
      exact this hab
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra h0
      have hdeg0 : a.natDegree = 0 := by omega
      exact ha_nu (Polynomial.isUnit_iff_degree_eq_zero.2
        ((Polynomial.degree_eq_natDegree ha_ne).trans (by simp [hdeg0])))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra h0
      have hdeg0 : b.natDegree = 0 := by omega
      exact hb_nu (Polynomial.isUnit_iff_degree_eq_zero.2
        ((Polynomial.degree_eq_natDegree hb_ne).trans (by simp [hdeg0])))
    have hsum : a.natDegree + b.natDegree = w := by
      have h := congrArg Polynomial.natDegree hab
      rw [natDegree_monicPoly g, Polynomial.natDegree_mul ha_ne hb_ne] at h
      exact h.symm
    have ha_lt : a.natDegree < w := by omega
    let aMon : Polynomial (ZMod p) := Polynomial.C (a.leadingCoeff)⁻¹ * a
    have haMon_monic : aMon.Monic :=
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
        (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha_ne))
    have haMon_deg : aMon.natDegree = a.natDegree := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 ha_ne))]
    have haMon_dvd : aMon ∣ monicPoly p g := by
      refine ⟨Polynomial.C a.leadingCoeff * b, ?_⟩
      calc monicPoly p g = a * b := hab
        _ = (Polynomial.C a.leadingCoeff * Polynomial.C (a.leadingCoeff)⁻¹) * (a * b) := by
            rw [← map_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.2 ha_ne), map_one,
              one_mul]
        _ = aMon * (Polynomial.C a.leadingCoeff * b) := by dsimp only [aMon]; ring
    let d : List ℕ := (List.range a.natDegree).map fun i => (aMon.coeff i).val
    have hd_len : d.length = a.natDegree := by simp [d]
    have hd_lt : ∀ x ∈ d, x < p := by
      intro x hx
      simp only [d, List.mem_map, List.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact ZMod.val_lt _
    have hd_poly : monicPoly p d = aMon := by
      ext i
      rw [monicPoly, Polynomial.coeff_add, Polynomial.coeff_X_pow, coeff_polyOfList, hd_len]
      by_cases hi : i < a.natDegree
      · rw [ite_eq_right (by omega), zero_add, List.getD_eq_getElem _ _ (by simp [d, hi])]
        simp [d]
      · by_cases heq : i = a.natDegree
        · subst heq
          rw [ite_eq_left rfl, List.getD_eq_default _ _ (by simp [d]), Nat.cast_zero, add_zero,
            ← haMon_deg, haMon_monic.coeff_natDegree]
        · rw [ite_eq_right heq, zero_add, List.getD_eq_default _ _ (by simp [d]; omega),
            Nat.cast_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    let c := Polynomial.evalCoeffList p (d ++ [1])
    have hc_lt : c < p ^ w := by
      have h1 : c < p ^ (d ++ [1]).length := evalCoeffList_lt_pow (d ++ [1]) fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hd_lt x hx
        · rw [List.mem_singleton.1 hx]; exact hp1
      have hlen1 : (d ++ [1]).length ≤ w := by simp [hd_len]; omega
      exact h1.trans_le (Nat.pow_le_pow_right hp.pos hlen1)
    have hdig : digitsP p w c = d ++ [1] :=
      digitsP_evalCoeffList_append_one hp1 d w (by omega) hd_lt
    have hcheck := hall c hc_lt
    rw [hdig] at hcheck
    have hcond : (2 ≤ (d ++ [1]).length ∧ (d ++ [1]).length ≤ g.length) ∧
        (d ++ [1]).getLastD 0 = 1 := by
      refine ⟨⟨?_, ?_⟩, getLastD_append_singleton d 1 0⟩
      · simp only [List.length_append, List.length_singleton, hd_len]
        omega
      · simp only [List.length_append, List.length_singleton, hd_len]
        change a.natDegree + 1 ≤ w
        omega
    have hdrop : (d ++ [1]).dropLast = d := by
      rw [List.dropLast_append_of_ne_nil (by simp : ([1] : List ℕ) ≠ []),
        List.dropLast_singleton, List.append_nil]
    simp only [hcond, and_self, ↓reduceIte, hdrop, decide_eq_true_eq] at hcheck
    exact hcheck ((polyModP_eq_zero_iff_dvd (by omega) (g ++ [1])).2
      (by rw [polyOfList_append_one, hd_poly]; exact haMon_dvd))

/-- `leastIrreducibleMonicP p (p ^ w) w` produces a length-`w` coefficient list with entries `< p`
whose monic polynomial `monicPoly p g` is irreducible over `ZMod p`. -/
theorem leastIrreducibleMonicP_spec {p : ℕ} [Fact p.Prime] {w : ℕ} (hw : 1 ≤ w) :
    let g := leastIrreducibleMonicP p (p ^ w) w
    g.length = w ∧ (∀ a ∈ g, a < p) ∧ Irreducible (monicPoly p g) := by
  have hp : p.Prime := Fact.out
  obtain ⟨g₀, hg₀_len, hg₀_lt, hg₀_irr⟩ := exists_irreducible_monic_natDegree_eq (p := p) hw
  let c₀ := Polynomial.evalCoeffList p g₀
  have hc₀_lt : c₀ < p ^ w := hg₀_len ▸ evalCoeffList_lt_pow g₀ hg₀_lt
  have hdig₀ : basePDigits p w c₀ = g₀ := hg₀_len ▸ basePDigits_evalCoeffList hp.pos g₀ hg₀_lt
  have hok₀ : isIrreducibleMonicP p (p ^ w) (basePDigits p w c₀) = true := by
    rw [hdig₀, ← hg₀_len]
    exact (irreducible_monicPoly_iff_isIrreducibleMonicP (hg₀_len.symm ▸ hw)).1 hg₀_irr
  have hsome : ((List.range (p ^ w)).find? fun c =>
      isIrreducibleMonicP p (p ^ w) (basePDigits p w c)).isSome :=
    List.find?_isSome.2 ⟨c₀, List.mem_range.2 hc₀_lt, hok₀⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  have htest : isIrreducibleMonicP p (p ^ w) (basePDigits p w c) = true :=
    List.find?_some (p := fun c => isIrreducibleMonicP p (p ^ w) (basePDigits p w c)) hc
  have hres : leastIrreducibleMonicP p (p ^ w) w = basePDigits p w c := by
    unfold leastIrreducibleMonicP
    rw [hc, Option.elim_some]
  have hlen : (basePDigits p w c).length = w := length_basePDigits p w c
  rw [hres]
  refine ⟨hlen, mem_basePDigits_lt hp.pos w c, ?_⟩
  rw [irreducible_monicPoly_iff_isIrreducibleMonicP (hlen.symm ▸ hw), hlen]
  exact htest

/-! #### Multiplicative inverse and Lagrange interpolation in `AdjoinRoot (monicPoly p g)` -/

private theorem mk_modByMonicHom_eq {p : ℕ} (g : List ℕ) (x : AdjoinRoot (monicPoly p g)) :
    AdjoinRoot.mk (monicPoly p g) (AdjoinRoot.modByMonicHom (monic_monicPoly p g) x) = x := by
  obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.modByMonicHom_mk]
  have hdiv := Polynomial.modByMonic_add_div f (monicPoly p g)
  have hmk := congrArg (AdjoinRoot.mk (monicPoly p g)) hdiv
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] using hmk

private theorem mkElem_extInv {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    [Fact (Irreducible (monicPoly p g))] {a : List ℕ} (ha : mkElem p g a ≠ 0) :
    mkElem p g (extInv p (p ^ g.length) g a) = (mkElem p g a)⁻¹ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Field (AdjoinRoot (monicPoly p g)) := AdjoinRoot.instField
  let invPol := AdjoinRoot.modByMonicHom (monic_monicPoly p g) (mkElem p g a)⁻¹
  have hinv_deg : invPol.degree < (monicPoly p g).degree := by
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (mkElem p g a)⁻¹
    change (AdjoinRoot.modByMonicHom (monic_monicPoly p g) (mkElem p g a)⁻¹).degree < _
    rw [← hf, AdjoinRoot.modByMonicHom_mk]
    exact Polynomial.degree_modByMonic_lt f (monic_monicPoly p g)
  let ds : List ℕ := (List.range g.length).map fun i => (invPol.coeff i).val
  have hds_len : ds.length = g.length := by simp [ds]
  have hds_lt : ∀ x ∈ ds, x < p := by
    intro x hx
    simp only [ds, List.mem_map, List.mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ZMod.val_lt _
  have hds_poly : polyOfList p ds = invPol := by
    ext i
    rw [coeff_polyOfList]
    by_cases hi : i < g.length
    · rw [List.getD_eq_getElem _ _ (by simp [ds, hi])]
      simp [ds]
    · rw [List.getD_eq_default _ _ (by simp [ds]; omega), Nat.cast_zero]
      have hdeg_lt : invPol.degree < (g.length : WithBot ℕ) := by
        rwa [Polynomial.degree_eq_natDegree (monic_monicPoly p g).ne_zero,
          natDegree_monicPoly g] at hinv_deg
      exact ((Polynomial.degree_lt_iff_coeff_zero _ _).1 hdeg_lt i (by omega)).symm
  have hds_mk : mkElem p g ds = (mkElem p g a)⁻¹ := by
    rw [mkElem, polyOfList_extNorm_eq hds_len.le, hds_poly]
    exact mk_modByMonicHom_eq g (mkElem p g a)⁻¹
  let c₀ := Polynomial.evalCoeffList p ds
  have hc₀_lt : c₀ < p ^ g.length := hds_len ▸ evalCoeffList_lt_pow ds hds_lt
  have hdig₀ : basePDigits p g.length c₀ = ds :=
    hds_len ▸ basePDigits_evalCoeffList hp.pos ds hds_lt
  have hmul₀ : extMul p g a (basePDigits p g.length c₀) = extOne p g.length := by
    obtain ⟨hl1, hm1⟩ := length_and_mem_extMul hp.pos g a (basePDigits p g.length c₀)
    have hmk : mkElem p g (extMul p g a (basePDigits p g.length c₀)) =
        mkElem p g (extOne p g.length) := by
      rw [mkElem_extMul hg, hdig₀, hds_mk, mul_inv_cancel₀ ha, mkElem_extOne hg]
    have hnorm := (extNorm_eq_iff_mkElem_eq (p := p) (g := g) _ _).1 hmk
    rwa [extNorm_eq_self hl1 hm1,
      extNorm_eq_self (length_extOne p g.length) (mem_extOne_lt hp.pos g.length)] at hnorm
  have hsome : ((List.range (p ^ g.length)).find? fun c =>
      decide (extMul p g a (basePDigits p g.length c) = extOne p g.length)).isSome :=
    List.find?_isSome.2 ⟨c₀, List.mem_range.2 hc₀_lt, decide_eq_true hmul₀⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hsome
  have hspec : extMul p g a (basePDigits p g.length c) = extOne p g.length :=
    of_decide_eq_true (List.find?_some (p := fun c =>
      decide (extMul p g a (basePDigits p g.length c) = extOne p g.length)) hc)
  have hprod : mkElem p g a * mkElem p g (basePDigits p g.length c) = 1 := by
    rw [← mkElem_extMul hg, hspec, mkElem_extOne hg]
  rw [extInv, hc, Option.elim_some]
  exact mul_left_cancel₀ ha (hprod.trans (mul_inv_cancel₀ ha).symm)

private theorem node_injOn_range {p : ℕ} [Fact p.Prime] {g : List ℕ} {D : ℕ}
    (hD : D < p ^ g.length) :
    Set.InjOn (fun v : ℕ => mkElem p g (basePDigits p g.length v))
      (Finset.range (D + 1) : Set ℕ) := by
  have hp : p.Prime := Fact.out
  intro u hu v hv huv
  simp only [Finset.coe_range, Set.mem_Iio] at hu hv
  have hnorm := (extNorm_eq_iff_mkElem_eq (p := p) (g := g) _ _).1 huv
  rw [extNorm_eq_self (length_basePDigits p g.length u) (mem_basePDigits_lt hp.pos g.length u),
    extNorm_eq_self (length_basePDigits p g.length v)
      (mem_basePDigits_lt hp.pos g.length v)] at hnorm
  have hfb := congrArg (Polynomial.evalCoeffList p) hnorm
  rwa [evalCoeffList_basePDigits hp.pos g.length u (by omega),
    evalCoeffList_basePDigits hp.pos g.length v (by omega)] at hfb

/-- `u`-th Lagrange basis value at `z` for nodes `basePDigits p g.length 0, …, D`. -/
private def extLagrangeBasis (p q : ℕ) (g : List ℕ) (D u : ℕ) (z : List ℕ) : List ℕ :=
  let w := g.length
  let xu := basePDigits p w u
  extListProd p g ((List.range (D + 1)).map fun v =>
    if v = u then extOne p w
    else
      let xv := basePDigits p w v
      extMul p g (extSub p w z xv) (extInv p q g (extSub p w xu xv)))

/-- Executable Lagrange interpolation over `AdjoinRoot (monicPoly p g)` evaluated at `z`. -/
private def extLagrangeEval (p q : ℕ) (g : List ℕ) (D : ℕ) (z : List ℕ) (ys : List (List ℕ)) :
    List ℕ :=
  extListSum p g.length ((List.range (D + 1)).map fun u =>
    extMul p g (ys.getD u []) (extLagrangeBasis p q g D u z))

private theorem length_and_mem_extLagrangeEval {p : ℕ} (hp : 0 < p) (q : ℕ) (g : List ℕ) (D : ℕ)
    (z : List ℕ) (ys : List (List ℕ)) :
    (extLagrangeEval p q g D z ys).length = g.length ∧
      ∀ x ∈ extLagrangeEval p q g D z ys, x < p :=
  length_and_mem_extListSum hp g.length _

private theorem mkElem_extLagrangeEval {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    [Fact (Irreducible (monicPoly p g))] {D : ℕ} (hD : D < p ^ g.length)
    (z : List ℕ) (ys : List (List ℕ)) :
    letI : Field (AdjoinRoot (monicPoly p g)) := AdjoinRoot.instField
    mkElem p g (extLagrangeEval p (p ^ g.length) g D z ys) =
      (Lagrange.interpolate (Finset.range (D + 1))
        (fun v : ℕ => mkElem p g (basePDigits p g.length v))
        (fun u => mkElem p g (ys.getD u []))).eval (mkElem p g z) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Field (AdjoinRoot (monicPoly p g)) := AdjoinRoot.instField
  have hinj := node_injOn_range (p := p) (g := g) hD
  rw [extLagrangeEval, mkElem_extListSum, List.map_map, Lagrange.interpolate_apply,
    ← Polynomial.coe_evalRingHom, map_sum, List.sum_map_range_eq_sum_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  simp only [Function.comp_apply, mkElem_extMul hg, Polynomial.coe_evalRingHom,
    Polynomial.eval_mul, Polynomial.eval_C]
  congr 1
  rw [extLagrangeBasis, mkElem_extListProd hg, List.map_map, List.prod_map_range,
    Fin.prod_univ_eq_prod_range, Lagrange.basis, Polynomial.eval_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hu)]
  simp only [Function.comp_apply, ↓reduceIte, mkElem_extOne hg, one_mul]
  refine Finset.prod_congr rfl fun v hv => ?_
  obtain ⟨hne, hvmem⟩ := Finset.mem_erase.1 hv
  have hne' : mkElem p g (basePDigits p g.length u) - mkElem p g (basePDigits p g.length v) ≠ 0 :=
    sub_ne_zero.2 fun h => hne (hinj (Finset.mem_range.2 hu) hvmem h).symm
  have hsubne : mkElem p g (extSub p g.length (basePDigits p g.length u)
      (basePDigits p g.length v)) ≠ 0 := by
    rw [mkElem_extSub]; exact hne'
  simp only [hne, ↓reduceIte, mkElem_extMul hg, mkElem_extSub, mkElem_extInv hg hsubne,
    Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, mul_comm]

/-! #### Direct CNF arithmetization and partial sums over commutative rings -/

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
private def cnfPoly (vs : List ℕ) (x : ℕ → R) (φ : CNF ℕ) : R :=
  (φ.map (clausePoly vs x)).prod

private theorem falsLitPoly_congr {vs : List ℕ} {x y : ℕ → R} {l : Literal ℕ}
    (h : x (vs.idxOf l.1) = y (vs.idxOf l.1)) :
    falsLitPoly vs x l = falsLitPoly vs y l := by
  simp only [falsLitPoly, h]

private theorem clausePoly_congr {vs : List ℕ} {x y : ℕ → R} {c : Clause ℕ}
    (h : ∀ l ∈ c, x (vs.idxOf l.1) = y (vs.idxOf l.1)) :
    clausePoly vs x c = clausePoly vs y c :=
  congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l hl => falsLitPoly_congr (h l hl)))

/-- `cnfPoly` depends only on the positions of the variables occurring in `φ`. -/
private theorem cnfPoly_congr {vs : List ℕ} {x y : ℕ → R} {φ : CNF ℕ}
    (h : ∀ v ∈ φ.vars, x (vs.idxOf v) = y (vs.idxOf v)) :
    cnfPoly vs x φ = cnfPoly vs y φ :=
  congrArg List.prod (List.map_congr_left fun c hc =>
    clausePoly_congr fun l hl => h l.1 (CNF.mem_vars.2 ⟨c, hc, l.2, hl⟩))

/-- Ring homomorphisms commute with `cnfPoly`. -/
private theorem map_cnfPoly {S : Type*} [CommRing S] (f : R →+* S) (vs : List ℕ) (x : ℕ → R)
    (φ : CNF ℕ) :
    f (cnfPoly vs x φ) = cnfPoly vs (f ∘ x) φ := by
  simp only [cnfPoly, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun c _ => ?_)
  simp only [Function.comp_apply, clausePoly, map_sub, map_one, map_list_prod, List.map_map]
  refine congrArg (1 - ·) (congrArg List.prod (List.map_congr_left fun l _ => ?_))
  cases h : l.2 <;> simp [falsLitPoly, h]

/-- On `{0, 1}`-valued inputs, `cnfPoly` agrees with Boolean evaluation `CNF.eval`. -/
private theorem cnfPoly_bool (vs : List ℕ) (b : ℕ → Bool) (φ : CNF ℕ) :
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

/-- Partial sum of the direct CNF arithmetization over Boolean assignments to variables after
prefix `r`. -/
def partialSum (φ : CNF ℕ) (r : List R) : R :=
  ∑ b : Fin (φ.numVars - r.length) → Bool,
    cnfPoly φ.distinctVars (pointOfPrefix r (List.ofFn b)) φ

/-- Substituting `Polynomial.X` at position `j` and constants `pt i` elsewhere. -/
private noncomputable def ptPoly (j : ℕ) (pt : ℕ → R) (i : ℕ) : Polynomial R :=
  if i = j then Polynomial.X else Polynomial.C (pt i)

/-- Univariate sum-check polynomial in variable `r.length`, summing over Boolean suffixes. -/
private noncomputable def partialSumPoly (φ : CNF ℕ) (r : List R) : Polynomial R :=
  ∑ b : Fin (φ.numVars - 1 - r.length) → Bool,
    cnfPoly φ.distinctVars
      (ptPoly r.length (pointOfPrefix (r ++ [0]) (List.ofFn b))) φ

/-- With an empty prefix, `partialSum` equals `SharpSAT φ` cast into `R`. -/
private theorem partialSum_nil (φ : CNF ℕ) : partialSum φ ([] : List R) = (SharpSAT φ : R) := by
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
private theorem partialSum_of_length_eq (φ : CNF ℕ) {r : List R} (hr : r.length = φ.numVars) :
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
private theorem natDegree_partialSumPoly_le (φ : CNF ℕ) (r : List R) :
    (partialSumPoly φ r).natDegree ≤ φ.vars.length :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_cnfPoly_ptPoly_le _ _ _ _

/-- Evaluating `partialSumPoly φ r` at `u` gives `partialSum φ (r ++ [u])`. -/
private theorem eval_partialSumPoly (φ : CNF ℕ) (r : List R) (u : R) :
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
private theorem eval_zero_add_eval_one_partialSumPoly (φ : CNF ℕ) {r : List R}
    (hr : r.length < φ.numVars) :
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

/-! #### Executable CNF arithmetization over `AdjoinRoot (monicPoly p g)` -/

/-- Literal falsification in `(ZMod p)[X] / (g)`. -/
private def falsLitExt (p : ℕ) (g : List ℕ) (vs : List ℕ) (xs : List (List ℕ))
    (l : Literal ℕ) : List ℕ :=
  if l.2 then extSub p g.length (extOne p g.length) (xs.getD (vs.idxOf l.1) [])
  else extNorm p g.length (xs.getD (vs.idxOf l.1) [])

/-- Clause polynomial in `(ZMod p)[X] / (g)`. -/
private def clauseExt (p : ℕ) (g : List ℕ) (vs : List ℕ) (xs : List (List ℕ))
    (c : Clause ℕ) : List ℕ :=
  extSub p g.length (extOne p g.length) (extListProd p g (c.map (falsLitExt p g vs xs)))

/-- Executable direct CNF arithmetization in `(ZMod p)[X] / (g)`. -/
private def evalExt (p : ℕ) (g : List ℕ) (φ : CNF ℕ) (xs : List (List ℕ)) : List ℕ :=
  extListProd p g (φ.map (clauseExt p g φ.distinctVars xs))

private theorem length_and_mem_evalExt {p : ℕ} (hp : 0 < p) (g : List ℕ) (φ : CNF ℕ)
    (xs : List (List ℕ)) :
    (evalExt p g φ xs).length = g.length ∧ ∀ x ∈ evalExt p g φ xs, x < p :=
  length_and_mem_extListProd hp g _

private theorem mkElem_evalExt {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    (φ : CNF ℕ) (xs : List (List ℕ)) :
    mkElem p g (evalExt p g φ xs) =
      ModSumCheck.cnfPoly φ.distinctVars (fun i => mkElem p g (xs.getD i [])) φ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [evalExt, mkElem_extListProd hg, ModSumCheck.cnfPoly, List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, clauseExt, mkElem_extSub, mkElem_extOne hg,
    mkElem_extListProd hg, ModSumCheck.clausePoly, List.map_map]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  cases h : l.2
  · simp [falsLitExt, ModSumCheck.falsLitPoly, h, mkElem_extNorm]
  · simp [falsLitExt, ModSumCheck.falsLitPoly, h, mkElem_extSub, mkElem_extOne hg]

/-! #### Polynomial-time certificates for `ModSumCheck` operations -/

section PolyTimeExt

open ComputableInPolyTime


private lemma length_encList_unary_le_of_lt {l : List ℕ} {B : ℕ} (h : ∀ a ∈ l, a < B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  have hsum := List.sum_le_length_nsmul (l.map fun a => 2 * (encUnary a).length + 1) (2 * B + 1)
    fun y hy => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      simp only [encUnary_apply, List.length_replicate]
      have := h a ha
      omega
  simpa only [List.length_map, smul_eq_mul] using hsum

private lemma basePDigits_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {w c : γ → ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => basePDigits p (w x) (c x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × (ℕ × List ℕ)) × ℕ => (q.1.2.1 / p, q.1.2.2 ++ [q.1.2.1 % p]))
      (encProd (encProd encIn (encProd encUnary (encList encUnary))) encUnary)
      (encProd encUnary (encList encUnary)) := by fun_prop
  have hfold : ComputableInPolyTime
      (fun x => (List.range (w x)).foldl
        (fun (st : ℕ × List ℕ) _ => (st.1 / p, st.2 ++ [st.1 % p])) (c x, []))
      encIn (encProd encUnary (encList encUnary)) := by
    refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hc.prod (const [])) ⟨range.comp hw, hstep, inferInstance, inferInstance⟩
      (growth := fun _ => 2 * p + 1) ⟨.const _, fun x st _ _ => ?_⟩
    have hdiv : st.1 / p ≤ st.1 := Nat.div_le_self _ _
    have hmod : st.1 % p < p := Nat.mod_lt _ hp
    simp only [length_encProd, encUnary_apply, List.length_replicate, encList_append, encList_cons,
      encList_nil, List.length_append, List.length_nil, length_delimit]
    omega
  exact (snd encUnary (encList encUnary)).comp hfold

private lemma digitsP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {steps c : γ → ℕ} (hsteps : ComputableInPolyTime steps encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => digitsP p (steps x) (c x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × (ℕ × List ℕ)) × ℕ =>
        if q.1.2.1 = 0 then q.1.2 else (q.1.2.1 / p, q.1.2.2 ++ [q.1.2.1 % p]))
      (encProd (encProd encIn (encProd encUnary (encList encUnary))) encUnary)
      (encProd encUnary (encList encUnary)) := by fun_prop
  have hfold : ComputableInPolyTime
      (fun x => (List.range (steps x)).foldl
        (fun (st : ℕ × List ℕ) _ => if st.1 = 0 then st else (st.1 / p, st.2 ++ [st.1 % p]))
        (c x, []))
      encIn (encProd encUnary (encList encUnary)) := by
    refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hc.prod (const [])) ⟨range.comp hsteps, hstep, inferInstance, inferInstance⟩
      (growth := fun _ => 2 * p + 1) ⟨.const _, fun x st _ _ => ?_⟩
    split_ifs
    · omega
    · have hdiv : st.1 / p ≤ st.1 := Nat.div_le_self _ _
      have hmod : st.1 % p < p := Nat.mod_lt _ hp
      simp only [length_encProd, encUnary_apply, List.length_replicate, encList_append,
        encList_cons, encList_nil, List.length_append, List.length_nil, length_delimit]
      omega
  exact (snd encUnary (encList encUnary)).comp hfold

private lemma extNorm_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {w : γ → ℕ}
    {a : γ → List ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extNorm p (w x) (a x)) encIn (encList encUnary) := by
  unfold extNorm; fun_prop

private lemma extOne_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {w : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => extOne p (w x)) encIn (encList encUnary) := by
  unfold extOne; fun_prop

private lemma extConst_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {w c : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => extConst p (w x) (c x)) encIn (encList encUnary) := by
  unfold extConst; fun_prop

private lemma extAdd_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {w : γ → ℕ}
    {a b : γ → List ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extAdd p (w x) (a x) (b x)) encIn (encList encUnary) := by
  unfold extAdd; fun_prop

private lemma extSub_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {w : γ → ℕ}
    {a b : γ → List ℕ} (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extSub p (w x) (a x) (b x)) encIn (encList encUnary) := by
  unfold extSub; fun_prop

private lemma mulXModP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ)
    {d r : γ → List ℕ} (hd : ComputableInPolyTime d encIn (encList encUnary))
    (hr : ComputableInPolyTime r encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => mulXModP p (d x) (r x)) encIn (encList encUnary) := by
  have hdlen : ComputableInPolyTime (fun x => (d x).length) encIn encUnary :=
    (length_list encUnary).comp hd
  unfold mulXModP
  refine mapWithInput (range.comp hdlen) ?_
  have hd' : ComputableInPolyTime (fun q : γ × ℕ => d q.1)
      (encProd encIn encUnary) (encList encUnary) := hd.comp (fst encIn encUnary)
  have hr' : ComputableInPolyTime (fun q : γ × ℕ => r q.1)
      (encProd encIn encUnary) (encList encUnary) := hr.comp (fst encIn encUnary)
  have hdlen' : ComputableInPolyTime (fun q : γ × ℕ => (d q.1).length)
      (encProd encIn encUnary) encUnary := hdlen.comp (fst encIn encUnary)
  have htop : ComputableInPolyTime (fun q : γ × ℕ => (r q.1).getD ((d q.1).length - 1) 0)
      (encProd encIn encUnary) encUnary :=
    listGetDWithInput hr' (unary_sub' hdlen' (const 1)) 0
  have hsh : ComputableInPolyTime
      (fun q : γ × ℕ => if q.2 = 0 then 0 else (r q.1).getD (q.2 - 1) 0)
      (encProd encIn encUnary) encUnary :=
    ite_decide (decide_eq' (snd encIn encUnary) (const 0)) (const 0)
      (listGetDWithInput hr' (unary_sub' (snd encIn encUnary) (const 1)) 0)
  have hdi : ComputableInPolyTime (fun q : γ × ℕ => (d q.1).getD q.2 0)
      (encProd encIn encUnary) encUnary :=
    listGetDWithInput hd' (snd encIn encUnary) 0
  exact unary_mod' (unary_add' (unary_mod' hsh (const p))
    (unary_sub' (const p) (unary_mod' (unary_mul' htop hdi) (const p)))) (const p)

private lemma polyModP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {d a : γ → List ℕ} (hd : ComputableInPolyTime d encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => polyModP p (d x) (a x)) encIn (encList encUnary) := by
  have hdlen : ComputableInPolyTime (fun x => (d x).length) encIn encUnary :=
    (length_list encUnary).comp hd
  let encSt := encProd (encProd encIn (encList encUnary)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (γ × List ℕ) × ℕ =>
        let shifted := mulXModP p (d q.1.1) q.1.2
        (List.range (d q.1.1).length).map fun i =>
          if i = 0 then (shifted.getD 0 0 + q.2) % p else shifted.getD i 0 % p)
      encSt (encList encUnary) := by
    have hγ : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => q.1.1) encSt encIn :=
      (fst (encProd encIn (encList encUnary)) encUnary).fst'
    have hacc : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => q.1.2)
        encSt (encList encUnary) :=
      (fst (encProd encIn (encList encUnary)) encUnary).snd'
    have hsh := mulXModP_pt p (hd.comp hγ) hacc
    refine mapWithInput (range.comp (hdlen.comp hγ)) ?_
    have hsh' := hsh.comp (fst encSt encUnary)
    have hq2 := (snd (encProd encIn (encList encUnary)) encUnary).comp (fst encSt encUnary)
    exact ite_decide (decide_eq' (snd encSt encUnary) (const 0))
      (unary_mod' (unary_add' (listGetDWithInput hsh' (const 0) 0) hq2) (const p))
      (unary_mod' (listGetDWithInput hsh' (snd encSt encUnary) 0) (const p))
  unfold polyModP
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (replicate hdlen (const 0))
    ⟨(listReverse encUnary).comp ha, hstep, inferInstance, inferInstance⟩
    (growth := fun x => (d x).length * (2 * p + 1))
    ⟨(polyBounded hdlen).mul (.const _), fun x st c _ => ?_⟩
  have hle : (encList encUnary ((List.range (d x).length).map fun i =>
      if i = 0 then ((mulXModP p (d x) st).getD 0 0 + c) % p
      else (mulXModP p (d x) st).getD i 0 % p)).length ≤ (d x).length * (2 * p + 1) := by
    refine (length_encList_unary_le_of_lt (B := p) fun y hy => ?_).trans_eq (by simp)
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨i, _, rfl⟩ := hy
    split_ifs <;> exact Nat.mod_lt _ hp
  exact hle.trans (Nat.le_add_left _ _)

private lemma extMul_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g a b : γ → List ℕ} (hg : ComputableInPolyTime g encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary))
    (hb : ComputableInPolyTime b encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extMul p (g x) (a x) (b x)) encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  let encSt := encProd (encProd encIn (encList encUnary)) encUnary
  have hstep : ComputableInPolyTime
      (fun q : (γ × List ℕ) × ℕ =>
        let shifted := mulXModP p (g q.1.1) q.1.2
        (List.range (g q.1.1).length).map fun i =>
          (shifted.getD i 0 + q.2 * (b q.1.1).getD i 0) % p)
      encSt (encList encUnary) := by
    have hγ : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => q.1.1) encSt encIn :=
      (fst (encProd encIn (encList encUnary)) encUnary).fst'
    have hacc : ComputableInPolyTime (fun q : (γ × List ℕ) × ℕ => q.1.2)
        encSt (encList encUnary) :=
      (fst (encProd encIn (encList encUnary)) encUnary).snd'
    have hsh := mulXModP_pt p (hg.comp hγ) hacc
    refine mapWithInput (range.comp (hglen.comp hγ)) ?_
    have hsh' := hsh.comp (fst encSt encUnary)
    have hb' := hb.comp (hγ.comp (fst encSt encUnary))
    have hq2 := (snd (encProd encIn (encList encUnary)) encUnary).comp (fst encSt encUnary)
    exact unary_mod' (unary_add' (listGetDWithInput hsh' (snd encSt encUnary) 0)
      (unary_mul' hq2 (listGetDWithInput hb' (snd encSt encUnary) 0))) (const p)
  unfold extMul
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (replicate hglen (const 0))
    ⟨(listReverse encUnary).comp (extNorm_pt p hglen ha), hstep, inferInstance, inferInstance⟩
    (growth := fun x => (g x).length * (2 * p + 1))
    ⟨(polyBounded hglen).mul (.const _), fun x st c _ => ?_⟩
  have hle : (encList encUnary ((List.range (g x).length).map fun i =>
      ((mulXModP p (g x) st).getD i 0 + c * (b x).getD i 0) % p)).length ≤
      (g x).length * (2 * p + 1) := by
    refine (length_encList_unary_le_of_lt (B := p) fun y hy => ?_).trans_eq (by simp)
    simp only [List.mem_map, List.mem_range] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact Nat.mod_lt _ hp
  exact hle.trans (Nat.le_add_left _ _)

private lemma extListProd_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g : γ → List ℕ} {ls : γ → List (List ℕ)}
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hls : ComputableInPolyTime ls encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => extListProd p (g x) (ls x)) encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have hstep : ComputableInPolyTime
      (fun q : (γ × List ℕ) × List ℕ => extMul p (g q.1.1) q.1.2 q.2)
      (encProd (encProd encIn (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    extMul_pt p hp (hg.comp (fst _ _).fst') (fst _ _).snd' (snd _ _)
  unfold extListProd
  refine foldlWithInput_of_bounded_growth (encA := encList encUnary)
    (encL := encList (encList encUnary))
    (extOne_pt p hglen) ⟨hls, hstep, inferInstance, inferInstance⟩
    (growth := fun x => (g x).length * (2 * p + 1))
    ⟨(polyBounded hglen).mul (.const _), fun x st v _ => ?_⟩
  obtain ⟨hl, hm⟩ := length_and_mem_extMul hp (g x) st v
  have hle := (length_encList_unary_le_of_lt hm).trans_eq (by rw [hl])
  omega

private lemma extListSum_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {w : γ → ℕ} {ls : γ → List (List ℕ)}
    (hw : ComputableInPolyTime w encIn encUnary)
    (hls : ComputableInPolyTime ls encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => extListSum p (w x) (ls x)) encIn (encList encUnary) := by
  have hstep : ComputableInPolyTime
      (fun q : (γ × List ℕ) × List ℕ => extAdd p (w q.1.1) q.1.2 q.2)
      (encProd (encProd encIn (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    extAdd_pt p (hw.comp (fst _ _).fst') (fst _ _).snd' (snd _ _)
  unfold extListSum
  refine foldlWithInput_of_bounded_growth (encA := encList encUnary)
    (encL := encList (encList encUnary))
    (replicate hw (const 0)) ⟨hls, hstep, inferInstance, inferInstance⟩
    (growth := fun x => w x * (2 * p + 1))
    ⟨(polyBounded hw).mul (.const _), fun x st v _ => ?_⟩
  have hle := (length_encList_unary_le_of_lt (mem_extAdd_lt hp (w x) st v)).trans_eq
    (by rw [length_extAdd])
  omega

private lemma listDropLast_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (l x).dropLast) encIn (encList encUnary) := by
  have heq : (fun x => (l x).dropLast) = fun x => (l x).take ((l x).length - 1) := by
    funext x
    exact List.dropLast_eq_take
  rw [heq]
  exact listTakeWithInput hl (unary_sub' ((length_list encUnary).comp hl) (const 1))

private lemma listGetLastD_pt {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => (l x).getLastD 0) encIn encUnary := by
  have hrev (xs : List ℕ) : xs.getLastD 0 = xs.reverse.headD 0 := by
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      cases tl with
      | nil => rfl
      | cons b tl' =>
        rw [List.reverse_cons]
        have hget : (a :: b :: tl').getLastD 0 = (b :: tl').getLastD 0 := rfl
        rw [hget, ih]
        cases h : (b :: tl').reverse with
        | nil => exact absurd (congrArg List.length h) (by simp)
        | cons _ _ => rfl
  have heq : (fun x => (l x).getLastD 0) = fun x => (l x).reverse.headD 0 :=
    funext fun x => hrev (l x)
  rw [heq]
  exact listHeadDWithInput ((listReverse encUnary).comp hl) (const 0)

private lemma isIrreducibleMonicP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q : γ → ℕ} {g : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => isIrreducibleMonicP p (q x) (g x)) encIn encBool := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have hall : ComputableInPolyTime
      (fun x => (List.range (q x)).all fun c =>
        let ds := digitsP p (g x).length c
        if 2 ≤ ds.length && ds.length ≤ (g x).length && ds.getLastD 0 = 1 then
          let d := ds.dropLast
          decide (polyModP p d (g x ++ [1]) ≠ List.replicate d.length 0)
        else true) encIn encBool := by
    refine allWithInput (range.comp hq) ?_
    have hds : ComputableInPolyTime
        (fun t : γ × ℕ => digitsP p (g t.1).length t.2)
        (encProd encIn encUnary) (encList encUnary) :=
      digitsP_pt p hp (hglen.comp (fst encIn encUnary)) (snd encIn encUnary)
    have hd : ComputableInPolyTime
        (fun t : γ × ℕ => (digitsP p (g t.1).length t.2).dropLast)
        (encProd encIn encUnary) (encList encUnary) := listDropLast_pt hds
    have hgl : ComputableInPolyTime
        (fun t : γ × ℕ => (digitsP p (g t.1).length t.2).getLastD 0)
        (encProd encIn encUnary) encUnary := listGetLastD_pt hds
    have hcond : ComputableInPolyTime
        (fun t : γ × ℕ =>
          decide (2 ≤ (digitsP p (g t.1).length t.2).length) &&
          decide ((digitsP p (g t.1).length t.2).length ≤ (g t.1).length) &&
          decide ((digitsP p (g t.1).length t.2).getLastD 0 = 1))
        (encProd encIn encUnary) encBool := by
      have hlen_ds := (length_list encUnary).comp hds
      have hlen_g := hglen.comp (fst encIn encUnary)
      exact bool_and' (bool_and' (unary_le' (const 2) hlen_ds) (unary_le' hlen_ds hlen_g))
        (decide_eq' hgl (const 1))
    have hmod : ComputableInPolyTime
        (fun t : γ × ℕ =>
          polyModP p (digitsP p (g t.1).length t.2).dropLast (g t.1 ++ [1]))
        (encProd encIn encUnary) (encList encUnary) :=
      polyModP_pt p hp hd (listAppend' (hg.comp (fst encIn encUnary)) (const [1]))
    have hrep : ComputableInPolyTime
        (fun t : γ × ℕ => List.replicate (digitsP p (g t.1).length t.2).dropLast.length 0)
        (encProd encIn encUnary) (encList encUnary) :=
      replicate ((length_list encUnary).comp hd) (const 0)
    have hne : ComputableInPolyTime
        (fun t : γ × ℕ =>
          decide (polyModP p (digitsP p (g t.1).length t.2).dropLast (g t.1 ++ [1]) ≠
            List.replicate (digitsP p (g t.1).length t.2).dropLast.length 0))
        (encProd encIn encUnary) encBool := by
      convert bool_not.comp (decide_eq' hmod hrep) using 1
      funext t
      simp
    convert ite' hcond hne (const true) using 1
  unfold isIrreducibleMonicP
  exact bool_and' (unary_le' (const 1) hglen) hall

private lemma leastIrreducibleMonicP_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q w : γ → ℕ} (hq : ComputableInPolyTime q encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => leastIrreducibleMonicP p (q x) (w x))
      encIn (encList encUnary) := by
  unfold leastIrreducibleMonicP
  refine optionElimWithInput
    (findWithInput (range.comp hq)
      (isIrreducibleMonicP_pt p hp (hq.comp (fst _ _))
        (basePDigits_pt p hp (hw.comp (fst _ _)) (snd _ _))))
    (replicate hw (const 0))
    (basePDigits_pt p hp (hw.comp (fst _ _)) (snd _ _))

private lemma extInv_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q : γ → ℕ} {g a : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (ha : ComputableInPolyTime a encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extInv p (q x) (g x) (a x)) encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  unfold extInv
  refine optionElimWithInput
    (findWithInput (range.comp hq)
      (decide_eq'
        (extMul_pt p hp (hg.comp (fst _ _)) (ha.comp (fst _ _))
          (basePDigits_pt p hp (hglen.comp (fst _ _)) (snd _ _)))
        (extOne_pt p (hglen.comp (fst _ _)))))
    (replicate hglen (const 0))
    (basePDigits_pt p hp (hglen.comp (fst _ _)) (snd _ _))

private lemma extLagrangeBasis_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q D u : γ → ℕ} {g z : γ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hD : ComputableInPolyTime D encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hz : ComputableInPolyTime z encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => extLagrangeBasis p (q x) (g x) (D x) (u x) (z x))
      encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  unfold extLagrangeBasis
  refine extListProd_pt p hp hg (mapWithInput (range.comp (unary_add' hD (const 1))) ?_)
  have hglen' := hglen.comp (fst encIn encUnary)
  have hg' := hg.comp (fst encIn encUnary)
  have hq' := hq.comp (fst encIn encUnary)
  have hz' := hz.comp (fst encIn encUnary)
  have hxu := basePDigits_pt p hp hglen' (hu.comp (fst encIn encUnary))
  have hxv := basePDigits_pt p hp hglen' (snd encIn encUnary)
  have hbranch := extMul_pt p hp hg' (extSub_pt p hglen' hz' hxv)
    (extInv_pt p hp hq' hg' (extSub_pt p hglen' hxu hxv))
  exact ite_decide (decide_eq' (snd encIn encUnary) (hu.comp (fst encIn encUnary)))
    (extOne_pt p hglen') hbranch

private lemma extLagrangeEval_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q D : γ → ℕ} {g z : γ → List ℕ} {ys : γ → List (List ℕ)}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hD : ComputableInPolyTime D encIn encUnary)
    (hz : ComputableInPolyTime z encIn (encList encUnary))
    (hys : ComputableInPolyTime ys encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => extLagrangeEval p (q x) (g x) (D x) (z x) (ys x))
      encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  unfold extLagrangeEval
  refine extListSum_pt p hp hglen (mapWithInput (range.comp (unary_add' hD (const 1))) ?_)
  exact extMul_pt p hp (hg.comp (fst _ _))
    (listGetDWithInput (hys.comp (fst _ _)) (snd _ _) [])
    (extLagrangeBasis_pt p hp (hq.comp (fst _ _)) (hg.comp (fst _ _))
      (hD.comp (fst _ _)) (snd _ _) (hz.comp (fst _ _)))

private lemma evalExt_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {g : γ → List ℕ} {φ : γ → CNF ℕ} {xs : γ → List (List ℕ)}
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hxs : ComputableInPolyTime xs encIn (encList (encList encUnary))) :
    ComputableInPolyTime (fun x => evalExt p (g x) (φ x) (xs x)) encIn (encList encUnary) := by
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have hvs : ComputableInPolyTime (fun x => (φ x).distinctVars) encIn (encList encNat) :=
    SAT.computableInPolyTime_distinctVars.comp hφ
  have hφ' : ComputableInPolyTime φ encIn (encList (encList (encProd encNat encBool))) := hφ
  unfold evalExt
  refine extListProd_pt p hp hg (mapWithInput hφ' ?_)
  unfold clauseExt
  let encCl := encList (encProd encNat encBool)
  have hglen1 := hglen.comp (fst encIn encCl)
  have hg1 := hg.comp (fst encIn encCl)
  refine extSub_pt p hglen1 (extOne_pt p hglen1)
    (extListProd_pt p hp hg1 (mapWithInput (snd encIn encCl) ?_))
  unfold falsLitExt
  let encLit := encProd encNat encBool
  have hglen2 := hglen1.comp (fst (encProd encIn encCl) encLit)
  have hvs2 := hvs.comp ((fst encIn encCl).comp (fst (encProd encIn encCl) encLit))
  have hxs2 := hxs.comp ((fst encIn encCl).comp (fst (encProd encIn encCl) encLit))
  have hlit_var : ComputableInPolyTime
      (fun t : (γ × Clause ℕ) × Literal ℕ => t.2.1)
      (encProd (encProd encIn encCl) encLit) encNat :=
    (fst encNat encBool).comp (snd (encProd encIn encCl) encLit)
  have hlit_pol : ComputableInPolyTime
      (fun t : (γ × Clause ℕ) × Literal ℕ => t.2.2)
      (encProd (encProd encIn encCl) encLit) encBool :=
    (snd encNat encBool).comp (snd (encProd encIn encCl) encLit)
  have hidx : ComputableInPolyTime
      (fun t : (γ × Clause ℕ) × Literal ℕ => (φ t.1.1).distinctVars.idxOf t.2.1)
      (encProd (encProd encIn encCl) encLit) encUnary :=
    idxOfWithInput hvs2 hlit_var
  have hval := listGetDWithInput hxs2 hidx []
  exact ite' hlit_pol (extSub_pt p hglen2 (extOne_pt p hglen2) hval) (extNorm_pt p hglen2 hval)

end PolyTimeExt

/-! ### 2. `m`-Round Extension-Field LFKN Sum-Check over `𝔽_{p^w}` -/

/-- State of the `m`-round extension-field sum-check loop. -/
private structure ExtSumCheckState where
  /-- Field values chosen in completed rounds, each a normalized length-`w` digit list. -/
  prefixVals : List (List ℕ)
  /-- Current claimed partial sum in `𝔽_{p^w}`. -/
  claim : List ℕ
  /-- Whether all round checks so far passed. -/
  passed : Bool
  deriving DecidableEq, Repr

/-- Encoding of `ExtSumCheckState` with unary coordinate entries. -/
private enc_structure encExtSumCheckState : ExtSumCheckState where
  prefixVals : (encList (encList encUnary)),
  claim : (encList encUnary),
  passed : encBool

/-- One round of the extension-field sum-check verifier on challenge `z` (a length-`w` vector). -/
private def extSumCheckStep (p q : ℕ) (g : List ℕ) (φ : CNF ℕ)
    (oracle : List (List ℕ) → ℕ → List ℕ) (st : ExtSumCheckState) (z : List ℕ) :
    ExtSumCheckState :=
  if !st.passed then st
  else
    let w := g.length
    let D := φ.vars.length
    let ys := (List.range (D + 1)).map fun u => extNorm p w (oracle st.prefixVals u)
    if extAdd p w (ys.getD 0 []) (ys.getD 1 []) = extNorm p w st.claim then
      let z' := extNorm p w z
      ⟨st.prefixVals ++ [z'], extLagrangeEval p q g D z' ys, true⟩
    else
      ⟨st.prefixVals, List.replicate w 0, false⟩

/-- Run the `m`-round extension-field sum-check verifier over challenges `zs` and perform the
final direct evaluation check against `evalExt p g φ`. -/
def extSumCheckVerify (p q : ℕ) (g : List ℕ) (φ : CNF ℕ) (c₀ : List ℕ)
    (oracle : List (List ℕ) → ℕ → List ℕ) (zs : List (List ℕ)) : Bool :=
  let w := g.length
  let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨[], extNorm p w c₀, true⟩
  final.passed && decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)

/-- Compositional polynomial-time certificate for `extSumCheckVerify`. -/
theorem extSumCheckVerify_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {q : γ → ℕ} {g c₀ : γ → List ℕ} {φ : γ → CNF ℕ} {zs : γ → List (List ℕ)}
    {oracle : γ → List (List ℕ) → ℕ → List ℕ}
    (hq : ComputableInPolyTime q encIn encUnary)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hc₀ : ComputableInPolyTime c₀ encIn (encList encUnary))
    (hzs : ComputableInPolyTime zs encIn (encList (encList encUnary)))
    (horacle : ComputableInPolyTime
      (fun t : (γ × List (List ℕ)) × ℕ => oracle t.1.1 t.1.2 t.2)
      (encProd (encProd encIn (encList (encList encUnary))) encUnary) (encList encUnary)) :
    ComputableInPolyTime
      (fun x => extSumCheckVerify p (q x) (g x) (φ x) (c₀ x) (oracle x) (zs x))
      encIn encBool := by
  open ComputableInPolyTime in
  have hglen : ComputableInPolyTime (fun x => (g x).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have hD : ComputableInPolyTime (fun x => (φ x).vars.length) encIn encUnary := by fun_prop
  have hstep : ComputableInPolyTime
      (fun t : (γ × ExtSumCheckState) × List ℕ =>
        extSumCheckStep p (q t.1.1) (g t.1.1) (φ t.1.1) (oracle t.1.1) t.1.2 t.2)
      (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encExtSumCheckState := by
    unfold extSumCheckStep
    have hγ : ComputableInPolyTime (fun t : (γ × ExtSumCheckState) × List ℕ => t.1.1)
        (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encIn :=
      (fst _ _).fst'
    have hst : ComputableInPolyTime (fun t : (γ × ExtSumCheckState) × List ℕ => t.1.2)
        (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encExtSumCheckState :=
      (fst _ _).snd'
    have hys : ComputableInPolyTime
        (fun t : (γ × ExtSumCheckState) × List ℕ =>
          (List.range ((φ t.1.1).vars.length + 1)).map fun u =>
            extNorm p (g t.1.1).length (oracle t.1.1 t.1.2.prefixVals u))
        (encProd (encProd encIn encExtSumCheckState) (encList encUnary))
        (encList (encList encUnary)) := by
      refine mapWithInput (range.comp (unary_add' (hD.comp hγ) (const 1))) ?_
      have hor : ComputableInPolyTime
          (fun s : ((γ × ExtSumCheckState) × List ℕ) × ℕ =>
            oracle s.1.1.1 s.1.1.2.prefixVals s.2)
          (encProd (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encUnary)
          (encList encUnary) :=
        horacle.comp (((hγ.comp (fst _ _)).prod
          (encExtSumCheckState_prefixVals_polyTime (hst.comp (fst _ _)))).prod (snd _ _))
      exact extNorm_pt p (hglen.comp (hγ.comp (fst _ _))) hor
    have h0 := listGetDWithInput hys (const 0) []
    have h1 := listGetDWithInput hys (const 1) []
    have hcond := decide_eq' (extAdd_pt p (hglen.comp hγ) h0 h1)
      (extNorm_pt p (hglen.comp hγ) (encExtSumCheckState_claim_polyTime hst))
    have hz' := extNorm_pt p (hglen.comp hγ) (snd _ _)
    have hlag := extLagrangeEval_pt p hp (hq.comp hγ) (hg.comp hγ) (hD.comp hγ) hz' hys
    have hbranch1 : ComputableInPolyTime
        (fun t : (γ × ExtSumCheckState) × List ℕ =>
          (⟨t.1.2.prefixVals ++ [extNorm p (g t.1.1).length t.2],
            extLagrangeEval p (q t.1.1) (g t.1.1) (φ t.1.1).vars.length
              (extNorm p (g t.1.1).length t.2)
              ((List.range ((φ t.1.1).vars.length + 1)).map fun u =>
                extNorm p (g t.1.1).length (oracle t.1.1 t.1.2.prefixVals u)),
            true⟩ : ExtSumCheckState))
        (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encExtSumCheckState :=
      encExtSumCheckState_mk_polyTime
        (listAppend' (encExtSumCheckState_prefixVals_polyTime hst) (cons' hz' (const [])))
        hlag (const true)
    have hbranch2 : ComputableInPolyTime
        (fun t : (γ × ExtSumCheckState) × List ℕ =>
          (⟨t.1.2.prefixVals, List.replicate (g t.1.1).length 0, false⟩ : ExtSumCheckState))
        (encProd (encProd encIn encExtSumCheckState) (encList encUnary)) encExtSumCheckState :=
      encExtSumCheckState_mk_polyTime (encExtSumCheckState_prefixVals_polyTime hst)
        (replicate (hglen.comp hγ) (const 0)) (const false)
    exact ite' (bool_not.comp (encExtSumCheckState_passed_polyTime hst)) hst
      (ite_decide hcond hbranch1 hbranch2)
  have hfold : ComputableInPolyTime
      (fun x => (zs x).foldl (extSumCheckStep p (q x) (g x) (φ x) (oracle x))
        ⟨[], extNorm p (g x).length (c₀ x), true⟩)
      encIn encExtSumCheckState := by
    refine foldlWithInput_of_bounded_growth (encA := encList encUnary)
      (encL := encList (encList encUnary))
      (encExtSumCheckState_mk_polyTime (const []) (extNorm_pt p hglen hc₀) (const true))
      ⟨hzs, hstep, inferInstance, inferInstance⟩
      (growth := fun x => 8 * ((g x).length * (2 * p + 1)) + 16)
      ⟨((PolyBounded.const 8).mul ((polyBounded hglen).mul (.const _))).add (.const 16),
        fun x st z _ => ?_⟩
    unfold extSumCheckStep
    dsimp only
    split_ifs
    · omega
    · have hz_le : (encList encUnary (extNorm p (g x).length z)).length ≤
          (g x).length * (2 * p + 1) := by
        simpa only [length_extNorm] using
          length_encList_unary_le_of_lt (mem_extNorm_lt hp (g x).length z)
      obtain ⟨hl_len, hl_lt⟩ := length_and_mem_extLagrangeEval hp (q x) (g x) (φ x).vars.length
        (extNorm p (g x).length z)
        ((List.range ((φ x).vars.length + 1)).map fun u =>
          extNorm p (g x).length (oracle x st.prefixVals u))
      have hlag_le := (length_encList_unary_le_of_lt hl_lt).trans_eq (by rw [hl_len])
      simp only [encExtSumCheckState_apply, encExtSumCheckStateFields, length_encProd,
        encBool_apply, List.length_singleton, encList_append, encList_cons, encList_nil,
        List.length_append, List.length_nil, length_delimit]
      omega
    · have hrep_le : (encList encUnary (List.replicate (g x).length 0)).length ≤
          (g x).length * (2 * p + 1) := by
        refine (length_encList_unary_le_of_lt (B := p) fun y hy => ?_).trans_eq (by simp)
        rw [List.mem_replicate] at hy
        exact hy.2 ▸ hp
      simp only [encExtSumCheckState_apply, encExtSumCheckStateFields, length_encProd,
        encBool_apply, List.length_singleton]
      omega
  unfold extSumCheckVerify
  exact bool_and' (encExtSumCheckState_passed_polyTime hfold)
    (decide_eq' (extNorm_pt p hglen (encExtSumCheckState_claim_polyTime hfold))
      (evalExt_pt p hp hg hφ (encExtSumCheckState_prefixVals_polyTime hfold)))

private theorem foldl_extSumCheckStep_of_passed_false (p q : ℕ) (g : List ℕ) (φ : CNF ℕ)
    (oracle : List (List ℕ) → ℕ → List ℕ) (st : ExtSumCheckState) (h : st.passed = false)
    (zs : List (List ℕ)) :
    zs.foldl (extSumCheckStep p q g φ oracle) st = st := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons]
    simp only [extSumCheckStep, h, Bool.not_false, ↓reduceIte]
    exact ih

private theorem foldl_extSumCheckStep_complete {p : ℕ} [Fact p.Prime] {g : List ℕ}
    (hg : 1 ≤ g.length) [Fact (Irreducible (monicPoly p g))] (φ : CNF ℕ)
    (hD : φ.vars.length < p ^ g.length) (oracle : List (List ℕ) → ℕ → List ℕ)
    (honest : ∀ r : List (List ℕ), r.length < φ.numVars →
      (∀ v ∈ r, v.length = g.length ∧ ∀ a ∈ v, a < p) →
      ∀ u ≤ φ.vars.length,
        mkElem p g (oracle r u) =
          ModSumCheck.partialSum φ ((r ++ [basePDigits p g.length u]).map (mkElem p g))) :
    ∀ (zs r : List (List ℕ)) (c : List ℕ), r.length + zs.length = φ.numVars →
      (∀ v ∈ r, v.length = g.length ∧ ∀ a ∈ v, a < p) →
      mkElem p g c = ModSumCheck.partialSum φ (r.map (mkElem p g)) →
      let final := zs.foldl (extSumCheckStep p (p ^ g.length) g φ oracle) ⟨r, c, true⟩
      final.passed = true ∧ final.prefixVals.length = φ.numVars ∧
        mkElem p g final.claim = ModSumCheck.partialSum φ (final.prefixVals.map (mkElem p g)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Field (AdjoinRoot (monicPoly p g)) := AdjoinRoot.instField
  intro zs
  induction zs with
  | nil =>
    intro r c hlen _ hc
    exact ⟨rfl, by simpa using hlen, hc⟩
  | cons z zs ih =>
    intro r c hlen hr hc
    have hrm : r.length < φ.numVars := by simp only [List.length_cons] at hlen; omega
    have hD1 : 1 ≤ φ.vars.length :=
      (Nat.succ_le_of_lt (Nat.zero_le r.length |>.trans_lt hrm)).trans
        (CNF.numVars_le_length_vars φ)
    set w := g.length
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => extNorm p w (oracle r u)
    have hys_get (u : ℕ) (hu : u ≤ D) :
        mkElem p g (ys.getD u []) =
          (ModSumCheck.partialSumPoly φ (r.map (mkElem p g))).eval
            (mkElem p g (basePDigits p w u)) := by
      have hu' : u < ys.length := by simp only [ys, List.length_map, List.length_range]; omega
      rw [List.getD_eq_getElem _ _ hu']
      simp only [ys, List.getElem_map, List.getElem_range]
      rw [mkElem_extNorm, honest r hrm hr u hu, ModSumCheck.eval_partialSumPoly,
        List.map_append, List.map_singleton]
    have hnode0 : mkElem p g (basePDigits p w 0) = 0 := by
      rw [basePDigits_zero_val, mkElem, polyOfList_extNorm_eq List.length_replicate.le,
        polyOfList_replicate_zero, map_zero]
    have hnode1 : mkElem p g (basePDigits p w 1) = 1 := by
      rw [basePDigits_one_val hp.one_lt hg]
      have heq : 1 :: List.replicate (w - 1) 0 = extOne p w := by
        refine List.ext_getElem (by simp [extOne]; omega) fun i hi₁ hi₂ => ?_
        cases i with
        | zero => simp [extOne, Nat.mod_eq_of_lt hp.one_lt]
        | succ i => simp [extOne]
      rw [heq, mkElem_extOne hg]
    have hchk_mk : mkElem p g (extAdd p w (ys.getD 0 []) (ys.getD 1 [])) =
        mkElem p g (extNorm p w c) := by
      rw [mkElem_extAdd (p := p), mkElem_extNorm, hys_get 0 (Nat.zero_le D), hys_get 1 hD1,
        hnode0, hnode1, eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm), hc]
    have hchk : extAdd p w (ys.getD 0 []) (ys.getD 1 []) = extNorm p w c := by
      have hnorm := (extNorm_eq_iff_mkElem_eq (p := p) (g := g) _ _).1 hchk_mk
      rwa [extNorm_eq_self (length_extAdd p w _ _) (mem_extAdd_lt hp.pos w _ _),
        extNorm_extNorm] at hnorm
    have hstep : extSumCheckStep p (p ^ w) g φ oracle ⟨r, c, true⟩ z =
        ⟨r ++ [extNorm p w z], extLagrangeEval p (p ^ w) g D (extNorm p w z) ys, true⟩ := by
      simp only [extSumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, w, D, ys, hchk]
    rw [List.foldl_cons, hstep]
    refine ih (r ++ [extNorm p w z]) (extLagrangeEval p (p ^ w) g D (extNorm p w z) ys)
      (by
        simp only [List.length_cons] at hlen
        simp only [List.length_append, List.length_singleton]
        omega)
      (fun v hv => by
        rcases List.mem_append.1 hv with hv | hv
        · exact hr v hv
        · rw [List.mem_singleton.1 hv]
          exact ⟨length_extNorm p w z, mem_extNorm_lt hp.pos w z⟩) ?_
    rw [mkElem_extLagrangeEval hg hD]
    have hdeg : (ModSumCheck.partialSumPoly φ (r.map (mkElem p g))).degree <
        (Finset.range (D + 1)).card := by
      rw [Finset.card_range]
      exact (Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.2 (ModSumCheck.natDegree_partialSumPoly_le φ _))).trans_lt
        (WithBot.coe_lt_coe.2 (Nat.lt_succ_self D))
    have hinterp := Lagrange.eq_interpolate (node_injOn_range (p := p) (g := g) hD) hdeg
    have hcongr : Lagrange.interpolate (Finset.range (D + 1))
          (fun v : ℕ => mkElem p g (basePDigits p w v))
          (fun u => mkElem p g (ys.getD u [])) =
        Lagrange.interpolate (Finset.range (D + 1))
          (fun v : ℕ => mkElem p g (basePDigits p w v))
          (fun u => (ModSumCheck.partialSumPoly φ (r.map (mkElem p g))).eval
            (mkElem p g (basePDigits p w u))) := by
      simp only [Lagrange.interpolate_apply]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [hys_get u (Nat.lt_succ_iff.1 (Finset.mem_range.1 hu))]
    rw [hcongr, ← hinterp, ModSumCheck.eval_partialSumPoly, List.map_append, List.map_singleton]

/-- **Completeness of extension-field sum-check**: against an honest prover oracle answering
`ModSumCheck.partialSum` in `AdjoinRoot (monicPoly p g)`, `extSumCheckVerify` accepts every
challenge tuple of length `φ.numVars`. -/
theorem extSumCheckVerify_complete {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    [Fact (Irreducible (monicPoly p g))] (φ : CNF ℕ) (hD : φ.vars.length < p ^ g.length)
    (c₀ : List ℕ) (hc₀ : mkElem p g c₀ = (SharpSAT φ : AdjoinRoot (monicPoly p g)))
    (oracle : List (List ℕ) → ℕ → List ℕ)
    (honest : ∀ r : List (List ℕ), r.length < φ.numVars →
      (∀ v ∈ r, v.length = g.length ∧ ∀ a ∈ v, a < p) →
      ∀ u ≤ φ.vars.length,
        mkElem p g (oracle r u) =
          ModSumCheck.partialSum φ ((r ++ [basePDigits p g.length u]).map (mkElem p g)))
    (zs : List (List ℕ)) (hzs : zs.length = φ.numVars) :
    extSumCheckVerify p (p ^ g.length) g φ c₀ oracle zs = true := by
  have hp : p.Prime := Fact.out
  have hrun := foldl_extSumCheckStep_complete hg φ hD oracle honest zs [] (extNorm p g.length c₀)
    (by simp [hzs]) (by simp) (by rw [mkElem_extNorm, hc₀, List.map_nil, partialSum_nil])
  obtain ⟨hpass, hlen, hclaim⟩ := hrun
  unfold extSumCheckVerify
  simp only [Bool.and_eq_true, decide_eq_true_eq, hpass, true_and]
  have hmk : mkElem p g (extNorm p g.length (zs.foldl
      (extSumCheckStep p (p ^ g.length) g φ oracle) ⟨[], extNorm p g.length c₀, true⟩).claim) =
      mkElem p g (evalExt p g φ (zs.foldl (extSumCheckStep p (p ^ g.length) g φ oracle)
        ⟨[], extNorm p g.length c₀, true⟩).prefixVals) := by
    rw [mkElem_extNorm, hclaim, ModSumCheck.partialSum_of_length_eq φ (by simp [hlen]),
      mkElem_evalExt hg]
    refine ModSumCheck.cnfPoly_congr fun v _ => ?_
    rw [← mkElem_nil p g, List.getD_map]
  have hnorm := (extNorm_eq_iff_mkElem_eq (p := p) (g := g) _ _).1 hmk
  obtain ⟨hel, hem⟩ := length_and_mem_evalExt hp.pos g φ _
  rwa [extNorm_extNorm, extNorm_eq_self hel hem] at hnorm

/-- At most `2 * 2 ^ W / q` binary words of width `W` map to a given field element of
`AdjoinRoot (monicPoly p g)` via `basePDigits p w (binaryValue u % p ^ w)`. -/
private theorem mul_card_filter_ext_eq_le {p W : ℕ} [Fact p.Prime] {g : List ℕ}
    (hqW : p ^ g.length ≤ 2 ^ W) (a : AdjoinRoot (monicPoly p g)) :
    p ^ g.length * (Finset.univ.filter fun u : Fin W → Bool =>
      mkElem p g (basePDigits p g.length (BitString.binaryValue (List.ofFn u) % p ^ g.length)) =
        a).card ≤ 2 * 2 ^ W := by
  have hp : p.Prime := Fact.out
  set q := p ^ g.length
  have hq_pos : 0 < q := pow_pos hp.pos _
  have hcard : (Finset.univ.filter fun u : Fin W → Bool =>
      mkElem p g (basePDigits p g.length (BitString.binaryValue (List.ofFn u) % q)) = a).card ≤
      2 ^ W / q + 1 := by
    calc (Finset.univ.filter fun u : Fin W → Bool =>
          mkElem p g (basePDigits p g.length (BitString.binaryValue (List.ofFn u) % q)) = a).card
        ≤ (Finset.range (2 ^ W / q + 1)).card := by
          refine Finset.card_le_card_of_injOn
            (fun u => BitString.binaryValue (List.ofFn u) / q) (fun u _ => ?_)
            (fun u hu v hv huv => ?_)
          · simp only [Finset.coe_range, Set.mem_Iio]
            have hlt : BitString.binaryValue (List.ofFn u) < 2 ^ W := by
              simpa only [List.length_ofFn] using BitString.binaryValue_lt_two_pow (List.ofFn u)
            exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hu hv
            have hmk : mkElem p g (basePDigits p g.length
                (BitString.binaryValue (List.ofFn u) % q)) =
              mkElem p g (basePDigits p g.length
                (BitString.binaryValue (List.ofFn v) % q)) := hu.trans hv.symm
            have hnorm := (extNorm_eq_iff_mkElem_eq (p := p) (g := g) _ _).1 hmk
            rw [extNorm_eq_self (length_basePDigits p g.length _)
                (mem_basePDigits_lt hp.pos g.length _),
              extNorm_eq_self (length_basePDigits p g.length _)
                (mem_basePDigits_lt hp.pos g.length _)] at hnorm
            have hmod : BitString.binaryValue (List.ofFn u) % q =
                BitString.binaryValue (List.ofFn v) % q := by
              have hfb := congrArg (Polynomial.evalCoeffList p) hnorm
              rwa [evalCoeffList_basePDigits hp.pos g.length _ (Nat.mod_lt _ hq_pos),
                evalCoeffList_basePDigits hp.pos g.length _ (Nat.mod_lt _ hq_pos)] at hfb
            have heq : BitString.binaryValue (List.ofFn u) =
                BitString.binaryValue (List.ofFn v) := by
              have hdiv : BitString.binaryValue (List.ofFn u) / q =
                  BitString.binaryValue (List.ofFn v) / q := huv
              rw [← Nat.div_add_mod (BitString.binaryValue (List.ofFn u)) q,
                ← Nat.div_add_mod (BitString.binaryValue (List.ofFn v)) q, hdiv, hmod]
            have hlist := BitString.binaryValue_injective_of_length_eq (by simp) heq
            funext i
            have := congrArg (fun l => l.getD i.val false) hlist
            rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
              List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),
              List.getElem_ofFn, List.getElem_ofFn] at this
            exact this
      _ = 2 ^ W / q + 1 := Finset.card_range _
  have hmul := Nat.div_mul_le_self (2 ^ W) q
  calc q * (Finset.univ.filter _).card ≤ q * (2 ^ W / q + 1) := Nat.mul_le_mul_left q hcard
    _ = 2 ^ W / q * q + q := by ring
    _ ≤ 2 ^ W + 2 ^ W := Nat.add_le_add hmul hqW
    _ = 2 * 2 ^ W := by ring

private theorem extSumCheck_sound_aux {p W : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    [Fact (Irreducible (monicPoly p g))] (φ : CNF ℕ) (hD : φ.vars.length < p ^ g.length)
    (hqW : p ^ g.length ≤ 2 ^ W) (oracle : List (List ℕ) → ℕ → List ℕ) :
    ∀ (k : ℕ) (r : List (List ℕ)) (c : List ℕ), r.length + k = φ.numVars →
      mkElem p g c ≠ ModSumCheck.partialSum φ (r.map (mkElem p g)) →
      p ^ g.length * (Finset.univ.filter fun u : Fin k → Fin W → Bool =>
        let zs := List.ofFn fun j : Fin k =>
          basePDigits p g.length (BitString.binaryValue (List.ofFn (u j)) % p ^ g.length)
        let final := zs.foldl (extSumCheckStep p (p ^ g.length) g φ oracle) ⟨r, c, true⟩
        (final.passed &&
          decide (extNorm p g.length final.claim = evalExt p g φ final.prefixVals)) = true).card ≤
        2 * k * φ.vars.length * (2 ^ W) ^ k := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let : Field (AdjoinRoot (monicPoly p g)) := AdjoinRoot.instField
  set w := g.length
  set q := p ^ w
  intro k
  induction k with
  | zero =>
    intro r c hlen hc
    have hrm : r.length = φ.numVars := by omega
    have hne : extNorm p w c ≠ evalExt p g φ r := by
      intro heq
      apply hc
      have hmk := congrArg (mkElem p g) heq
      rw [mkElem_extNorm, mkElem_evalExt hg] at hmk
      rw [ModSumCheck.partialSum_of_length_eq φ (by simp [hrm]), hmk]
      refine ModSumCheck.cnfPoly_congr fun v _ => ?_
      rw [← mkElem_nil p g, List.getD_map]
    have hempty : (Finset.univ.filter fun u : Fin 0 → Fin W → Bool =>
        let zs := List.ofFn fun j : Fin 0 =>
          basePDigits p w (BitString.binaryValue (List.ofFn (u j)) % q)
        let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨r, c, true⟩
        (final.passed &&
          decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true) = ∅ := by
      ext u
      simp [hne]
    rw [hempty, Finset.card_empty, mul_zero]
    exact Nat.zero_le _
  | succ k ih =>
    intro r c hlen hc
    have hrm : r.length < φ.numVars := by omega
    have hD1 : 1 ≤ φ.vars.length :=
      (Nat.succ_le_of_lt (Nat.zero_le r.length |>.trans_lt hrm)).trans
        (CNF.numVars_le_length_vars φ)
    set D := φ.vars.length
    set ys := (List.range (D + 1)).map fun u => extNorm p w (oracle r u)
    by_cases hchk : extAdd p w (ys.getD 0 []) (ys.getD 1 []) = extNorm p w c
    · let Q : Polynomial (AdjoinRoot (monicPoly p g)) :=
        Lagrange.interpolate (Finset.range (D + 1))
          (fun v : ℕ => mkElem p g (basePDigits p w v))
          (fun u => mkElem p g (ys.getD u []))
      let S : Polynomial (AdjoinRoot (monicPoly p g)) :=
        ModSumCheck.partialSumPoly φ (r.map (mkElem p g))
      have hnode0 : mkElem p g (basePDigits p w 0) = 0 := by
        rw [basePDigits_zero_val, mkElem, polyOfList_extNorm_eq List.length_replicate.le,
          polyOfList_replicate_zero, map_zero]
      have hnode1 : mkElem p g (basePDigits p w 1) = 1 := by
        rw [basePDigits_one_val hp.one_lt hg]
        have heq : 1 :: List.replicate (w - 1) 0 = extOne p w := by
          refine List.ext_getElem (by simp [extOne]; omega) fun i hi₁ hi₂ => ?_
          cases i with
          | zero => simp [extOne, Nat.mod_eq_of_lt hp.one_lt]
          | succ i => simp [extOne]
        rw [heq, mkElem_extOne hg]
      have hQ0 : Q.eval 0 = mkElem p g (ys.getD 0 []) := by
        rw [← hnode0]
        exact Lagrange.eval_interpolate_at_node
          (r := fun u => mkElem p g (ys.getD u []))
          (node_injOn_range (p := p) (g := g) hD) (Finset.mem_range.2 (Nat.succ_pos D))
      have hQ1 : Q.eval 1 = mkElem p g (ys.getD 1 []) := by
        rw [← hnode1]
        exact Lagrange.eval_interpolate_at_node
          (r := fun u => mkElem p g (ys.getD u []))
          (node_injOn_range (p := p) (g := g) hD) (Finset.mem_range.2 (by omega : 1 < D + 1))
      have hQS_ne : Q - S ≠ 0 := by
        intro h0
        have hQS : Q = S := sub_eq_zero.1 h0
        apply hc
        have hsum : mkElem p g c = mkElem p g (ys.getD 0 []) + mkElem p g (ys.getD 1 []) := by
          rw [← mkElem_extNorm p g c, ← hchk, mkElem_extAdd]
        rw [hsum, ← hQ0, ← hQ1, hQS,
          ModSumCheck.eval_zero_add_eval_one_partialSumPoly φ (by simpa using hrm)]
      have hQdeg : Q.natDegree ≤ D := by
        have hlt := Lagrange.degree_interpolate_lt (fun u => mkElem p g (ys.getD u []))
          (node_injOn_range (p := p) (g := g) hD)
        rw [Finset.card_range] at hlt
        by_cases hQ0' : Q = 0
        · simp [hQ0']
        · rw [Polynomial.degree_eq_natDegree hQ0'] at hlt
          exact Nat.lt_succ_iff.1 (WithBot.coe_lt_coe.1 hlt)
      have hQS_deg : (Q - S).natDegree ≤ D :=
        (Polynomial.natDegree_sub_le Q S).trans
          (max_le hQdeg (ModSumCheck.natDegree_partialSumPoly_le φ _))
      let Bad : Finset (AdjoinRoot (monicPoly p g)) := (Q - S).roots.toFinset
      have hBad_card : Bad.card ≤ D :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hQS_deg)
      let accPred (u₀ : Fin W → Bool) (u' : Fin k → Fin W → Bool) : Prop :=
        let z := basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)
        let zs := List.ofFn fun j : Fin k =>
          basePDigits p w (BitString.binaryValue (List.ofFn (u' j)) % q)
        let final := zs.foldl (extSumCheckStep p q g φ oracle)
          ⟨r ++ [z], extLagrangeEval p q g D z ys, true⟩
        (final.passed &&
          decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true
      have hsplit : (Finset.univ.filter fun u : Fin (k + 1) → Fin W → Bool =>
          let zs := List.ofFn fun j : Fin (k + 1) =>
            basePDigits p w (BitString.binaryValue (List.ofFn (u j)) % q)
          let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨r, c, true⟩
          (final.passed &&
            decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true).card =
          ∑ u₀ : Fin W → Bool, (Finset.univ.filter fun u' : Fin k → Fin W → Bool =>
            accPred u₀ u').card := by
        classical
        rw [← Finset.card_map
          (Fin.consEquiv fun _ : Fin (k + 1) => Fin W → Bool).symm.toEmbedding]
        have hmap : (Finset.univ.filter fun u : Fin (k + 1) → Fin W → Bool =>
            let zs := List.ofFn fun j : Fin (k + 1) =>
              basePDigits p w (BitString.binaryValue (List.ofFn (u j)) % q)
            let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨r, c, true⟩
            (final.passed &&
              decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true).map
              (Fin.consEquiv fun _ : Fin (k + 1) => Fin W → Bool).symm.toEmbedding =
            Finset.univ.filter fun x : (Fin W → Bool) × (Fin k → Fin W → Bool) =>
              accPred x.1 x.2 := by
          ext ⟨u₀, u'⟩
          simp only [Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter, Finset.mem_univ,
            true_and]
          change (let zs := List.ofFn (fun j : Fin (k + 1) =>
              basePDigits p w
                (BitString.binaryValue
                  (List.ofFn (Fin.cons (α := fun _ => Fin W → Bool) u₀ u' j)) % q));
            let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨r, c, true⟩;
            (final.passed &&
              decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true) ↔ _
          have hcons : (List.ofFn fun j : Fin (k + 1) =>
                basePDigits p w
                  (BitString.binaryValue
                    (List.ofFn (Fin.cons (α := fun _ => Fin W → Bool) u₀ u' j)) % q)) =
              basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q) ::
                List.ofFn fun j : Fin k =>
                  basePDigits p w (BitString.binaryValue (List.ofFn (u' j)) % q) := by
            rw [List.ofFn_succ]
            simp
          have hnorm_z : extNorm p w
              (basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)) =
              basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q) :=
            extNorm_eq_self (length_basePDigits p w _) (mem_basePDigits_lt hp.pos w _)
          have hstep : extSumCheckStep p q g φ oracle ⟨r, c, true⟩
              (basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)) =
              ⟨r ++ [basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)],
                extLagrangeEval p q g D
                  (basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)) ys, true⟩ := by
            simp only [extSumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, w, D, ys,
              hchk, hnorm_z]
          simp only [hcons, List.foldl_cons, hstep, accPred]
        rw [hmap, Finset.card_filter, Fintype.sum_prod_type]
        simp only [Finset.card_filter]
      rw [hsplit]
      let isBad (u₀ : Fin W → Bool) : Prop :=
        mkElem p g (basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)) ∈ Bad
      classical
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) isBad, mul_add]
      have hbad_sum : q * ∑ u₀ ∈ Finset.univ.filter isBad,
          (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
          2 * D * (2 ^ W) ^ (k + 1) := by
        have htriv (u₀ : Fin W → Bool) :
            (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
              (2 ^ W) ^ k :=
          (Finset.card_filter_le _ _).trans_eq (by simp)
        have hbad_u0 : q * (Finset.univ.filter isBad).card ≤ 2 * D * 2 ^ W := by
          have hsub : Finset.univ.filter isBad ⊆ Bad.biUnion fun a =>
              Finset.univ.filter fun u₀ : Fin W → Bool =>
                mkElem p g (basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)) = a := by
            intro u₀ hu₀
            exact Finset.mem_biUnion.2 ⟨_, (Finset.mem_filter.1 hu₀).2, by simp⟩
          calc q * (Finset.univ.filter isBad).card
              ≤ q * ∑ a ∈ Bad, (Finset.univ.filter fun u₀ : Fin W → Bool =>
                  mkElem p g (basePDigits p w
                    (BitString.binaryValue (List.ofFn u₀) % q)) = a).card :=
                Nat.mul_le_mul_left q ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
            _ = ∑ a ∈ Bad, q * (Finset.univ.filter fun u₀ : Fin W → Bool =>
                  mkElem p g (basePDigits p w
                    (BitString.binaryValue (List.ofFn u₀) % q)) = a).card :=
                Finset.mul_sum ..
            _ ≤ ∑ _a ∈ Bad, 2 * 2 ^ W :=
                Finset.sum_le_sum fun a _ => mul_card_filter_ext_eq_le hqW a
            _ = Bad.card * (2 * 2 ^ W) := by simp
            _ ≤ D * (2 * 2 ^ W) := Nat.mul_le_mul_right _ hBad_card
            _ = 2 * D * 2 ^ W := by ring
        calc q * ∑ u₀ ∈ Finset.univ.filter isBad,
              (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card
            ≤ q * ∑ _u₀ ∈ Finset.univ.filter isBad, (2 ^ W) ^ k :=
              Nat.mul_le_mul_left q (Finset.sum_le_sum fun u₀ _ => htriv u₀)
          _ = (q * (Finset.univ.filter isBad).card) * (2 ^ W) ^ k := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ (2 * D * 2 ^ W) * (2 ^ W) ^ k := Nat.mul_le_mul_right _ hbad_u0
          _ = 2 * D * (2 ^ W) ^ (k + 1) := by rw [pow_succ]; ring
      have hgood_sum : q * ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
          (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card ≤
          2 * k * D * (2 ^ W) ^ (k + 1) := by
        rw [Finset.mul_sum]
        calc ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
              q * (Finset.univ.filter fun u' : Fin k → Fin W → Bool => accPred u₀ u').card
            ≤ ∑ _u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀),
              2 * k * D * (2 ^ W) ^ k := by
              refine Finset.sum_le_sum fun u₀ hu₀ => ?_
              have hnot : ¬isBad u₀ := (Finset.mem_filter.1 hu₀).2
              set z := basePDigits p w (BitString.binaryValue (List.ofFn u₀) % q)
              have hne : mkElem p g (extLagrangeEval p q g D z ys) ≠
                  ModSumCheck.partialSum φ ((r ++ [z]).map (mkElem p g)) := by
                rw [mkElem_extLagrangeEval hg hD, List.map_append, List.map_singleton,
                  ← ModSumCheck.eval_partialSumPoly]
                intro heq
                apply hnot
                dsimp only [isBad, Bad]
                rw [Multiset.mem_toFinset, Polynomial.mem_roots hQS_ne, Polynomial.IsRoot,
                  Polynomial.eval_sub, sub_eq_zero]
                exact heq
              exact ih (r ++ [z]) (extLagrangeEval p q g D z ys) (by simp; omega) hne
          _ = (Finset.univ.filter (fun u₀ : Fin W → Bool => ¬isBad u₀)).card *
                (2 * k * D * (2 ^ W) ^ k) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ W * (2 * k * D * (2 ^ W) ^ k) :=
              Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
          _ = 2 * k * D * (2 ^ W) ^ (k + 1) := by rw [pow_succ]; ring
      calc q * ∑ u₀ ∈ Finset.univ.filter isBad, _ +
            q * ∑ u₀ ∈ Finset.univ.filter (fun u₀ => ¬isBad u₀), _
          ≤ 2 * D * (2 ^ W) ^ (k + 1) + 2 * k * D * (2 ^ W) ^ (k + 1) :=
            Nat.add_le_add hbad_sum hgood_sum
        _ = 2 * (k + 1) * D * (2 ^ W) ^ (k + 1) := by ring
    · have hempty : (Finset.univ.filter fun u : Fin (k + 1) → Fin W → Bool =>
          let zs := List.ofFn fun j : Fin (k + 1) =>
            basePDigits p w (BitString.binaryValue (List.ofFn (u j)) % q)
          let final := zs.foldl (extSumCheckStep p q g φ oracle) ⟨r, c, true⟩
          (final.passed &&
            decide (extNorm p w final.claim = evalExt p g φ final.prefixVals)) = true) = ∅ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [List.ofFn_succ, List.foldl_cons]
        have hstep : extSumCheckStep p q g φ oracle ⟨r, c, true⟩
            (basePDigits p w (BitString.binaryValue (List.ofFn (u 0)) % q)) =
            ⟨r, List.replicate w 0, false⟩ := by
          simp only [extSumCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, w, D, ys, hchk]
        rw [hstep, foldl_extSumCheckStep_of_passed_false _ _ _ _ _ _ rfl]
        simp
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _

/-- **Soundness of extension-field sum-check**: if `monicPoly p g` is irreducible of degree `w ≥ 1`,
`φ.vars.length < p ^ w ≤ 2 ^ W`, and `mkElem p g c₀ ≠ (SharpSAT φ : AdjoinRoot (monicPoly p g))`,
then against every stateless oracle, at most a `2 * φ.numVars * φ.vars.length / p ^ w` fraction of
`(φ.numVars * W)`-bit challenge strings are accepted. -/
theorem extSumCheckVerify_sound {p W : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    [Fact (Irreducible (monicPoly p g))] (φ : CNF ℕ) (hD : φ.vars.length < p ^ g.length)
    (hqW : p ^ g.length ≤ 2 ^ W) (c₀ : List ℕ)
    (hc₀ : mkElem p g c₀ ≠ (SharpSAT φ : AdjoinRoot (monicPoly p g)))
    (oracle : List (List ℕ) → ℕ → List ℕ) :
    p ^ g.length * (Finset.univ.filter fun v : Fin (φ.numVars * W) → Bool =>
      extSumCheckVerify p (p ^ g.length) g φ c₀ oracle
        ((BitString.listRows φ.numVars W (List.ofFn v)).map fun row =>
          basePDigits p g.length (BitString.binaryValue row % p ^ g.length)) = true).card ≤
      2 * φ.numVars * φ.vars.length * 2 ^ (φ.numVars * W) := by
  have hmain := extSumCheck_sound_aux hg φ hD hqW oracle φ.numVars [] (extNorm p g.length c₀)
    (by simp) (by rw [mkElem_extNorm, List.map_nil, ModSumCheck.partialSum_nil]; exact hc₀)
  rw [← pow_mul, Nat.mul_comm W] at hmain
  refine (Nat.mul_le_mul_left (p ^ g.length) ?_).trans hmain
  refine le_of_eq (Finset.card_equiv BitString.blocksEquiv fun v => ?_)
  have hrows : (BitString.listRows φ.numVars W (List.ofFn v)).map
      (fun row => basePDigits p g.length (BitString.binaryValue row % p ^ g.length)) =
      List.ofFn fun j : Fin φ.numVars =>
        basePDigits p g.length
          (BitString.binaryValue (List.ofFn (BitString.blocksEquiv v j)) % p ^ g.length) := by
    rw [BitString.listRows_eq_ofFn, BitString.ofList_ofFn, List.map_ofFn]
    rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrows]
  rfl

end ModSumCheck

/-! ### 3. `ModP p` Prover Oracle and `ModP p ⊆ P/poly → ModP p ⊆ MA` -/

section ModPCollapse


/-- A query to the extension-field sum-check prover for `ModP p`: the CNF formula, monic modulus
coefficients `g`, assigned field prefix, coordinate index `j`, and candidate residue `a`. -/
private structure ExtSumCheckQuery where
  /-- The CNF formula being summed. -/
  formula : CNF ℕ
  /-- Lower coefficients of the monic modulus `g` (encoded in unary). -/
  modulus : List ℕ
  /-- Field values already assigned to the first variables (encoded as lists of unary digits). -/
  prefixVals : List (List ℕ)
  /-- Coordinate index `j < modulus.length` to extract (encoded in unary). -/
  coordIdx : ℕ
  /-- Candidate residue `a` modulo `p` (encoded in unary). -/
  residue : ℕ
  deriving DecidableEq, Repr

/-- Encoding of `ExtSumCheckQuery` as `encCNF` paired with unary modulus, prefix coordinates,
coordinate index, and candidate residue. -/
private enc_structure encExtSumCheckQuery : ExtSumCheckQuery where
  formula : encCNF,
  modulus : (encList encUnary),
  prefixVals : (encList (encList encUnary)),
  coordIdx : encUnary,
  residue : encUnary

private def extSumCheckQueryDecoder : Decoder encExtSumCheckQuery :=
  (cnfDecoder.pair
    ((Decoder.list Decoder.unary).pair
      ((Decoder.list (Decoder.list Decoder.unary)).pair
        (Decoder.unary.pair Decoder.unary)))).map
    (fun ⟨φ, g, r, j, a⟩ => ⟨φ, g, r, j, a⟩)
    (fun q => (q.formula, q.modulus, q.prefixVals, q.coordIdx, q.residue))
    (fun ⟨_, _, _, _, _⟩ => rfl)
    (fun ⟨_, _, _, _, _⟩ => rfl)

/-- Unreduced sum of coordinate `q.coordIdx` of `ModSumCheck.evalExt` over all Boolean suffixes. -/
private def honestCoordSum (p : ℕ) (q : ExtSumCheckQuery) : ℕ :=
  ∑ b : Fin (q.formula.numVars - q.prefixVals.length) → Bool,
    List.getD (ModSumCheck.evalExt p q.modulus q.formula
      (q.prefixVals ++
        (List.ofFn b).map fun bit => if bit then ModSumCheck.extOne p q.modulus.length else []))
      q.coordIdx 0

private theorem honestCoordSum_residue_irrel (p : ℕ) (φ : CNF ℕ) (g : List ℕ)
    (r : List (List ℕ)) (j a b : ℕ) :
    honestCoordSum p ⟨φ, g, r, j, a⟩ = honestCoordSum p ⟨φ, g, r, j, b⟩ := rfl

private theorem natCast_honestCoordSum {p : ℕ} [Fact p.Prime] {g : List ℕ} (hg : 1 ≤ g.length)
    (φ : CNF ℕ) (r : List (List ℕ)) (j : ℕ) (hj : j < g.length) (a : ℕ) :
    ((honestCoordSum p ⟨φ, g, r, j, a⟩ : ℕ) : ZMod p) =
      (AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
        (ModSumCheck.partialSum φ (r.map (ModSumCheck.mkElem p g)))).coeff j := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold honestCoordSum ModSumCheck.partialSum
  rw [Nat.cast_sum, map_sum, List.length_map]
  change _ = Polynomial.lcoeff (ZMod p) j
    (∑ b : Fin (φ.numVars - r.length) → Bool,
      AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
        (ModSumCheck.cnfPoly φ.distinctVars
          (ModSumCheck.pointOfPrefix (r.map (ModSumCheck.mkElem p g)) (List.ofFn b)) φ))
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = (AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
    (ModSumCheck.cnfPoly φ.distinctVars
      (ModSumCheck.pointOfPrefix (r.map (ModSumCheck.mkElem p g)) (List.ofFn b)) φ)).coeff j
  rw [← ModSumCheck.coeff_modByMonicHom_mkElem (p := p) g
    (ModSumCheck.evalExt p g φ
      (r ++ (List.ofFn b).map fun bit => if bit then ModSumCheck.extOne p g.length else []))
    j hj, ModSumCheck.mkElem_evalExt hg]
  refine congrArg (fun x => (AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g) x).coeff j)
    (ModSumCheck.cnfPoly_congr fun v _ => ?_)
  set t := φ.distinctVars.idxOf v
  unfold ModSumCheck.pointOfPrefix
  rw [List.length_map]
  by_cases hlt : t < r.length
  · simp only [hlt, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
      List.getElem_append_left hlt,
      List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt),
      List.getElem_map]
  · simp only [hlt, ↓reduceIte]
    by_cases hlt2 : t - r.length < (List.ofFn b).length
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, List.length_map]; omega),
        List.getElem_append_right (Nat.not_lt.1 hlt), List.getElem_map,
        List.getD_eq_getElem _ _ hlt2]
      cases (List.ofFn b)[t - r.length]
      · simp [ModSumCheck.mkElem_nil]
      · simp [ModSumCheck.mkElem_extOne hg]
    · rw [List.getD_eq_default _ _ (by rw [List.length_append, List.length_map]; omega),
        List.getD_eq_default _ _ (Nat.not_lt.1 hlt2)]
      simp [ModSumCheck.mkElem_nil]

/-- The `#P` counting verifier for `honestCoordSum p`: given `(q, b ++ s)`, checks that the
binary value of `s` is strictly below the `q.coordIdx`-th coordinate of `evalExt`. -/
private def honestCoordVerifier (p : ℕ) (x : ExtSumCheckQuery × List Bool) : Bool :=
  let q := x.1
  let rem := q.formula.numVars - q.prefixVals.length
  let u := x.2.take rem
  let s := x.2.drop rem
  let val := List.getD (ModSumCheck.evalExt p q.modulus q.formula
    (q.prefixVals ++ u.map fun bit => if bit then ModSumCheck.extOne p q.modulus.length else []))
    q.coordIdx 0
  decide (BitString.boundedBinaryValue p s < val)

private theorem honestCoordSum_mem_SharpP {p : ℕ} (hp : 0 < p) :
    honestCoordSum p ∈ SharpP encExtSumCheckQuery := by
  open ComputableInPolyTime in
  let sBits : ℕ := Nat.log 2 p + 1
  have hrem : ComputableInPolyTime
      (fun q : ExtSumCheckQuery => q.formula.numVars - q.prefixVals.length)
      encExtSumCheckQuery encUnary := by
    have h1 : ComputableInPolyTime (fun q : ExtSumCheckQuery => q.formula.numVars)
        encExtSumCheckQuery encUnary := by fun_prop
    have h2 : ComputableInPolyTime (fun q : ExtSumCheckQuery => q.prefixVals.length)
        encExtSumCheckQuery encUnary := (length_list (encList encUnary)).comp (by fun_prop)
    exact unary_sub' h1 h2
  have hlen : ComputableInPolyTime
      (fun q : ExtSumCheckQuery => (q.formula.numVars - q.prefixVals.length) + sBits)
      encExtSumCheckQuery encUnary :=
    unary_add' hrem (const sBits)
  have hV : ComputableInPolyTime (honestCoordVerifier p)
      (encProd encExtSumCheckQuery encBits) encBool := by
    unfold honestCoordVerifier
    have hrem' := hrem.comp (fst encExtSumCheckQuery encBits)
    have hu := bitsTakeWithInput (snd encExtSumCheckQuery encBits) hrem'
    have hs := bitsDropWithInput (snd encExtSumCheckQuery encBits) hrem'
    have hg : ComputableInPolyTime (fun x : ExtSumCheckQuery × List Bool => x.1.modulus)
        (encProd encExtSumCheckQuery encBits) (encList encUnary) :=
      encExtSumCheckQuery_modulus_polyTime (fst _ _)
    have hglen := (length_list encUnary).comp hg
    have huVec : ComputableInPolyTime
        (fun x : ExtSumCheckQuery × List Bool =>
          (x.2.take (x.1.formula.numVars - x.1.prefixVals.length)).map
            fun bit => if bit then ModSumCheck.extOne p x.1.modulus.length else [])
        (encProd encExtSumCheckQuery encBits) (encList (encList encUnary)) :=
      mapWithInput (bitsToList.comp hu)
        (ite' (snd (encProd encExtSumCheckQuery encBits) encBool)
          (ModSumCheck.extOne_pt p (hglen.comp (fst (encProd encExtSumCheckQuery encBits) encBool)))
          (const []))
    have hxs := listAppend' (encExtSumCheckQuery_prefixVals_polyTime (fst _ _)) huVec
    have heval :=
      ModSumCheck.evalExt_pt p hp hg (encExtSumCheckQuery_formula_polyTime (fst _ _)) hxs
    have hval := listGetDWithInput heval (encExtSumCheckQuery_coordIdx_polyTime (fst _ _)) 0
    exact unary_lt' (bitsBoundedBinaryValueWithInput (const p) hs) hval
  have hcount : ∀ q : ExtSumCheckQuery,
      acceptCount (honestCoordVerifier p) q
        ((q.formula.numVars - q.prefixVals.length) + sBits) = honestCoordSum p q := by
    intro q
    set rem := q.formula.numVars - q.prefixVals.length
    have hs_gt : p < 2 ^ sBits := Nat.lt_pow_succ_log_self one_lt_two p
    unfold acceptCount honestCoordSum honestCoordVerifier
    dsimp only
    rw [BitString.card_filter_ofFn_add rem sBits fun u s =>
      decide (BitString.boundedBinaryValue p s <
        List.getD (ModSumCheck.evalExt p q.modulus q.formula
          (q.prefixVals ++ u.map fun bit =>
            if bit then ModSumCheck.extOne p q.modulus.length else []))
          q.coordIdx 0) = true]
    refine Finset.sum_congr rfl fun b _ => ?_
    set vec := ModSumCheck.evalExt p q.modulus q.formula
      (q.prefixVals ++ (List.ofFn b).map fun bit =>
        if bit then ModSumCheck.extOne p q.modulus.length else [])
    have hval_lt : vec.getD q.coordIdx 0 < p := by
      obtain ⟨_, hmem⟩ := ModSumCheck.length_and_mem_evalExt hp q.modulus q.formula _
      by_cases hlt : q.coordIdx < vec.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact hmem _ (List.getElem_mem hlt)
      · rw [List.getD_eq_default _ _ (Nat.not_lt.1 hlt)]
        exact hp
    have hfilt : (Finset.univ.filter fun s : Fin sBits → Bool =>
        decide (BitString.boundedBinaryValue p (List.ofFn s) < vec.getD q.coordIdx 0) = true) =
        Finset.univ.filter fun s : Fin sBits → Bool =>
          BitString.binaryValue (List.ofFn s) < vec.getD q.coordIdx 0 := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        BitString.boundedBinaryValue_eq, min_lt_iff]
      omega
    rw [hfilt, BitString.card_filter_binaryValue_lt (by omega : vec.getD q.coordIdx 0 ≤ 2 ^ sBits)]
  convert mem_SharpP_of_polyTime_length hV hlen using 1
  funext q
  exact (hcount q).symm

/-- The residue test set: `honestCoordSum p q % p = q.residue % p`. -/
private def proverResidueSet (p : ℕ) : Set ExtSumCheckQuery :=
  {q | honestCoordSum p q % p = q.residue % p}

private theorem proverResidueSet_mem_PPolyOn {p : ℕ} (hp : p.Prime)
    (hModP : ModP p encBits ⊆ PPolyOn encBits) :
    proverResidueSet p ∈ PPolyOn encExtSumCheckQuery := by
  open ComputableInPolyTime in
  have hshift_pt : ComputableInPolyTime (fun q : ExtSumCheckQuery => p - q.residue % p)
      encExtSumCheckQuery encNat :=
    unary_to_binary.comp
      (unary_sub' (const p) (unary_mod' (encExtSumCheckQuery_residue_polyTime id') (const p)))
  have hsum_sharp : (fun q => honestCoordSum p q + (p - q.residue % p)) ∈
      SharpP encExtSumCheckQuery :=
    SharpP.add_mem (honestCoordSum_mem_SharpP hp.pos) (mem_SharpP_of_polyTime hshift_pt)
  have hcoMod : proverResidueSet p ∈ coModP p encExtSumCheckQuery := by
    refine mem_coModP_iff_exists_SharpP.2 ⟨_, hsum_sharp, fun q => ?_⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    change honestCoordSum p q % p = q.residue % p ↔
      (honestCoordSum p q + (p - q.residue % p)) % p = 0
    rw [← ZMod.natCast_eq_natCast_iff', ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, ZMod.natCast_sub_mod_eq_neg, add_neg_eq_zero]
  have hMod : proverResidueSet p ∈ ModP p encExtSumCheckQuery := by
    rwa [coModP_eq_ModP hp] at hcoMod
  have hvalid : ({w : List Bool | encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w} :
      Set (List Bool)) ∈ P encBits :=
    ⟨fun w => decide (encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w),
      decide_eq' (encoding_comp extSumCheckQueryDecoder.computableInPolyTime) id',
      fun _ => ⟨decide_eq_true, of_decide_eq_true⟩⟩
  have hpre : (extSumCheckQueryDecoder.decode ⁻¹' proverResidueSet p) ∈ ModP p encBits :=
    PolyTimeReducible.mem_ModP
      ⟨extSumCheckQueryDecoder.decode, extSumCheckQueryDecoder.computableInPolyTime,
        fun _ => Iff.rfl⟩ hMod
  have heq_img : encExtSumCheckQuery '' proverResidueSet p =
      {w : List Bool | encExtSumCheckQuery (extSumCheckQueryDecoder.decode w) = w} ∩
        (extSumCheckQueryDecoder.decode ⁻¹' proverResidueSet p) := by
    ext w
    exact ⟨fun ⟨b, hb, hbw⟩ =>
        hbw ▸ ⟨congrArg encExtSumCheckQuery (extSumCheckQueryDecoder.decode_enc b), by
          change extSumCheckQueryDecoder.decode (encExtSumCheckQuery b) ∈ proverResidueSet p
          rwa [extSumCheckQueryDecoder.decode_enc b]⟩,
      fun ⟨hw, hb⟩ => ⟨extSumCheckQueryDecoder.decode w, hb, hw⟩⟩
  have himg : encExtSumCheckQuery '' proverResidueSet p ∈ PPolyOn encBits :=
    hModP (heq_img ▸ inter_mem_ModP hp (P_subset_ModP hp.two_le hvalid) hpre)
  obtain ⟨M, hM, hspec⟩ := himg
  refine ⟨M, hM, fun q => ?_⟩
  have hs := hspec (encExtSumCheckQuery q)
  simp only [encBits_apply] at hs
  rw [← hs]
  exact ⟨fun hq => ⟨q, hq, rfl⟩, fun ⟨q', hq', heq⟩ => encExtSumCheckQuery.injective heq ▸ hq'⟩

/-! #### Extension-field parameters, bounds, and polynomial-time MA verifier for `ModSAT p` -/

/-- Minimum field size bound guaranteeing `p ^ w > 16 (m + 1) (D + 1)`. -/
private def extTargetSize (φ : CNF ℕ) : ℕ :=
  16 * (φ.numVars + 1) * (φ.vars.length + 1) + 2

/-- Extension degree `w = ⌈log_p (16 (m + 1) (D + 1) + 2)⌉`. -/
private def extDeg (p : ℕ) (φ : CNF ℕ) : ℕ :=
  Nat.clog p (extTargetSize φ)

/-- Extension field cardinality `q = p ^ extDeg p φ`. -/
private def extCard (p : ℕ) (φ : CNF ℕ) : ℕ :=
  p ^ extDeg p φ

/-- Bit width `W = ⌊log₂ (p ^ w)⌋ + 1` for sampling challenges in `𝔽_{p^w}`. -/
private def extFieldBits (p : ℕ) (φ : CNF ℕ) : ℕ :=
  Nat.log 2 (extCard p φ) + 1

private theorem one_le_extDeg {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) : 1 ≤ extDeg p φ :=
  Nat.clog_pos hp (by unfold extTargetSize; omega)

private theorem extTargetSize_le_extCard {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extTargetSize φ ≤ extCard p φ :=
  Nat.le_pow_clog hp _

private theorem extCard_le {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extCard p φ ≤ p * extTargetSize φ := by
  have hw := one_le_extDeg hp φ
  have hlt : p ^ (extDeg p φ - 1) < extTargetSize φ := by
    unfold extDeg at hw ⊢
    exact (Nat.lt_clog_iff_pow_lt hp).1 (by omega)
  have heq : extCard p φ = p * p ^ (extDeg p φ - 1) := by
    unfold extCard
    conv_lhs => rw [show extDeg p φ = (extDeg p φ - 1) + 1 by omega, pow_succ']
  rw [heq]
  exact Nat.mul_le_mul_left p hlt.le

private theorem extDeg_le_extTargetSize {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    extDeg p φ ≤ extTargetSize φ := by
  have hw := one_le_extDeg hp φ
  have h1 : extDeg p φ ≤ p ^ (extDeg p φ - 1) + 1 := by
    have h2 : extDeg p φ - 1 < 2 ^ (extDeg p φ - 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (extDeg p φ - 1) ≤ p ^ (extDeg p φ - 1) := Nat.pow_le_pow_left (by omega) _
    omega
  have hlt : p ^ (extDeg p φ - 1) < extTargetSize φ := by
    unfold extDeg at hw ⊢
    exact (Nat.lt_clog_iff_pow_lt hp).1 (by omega)
  omega

private theorem extCard_lt_two_pow_extFieldBits (p : ℕ) (φ : CNF ℕ) :
    extCard p φ < 2 ^ extFieldBits p φ :=
  Nat.lt_pow_succ_log_self one_lt_two _

private theorem two_pow_extFieldBits_le {p : ℕ} (hp : 0 < p) (φ : CNF ℕ) :
    2 ^ extFieldBits p φ ≤ 2 * extCard p φ := by
  unfold extFieldBits
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (pow_pos hp _).ne')

private theorem extTargetSize_le_poly {φ : CNF ℕ} {n : ℕ} (hD : φ.vars.length ≤ n) :
    extTargetSize φ ≤ 18 * (n + 1) ^ 2 := by
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  unfold extTargetSize
  have hmul := Nat.mul_le_mul (Nat.add_le_add_right hm 1) (Nat.add_le_add_right hD 1)
  nlinarith

private theorem extFieldBits_le_linear {p : ℕ} (hp : 1 < p) {φ : CNF ℕ} {n : ℕ}
    (hD : φ.vars.length ≤ n) :
    extFieldBits p φ ≤ 2 * n + p + 8 := by
  have hT := extTargetSize_le_poly hD
  have hC : extCard p φ ≤ 18 * p * (n + 1) ^ 2 :=
    (extCard_le hp φ).trans (by nlinarith)
  have hpow : extCard p φ < 2 ^ (2 * n + p + 7) := by
    have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
    have h2 : (n + 1) ^ 2 ≤ 2 ^ (2 * n + 2) := by
      calc (n + 1) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hn 2
        _ = 2 ^ (2 * n + 2) := by rw [← pow_mul]; congr 1; ring
    have hp2 : p ≤ 2 ^ p := Nat.lt_two_pow_self.le
    have h18 : 18 < 2 ^ 5 := by norm_num
    calc extCard p φ ≤ 18 * p * (n + 1) ^ 2 := hC
      _ < 2 ^ 5 * p * (n + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h18 (by omega)) (by positivity)
      _ ≤ 2 ^ 5 * 2 ^ p * 2 ^ (2 * n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hp2) h2
      _ = 2 ^ (2 * n + p + 7) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hpos : 0 < extCard p φ := pow_pos (by omega) _
  unfold extFieldBits
  have hlog : Nat.log 2 (extCard p φ) < 2 * n + p + 7 :=
    (Nat.log_lt_iff_lt_pow one_lt_two hpos.ne').2 hpow
  omega

private noncomputable def extQueryBoundPoly (p : ℕ) : Polynomial ℕ :=
  Polynomial.C (300 * (2 * p + 1) ^ 2 + 100) * (Polynomial.X + 1) ^ 4

private noncomputable def extRandPoly (p : ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C (p + 8) * Polynomial.X

private theorem extRandLen_le {p : ℕ} (hp : 1 < p) (φ : CNF ℕ) :
    φ.numVars * extFieldBits p φ ≤ (extRandPoly p).eval (encCNF φ).length := by
  set n := (encCNF φ).length
  have hD : φ.vars.length ≤ n := SAT.length_vars_le φ
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have hW := extFieldBits_le_linear hp hD
  have hmul := Nat.mul_le_mul hm hW
  simp only [extRandPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  nlinarith

private theorem length_encExtSumCheckQuery_le {p : ℕ} (hp : 1 < p) {φ : CNF ℕ}
    {g : List ℕ} {r : List (List ℕ)} {uVec : List ℕ} {j a : ℕ}
    (hg_len : g.length = extDeg p φ) (hg_lt : ∀ x ∈ g, x < p)
    (hr_len : r.length ≤ φ.numVars)
    (hr_props : ∀ v ∈ r, v.length = extDeg p φ ∧ ∀ x ∈ v, x < p)
    (hu_len : uVec.length = extDeg p φ) (hu_lt : ∀ x ∈ uVec, x < p)
    (hj : j < extDeg p φ) (ha : a < p) :
    (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩).length ≤
      (extQueryBoundPoly p).eval (encCNF φ).length := by
  set n := (encCNF φ).length
  have hD : φ.vars.length ≤ n := SAT.length_vars_le φ
  have hm : φ.numVars ≤ n := (CNF.numVars_le_length_vars φ).trans hD
  have hw_le : extDeg p φ ≤ 18 * (n + 1) ^ 2 :=
    (extDeg_le_extTargetSize hp φ).trans (extTargetSize_le_poly hD)
  have hg_enc : (encList encUnary g).length ≤ extDeg p φ * (2 * p + 1) := by
    rw [← hg_len]
    exact ModSumCheck.length_encList_unary_le_of_lt hg_lt
  have hr_enc : (encList (encList encUnary) (r ++ [uVec])).length ≤
      (n + 1) * (2 * (extDeg p φ * (2 * p + 1)) + 1) := by
    rw [length_encList]
    have hsum := List.sum_le_length_nsmul
      ((r ++ [uVec]).map fun v => 2 * (encList encUnary v).length + 1)
      (2 * (extDeg p φ * (2 * p + 1)) + 1)
      fun y hy => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
        have hv_le : (encList encUnary v).length ≤ extDeg p φ * (2 * p + 1) := by
          rcases List.mem_append.1 hv with hv | hv
          · obtain ⟨hl, hlt⟩ := hr_props v hv
            rw [← hl]
            exact ModSumCheck.length_encList_unary_le_of_lt hlt
          · rw [List.mem_singleton.1 hv, ← hu_len]
            exact ModSumCheck.length_encList_unary_le_of_lt hu_lt
        omega
    simp only [List.length_map, List.length_append, List.length_singleton, smul_eq_mul] at hsum
    exact hsum.trans (Nat.mul_le_mul_right _ (by omega))
  rw [encExtSumCheckQuery_apply, encExtSumCheckQueryFields, length_encProd, length_encProd,
    length_encProd, length_encProd]
  simp only [encUnary_apply, List.length_replicate, extQueryBoundPoly, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one]
  set P := 2 * p + 1
  have hP1 : 1 ≤ P := by omega
  have hP2 : P ≤ P ^ 2 := Nat.le_self_pow two_ne_zero P
  have h1 : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by decide) (n + 1)
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have hwn : (n + 1) * extDeg p φ ≤ 18 * (n + 1) ^ 3 := by
    calc (n + 1) * extDeg p φ ≤ (n + 1) * (18 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hw_le
      _ = 18 * (n + 1) ^ 3 := by ring
  have hwnP : (n + 1) * (extDeg p φ * P) ≤ 18 * P ^ 2 * (n + 1) ^ 4 := by
    calc (n + 1) * (extDeg p φ * P) = ((n + 1) * extDeg p φ) * P := by ring
      _ ≤ (18 * (n + 1) ^ 3) * P := Nat.mul_le_mul_right P hwn
      _ ≤ (18 * (n + 1) ^ 4) * P ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 18 h3) hP2
      _ = 18 * P ^ 2 * (n + 1) ^ 4 := by ring
  have hwP : extDeg p φ * P ≤ 18 * P ^ 2 * (n + 1) ^ 4 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans hwnP
  have h1_4 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hp_le : p ≤ P ^ 2 * (n + 1) ^ 4 := by
    have : p ≤ P ^ 2 := (by omega : p ≤ P).trans hP2
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hr_exp : (n + 1) * (2 * (extDeg p φ * P) + 1) =
      2 * ((n + 1) * (extDeg p φ * P)) + (n + 1) := by ring
  rw [hr_exp] at hr_enc
  nlinarith

private theorem extTargetSize_pt {γ : Type} {encIn : γ ↪ List Bool} {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extTargetSize (φ x)) encIn encUnary := by
  unfold extTargetSize; fun_prop

private theorem extDeg_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extDeg p (φ x)) encIn encUnary :=
  (ComputableInPolyTime.unary_clog_const p).comp (extTargetSize_pt hφ)

private theorem extCard_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extCard p (φ x)) encIn encUnary :=
  ComputableInPolyTime.unary_pow_clog_const (extTargetSize_pt hφ) p p

private theorem extFieldBits_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) {φ : γ → CNF ℕ}
    (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extFieldBits p (φ x)) encIn encUnary :=
  ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_log_two.comp (extCard_pt p hφ)) (ComputableInPolyTime.const 1)

/-- The deterministic irreducible modulus `g` selected for formula `φ` over `ZMod p`. -/
private def extModulus (p : ℕ) (φ : CNF ℕ) : List ℕ :=
  ModSumCheck.leastIrreducibleMonicP p (extCard p φ) (extDeg p φ)

private theorem extModulus_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {φ : γ → CNF ℕ} (hφ : ComputableInPolyTime φ encIn encCNF) :
    ComputableInPolyTime (fun x => extModulus p (φ x)) encIn (encList encUnary) :=
  ModSumCheck.leastIrreducibleMonicP_pt p hp (extCard_pt p hφ) (extDeg_pt p hφ)

/-- Reconstruct a field element `oracle r u ∈ 𝔽_{p^w}` from advice `adv` by querying
`proverResidueSet p` across each coordinate `j < w` and residue `a < p`. -/
private def extOracleOf (p : ℕ) (S W_blk : Polynomial ℕ) (m : ℕ) (φ : CNF ℕ) (g : List ℕ)
    (adv : List Bool) (rPref : List (List ℕ)) (u : ℕ) : List ℕ :=
  let w := g.length
  let uVec := ModSumCheck.basePDigits p w u
  (List.range w).map fun j =>
    ((List.range p).find? fun a =>
      evalAdvice (S.eval m) (W_blk.eval m) adv
        (encExtSumCheckQuery ⟨φ, g, rPref ++ [uVec], j, a⟩)).getD 0

private theorem extOracleOf_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    (S W_blk : Polynomial ℕ) {m : γ → ℕ} {φ : γ → CNF ℕ} {g : γ → List ℕ} {adv : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hg : ComputableInPolyTime g encIn (encList encUnary))
    (hadv : ComputableInPolyTime adv encIn encBits) :
    ComputableInPolyTime
      (fun t : (γ × List (List ℕ)) × ℕ =>
        extOracleOf p S W_blk (m t.1.1) (φ t.1.1) (g t.1.1) (adv t.1.1) t.1.2 t.2)
      (encProd (encProd encIn (encList (encList encUnary))) encUnary) (encList encUnary) := by
  open ComputableInPolyTime in
  let encQ := encProd (encProd encIn (encList (encList encUnary))) encUnary
  have hγ : ComputableInPolyTime (fun t : (γ × List (List ℕ)) × ℕ => t.1.1) encQ encIn :=
    (fst _ _).fst'
  have hr : ComputableInPolyTime (fun t : (γ × List (List ℕ)) × ℕ => t.1.2)
      encQ (encList (encList encUnary)) := (fst _ _).snd'
  have hglen : ComputableInPolyTime (fun t : (γ × List (List ℕ)) × ℕ => (g t.1.1).length)
      encQ encUnary := (length_list encUnary).comp (hg.comp hγ)
  have huVec := ModSumCheck.basePDigits_pt p hp hglen (snd _ _)
  have hpref := listAppend' hr (cons' huVec (const []))
  unfold extOracleOf
  refine mapWithInput (range.comp hglen) ?_
  have hfind : ComputableInPolyTime
      (fun s : ((γ × List (List ℕ)) × ℕ) × ℕ =>
        (List.range p).find? fun a =>
          evalAdvice (S.eval (m s.1.1.1)) (W_blk.eval (m s.1.1.1)) (adv s.1.1.1)
            (encExtSumCheckQuery
              ⟨φ s.1.1.1, g s.1.1.1,
                s.1.1.2 ++ [ModSumCheck.basePDigits p (g s.1.1.1).length s.1.2], s.2, a⟩))
      (encProd encQ encUnary) (encOption encUnary) := by
    refine findWithInput (const (List.range p)) ?_
    have hq : ComputableInPolyTime
        (fun z : (((γ × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
          encExtSumCheckQuery
            ⟨φ z.1.1.1.1, g z.1.1.1.1,
              z.1.1.1.2 ++ [ModSumCheck.basePDigits p (g z.1.1.1.1).length z.1.1.2],
              z.1.2, z.2⟩)
        (encProd (encProd encQ encUnary) encUnary) encBits :=
      encoding_comp (encExtSumCheckQuery_mk_polyTime
        (hφ.comp (hγ.comp (fst _ _).fst'))
        (hg.comp (hγ.comp (fst _ _).fst'))
        (hpref.comp (fst _ _).fst')
        ((fst _ _).snd')
        (snd _ _))
    exact computableInPolyTime_evalAdvice_eval S W_blk
      (hm.comp (hγ.comp (fst _ _).fst'))
      (hadv.comp (hγ.comp (fst _ _).fst')) hq
  exact optionGetDWithInput hfind (const 0)

/-- Honest completeness of `extOracleOf` when `adv` correctly decides `proverResidueSet p` on all
queries of length `≤ extQueryBoundPoly p |>.eval m` with `(encCNF φ).length ≤ m`. -/
private theorem extOracleOf_honest {p : ℕ} [Fact p.Prime] {L_prover : Language Bool}
    (hL_spec : ∀ q : ExtSumCheckQuery, q ∈ proverResidueSet p ↔ encExtSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {m : ℕ} {adv : List Bool}
    (hadv_eval : ∀ w : List Bool, w.length ≤ (extQueryBoundPoly p).eval m →
      (evalAdvice (S.eval m) (W_blk.eval m) adv w = true ↔ w ∈ L_prover))
    {φ : CNF ℕ} (hφm : (encCNF φ).length ≤ m) :
    let g := extModulus p φ
    ∀ r : List (List ℕ), r.length < φ.numVars →
      (∀ v ∈ r, v.length = g.length ∧ ∀ a ∈ v, a < p) →
      ∀ u ≤ φ.vars.length,
        ModSumCheck.mkElem p g (extOracleOf p S W_blk m φ g adv r u) =
          ModSumCheck.partialSum φ ((r ++ [ModSumCheck.basePDigits p g.length u]).map
            (ModSumCheck.mkElem p g)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  intro g r hrlen hrprops u hu
  have hw1 : 1 ≤ extDeg p φ := one_le_extDeg hp.one_lt φ
  obtain ⟨hglen, hglt, _⟩ := ModSumCheck.leastIrreducibleMonicP_spec (p := p) hw1
  change g.length = extDeg p φ at hglen
  change ∀ a ∈ g, a < p at hglt
  have hg1 : 1 ≤ g.length := hglen.symm ▸ hw1
  have hmono : (extQueryBoundPoly p).eval (encCNF φ).length ≤ (extQueryBoundPoly p).eval m := by
    simp only [extQueryBoundPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hφm 1) 4)
  set uVec := ModSumCheck.basePDigits p g.length u
  have hu_len : uVec.length = extDeg p φ := by rw [ModSumCheck.length_basePDigits, hglen]
  have hu_lt : ∀ x ∈ uVec, x < p := ModSumCheck.mem_basePDigits_lt hp.pos g.length u
  have hcoord (j : ℕ) (hj : j < g.length) :
      ((extOracleOf p S W_blk m φ g adv r u).getD j 0 : ZMod p) =
        (AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
          (ModSumCheck.partialSum φ ((r ++ [uVec]).map (ModSumCheck.mkElem p g)))).coeff j := by
    rw [← natCast_honestCoordSum hg1 φ (r ++ [uVec]) j hj 0]
    set a₀ := honestCoordSum p ⟨φ, g, r ++ [uVec], j, 0⟩ % p
    have ha₀_lt : a₀ < p := Nat.mod_lt _ hp.pos
    have htest (a : ℕ) (ha : a < p) :
        evalAdvice (S.eval m) (W_blk.eval m) adv
          (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩) = decide (a = a₀) := by
      have hqlen := (length_encExtSumCheckQuery_le hp.one_lt hglen hglt hrlen.le
        (fun v hv => by simpa only [hglen] using hrprops v hv) hu_len hu_lt
        (hglen ▸ hj) ha).trans hmono
      rw [Bool.eq_iff_iff, hadv_eval _ hqlen, ← hL_spec, decide_eq_true_eq]
      change honestCoordSum p ⟨φ, g, r ++ [uVec], j, a⟩ % p = a % p ↔ a = a₀
      rw [honestCoordSum_residue_irrel p φ g (r ++ [uVec]) j a 0, Nat.mod_eq_of_lt ha]
      exact eq_comm
    have hfind : ((List.range p).find? fun a =>
        evalAdvice (S.eval m) (W_blk.eval m) adv
          (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) = some a₀ := by
      have hcongr : ((List.range p).find? fun a =>
          evalAdvice (S.eval m) (W_blk.eval m) adv
            (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) =
          (List.range p).find? (fun a => decide (a = a₀)) := by
        have haux (l : List ℕ) (hl : ∀ a ∈ l, a < p) :
            l.find? (fun a => evalAdvice (S.eval m) (W_blk.eval m) adv
              (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)) =
            l.find? (fun a => decide (a = a₀)) := by
          induction l with
          | nil => rfl
          | cons x l ih =>
            simp only [List.find?_cons, htest x (hl x (by simp))]
            cases decide (x = a₀)
            · exact ih fun y hy => hl y (by simp [hy])
            · rfl
        exact haux (List.range p) fun a ha => List.mem_range.1 ha
      rw [hcongr]
      have hsome : ((List.range p).find? fun a => decide (a = a₀)).isSome :=
        List.find?_isSome.2 ⟨a₀, List.mem_range.2 ha₀_lt, decide_eq_true rfl⟩
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hsome
      have hba : b = a₀ := of_decide_eq_true (List.find?_some (p := fun a => decide (a = a₀)) hb)
      rw [hb, hba]
    have hj_len : j < (extOracleOf p S W_blk m φ g adv r u).length := by
      simp [extOracleOf, hj]
    rw [List.getD_eq_getElem _ _ hj_len]
    simp only [extOracleOf, List.getElem_map, List.getElem_range]
    change (((List.range p).find? fun a =>
      evalAdvice (S.eval m) (W_blk.eval m) adv
        (encExtSumCheckQuery ⟨φ, g, r ++ [uVec], j, a⟩)).getD 0 : ZMod p) = _
    rw [hfind, Option.getD_some, ZMod.natCast_mod]
  -- Two elements of `AdjoinRoot (monicPoly p g)` with equal `modByMonicHom` are equal.
  have hpoly_eq : AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
      (ModSumCheck.mkElem p g (extOracleOf p S W_blk m φ g adv r u)) =
      AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g)
        (ModSumCheck.partialSum φ ((r ++ [uVec]).map (ModSumCheck.mkElem p g))) := by
    ext j
    by_cases hj : j < g.length
    · rw [ModSumCheck.coeff_modByMonicHom_mkElem g _ j hj, hcoord j hj]
    · have hdeg_lt (x : AdjoinRoot (ModSumCheck.monicPoly p g)) :
          (AdjoinRoot.modByMonicHom (ModSumCheck.monic_monicPoly p g) x).degree <
            (g.length : WithBot ℕ) := by
        obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
        rw [AdjoinRoot.modByMonicHom_mk]
        have h := Polynomial.degree_modByMonic_lt f (ModSumCheck.monic_monicPoly p g)
        rwa [Polynomial.degree_eq_natDegree (ModSumCheck.monic_monicPoly p g).ne_zero,
          ModSumCheck.natDegree_monicPoly g] at h
      rw [(Polynomial.degree_lt_iff_coeff_zero _ _).1 (hdeg_lt _) j (by omega),
        (Polynomial.degree_lt_iff_coeff_zero _ _).1 (hdeg_lt _) j (by omega)]
  rw [← ModSumCheck.mk_modByMonicHom_eq g (ModSumCheck.mkElem p g _),
    ← ModSumCheck.mk_modByMonicHom_eq g (ModSumCheck.partialSum φ _), hpoly_eq]

/-- Extract `φ.numVars` field challenges from `coins` in `𝔽_{p^w}`. -/
private def extChallengesOf (p : ℕ) (φ : CNF ℕ) (coins : List Bool) : List (List ℕ) :=
  let w := extDeg p φ
  let q := extCard p φ
  let W := extFieldBits p φ
  (BitString.listRows φ.numVars W coins).map fun row =>
    ModSumCheck.basePDigits p w (BitString.boundedBinaryValue (2 * q) row % q)

private theorem extChallengesOf_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    {φ : γ → CNF ℕ} {coins : γ → List Bool}
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => extChallengesOf p (φ x) (coins x))
      encIn (encList (encList encUnary)) := by
  open ComputableInPolyTime in
  have hm : ComputableInPolyTime (fun x => (φ x).numVars) encIn encUnary :=
    SAT.computableInPolyTime_numVars.comp hφ
  have hw := extDeg_pt p hφ
  have hq := extCard_pt p hφ
  have hW := extFieldBits_pt p hφ
  have hrows := bitsRowsWithInput hm hW hcoins
  unfold extChallengesOf
  refine mapWithInput hrows ?_
  have h2q := unary_mul' (const 2) (hq.comp (fst encIn encBits))
  have hval := unary_mod' (bitsBoundedBinaryValueWithInput h2q (snd encIn encBits))
    (hq.comp (fst encIn encBits))
  exact ModSumCheck.basePDigits_pt p hp (hw.comp (fst encIn encBits)) hval

/-- Core extension-field LFKN check for `SharpSAT φ ≡ c₀ (mod p)` using advice `adv` (for length
parameter `m`) and random string `coins`. -/
private def extVerifyFormula (p : ℕ) (S W_blk : Polynomial ℕ) (m : ℕ) (φ : CNF ℕ)
    (c₀ : ℕ) (adv coins : List Bool) : Bool :=
  ModSumCheck.extSumCheckVerify p (extCard p φ) (extModulus p φ) φ
    (ModSumCheck.extConst p (extModulus p φ).length c₀)
    (extOracleOf p S W_blk m φ (extModulus p φ) adv) (extChallengesOf p φ coins)

section ExtVerifyPT

attribute [local irreducible] extModulus extCard extDeg extOracleOf extChallengesOf
  ModSumCheck.extConst ModSumCheck.extSumCheckVerify

private theorem extVerifyFormula_pt {γ : Type} {encIn : γ ↪ List Bool} (p : ℕ) (hp : 0 < p)
    (S W_blk : Polynomial ℕ) {m c₀ : γ → ℕ} {φ : γ → CNF ℕ} {adv coins : γ → List Bool}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hφ : ComputableInPolyTime φ encIn encCNF)
    (hc₀ : ComputableInPolyTime c₀ encIn encUnary)
    (hadv : ComputableInPolyTime adv encIn encBits)
    (hcoins : ComputableInPolyTime coins encIn encBits) :
    ComputableInPolyTime (fun x => extVerifyFormula p S W_blk (m x) (φ x) (c₀ x) (adv x) (coins x))
      encIn encBool := by
  open ComputableInPolyTime in
  have hg := extModulus_pt p hp hφ
  have hglen : ComputableInPolyTime (fun x => (extModulus p (φ x)).length) encIn encUnary :=
    (length_list encUnary).comp hg
  have hmain := ModSumCheck.extSumCheckVerify_pt p hp
    (q := fun x => extCard p (φ x))
    (g := fun x => extModulus p (φ x))
    (φ := φ)
    (c₀ := fun x => ModSumCheck.extConst p (extModulus p (φ x)).length (c₀ x))
    (zs := fun x => extChallengesOf p (φ x) (coins x))
    (oracle := fun x => extOracleOf p S W_blk (m x) (φ x) (extModulus p (φ x)) (adv x))
    (extCard_pt p hφ) hg hφ
    (ModSumCheck.extConst_pt p hglen hc₀) (extChallengesOf_pt p hp hφ hcoins)
    (extOracleOf_pt p hp S W_blk hm hφ hg hadv)
  have heq : (fun x => extVerifyFormula p S W_blk (m x) (φ x) (c₀ x) (adv x) (coins x)) =
      (fun x => ModSumCheck.extSumCheckVerify p (extCard p (φ x)) (extModulus p (φ x)) (φ x)
        (ModSumCheck.extConst p (extModulus p (φ x)).length (c₀ x))
        (extOracleOf p S W_blk (m x) (φ x) (extModulus p (φ x)) (adv x))
        (extChallengesOf p (φ x) (coins x))) :=
    funext fun _ => rfl
  rw [heq]
  exact hmain

end ExtVerifyPT

/-- Perfect completeness of `extVerifyFormula`: if `SharpSAT φ % p = c₀ % p`, honest advice `adv`
causes `extVerifyFormula` to accept EVERY coin string. -/
private theorem extVerifyFormula_complete {p : ℕ} [Fact p.Prime] {L_prover : Language Bool}
    (hL_spec : ∀ q : ExtSumCheckQuery, q ∈ proverResidueSet p ↔ encExtSumCheckQuery q ∈ L_prover)
    {S W_blk : Polynomial ℕ} {m : ℕ} {adv : List Bool}
    (hadv_eval : ∀ w : List Bool, w.length ≤ (extQueryBoundPoly p).eval m →
      (evalAdvice (S.eval m) (W_blk.eval m) adv w = true ↔ w ∈ L_prover))
    {φ : CNF ℕ} (hφm : (encCNF φ).length ≤ m) {c₀ : ℕ}
    (hc₀ : SharpSAT φ % p = c₀ % p) (coins : List Bool) :
    extVerifyFormula p S W_blk m φ c₀ adv coins = true := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hw1 : 1 ≤ extDeg p φ := one_le_extDeg hp.one_lt φ
  obtain ⟨hglen, _, hgirr⟩ := ModSumCheck.leastIrreducibleMonicP_spec (p := p) hw1
  set g := extModulus p φ
  change g.length = extDeg p φ at hglen
  change Irreducible (ModSumCheck.monicPoly p g) at hgirr
  have : Fact (Irreducible (ModSumCheck.monicPoly p g)) := ⟨hgirr⟩
  have hg1 : 1 ≤ g.length := hglen.symm ▸ hw1
  have hcard : extCard p φ = p ^ g.length := by rw [hglen]; rfl
  have hD : φ.vars.length < p ^ g.length := by
    rw [← hcard]
    have h1 := extTargetSize_le_extCard hp.one_lt φ
    unfold extTargetSize at h1
    nlinarith
  have hc₀_eq : ModSumCheck.mkElem p g (ModSumCheck.extConst p g.length c₀) =
      (SharpSAT φ : AdjoinRoot (ModSumCheck.monicPoly p g)) := by
    rw [ModSumCheck.mkElem_extConst hg1]
    have hz : (c₀ : ZMod p) = (SharpSAT φ : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' c₀ (SharpSAT φ) p).2 hc₀.symm
    change AdjoinRoot.of (ModSumCheck.monicPoly p g) (c₀ : ZMod p) =
      AdjoinRoot.of (ModSumCheck.monicPoly p g) (SharpSAT φ : ZMod p)
    rw [hz]
  unfold extVerifyFormula
  rw [hcard]
  refine ModSumCheck.extSumCheckVerify_complete hg1 φ hD _ hc₀_eq _
    (extOracleOf_honest hL_spec hadv_eval hφm) _ ?_
  simp [extChallengesOf]

/-- Soundness of `extVerifyFormula`: if `SharpSAT φ % p ≠ c₀ % p`, then for EVERY advice string
`adv` and EVERY coin length `R ≥ φ.numVars * extFieldBits p φ`, at most `1 / 8` of all `R`-bit
coin strings are accepted. -/
private theorem extVerifyFormula_sound {p : ℕ} [Fact p.Prime] (S W_blk : Polynomial ℕ)
    (m : ℕ) {φ : CNF ℕ} {c₀ : ℕ} (hc₀ : SharpSAT φ % p ≠ c₀ % p) (adv : List Bool)
    {R : ℕ} (hR : φ.numVars * extFieldBits p φ ≤ R) :
    8 * (Finset.univ.filter fun coins : Fin R → Bool =>
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn coins) = true).card ≤ 2 ^ R := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hw1 : 1 ≤ extDeg p φ := one_le_extDeg hp.one_lt φ
  obtain ⟨hglen, _, hgirr⟩ := ModSumCheck.leastIrreducibleMonicP_spec (p := p) hw1
  set g := extModulus p φ
  change g.length = extDeg p φ at hglen
  change Irreducible (ModSumCheck.monicPoly p g) at hgirr
  have : Fact (Irreducible (ModSumCheck.monicPoly p g)) := ⟨hgirr⟩
  let : Field (AdjoinRoot (ModSumCheck.monicPoly p g)) := AdjoinRoot.instField
  have hg1 : 1 ≤ g.length := hglen.symm ▸ hw1
  have hcard : extCard p φ = p ^ g.length := by rw [hglen]; rfl
  have hD : φ.vars.length < p ^ g.length := by
    rw [← hcard]
    have h1 := extTargetSize_le_extCard hp.one_lt φ
    unfold extTargetSize at h1
    nlinarith
  have hqW : p ^ g.length ≤ 2 ^ extFieldBits p φ :=
    (hcard ▸ extCard_lt_two_pow_extFieldBits p φ).le
  have h2W : 2 ^ extFieldBits p φ ≤ 2 * extCard p φ := two_pow_extFieldBits_le hp.pos φ
  have hc₀_ne : ModSumCheck.mkElem p g (ModSumCheck.extConst p g.length c₀) ≠
      (SharpSAT φ : AdjoinRoot (ModSumCheck.monicPoly p g)) := by
    rw [ModSumCheck.mkElem_extConst hg1]
    intro heq
    have hinj := RingHom.injective (AdjoinRoot.of (ModSumCheck.monicPoly p g))
    have hz : (c₀ : ZMod p) = (SharpSAT φ : ZMod p) := by
      apply hinj
      simpa only [map_natCast] using heq
    exact hc₀ ((ZMod.natCast_eq_natCast_iff' c₀ (SharpSAT φ) p).1 hz).symm
  -- `extVerifyFormula` depends only on the first `φ.numVars * extFieldBits p φ` bits of `coins`.
  have htake_eq (coins : Fin R → Bool) :
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn coins) =
        extVerifyFormula p S W_blk m φ c₀ adv
          ((List.ofFn coins).take (φ.numVars * extFieldBits p φ)) := by
    unfold extVerifyFormula extChallengesOf
    dsimp only
    rw [BitString.listRows_take]
  simp_rw [htake_eq]
  -- Reduce to `R₀ = φ.numVars * extFieldBits p φ`.
  set R₀ := φ.numVars * extFieldBits p φ
  have hcard_take : (Finset.univ.filter fun coins : Fin R → Bool =>
      extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) = true).card *
        1 =
      (Finset.univ.filter fun v : Fin R₀ → Bool =>
        extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn v) = true).card * 2 ^ (R - R₀) := by
    rw [mul_one]
    have h := BitString.card_filter_ofFn_add R₀ (R - R₀)
      (fun u _ => extVerifyFormula p S W_blk m φ c₀ adv u = true)
    have heqR : R₀ + (R - R₀) = R := Nat.add_sub_cancel' hR
    have hcast : (Finset.univ.filter fun coins : Fin R → Bool =>
        extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) = true).card =
        (Finset.univ.filter fun coins : Fin (R₀ + (R - R₀)) → Bool =>
          extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) = true).card := by
      refine Finset.card_equiv (Equiv.arrowCongr (finCongr heqR.symm) (Equiv.refl Bool)) fun w => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (w ∘ (finCongr heqR.symm).symm) = List.ofFn w := by
        refine List.ext_getElem (by simp [heqR]) fun i _ _ => ?_
        simp
      change _ ↔ extVerifyFormula p S W_blk m φ c₀ adv
        ((List.ofFn (w ∘ (finCongr heqR.symm).symm)).take R₀) = true
      rw [hof]
    rw [hcast, h]
    have hconst : ∀ u : Fin R₀ → Bool,
        (Finset.univ.filter fun _ : Fin (R - R₀) → Bool =>
          extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn u) = true).card =
        if extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn u) = true then 2 ^ (R - R₀) else 0 := by
      intro u
      split_ifs with hu
      · simp [hu]
      · simp [hu]
    simp_rw [hconst]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
  rw [show 2 ^ R = 2 ^ R₀ * 2 ^ (R - R₀) by rw [← pow_add, Nat.add_sub_cancel' hR]]
  have hstep1 : 8 * (Finset.univ.filter fun coins : Fin R → Bool =>
      extVerifyFormula p S W_blk m φ c₀ adv ((List.ofFn coins).take R₀) = true).card =
      (8 * (Finset.univ.filter fun v : Fin R₀ → Bool =>
        extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn v) = true).card) * 2 ^ (R - R₀) := by
    rw [mul_assoc, ← hcard_take, mul_one]
  rw [hstep1]
  refine Nat.mul_le_mul_right _ ?_
  have hsound := ModSumCheck.extSumCheckVerify_sound hg1 φ hD hqW
    (ModSumCheck.extConst p g.length c₀) hc₀_ne (extOracleOf p S W_blk m φ g adv)
  have hrow_eq (v : Fin R₀ → Bool) :
      extVerifyFormula p S W_blk m φ c₀ adv (List.ofFn v) =
        ModSumCheck.extSumCheckVerify p (p ^ g.length) g φ (ModSumCheck.extConst p g.length c₀)
          (extOracleOf p S W_blk m φ g adv)
          ((BitString.listRows φ.numVars (extFieldBits p φ) (List.ofFn v)).map fun row =>
            ModSumCheck.basePDigits p g.length (BitString.binaryValue row % p ^ g.length)) := by
    unfold extVerifyFormula extChallengesOf
    dsimp only
    rw [hcard, hglen]
    congr 1
    refine List.map_congr_left fun row hrow => ?_
    have hrow_len := BitString.length_of_mem_listRows hrow
    have hrow_lt : BitString.binaryValue row < 2 ^ extFieldBits p φ := by
      simpa only [hrow_len] using BitString.binaryValue_lt_two_pow row
    have hle_2q : BitString.binaryValue row ≤ 2 * p ^ extDeg p φ := by
      simpa only [extCard] using hrow_lt.le.trans h2W
    rw [BitString.boundedBinaryValue_eq, Nat.min_eq_right hle_2q]
  simp_rw [hrow_eq]
  have h16 : 16 * φ.numVars * φ.vars.length ≤ p ^ g.length := by
    rw [← hcard]
    have h1 := extTargetSize_le_extCard hp.one_lt φ
    unfold extTargetSize at h1
    nlinarith
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp.pos g.length)
  calc p ^ g.length * (8 * _) = 8 * (p ^ g.length * _) := by ring
    _ ≤ 8 * (2 * φ.numVars * φ.vars.length * 2 ^ R₀) := Nat.mul_le_mul_left 8 hsound
    _ = (16 * φ.numVars * φ.vars.length) * 2 ^ R₀ := by ring
    _ ≤ p ^ g.length * 2 ^ R₀ := Nat.mul_le_mul_right _ h16

/-- The `MA` verifier for `ModSAT p`: Merlin sends `(c₀, adv)` (`cBits` bits for `c₀ ∈ {1,…,p-1}`
followed by the circuit advice string `adv`), and Arthur checks `0 < c₀ < p` and runs
`extVerifyFormula`. -/
private def modSATMAVerifier (p : ℕ) (S W_blk P_adv : Polynomial ℕ)
    (x : CNF ℕ × List Bool) : Bool :=
  let cBits := Nat.log 2 p + 1
  let n := (encCNF x.1).length
  let c₀ := BitString.boundedBinaryValue p (x.2.take cBits)
  let adv := (x.2.drop cBits).take (P_adv.eval n)
  let coins := x.2.drop (cBits + P_adv.eval n)
  decide (0 < c₀) && decide (c₀ < p) && extVerifyFormula p S W_blk n x.1 c₀ adv coins

private theorem computableInPolyTime_modSATMAVerifier {p : ℕ} (hp : 0 < p)
    (S W_blk P_adv : Polynomial ℕ) :
    ComputableInPolyTime (modSATMAVerifier p S W_blk P_adv) (encProd encCNF encBits) encBool := by
  open ComputableInPolyTime in
  let cBits := Nat.log 2 p + 1
  have hn : ComputableInPolyTime (fun x : CNF ℕ × List Bool => (encCNF x.1).length)
      (encProd encCNF encBits) encUnary := (encoding_length encCNF).comp (fst _ _)
  have hc₀ : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => BitString.boundedBinaryValue p (x.2.take cBits))
      (encProd encCNF encBits) encUnary :=
    bitsBoundedBinaryValueWithInput (const p) (bitsTakeWithInput (snd _ _) (const cBits))
  have hadv : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => (x.2.drop cBits).take (P_adv.eval (encCNF x.1).length))
      (encProd encCNF encBits) encBits :=
    bitsTakeWithInput (bitsDropWithInput (snd _ _) (const cBits)) ((unary_eval P_adv).comp hn)
  have hcoins : ComputableInPolyTime
      (fun x : CNF ℕ × List Bool => x.2.drop (cBits + P_adv.eval (encCNF x.1).length))
      (encProd encCNF encBits) encBits :=
    bitsDropWithInput (snd _ _) (unary_add' (const cBits) ((unary_eval P_adv).comp hn))
  unfold modSATMAVerifier
  exact bool_and' (bool_and' (unary_lt' (const 0) hc₀) (unary_lt' hc₀ (const p)))
    (extVerifyFormula_pt p hp S W_blk hn (fst _ _) hc₀ hadv hcoins)

/-- **LFKN checkability of `ModSAT p` under `ModP p ⊆ P/poly`** for prime `p`
[LundFortnowKarloffNisan1992]. -/
private theorem modSAT_mem_MA_of_prime {p : ℕ} (hp : p.Prime)
    (hModP : ModP p encBits ⊆ PPolyOn encBits) :
    ModSAT p ∈ MA encCNF := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ := proverResidueSet_mem_PPolyOn hp hModP
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly (extQueryBoundPoly p)
  let cBits := Nat.log 2 p + 1
  have hcBits_gt : p < 2 ^ cBits := Nat.lt_pow_succ_log_self one_lt_two p
  refine ⟨Polynomial.C cBits + P_adv, extRandPoly p, modSATMAVerifier p S W_blk P_adv,
    computableInPolyTime_modSATMAVerifier hp.pos S W_blk P_adv, fun φ => ?_⟩
  set n := (encCNF φ).length
  have hq_eval : (Polynomial.C cBits + P_adv).eval n = cBits + P_adv.eval n := by
    simp only [Polynomial.eval_add, Polynomial.eval_C]
  constructor
  · -- Completeness: Merlin sends `c₀ = SharpSAT φ % p` and the honest advice `α_adv n`.
    intro hφ
    set c₀ := SharpSAT φ % p
    have hc₀_pos : 0 < c₀ := Nat.pos_of_ne_zero hφ
    have hc₀_lt : c₀ < p := Nat.mod_lt _ hp.pos
    obtain ⟨u_c, hu_c⟩ := BitString.exists_binaryValue_eq (hc₀_lt.trans hcBits_gt)
    let y : Fin ((Polynomial.C cBits + P_adv).eval n) → Bool :=
      BitString.ofList _ (List.ofFn u_c ++ α_adv n)
    have hy_list : List.ofFn y = List.ofFn u_c ++ α_adv n :=
      BitString.ofFn_ofList (by rw [List.length_append, List.length_ofFn, hα_len n, hq_eval])
    refine ⟨y, ?_⟩
    dsimp only [BoundedErrorAt]
    have hall : ∀ coins : Fin ((extRandPoly p).eval n) → Bool,
        modSATMAVerifier p S W_blk P_adv (φ, List.ofFn y ++ List.ofFn coins) = true := by
      intro coins
      unfold modSATMAVerifier
      dsimp only
      rw [hy_list, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_ofFn]),
        List.take_of_length_le (by rw [List.length_ofFn]),
        List.drop_left' List.length_ofFn,
        List.take_left' (hα_len n),
        ← List.append_assoc,
        List.drop_left' (by rw [List.length_append, List.length_ofFn, hα_len n])]
      rw [BitString.boundedBinaryValue_eq, hu_c, Nat.min_eq_right hc₀_lt.le]
      simp only [hc₀_pos, hc₀_lt, decide_true, Bool.true_and]
      exact extVerifyFormula_complete hL_spec (hα_eval n) le_rfl (Nat.mod_mod _ p).symm _
    rw [Finset.filter_true_of_mem fun coins _ => hall coins,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  · -- Soundness: `SharpSAT φ % p = 0`, so any `c₀ ∈ {1,…,p-1}` disagrees with `SharpSAT φ` mod `p`.
    intro hφ y
    have hzero : SharpSAT φ % p = 0 := Classical.not_not.1 hφ
    dsimp only [BoundedErrorAt]
    have hylen : (List.ofFn y).length = cBits + P_adv.eval n := by rw [List.length_ofFn, hq_eval]
    set c₀ := BitString.boundedBinaryValue p ((List.ofFn y).take cBits)
    set adv := ((List.ofFn y).drop cBits).take (P_adv.eval n)
    have hval_eq (coins : Fin ((extRandPoly p).eval n) → Bool) :
        modSATMAVerifier p S W_blk P_adv (φ, List.ofFn y ++ List.ofFn coins) =
          (decide (0 < c₀) && decide (c₀ < p) &&
            extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins)) := by
      unfold modSATMAVerifier
      dsimp only
      have h1 : cBits ≤ (List.ofFn y).length := by omega
      have h2 : P_adv.eval n ≤ ((List.ofFn y).drop cBits).length := by
        rw [List.length_drop]; omega
      change (decide (0 < BitString.boundedBinaryValue p
            ((List.ofFn y ++ List.ofFn coins).take cBits)) &&
          decide (BitString.boundedBinaryValue p
            ((List.ofFn y ++ List.ofFn coins).take cBits) < p) &&
          extVerifyFormula p S W_blk n φ
            (BitString.boundedBinaryValue p ((List.ofFn y ++ List.ofFn coins).take cBits))
            (((List.ofFn y ++ List.ofFn coins).drop cBits).take (P_adv.eval n))
            ((List.ofFn y ++ List.ofFn coins).drop (cBits + P_adv.eval n))) = _
      rw [List.take_append_of_le_length h1,
        List.drop_append_of_le_length h1,
        List.take_append_of_le_length h2,
        List.drop_left' hylen]
    simp_rw [hval_eq]
    by_cases hvalid : 0 < c₀ ∧ c₀ < p
    · have hc₀_ne : SharpSAT φ % p ≠ c₀ % p := by
        rw [hzero, Nat.mod_eq_of_lt hvalid.2]
        omega
      have hsound := extVerifyFormula_sound S W_blk n hc₀_ne adv
        (R := (extRandPoly p).eval n) (extRandLen_le hp.one_lt φ)
      simp only [hvalid.1, hvalid.2, decide_true, Bool.true_and]
      have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun coins : Fin ((extRandPoly p).eval n) → Bool =>
          extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins) = false)
      simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at htot
      change 2 * 2 ^ ((extRandPoly p).eval n) ≤
        3 * (Finset.univ.filter fun coins : Fin ((extRandPoly p).eval n) → Bool =>
          extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins) = false).card
      omega
    · have hfalse : (decide (0 < c₀) && decide (c₀ < p)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
        tauto
      have hall : ∀ coins : Fin ((extRandPoly p).eval n) → Bool,
          (decide (0 < c₀) && decide (c₀ < p) &&
            extVerifyFormula p S W_blk n φ c₀ adv (List.ofFn coins)) = false := fun _ => by
        rw [hfalse, Bool.false_and]
      rw [Finset.filter_true_of_mem fun coins _ => hall coins,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      omega

/-- **`MA` is closed under union**: Merlin prefixes his proof with a single branch bit selecting
`A` (`false`) or `B` (`true`), and Arthur runs the selected `MA` verifier on truncated proof and
randomness prefixes. -/
theorem union_mem_MA {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ MA enc) (hB : B ∈ MA enc) : A ∪ B ∈ MA enc := by
  open ComputableInPolyTime in
  obtain ⟨q₁, p₁, V₁, hV₁, hMA₁⟩ := hA
  obtain ⟨q₂, p₂, V₂, hV₂, hMA₂⟩ := hB
  let q : Polynomial ℕ := 1 + q₁ + q₂
  let p : Polynomial ℕ := p₁ + p₂
  let V (x : α × List Bool) : Bool :=
    let n := (enc x.1).length
    let tag := x.2.headD false
    let proof := x.2.drop 1
    let coins := x.2.drop (q.eval n)
    if !tag then
      V₁ (x.1, proof.take (q₁.eval n) ++ coins.take (p₁.eval n))
    else
      V₂ (x.1, proof.take (q₂.eval n) ++ coins.take (p₂.eval n))
  have hV : ComputableInPolyTime V (encProd enc encBits) encBool := by
    have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
    have htag : ComputableInPolyTime (fun x : α × List Bool => x.2.headD false)
        (encProd enc encBits) encBool :=
      (listHeadDWithInput (bitsToList.comp (snd enc encBits)) (const false)).of_enc_eq fun x => by
        rfl
    have hproof : ComputableInPolyTime (fun x : α × List Bool => x.2.drop 1)
        (encProd enc encBits) encBits := bitsDropWithInput (snd enc encBits) (const 1)
    have hcoins : ComputableInPolyTime
        (fun x : α × List Bool => x.2.drop (q.eval (enc x.1).length))
        (encProd enc encBits) encBits :=
      bitsDropWithInput (snd enc encBits) ((unary_eval q).comp hn)
    have hb1 : ComputableInPolyTime
        (fun x : α × List Bool =>
          V₁ (x.1, (x.2.drop 1).take (q₁.eval (enc x.1).length) ++
            (x.2.drop (q.eval (enc x.1).length)).take (p₁.eval (enc x.1).length)))
        (encProd enc encBits) encBool :=
      hV₁.comp ((fst enc encBits).prod (bitsAppend
        (bitsTakeWithInput hproof ((unary_eval q₁).comp hn))
        (bitsTakeWithInput hcoins ((unary_eval p₁).comp hn))))
    have hb2 : ComputableInPolyTime
        (fun x : α × List Bool =>
          V₂ (x.1, (x.2.drop 1).take (q₂.eval (enc x.1).length) ++
            (x.2.drop (q.eval (enc x.1).length)).take (p₂.eval (enc x.1).length)))
        (encProd enc encBits) encBool :=
      hV₂.comp ((fst enc encBits).prod (bitsAppend
        (bitsTakeWithInput hproof ((unary_eval q₂).comp hn))
        (bitsTakeWithInput hcoins ((unary_eval p₂).comp hn))))
    exact ite' (bool_not.comp htag) hb1 hb2
  refine ⟨q, p, V, hV, fun a => ?_⟩
  set n := (enc a).length
  have hq_eval : q.eval n = 1 + q₁.eval n + q₂.eval n := by
    simp only [q, Polynomial.eval_add, Polynomial.eval_one]
  have hp_eval : p.eval n = p₁.eval n + p₂.eval n := Polynomial.eval_add
  have hq1_le : q₁.eval n ≤ q₁.eval n + q₂.eval n := Nat.le_add_right _ _
  have hq2_le : q₂.eval n ≤ q₁.eval n + q₂.eval n := Nat.le_add_left _ _
  have hp1_le : p₁.eval n ≤ p.eval n := by rw [hp_eval]; omega
  have hp2_le : p₂.eval n ≤ p.eval n := by rw [hp_eval]; omega
  have hV_tag (y : Fin (q.eval n) → Bool) (r : Fin (p.eval n) → Bool) :
      V (a, List.ofFn y ++ List.ofFn r) =
        if !(List.ofFn y).headD false then
          V₁ (a, ((List.ofFn y).drop 1).take (q₁.eval n) ++ (List.ofFn r).take (p₁.eval n))
        else
          V₂ (a, ((List.ofFn y).drop 1).take (q₂.eval n) ++ (List.ofFn r).take (p₂.eval n)) := by
    have hlen_y : (List.ofFn y).length = q.eval n := List.length_ofFn
    have hhead : (List.ofFn y ++ List.ofFn r).headD false = (List.ofFn y).headD false := by
      cases h : List.ofFn y with
      | nil =>
        have h0 := congrArg List.length h
        rw [hlen_y, hq_eval, List.length_nil] at h0
        omega
      | cons _ _ => rfl
    have hdrop1 : ((List.ofFn y ++ List.ofFn r).drop 1).take (q₁.eval n) =
        ((List.ofFn y).drop 1).take (q₁.eval n) := by
      rw [List.drop_append_of_le_length (by rw [hlen_y]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hlen_y]; omega)]
    have hdrop2 : ((List.ofFn y ++ List.ofFn r).drop 1).take (q₂.eval n) =
        ((List.ofFn y).drop 1).take (q₂.eval n) := by
      rw [List.drop_append_of_le_length (by rw [hlen_y]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hlen_y]; omega)]
    have hcoins : (List.ofFn y ++ List.ofFn r).drop (q.eval n) = List.ofFn r :=
      List.drop_left' hlen_y
    unfold V
    dsimp only
    change (if !(List.ofFn y ++ List.ofFn r).headD false then
      V₁ (a, ((List.ofFn y ++ List.ofFn r).drop 1).take (q₁.eval n) ++
        ((List.ofFn y ++ List.ofFn r).drop (q.eval n)).take (p₁.eval n))
      else V₂ (a, ((List.ofFn y ++ List.ofFn r).drop 1).take (q₂.eval n) ++
        ((List.ofFn y ++ List.ofFn r).drop (q.eval n)).take (p₂.eval n))) = _
    rw [hhead, hdrop1, hdrop2, hcoins]
  have hbuild_y {m : ℕ} (hm : m ≤ q.eval n - 1) (b : Bool) (u : Fin m → Bool) :
      let y : Fin (q.eval n) → Bool := BitString.ofList (q.eval n) (b :: List.ofFn u)
      (List.ofFn y).headD false = b ∧ ((List.ofFn y).drop 1).take m = List.ofFn u := by
    refine ⟨?_, ?_⟩
    · rw [BitString.ofFn_ofList_eq_take, List.cons_append,
        List.take_cons (by omega : 0 < q.eval n)]
      rfl
    · rw [BitString.ofFn_ofList_eq_take, List.cons_append,
        List.take_cons (by omega : 0 < q.eval n), List.drop_succ_cons, List.drop_zero,
        List.take_take, Nat.min_eq_left hm,
        List.take_append_of_le_length (by rw [List.length_ofFn]),
        List.take_of_length_le (by rw [List.length_ofFn])]
  constructor
  · intro ha
    rcases ha with haA | haB
    · obtain ⟨y₁, hy₁⟩ := (hMA₁ a).1 haA
      obtain ⟨hy_head, hy_take⟩ := hbuild_y (by omega : q₁.eval n ≤ q.eval n - 1) false y₁
      refine ⟨BitString.ofList (q.eval n) (false :: List.ofFn y₁), ?_⟩
      dsimp only [BoundedErrorAt]
      simp_rw [hV_tag, hy_head, hy_take]
      exact BitString.mul_two_pow_le_mul_card_filter_take hp1_le
        (fun w => V₁ (a, List.ofFn y₁ ++ w) = true) hy₁
    · obtain ⟨y₂, hy₂⟩ := (hMA₂ a).1 haB
      obtain ⟨hy_head, hy_take⟩ := hbuild_y (by omega : q₂.eval n ≤ q.eval n - 1) true y₂
      refine ⟨BitString.ofList (q.eval n) (true :: List.ofFn y₂), ?_⟩
      dsimp only [BoundedErrorAt]
      simp_rw [hV_tag, hy_head, hy_take]
      exact BitString.mul_two_pow_le_mul_card_filter_take hp2_le
        (fun w => V₂ (a, List.ofFn y₂ ++ w) = true) hy₂
  · intro ha y
    have hnotA : a ∉ A := fun h => ha (Or.inl h)
    have hnotB : a ∉ B := fun h => ha (Or.inr h)
    dsimp only [BoundedErrorAt]
    have hlen_y : (List.ofFn y).length = q.eval n := List.length_ofFn
    cases htag : (List.ofFn y).headD false
    · set y₁L := ((List.ofFn y).drop 1).take (q₁.eval n)
      have hy₁_len : y₁L.length = q₁.eval n := by
        rw [List.length_take, List.length_drop, hlen_y, Nat.min_eq_left (by omega)]
      have hrej := (hMA₁ a).2 hnotA (BitString.ofList (q₁.eval n) y₁L)
      rw [BitString.ofFn_ofList hy₁_len] at hrej
      simp_rw [hV_tag, htag]
      exact BitString.mul_two_pow_le_mul_card_filter_take hp1_le
        (fun w => V₁ (a, y₁L ++ w) = false) hrej
    · set y₂L := ((List.ofFn y).drop 1).take (q₂.eval n)
      have hy₂_len : y₂L.length = q₂.eval n := by
        rw [List.length_take, List.length_drop, hlen_y, Nat.min_eq_left (by omega)]
      have hrej := (hMA₂ a).2 hnotB (BitString.ofList (q₂.eval n) y₂L)
      rw [BitString.ofFn_ofList hy₂_len] at hrej
      simp_rw [hV_tag, htag]
      exact BitString.mul_two_pow_le_mul_card_filter_take hp2_le
        (fun w => V₂ (a, y₂L ++ w) = false) hrej

private theorem biUnion_mem_MA {α : Type} {enc : α ↪ List Bool} (s : Finset ℕ) (B : ℕ → Set α)
    (hB : ∀ p ∈ s, B p ∈ MA enc) : (⋃ p ∈ s, B p) ∈ MA enc := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] using
      NP_subset_MA (P_subset_NP empty_mem_P)
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact union_mem_MA (hB a (Finset.mem_insert_self a s))
      (ih fun p hp => hB p (Finset.mem_insert_of_mem hp))

/-- **LFKN collapse for `ModP k`** for every modulus `k : ℕ` (prime, prime-power, or composite)
[LundFortnowKarloffNisan1992, Section 3], [BeigelGill1992, Theorem 32]: if
`ModP k encBits ⊆ PPolyOn encBits`, then `ModP k enc ⊆ MA enc` for every instance encoding `enc`.
Prime moduli use extension-field sum-check over `𝔽_{p^w}`; composite moduli follow via Hertrampf's
prime-factorization union decomposition (`mem_ModP_iff_primeFactors`) and union closure of `MA`
(`union_mem_MA`). -/
theorem ModP_subset_MA_of_ModP_subset_PPolyOn {k : ℕ} {α : Type} {enc : α ↪ List Bool}
    (hModP : ModP k encBits ⊆ PPolyOn encBits) :
    ModP k enc ⊆ MA enc := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [ModP_zero]
    exact NP_subset_MA
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := (mem_ModP_iff_primeFactors hk).mp hA
    refine biUnion_mem_MA k.primeFactors B fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_ppoly : ModP p encBits ⊆ PPolyOn encBits :=
      (ModP_subset_ModP_of_dvd (Nat.dvd_of_mem_primeFactors hp) hk).trans hModP
    exact ((ModSAT_modPComplete p).2 enc _ (hB p hp)).mem_MA
      (modSAT_mem_MA_of_prime hp_prime hp_ppoly)

/-- **LFKN checkability of `ModSAT k` under `ModP k ⊆ P/poly`** for every modulus `k : ℕ`
[LundFortnowKarloffNisan1992, Section 3]: if `ModP k encBits ⊆ PPolyOn encBits`, then
`ModSAT k ∈ MA encCNF`. -/
theorem ModSAT_mem_MA_of_ModP_subset_PPolyOn {k : ℕ}
    (hModP : ModP k encBits ⊆ PPolyOn encBits) :
    ModSAT k ∈ MA encCNF :=
  ModP_subset_MA_of_ModP_subset_PPolyOn hModP (ModSAT_modPComplete k).1

/-- **LFKN collapse for `⊕P`** [LundFortnowKarloffNisan1992, Section 3]:
if `ParityP encBits ⊆ PPolyOn encBits`, then `ParityP enc ⊆ MA enc` for every instance encoding
`enc`. -/
theorem ParityP_subset_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    ParityP enc ⊆ MA enc := by
  rw [← ModP_two] at hParity ⊢
  exact ModP_subset_MA_of_ModP_subset_PPolyOn hParity

/-! ### 4. Toda + LFKN Collapse: `⊕P ⊆ P/poly → PH = MA` -/

/-- Forward direction `PH enc ⊆ MA enc` under `⊕P ⊆ P/poly`, combining Toda's `PH ⊆ BP·⊕P` at error
`1 / 8` with the length-uniform `P/poly` prover advice over `𝔽_{2^w}`. -/
private theorem PH_subset_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    PH enc ⊆ MA enc := by
  open ComputableInPolyTime in
  intro L hL
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, ps, V₀, -, hV₀, hLV₀⟩ := mem_PH.1 hL
  obtain ⟨ρ, ζ, W, hW, hrep⟩ := Toda.exists_isRandomParityRep_alternation hV₀ ps true 0 3
  let L' : Set (α × List Bool) :=
    {x | Odd (acceptCount (fun y => W (y.1, x.2 ++ y.2)) x.1 (ζ.eval (enc x.1).length))}
  have hL'_Parity : L' ∈ ParityP (encProd enc encBits) := by
    refine mem_ParityP.2 ⟨ζ,
      padVerifier (fun x : α × List Bool => ζ.eval (enc x.1).length)
        (fun x : (α × List Bool) × List Bool => W (x.1.1, x.1.2 ++ x.2)),
      computableInPolyTime_padVerifier
        ((unary_eval ζ).comp ((encoding_length enc).comp (fst enc encBits)))
        (hW.comp (((fst (encProd enc encBits) encBits).fst').prod
          (bitsAppend ((fst (encProd enc encBits) encBits).snd')
            (snd (encProd enc encBits) encBits)))),
      fun x => ?_⟩
    rw [acceptCount_padVerifier_of_le _ _ (a := x)
      (Polynomial.eval_mono _ (length_le_encProd_left _ _ x))]
    rfl
  obtain ⟨red, hred, hiff⟩ := ParitySAT_parityPComplete.2 (encProd enc encBits) L' hL'_Parity
  have hred_len_pt : ComputableInPolyTime (fun x : α × List Bool => (encCNF (red x)).length)
      (encProd enc encBits) encUnary := (encoding_length encCNF).comp hred
  obtain ⟨M_red, hM_red⟩ := hred_len_pt.polyBounded.exists_polynomial
  let M_poly : Polynomial ℕ := M_red.comp (2 * Polynomial.X + 1 + ρ)
  have hred_le (a : α) (r : Fin (ρ.eval (enc a).length) → Bool) :
      (encCNF (red (a, List.ofFn r))).length ≤ M_poly.eval (enc a).length := by
    have h1 := hM_red (a, List.ofFn r)
    have hpair : (encProd enc encBits (a, List.ofFn r)).length =
        (2 * Polynomial.X + 1 + ρ).eval (enc a).length := by
      simp only [length_encProd, encBits_apply, List.length_ofFn, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    rw [hpair, ← Polynomial.eval_comp] at h1
    exact h1
  obtain ⟨L_prover, hL_PPoly, hL_spec⟩ :=
    proverResidueSet_mem_PPolyOn Nat.prime_two (ModP_two.symm ▸ hParity)
  obtain ⟨S, W_blk, P_adv, α_adv, hα_len, -, hα_eval⟩ :=
    PPoly.exists_evalAdvice hL_PPoly (extQueryBoundPoly 2)
  let Q : Polynomial ℕ := P_adv.comp M_poly
  let R_sc : Polynomial ℕ := (extRandPoly 2).comp M_poly
  let V_ma (x : α × List Bool) : Bool :=
    let n := (enc x.1).length
    let m := M_poly.eval n
    let adv := x.2.take (Q.eval n)
    let coins := x.2.drop (Q.eval n)
    let r := coins.take (ρ.eval n)
    let s := coins.drop (ρ.eval n)
    extVerifyFormula 2 S W_blk m (red (x.1, r)) 1 adv s
  have hV_ma : ComputableInPolyTime V_ma (encProd enc encBits) encBool := by
    have hn : ComputableInPolyTime (fun x : α × List Bool => (enc x.1).length)
        (encProd enc encBits) encUnary := (encoding_length enc).comp (fst enc encBits)
    have hm : ComputableInPolyTime (fun x : α × List Bool => M_poly.eval (enc x.1).length)
        (encProd enc encBits) encUnary := (unary_eval M_poly).comp hn
    have hQ : ComputableInPolyTime (fun x : α × List Bool => Q.eval (enc x.1).length)
        (encProd enc encBits) encUnary := (unary_eval Q).comp hn
    have hρ : ComputableInPolyTime (fun x : α × List Bool => ρ.eval (enc x.1).length)
        (encProd enc encBits) encUnary := (unary_eval ρ).comp hn
    have hadv : ComputableInPolyTime
        (fun x : α × List Bool => x.2.take (Q.eval (enc x.1).length))
        (encProd enc encBits) encBits := bitsTakeWithInput (snd enc encBits) hQ
    have hcoins : ComputableInPolyTime
        (fun x : α × List Bool => x.2.drop (Q.eval (enc x.1).length))
        (encProd enc encBits) encBits := bitsDropWithInput (snd enc encBits) hQ
    have hr : ComputableInPolyTime
        (fun x : α × List Bool =>
          (x.2.drop (Q.eval (enc x.1).length)).take (ρ.eval (enc x.1).length))
        (encProd enc encBits) encBits := bitsTakeWithInput hcoins hρ
    have hs : ComputableInPolyTime
        (fun x : α × List Bool =>
          (x.2.drop (Q.eval (enc x.1).length)).drop (ρ.eval (enc x.1).length))
        (encProd enc encBits) encBits := bitsDropWithInput hcoins hρ
    have hφ : ComputableInPolyTime
        (fun x : α × List Bool =>
          red (x.1, (x.2.drop (Q.eval (enc x.1).length)).take (ρ.eval (enc x.1).length)))
        (encProd enc encBits) encCNF := hred.comp ((fst enc encBits).prod hr)
    exact extVerifyFormula_pt 2 (by omega) S W_blk hm hφ (const 1) hadv hs
  refine ⟨Q, ρ + R_sc, V_ma, hV_ma, fun a => ?_⟩
  set n := (enc a).length
  set m := M_poly.eval n
  have hQ_eq : Q.eval n = P_adv.eval m := Polynomial.eval_comp
  have hRsc_eq : R_sc.eval n = (extRandPoly 2).eval m := Polynomial.eval_comp
  have hsum_eval : (ρ + R_sc).eval n = ρ.eval n + R_sc.eval n := Polynomial.eval_add
  classical
  have ha_rep : 8 * (Finset.univ.filter fun r : Fin (ρ.eval n) → Bool =>
      ¬(red (a, List.ofFn r) ∈ ParitySAT ↔ a ∈ L)).card ≤ 2 ^ ρ.eval n := by
    have h1 := hrep a [] (by simp)
    simp only [Polynomial.eval_ofNat, List.nil_append, ← hLV₀ a] at h1
    convert h1 using 2
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    exact not_congr (iff_congr (hiff (a, List.ofFn r)).symm Iff.rfl)
  have hsplit_V (adv : List Bool) (hadv : adv.length = Q.eval n) (b : Bool) :
      (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, adv ++ List.ofFn coins) = b).card =
      ∑ r : Fin (ρ.eval n) → Bool,
        (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
          extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 adv (List.ofFn s) = b).card := by
    have hcast : (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, adv ++ List.ofFn coins) = b).card =
        (Finset.univ.filter fun coins : Fin (ρ.eval n + R_sc.eval n) → Bool =>
          V_ma (a, adv ++ List.ofFn coins) = b).card := by
      refine Finset.card_equiv (Equiv.arrowCongr (finCongr hsum_eval) (Equiv.refl Bool)) fun w => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (w ∘ (finCongr hsum_eval).symm) = List.ofFn w := by
        refine List.ext_getElem (by simp [hsum_eval]) fun i _ _ => ?_
        simp
      change _ ↔ V_ma (a, adv ++ List.ofFn (w ∘ (finCongr hsum_eval).symm)) = b
      rw [hof]
    rw [hcast]
    have hadd := BitString.card_filter_ofFn_add (ρ.eval n) (R_sc.eval n)
      (fun u v => extVerifyFormula 2 S W_blk m (red (a, u)) 1 adv v = b)
    have hcongr : (Finset.univ.filter fun coins : Fin (ρ.eval n + R_sc.eval n) → Bool =>
        V_ma (a, adv ++ List.ofFn coins) = b) =
        Finset.univ.filter fun coins : Fin (ρ.eval n + R_sc.eval n) → Bool =>
          extVerifyFormula 2 S W_blk m (red (a, (List.ofFn coins).take (ρ.eval n))) 1 adv
            ((List.ofFn coins).drop (ρ.eval n)) = b := by
      refine Finset.filter_congr fun coins _ => ?_
      unfold V_ma
      dsimp only
      change extVerifyFormula 2 S W_blk m
        (red (a, ((adv ++ List.ofFn coins).drop (Q.eval n)).take (ρ.eval n))) 1
        ((adv ++ List.ofFn coins).take (Q.eval n))
        (((adv ++ List.ofFn coins).drop (Q.eval n)).drop (ρ.eval n)) = b ↔ _
      rw [List.take_left' hadv, List.drop_left' hadv]
    rw [hcongr, hadd]
  constructor
  · -- Completeness: Merlin sends the single length-uniform advice string `α_adv m`.
    intro ha
    let y : Fin (Q.eval n) → Bool := BitString.ofList (Q.eval n) (α_adv m)
    have hy_list : List.ofFn y = α_adv m := BitString.ofFn_ofList (by rw [hα_len m, hQ_eq])
    refine ⟨y, ?_⟩
    dsimp only [BoundedErrorAt]
    change 2 * 2 ^ ((ρ + R_sc).eval n) ≤
      3 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = true).card
    rw [hsplit_V (List.ofFn y) List.length_ofFn true, hy_list, hsum_eval, pow_add]
    classical
    let goodR (r : Fin (ρ.eval n) → Bool) : Prop := red (a, List.ofFn r) ∈ ParitySAT
    have hbad : 8 * (Finset.univ.filter fun r : Fin (ρ.eval n) → Bool => ¬goodR r).card ≤
        2 ^ ρ.eval n := by
      refine (Nat.mul_le_mul_left 8 (Finset.card_le_card fun r hr => ?_)).trans ha_rep
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, goodR] at hr ⊢
      tauto
    have hgood_tot := Finset.card_filter_add_card_filter_not (s := Finset.univ) goodR
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hgood_tot
    have hgood_lb : 7 * 2 ^ ρ.eval n ≤ 8 * (Finset.univ.filter goodR).card := by omega
    have hsum_lb : (Finset.univ.filter goodR).card * 2 ^ R_sc.eval n ≤
        ∑ r : Fin (ρ.eval n) → Bool,
          (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
            extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (α_adv m) (List.ofFn s) =
              true).card := by
      calc (Finset.univ.filter goodR).card * 2 ^ R_sc.eval n
          = ∑ _r ∈ Finset.univ.filter goodR, 2 ^ R_sc.eval n := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ r ∈ Finset.univ.filter goodR,
            (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
              extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (α_adv m) (List.ofFn s) =
                true).card := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hr_sat : SharpSAT (red (a, List.ofFn r)) % 2 = 1 % 2 := by
              have hodd : Odd (SharpSAT (red (a, List.ofFn r))) := (Finset.mem_filter.1 hr).2
              simpa only [Nat.odd_iff] using hodd
            have hall : ∀ s : Fin (R_sc.eval n) → Bool,
                extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (α_adv m) (List.ofFn s) =
                  true := fun s =>
              extVerifyFormula_complete hL_spec (hα_eval m) (hred_le a r) hr_sat (List.ofFn s)
            rw [Finset.filter_true_of_mem fun s _ => hall s,
              Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ ∑ r : Fin (ρ.eval n) → Bool, _ :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have hmul : 7 * (2 ^ ρ.eval n * 2 ^ R_sc.eval n) ≤
        8 * ((Finset.univ.filter goodR).card * 2 ^ R_sc.eval n) := by
      calc 7 * (2 ^ ρ.eval n * 2 ^ R_sc.eval n)
          = (7 * 2 ^ ρ.eval n) * 2 ^ R_sc.eval n := by ring
        _ ≤ (8 * (Finset.univ.filter goodR).card) * 2 ^ R_sc.eval n :=
            Nat.mul_le_mul_right _ hgood_lb
        _ = 8 * ((Finset.univ.filter goodR).card * 2 ^ R_sc.eval n) := by ring
    have h8 := hmul.trans (Nat.mul_le_mul_left 8 hsum_lb)
    omega
  · -- Soundness: at most `1 / 8` of `r` are bad, and on every good `r` LFKN accepts `≤ 1 / 8`.
    intro ha y
    dsimp only [BoundedErrorAt]
    change 2 * 2 ^ ((ρ + R_sc).eval n) ≤
      3 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = false).card
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = false)
    simp only [Bool.not_eq_false, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at htot
    suffices hacc : 4 * (Finset.univ.filter fun coins : Fin ((ρ + R_sc).eval n) → Bool =>
        V_ma (a, List.ofFn y ++ List.ofFn coins) = true).card ≤ 2 ^ ((ρ + R_sc).eval n) by
      omega
    rw [hsplit_V (List.ofFn y) List.length_ofFn true, hsum_eval, pow_add]
    classical
    let badR (r : Fin (ρ.eval n) → Bool) : Prop := red (a, List.ofFn r) ∈ ParitySAT
    have hbad : 8 * (Finset.univ.filter badR).card ≤ 2 ^ ρ.eval n := by
      refine (Nat.mul_le_mul_left 8 (Finset.card_le_card fun r hr => ?_)).trans ha_rep
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, badR] at hr ⊢
      tauto
    have h8 : 8 * ∑ r : Fin (ρ.eval n) → Bool,
        (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
          extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (List.ofFn y) (List.ofFn s) =
            true).card ≤ 2 * (2 ^ ρ.eval n * 2 ^ R_sc.eval n) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) badR, mul_add]
      have hpart1 : 8 * ∑ r ∈ Finset.univ.filter badR,
          (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
            extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (List.ofFn y) (List.ofFn s) =
              true).card ≤ 2 ^ ρ.eval n * 2 ^ R_sc.eval n := by
        calc 8 * ∑ r ∈ Finset.univ.filter badR, _
            ≤ 8 * ∑ _r ∈ Finset.univ.filter badR, 2 ^ R_sc.eval n :=
              Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun r _ =>
                (Finset.card_filter_le _ _).trans_eq (by simp))
          _ = (8 * (Finset.univ.filter badR).card) * 2 ^ R_sc.eval n := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ 2 ^ ρ.eval n * 2 ^ R_sc.eval n := Nat.mul_le_mul_right _ hbad
      have hpart2 : 8 * ∑ r ∈ Finset.univ.filter (fun r => ¬badR r),
          (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
            extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (List.ofFn y) (List.ofFn s) =
              true).card ≤ 2 ^ ρ.eval n * 2 ^ R_sc.eval n := by
        rw [Finset.mul_sum]
        calc ∑ r ∈ Finset.univ.filter (fun r => ¬badR r),
              8 * (Finset.univ.filter fun s : Fin (R_sc.eval n) → Bool =>
                extVerifyFormula 2 S W_blk m (red (a, List.ofFn r)) 1 (List.ofFn y) (List.ofFn s) =
                  true).card
            ≤ ∑ _r ∈ Finset.univ.filter (fun r => ¬badR r), 2 ^ R_sc.eval n := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hnot : ¬Odd (SharpSAT (red (a, List.ofFn r))) := (Finset.mem_filter.1 hr).2
              have hne : SharpSAT (red (a, List.ofFn r)) % 2 ≠ 1 % 2 := by
                rw [Nat.odd_iff] at hnot
                omega
              have hR_le : (red (a, List.ofFn r)).numVars * extFieldBits 2 (red (a, List.ofFn r)) ≤
                  R_sc.eval n :=
                (extRandLen_le one_lt_two (red (a, List.ofFn r))).trans
                  (hRsc_eq ▸ Polynomial.eval_mono _ (hred_le a r))
              exact extVerifyFormula_sound S W_blk m hne (List.ofFn y) hR_le
          _ = (Finset.univ.filter (fun r : Fin (ρ.eval n) → Bool => ¬badR r)).card *
                2 ^ R_sc.eval n := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ ρ.eval n * 2 ^ R_sc.eval n :=
              Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp))
      exact (Nat.add_le_add hpart1 hpart2).trans_eq (by ring)
    omega

/-- **Collapse `PH = MA` under `⊕P ⊆ P/poly`** [LundFortnowKarloffNisan1992, Section 3],
[Toda1991, Section 2]: combining `PH ⊆ MA` (from Toda's `PH ⊆ BP·⊕P` at error `1 / 8` and
length-uniform `P/poly` prover advice over `𝔽_{2^w}`) with `MA ⊆ Σ₂ ⊆ PH`
(`MA_subset_SigmaP_two`, `SigmaP_subset_PH`). -/
theorem PH_eq_MA_of_ParityP_subset_PPolyOn {α : Type} {enc : α ↪ List Bool}
    (hParity : ParityP encBits ⊆ PPolyOn encBits) :
    PH enc = MA enc :=
  (PH_subset_MA_of_ParityP_subset_PPolyOn hParity).antisymm
    (MA_subset_SigmaP_two.trans (SigmaP_subset_PH 2))

end ModPCollapse

/-! ### 5. Exponential Modular Counting Classes (`ModEXP`, `ParityEXP`) and Padding -/

section ModEXPPadding


/-- **Exponential-time modular counting (`Mod_k EXP`)**: the union of `ModTIME k enc (2 ^ n ^ d)`
over `d : ℕ`. -/
@[expose] def ModEXP (k : ℕ) {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ d, ModTIME k enc fun n => 2 ^ n ^ d

/-- **Exponential-time parity (`⊕EXP`)**: the union of `ParityTIME enc (2 ^ n ^ d)` over `d : ℕ`.
-/
@[expose] def ParityEXP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ d, ParityTIME enc fun n => 2 ^ n ^ d

theorem mem_ModEXP_iff {k : ℕ} {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ ModEXP k enc ↔ ∃ d, A ∈ ModTIME k enc fun n => 2 ^ n ^ d :=
  Set.mem_iUnion

theorem mem_ParityEXP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ ParityEXP enc ↔ ∃ d, A ∈ ParityTIME enc fun n => 2 ^ n ^ d :=
  Set.mem_iUnion

/-- Modulo two, `ModEXP 2 = ParityEXP`. -/
theorem ModEXP_two {α : Type} {enc : α ↪ List Bool} : ModEXP 2 enc = ParityEXP enc := by
  ext A
  simp only [mem_ModEXP_iff, mem_ParityEXP_iff, ModTIME_two]

/-- **`ModP k ⊆ ModEXP k`** for every fixed modulus `k`. -/
theorem ModP_subset_ModEXP {k : ℕ} {α : Type} {enc : α ↪ List Bool} :
    ModP k enc ⊆ ModEXP k enc := by
  intro A hA
  obtain ⟨d, hd⟩ := mem_ModP_iff_exists_mem_ModTIME.mp hA
  refine mem_ModEXP_iff.mpr ⟨d + 1, ?_⟩
  obtain ⟨f, hf, hAf⟩ := hd
  refine ⟨f, SharpTIME_mono_of_le_mul_add (C := d ^ d + 1) (fun n => ?_) hf, hAf⟩
  by_cases hnd : n ≤ d
  · have h1 : n ^ d ≤ d ^ d := Nat.pow_le_pow_left hnd d
    exact h1.trans (Nat.le_trans (Nat.le_succ _) (Nat.le_add_left _ _))
  · have hdn : d * n ≤ n ^ (d + 1) := by
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp
      · have hn1 : 1 ≤ n := by omega
        calc d * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
          _ = n ^ 2 := (sq n).symm
          _ ≤ n ^ (d + 1) := Nat.pow_le_pow_right hn1 (by omega)
    have h1 : n ^ d ≤ 2 ^ n ^ (d + 1) := by
      calc n ^ d ≤ (2 ^ n) ^ d := Nat.pow_le_pow_left Nat.lt_two_pow_self.le d
        _ = 2 ^ (n * d) := (pow_mul 2 n d).symm
        _ = 2 ^ (d * n) := by rw [Nat.mul_comm]
        _ ≤ 2 ^ n ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) hdn
    exact h1.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _))

/-- **`⊕P ⊆ ⊕EXP`**. -/
theorem ParityP_subset_ParityEXP {α : Type} {enc : α ↪ List Bool} :
    ParityP enc ⊆ ParityEXP enc := by
  rw [← ModP_two, ← ModEXP_two]
  exact ModP_subset_ModEXP

private theorem modPadLang_mem_ModP {k d : ℕ} {A : Set (List Bool)}
    (hA : A ∈ ModTIME k encBits fun n => 2 ^ n ^ d) :
    ArthurMerlin.expPadWord d '' A ∈ ModP k encBits := by
  obtain ⟨f, ⟨c₁, c₂, tapes, State, hfin, machine, _, hm⟩, hAf⟩ := hA
  obtain ⟨width, hwidth, hcodes⟩ := machine.exists_branchWidth
  let p_cert : Polynomial ℕ :=
    (Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂) * Polynomial.C width
  let V_pad (z : List Bool × List Bool) : Bool :=
    ArthurMerlin.isValidExpPad d z.1 &&
      Turing.MultiTapeCTM.Checker.checkBinary machine width true
        ((ArthurMerlin.expPadDec.decode z.1).1, z.2)
  have hV_pad : ComputableInPolyTime V_pad (encProd encBits encBits) encBool := by
    have hval :=
      (ArthurMerlin.computableInPolyTime_isValidExpPad d).comp
        (ComputableInPolyTime.fst encBits encBits)
    have hdec1 : ComputableInPolyTime
        (fun z : List Bool × List Bool => (ArthurMerlin.expPadDec.decode z.1).1)
        (encProd encBits encBits) encBits :=
      (ComputableInPolyTime.fst encBits encUnary).comp
        (ArthurMerlin.expPadDec.computableInPolyTime.comp
          (ComputableInPolyTime.fst encBits encBits))
    have hchk :=
      (Turing.MultiTapeCTM.Checker.computableInPolyTime_checkBinary machine width true).comp
        (hdec1.prod (ComputableInPolyTime.snd encBits encBits))
    exact ComputableInPolyTime.bool_and' hval hchk
  refine ⟨fun w => acceptCount V_pad w (p_cert.eval w.length),
    ⟨p_cert, V_pad, hV_pad, fun _ => rfl⟩, fun w => ?_⟩
  have hacc_pad (x : List Bool) :
      acceptCount V_pad (ArthurMerlin.expPadWord d x)
        (p_cert.eval (ArthurMerlin.expPadWord d x).length) = f x := by
    have hdec : ArthurMerlin.expPadDec.decode (ArthurMerlin.expPadWord d x) =
        (x, 2 ^ x.length ^ d) := ArthurMerlin.expPadDec_expPadWord d x
    have hvis : ArthurMerlin.isValidExpPad d (ArthurMerlin.expPadWord d x) = true :=
      (ArthurMerlin.isValidExpPad_eq_true_iff d _).mpr ⟨x, rfl⟩
    have hpeq : p_cert.eval (ArthurMerlin.expPadWord d x).length =
        (c₁ * (ArthurMerlin.expPadWord d x).length + c₂) * width := by
      simp only [p_cert, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X]
    have hacc1 : acceptCount V_pad (ArthurMerlin.expPadWord d x)
          (p_cert.eval (ArthurMerlin.expPadWord d x).length) =
        acceptCount (Turing.MultiTapeCTM.Checker.checkBinary machine width true) x
          ((c₁ * (ArthurMerlin.expPadWord d x).length + c₂) * width) := by
      rw [hpeq]
      unfold acceptCount
      refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
      simp only [V_pad, hvis, hdec, Bool.true_and]
    rw [hacc1, Turing.MultiTapeCTM.Checker.acceptCount_checkBinary machine hwidth x (hcodes x)]
    obtain ⟨hhalt, hcount⟩ := hm x
    simp only [encBits_apply] at hhalt hcount
    have hlen : 2 ^ x.length ^ d ≤ (ArthurMerlin.expPadWord d x).length := by
      rw [ArthurMerlin.length_expPadWord]
      omega
    have hclock : c₁ * 2 ^ x.length ^ d + c₂ ≤ c₁ * (ArthurMerlin.expPadWord d x).length + c₂ :=
      Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hlen) c₂
    have hstable := hhalt.branchCount_eq hclock (fun out => (out == [true]) == true)
    simpa only [Turing.MultiTapeCTM.acceptCount, beq_true] using hstable.trans hcount
  constructor
  · rintro ⟨x, hx, rfl⟩
    dsimp only
    rw [hacc_pad x]
    exact (hAf x).1 hx
  · intro hne
    dsimp only at hne
    have hpos : 0 < acceptCount V_pad w (p_cert.eval w.length) := by
      by_contra h0
      have hzero : acceptCount V_pad w (p_cert.eval w.length) = 0 := by omega
      simp [hzero] at hne
    obtain ⟨r, hr⟩ := Finset.card_pos.1 hpos
    have hr' := (Finset.mem_filter.1 hr).2
    simp only [V_pad, Bool.and_eq_true] at hr'
    obtain ⟨x, rfl⟩ := (ArthurMerlin.isValidExpPad_eq_true_iff d w).mp hr'.1
    refine ⟨x, (hAf x).2 ?_, rfl⟩
    rwa [hacc_pad x] at hne

/-- **Exponential padding for `ModP k ⊆ MA`**: for every modulus `k`, if
`ModP k encBits ⊆ MA encBits`, then `ModEXP k encBits ⊆ MAEXP encBits`. -/
theorem ModEXP_subset_MAEXP_of_ModP_subset_MA (k : ℕ)
    (h : ModP k encBits ⊆ MA encBits) :
    ModEXP k encBits ⊆ MAEXP encBits := fun _ hA =>
  let ⟨_, hd⟩ := mem_ModEXP_iff.mp hA
  ArthurMerlin.mem_MAEXP_of_expPadWord_mem_MA (h (modPadLang_mem_ModP hd))

/-- **LFKN collapse for `ModEXP k`** for every modulus `k : ℕ` (prime, prime-power, or composite):
if `ModEXP k encBits ⊆ PPolyOn encBits`, then `ModEXP k encBits ⊆ MAEXP encBits`. -/
theorem ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn {k : ℕ}
    (h : ModEXP k encBits ⊆ PPolyOn encBits) :
    ModEXP k encBits ⊆ MAEXP encBits :=
  ModEXP_subset_MAEXP_of_ModP_subset_MA k
    (ModP_subset_MA_of_ModP_subset_PPolyOn (ModP_subset_ModEXP.trans h))

/-- **LFKN collapse for `⊕EXP`**: if `ParityEXP encBits ⊆ PPolyOn encBits`, then
`ParityEXP encBits ⊆ MAEXP encBits`. -/
theorem ParityEXP_subset_MAEXP_of_ParityEXP_subset_PPolyOn
    (h : ParityEXP encBits ⊆ PPolyOn encBits) :
    ParityEXP encBits ⊆ MAEXP encBits := by
  rw [← ModEXP_two] at h ⊢
  exact ModEXP_subset_MAEXP_of_ModEXP_subset_PPolyOn h

end ModEXPPadding

end Cslib.Complexity
