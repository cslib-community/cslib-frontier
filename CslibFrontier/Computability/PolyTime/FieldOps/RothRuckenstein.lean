/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.FieldOps.Kernel
public import CslibFrontier.Foundations.Data.Code.RothRuckenstein
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable polynomial-time Roth–Ruckenstein bivariate root-finding over `FieldOps`

This module implements executable breadth-first Roth–Ruckenstein bivariate root-finding
[RothRuckenstein2000] over an arbitrary represented field `ops : Cslib.FieldOps α`, together with:

1. **Bivariate list representation (`bivOfList`) and primitives**: zero testing (`isZero`,
   `rowIsZero`, `bivIsZero`), `X = 0` specialization (`evalZeroPoly`), `X`-valuation and power
   stripping (`maxRowLen`, `xVal`, `stripX`), and the bivariate shift `Q(X, β + X * Y₁)`
   (`shiftYStep`, `shiftY`).
2. **Algebraic soundness and completeness over any `FieldOps.Lawful`**: equivalence with
   `Cslib.Code.RothRuckenstein.{rrLevels, rrRoots}` (`Lawful.rrLevels_map`, `Lawful.rrRoots_map`),
   root-count bound (`Lawful.length_rrRoots_le`), unconditional soundness against `Q.eval P = 0`
   and `(Y - C P) ∣ Q` (`Lawful.eval_eq_zero_of_mem_rrRoots`,
   `Lawful.X_sub_C_dvd_of_mem_rrRoots`), and completeness for degree-`< k` roots over exhaustive
   candidate lists (`Lawful.mem_rrRoots_iff`, `Lawful.exists_mem_rrRoots_of_dvd`, plus canonical
   `nodeEnum` specializations).
3. **Compositional polynomial-time certificates (`FieldOps.IsPolyTime.rrLevels`, `.rrRoots`,
   `.rrRootsNodeEnum`)** via `FieldOps.IsPolyTime`.
4. **Binary prime-modulus instantiation (`zmodBinOps_rrRoots_*`)** for `ZMod p` over binary
   `encNat` coefficients (`encCoeffTable encNat`) with unary `p` and `k` (`encUnary`) (#13700).

## References

* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
-/

public section

namespace Cslib.FieldOps

open Polynomial Turing.MultiTapeTM
open scoped Polynomial.Bivariate

section Definitions

variable {α : Type}

/-- Interpret a nested ascending coefficient list `Q : List (List α)` (outer list for powers of
`Y`, inner lists for powers of `X`) as a bivariate polynomial in `R[X][Y]` via `toRing`. -/
@[expose] noncomputable def bivOfList {R : Type*} [Semiring R]
    (toRing : α → R) (Q : List (List α)) : R[X][Y] :=
  ofCoeffList (Q.map fun r => ofCoeffList (r.map toRing))

/-- Maximum row length among the coefficient lists of `Q`. -/
@[expose] def maxRowLen (Q : List (List α)) : ℕ :=
  Q.foldl (fun m r => max m r.length) 0

/-- Test whether `a : α` represents zero modulo `ops.norm`. -/
@[expose] def isZero (ops : FieldOps α) [DecidableEq α] (a : α) : Bool :=
  decide (ops.norm a = ops.norm ops.zero)

/-- Test whether every entry of a coefficient row `r : List α` represents zero. -/
@[expose] def rowIsZero (ops : FieldOps α) [DecidableEq α] (r : List α) : Bool :=
  r.all ops.isZero

/-- Test whether every entry of a bivariate coefficient table `Q : List (List α)` represents
zero. -/
@[expose] def bivIsZero (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : Bool :=
  Q.all ops.rowIsZero

/-- Coefficient list of the `X = 0` specialization `Q(0, Y)` obtained by reading each row's
constant term. -/
@[expose] def evalZeroPoly (ops : FieldOps α) (Q : List (List α)) : List α :=
  Q.map fun r => r.headD ops.zero

/-- Maximum common power of `X` dividing every row of `Q` (or `0` when `Q` represents zero). -/
@[expose] def xVal (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : ℕ :=
  ((List.range (maxRowLen Q)).find? fun i =>
    Q.any fun row => !ops.isZero (row.getD i ops.zero)).getD 0

/-- Strip the common power `X ^ (ops.xVal Q)` from every row of `Q`. -/
@[expose] def stripX (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) : List (List α) :=
  let d := ops.xVal Q
  Q.map (·.drop d)

/-- Single Horner step for `Q(X, β + X * Y₁)`: computes `c(X) + (β + X * Y₁) * R(X, Y₁)`. -/
@[expose] def shiftYStep (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) : List (List α) :=
  ops.padd c (ops.psmul β (R.getD 0 [])) ::
    (List.range R.length).map fun j =>
      ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])

/-- Compute the bivariate Roth–Ruckenstein shift `Q(X, β + X * Y₁)` over `ops`. -/
@[expose] def shiftY (ops : FieldOps α) (Q : List (List α)) (β : α) : List (List α) :=
  Q.reverse.foldl (fun R c => ops.shiftYStep β c R) []

/-- Single breadth-first Roth–Ruckenstein frontier expansion step over candidate elements
`enum : List α`. -/
@[expose] def rrStep (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (L : List (List α × List (List α))) : List (List α × List (List α)) :=
  L.flatMap fun p =>
    (enum.filter fun β => ops.isZero (ops.peval (ops.evalZeroPoly p.2) β)).map fun β =>
      (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β))

/-- Iterated `k`-step breadth-first Roth–Ruckenstein frontier `(prefix, Q_s)` over `ops`. -/
@[expose] def rrLevels (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (Q : List (List α)) (k : ℕ) : List (List α × List (List α)) :=
  (ops.rrStep enum)^[k] (if ops.bivIsZero Q then [] else [([], ops.stripX Q)])

/-- Breadth-first Roth–Ruckenstein root-finding over `ops`, returning ascending coefficient lists
of length `k` for roots `P` of `Q(X, P(X)) = 0` with coefficients in `enum`. -/
@[expose] def rrRoots (ops : FieldOps α) [DecidableEq α] (enum : List α)
    (Q : List (List α)) (k : ℕ) : List (List α) :=
  ((ops.rrLevels enum Q k).filter fun p => ops.rowIsZero (p.2.getD 0 [])).map Prod.fst

/-- Canonical enumeration of the first `q` field nodes `ops.node 0, ..., ops.node (q - 1)`. -/
@[expose] def nodeEnum (ops : FieldOps α) (q : ℕ) : List α :=
  (List.range q).map ops.node

end Definitions

section ListStructural

variable {α : Type}

private theorem le_maxRowLen_of_mem {Q : List (List α)} {r : List α} (hr : r ∈ Q) :
    r.length ≤ maxRowLen Q := by
  have hgen : ∀ (l : List (List α)) (m : ℕ),
      (r ∈ l → r.length ≤ l.foldl (fun acc row => max acc row.length) m) ∧
        m ≤ l.foldl (fun acc row => max acc row.length) m := by
    intro l
    induction l with
    | nil =>
      intro m
      exact ⟨fun h => absurd h List.not_mem_nil, le_rfl⟩
    | cons x xs ih =>
      intro m
      refine ⟨fun h => ?_, (le_max_left m x.length).trans (ih (max m x.length)).2⟩
      rcases List.mem_cons.mp h with rfl | hxs
      · exact (le_max_right m r.length).trans (ih (max m r.length)).2
      · exact (ih (max m x.length)).1 hxs
  exact (hgen Q 0).1 hr

private theorem maxRowLen_le {Q : List (List α)} {B : ℕ}
    (hB : ∀ r ∈ Q, r.length ≤ B) : maxRowLen Q ≤ B :=
  Q.foldlRecOn (motive := fun m => m ≤ B) _ (Nat.zero_le B) fun _ hm x hx =>
    max_le hm (hB x hx)

private theorem maxRowLen_stripX_le [DecidableEq α] (ops : FieldOps α) (Q : List (List α)) :
    maxRowLen (ops.stripX Q) ≤ maxRowLen Q := by
  refine maxRowLen_le fun r hr => ?_
  obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hr
  exact (List.length_drop ..).trans_le ((Nat.sub_le _ _).trans (le_maxRowLen_of_mem horig))

private theorem length_stripX (ops : FieldOps α) [DecidableEq α] (Q : List (List α)) :
    (ops.stripX Q).length = Q.length := by
  simp only [stripX, List.length_map]

private theorem length_shiftYStep (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) : (ops.shiftYStep β c R).length = R.length + 1 := by
  simp only [shiftYStep, List.length_cons, List.length_map, List.length_range]

private theorem length_shiftY (ops : FieldOps α) (Q : List (List α)) (β : α) :
    (ops.shiftY Q β).length = Q.length := by
  have hfold : ∀ (l : List (List α)) (R : List (List α)),
      (l.foldl (fun acc c => ops.shiftYStep β c acc) R).length = R.length + l.length := by
    intro l
    induction l with
    | nil =>
      intro R
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    | cons c cs ih =>
      intro R
      rw [List.foldl_cons, ih, length_shiftYStep, List.length_cons]
      omega
  simpa only [shiftY, List.length_nil, Nat.zero_add, List.length_reverse] using
    hfold Q.reverse []

private theorem maxRowLen_shiftYStep (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) :
    maxRowLen (ops.shiftYStep β c R) ≤ max c.length (maxRowLen R + 1) := by
  refine maxRowLen_le fun row hrow => ?_
  rcases List.mem_cons.mp hrow with rfl | htail
  · rw [length_padd, length_psmul]
    have h0 : (R.getD 0 []).length ≤ maxRowLen R := by
      cases hR : R with
      | nil => simp only [List.getD_nil, List.length_nil, Nat.zero_le]
      | cons r0 rs =>
        simpa only [List.getD_cons_zero] using
          le_maxRowLen_of_mem (hR ▸ (List.mem_cons_self : r0 ∈ r0 :: rs))
    exact max_le (le_max_left _ _) ((h0.trans (Nat.le_succ _)).trans (le_max_right _ _))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp htail
    rw [length_padd, length_psmul, List.length_cons]
    have hjlt : j < R.length := List.mem_range.mp hj
    have hj_le : (R.getD j []).length ≤ maxRowLen R :=
      le_maxRowLen_of_mem (List.getD_eq_getElem R [] hjlt ▸ List.getElem_mem hjlt)
    have hj1_le : (R.getD (j + 1) []).length ≤ maxRowLen R := by
      by_cases h1 : j + 1 < R.length
      · exact le_maxRowLen_of_mem (List.getD_eq_getElem R [] h1 ▸ List.getElem_mem h1)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h1)]
        exact Nat.zero_le _
    exact (max_le (hj1_le.trans (Nat.le_succ _)) (Nat.add_le_add_right hj_le 1)).trans
      (le_max_right _ _)

private theorem maxRowLen_shiftY (ops : FieldOps α) (Q : List (List α)) (β : α) :
    maxRowLen (ops.shiftY Q β) ≤ maxRowLen Q + Q.length := by
  have hfold : ∀ (l : List (List α)) (R : List (List α)),
      (∀ c ∈ l, c.length ≤ maxRowLen Q) →
      maxRowLen (l.foldl (fun acc c => ops.shiftYStep β c acc) R) ≤
        max (maxRowLen Q) (maxRowLen R) + l.length := by
    intro l
    induction l with
    | nil =>
      intro R _
      simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
      exact le_max_right _ _
    | cons c cs ih =>
      intro R hl
      rw [List.foldl_cons, List.length_cons]
      have hsub := ih (ops.shiftYStep β c R) fun r hr => hl r (List.mem_cons_of_mem c hr)
      have hstep := maxRowLen_shiftYStep ops β c R
      have hc : c.length ≤ maxRowLen Q := hl c List.mem_cons_self
      have hstep' : max (maxRowLen Q) (maxRowLen (ops.shiftYStep β c R)) ≤
          max (maxRowLen Q) (maxRowLen R) + 1 := by
        refine max_le (le_trans (le_max_left (maxRowLen Q) (maxRowLen R)) (Nat.le_add_right _ 1))
          (hstep.trans (max_le ?_ ?_))
        · exact (hc.trans (le_max_left (maxRowLen Q) (maxRowLen R))).trans (Nat.le_add_right _ 1)
        · exact Nat.add_le_add_right (le_max_right _ _) 1
      exact hsub.trans (by omega)
  have hres := hfold Q.reverse [] fun c hc => le_maxRowLen_of_mem (List.mem_reverse.mp hc)
  have hz : maxRowLen ([] : List (List α)) = 0 := rfl
  rw [hz, max_eq_left (Nat.zero_le _), List.length_reverse] at hres
  exact hres

end ListStructural

section PolyCoeffBridge

variable {α : Type}

/-- Coefficient formula for `bivOfList` in the outer `Y`-variable. -/
theorem coeff_bivOfList {R : Type*} [Semiring R] (toRing : α → R) (Q : List (List α))
    (j : ℕ) : (bivOfList toRing Q).coeff j = ofCoeffList ((Q.getD j []).map toRing) := by
  rw [bivOfList, coeff_ofCoeffList, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : Q[j]? <;> simp only [Option.map_none, Option.map_some, Option.getD_none,
    Option.getD_some, List.map_nil, ofCoeffList_nil, List.getD_eq_getElem?_getD, h]

/-- Coefficient formula for `bivOfList` in both `(Y, X)` degrees. -/
theorem coeff_coeff_bivOfList {R : Type*} [Semiring R] (toRing : α → R) (z0 : α)
    (h0 : toRing z0 = 0) (Q : List (List α)) (j i : ℕ) :
    ((bivOfList toRing Q).coeff j).coeff i = toRing ((Q.getD j []).getD i z0) := by
  rw [coeff_bivOfList, coeff_ofCoeffList, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (Q[j]?.getD [])[i]? with
  | none =>
    simp only [List.getD_eq_getElem?_getD, h, Option.map_none, Option.getD_none, h0]
  | some a =>
    simp only [List.getD_eq_getElem?_getD, h, Option.map_some, Option.getD_some]

/-- `Y`-degree bound on `bivOfList`. -/
theorem natDegree_bivOfList_le {R : Type*} [Semiring R] (toRing : α → R) (Q : List (List α)) :
    (bivOfList toRing Q).natDegree ≤ Q.length - 1 := by
  simpa only [bivOfList, List.length_map] using
    natDegree_ofCoeffList_le (Q.map fun r => ofCoeffList (r.map toRing))

end PolyCoeffBridge

section RingAlgebraic

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F}

namespace RingLawful

/-- `ops.evalZeroPoly Q` represents
`Cslib.Code.RothRuckenstein.evalZeroPoly (bivOfList toField Q)`. -/
theorem ofCoeffList_evalZeroPoly (h : ops.RingLawful toField) (Q : List (List α)) :
    ofCoeffList ((ops.evalZeroPoly Q).map toField) =
      Cslib.Code.RothRuckenstein.evalZeroPoly (bivOfList toField Q) := by
  ext j
  rw [Cslib.Code.RothRuckenstein.coeff_evalZeroPoly,
    coeff_coeff_bivOfList _ ops.zero h.toRing_zero,
    coeff_ofCoeffList, evalZeroPoly, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_map]
  cases hqj : Q[j]? with
  | none =>
    simp only [Option.map_none, Option.getD_none, List.getD_eq_getElem?_getD, hqj,
      List.getElem?_nil, h.toRing_zero]
  | some r =>
    simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hqj]
    cases r with
    | nil =>
      simp only [List.headD_nil, List.getElem?_nil, Option.getD_none, h.toRing_zero]
    | cons a t =>
      simp only [List.headD_cons, List.getElem?_cons_zero, Option.getD_some]

private theorem bivOfList_shiftYStep (h : ops.RingLawful toField) (β : α) (c : List α)
    (R : List (List α)) :
    bivOfList toField (ops.shiftYStep β c R) =
      C (ofCoeffList (c.map toField)) +
        (C (C (toField β)) + C X * Y) * bivOfList toField R := by
  ext : 1
  refine Finsupp.ext fun j => ?_
  rw [coeff_bivOfList, coeff_add, coeff_C, add_mul, coeff_add, coeff_C_mul, mul_assoc,
    coeff_C_mul, shiftYStep]
  cases j with
  | zero =>
    have hX0 : (Y * bivOfList toField R).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]
    simp only [↓reduceIte, hX0, mul_zero, add_zero, List.getD_cons_zero, h.ofCoeffList_padd,
      h.ofCoeffList_psmul, coeff_bivOfList]
  | succ k =>
    have hXk : (Y * bivOfList toField R).coeff (k + 1) = (bivOfList toField R).coeff k :=
      Polynomial.coeff_X_mul _ _
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, hXk, List.getD_cons_succ]
    by_cases hk : k < R.length
    · have hlt : k < ((List.range R.length).map fun j =>
          ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])).length := by
        simp only [List.length_map, List.length_range]
        exact hk
      rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range, h.ofCoeffList_padd,
        h.ofCoeffList_psmul, coeff_bivOfList, coeff_bivOfList, List.map_cons, ofCoeffList_cons,
        h.toRing_zero, C_0, zero_add]
    · have hk' : R.length ≤ k := Nat.le_of_not_lt hk
      have hge : ((List.range R.length).map fun j =>
          ops.padd (ops.psmul β (R.getD (j + 1) [])) (ops.zero :: R.getD j [])).length ≤ k := by
        simp only [List.length_map, List.length_range]
        exact hk'
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none, List.map_nil,
        ofCoeffList_nil, coeff_bivOfList, coeff_bivOfList, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none hk',
        List.getElem?_eq_none (Nat.le_succ_of_le hk')]
      simp only [Option.getD_none, List.map_nil, ofCoeffList_nil, mul_zero, add_zero]

private theorem eval_bivOfList_shiftYStep (h : ops.RingLawful toField) (β : α) (c : List α)
    (R : List (List α)) (P₁ : F[X]) :
    (bivOfList toField (ops.shiftYStep β c R)).eval P₁ =
      ofCoeffList (c.map toField) + (C (toField β) + X * P₁) * (bivOfList toField R).eval P₁ := by
  rw [h.bivOfList_shiftYStep, eval_add, eval_C, eval_mul, eval_add, eval_C, eval_mul, eval_C,
    eval_X]

/-- `ops.shiftY Q β` represents
`Cslib.Code.RothRuckenstein.shiftY (bivOfList toField Q) (toField β)`. -/
theorem bivOfList_shiftY (h : ops.RingLawful toField) (Q : List (List α)) (β : α) :
    bivOfList toField (ops.shiftY Q β) =
      Cslib.Code.RothRuckenstein.shiftY (bivOfList toField Q) (toField β) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (fun (m n : ℕ) (hmn : (X : F[X]) ^ m = X ^ n) => ?_) fun n => ?_)
  · have hdeg := congrArg Polynomial.natDegree hmn
    simpa only [natDegree_X_pow] using hdeg
  · change (bivOfList toField (ops.shiftY Q β)).eval ((X : F[X]) ^ n) =
      (Cslib.Code.RothRuckenstein.shiftY (bivOfList toField Q) (toField β)).eval ((X : F[X]) ^ n)
    rw [Cslib.Code.RothRuckenstein.eval_shiftY, shiftY]
    conv_rhs =>
      rw [bivOfList, eval_ofCoeffList, evalCoeffList, List.foldr_map,
        List.foldr_eq_foldl_reverse]
    have hgen : ∀ (l : List (List α)) (R : List (List α)),
        (bivOfList toField (l.foldl (fun acc c => ops.shiftYStep β c acc) R)).eval
            ((X : F[X]) ^ n) =
          l.foldl (fun acc c => ofCoeffList (c.map toField) +
            (C (toField β) + X * (X : F[X]) ^ n) * acc)
            ((bivOfList toField R).eval ((X : F[X]) ^ n)) := by
      intro l
      induction l with
      | nil =>
        intro R
        rfl
      | cons c cs ih =>
        intro R
        rw [List.foldl_cons, List.foldl_cons, ih, h.eval_bivOfList_shiftYStep]
    simpa only [bivOfList, List.map_nil, ofCoeffList_nil, eval_zero] using hgen Q.reverse []

end RingLawful

end RingAlgebraic

section FieldAlgebraic

variable {α : Type} [DecidableEq α] {F : Type*} [Field F]
variable {ops : FieldOps α} {toField : α → F} {q : ℕ}

namespace Lawful

/-- `ops.isZero a` detects `toField a = 0`. -/
theorem isZero_eq_true_iff (h : ops.Lawful toField q) (a : α) :
    ops.isZero a = true ↔ toField a = 0 := by
  rw [isZero, decide_eq_true_eq, h.norm_eq_iff, h.toRing_zero]

/-- `ops.rowIsZero r` detects `ofCoeffList (r.map toField) = 0`. -/
theorem rowIsZero_eq_true_iff (h : ops.Lawful toField q) (r : List α) :
    ops.rowIsZero r = true ↔ ofCoeffList (r.map toField) = 0 := by
  rw [rowIsZero, List.all_eq_true]
  constructor
  · intro hr
    ext i
    rw [coeff_ofCoeffList, coeff_zero, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hi : r[i]? with
    | none => rfl
    | some a =>
      simp only [Option.map_some, Option.getD_some]
      exact (h.isZero_eq_true_iff a).mp (hr a (List.mem_of_getElem? hi))
  · intro hr a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hc := congrArg (fun p : F[X] => p.coeff i) hr
    have hilt : i < (r.map toField).length := by
      rw [List.length_map]
      exact hi
    rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ hilt, List.getElem_map, coeff_zero] at hc
    exact (h.isZero_eq_true_iff _).mpr hc

/-- `ops.bivIsZero Q` detects `bivOfList toField Q = 0`. -/
theorem bivIsZero_eq_true_iff (h : ops.Lawful toField q) (Q : List (List α)) :
    ops.bivIsZero Q = true ↔ bivOfList toField Q = 0 := by
  rw [bivIsZero, List.all_eq_true]
  constructor
  · intro hQ
    ext : 1
    refine Finsupp.ext fun j => ?_
    rw [coeff_bivOfList, coeff_zero]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (h.rowIsZero_eq_true_iff _).mp (hQ _ (List.getElem_mem hj))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      simp only [Option.getD_none, List.map_nil, ofCoeffList_nil]
  · intro hQ r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have hc := congrArg (fun P : F[X][Y] => P.coeff j) hQ
    rw [coeff_bivOfList, List.getD_eq_getElem _ _ hj, coeff_zero] at hc
    exact (h.rowIsZero_eq_true_iff _).mpr hc

private theorem any_not_isZero_iff_exists_coeff_ne_zero (h : ops.Lawful toField q)
    (Q : List (List α)) (i : ℕ) :
    (Q.any fun row => !ops.isZero (row.getD i ops.zero)) = true ↔
      ∃ j, ((bivOfList toField Q).coeff j).coeff i ≠ 0 := by
  simp only [List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨row, hrow, hnz⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    refine ⟨j, ?_⟩
    rw [coeff_coeff_bivOfList _ ops.zero h.toRing_zero, List.getD_eq_getElem _ _ hj]
    exact fun h0 => Bool.noConfusion (((h.isZero_eq_true_iff _).mpr h0).symm.trans hnz)
  · rintro ⟨j, hj⟩
    have hj_lt : j < Q.length := by
      by_contra hge
      rw [coeff_coeff_bivOfList _ ops.zero h.toRing_zero,
        List.getD_eq_default _ _ (Nat.le_of_not_lt hge), List.getD_nil, h.toRing_zero] at hj
      exact hj rfl
    refine ⟨Q[j], List.getElem_mem hj_lt, ?_⟩
    rw [coeff_coeff_bivOfList _ ops.zero h.toRing_zero, List.getD_eq_getElem _ _ hj_lt] at hj
    cases hiz : ops.isZero (Q[j].getD i ops.zero)
    · rfl
    · exact absurd ((h.isZero_eq_true_iff _).mp hiz) hj

/-- `ops.xVal Q` matches `Cslib.Code.RothRuckenstein.xVal (bivOfList toField Q)`. -/
theorem xVal_eq (h : ops.Lawful toField q) (Q : List (List α)) :
    ops.xVal Q = Cslib.Code.RothRuckenstein.xVal (bivOfList toField Q) := by
  by_cases hQ : bivOfList toField Q = 0
  · rw [hQ, Cslib.Code.RothRuckenstein.xVal_zero, xVal,
      List.find?_range_eq_none.2 fun i _ => ?_, Option.getD_none]
    by_contra ha
    obtain ⟨j, hj⟩ := (any_not_isZero_iff_exists_coeff_ne_zero h Q i).mp (by simpa using ha)
    simp [hQ] at hj
  · set d := Cslib.Code.RothRuckenstein.xVal (bivOfList toField Q)
    have hnz : ∃ j, ((bivOfList toField Q).coeff j).coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      refine Cslib.Code.RothRuckenstein.evalZeroPoly_stripX_ne_zero hQ ?_
      ext j
      rw [Cslib.Code.RothRuckenstein.coeff_evalZeroPoly]
      have hc := congrArg (fun p : F[X] => p.coeff d)
        (congrArg (fun P : F[X][Y] => P.coeff j)
          (Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX (bivOfList toField Q)))
      rw [coeff_C_mul, coeff_X_pow_mul'] at hc
      split_ifs at hc
      · rw [Nat.sub_self] at hc
        exact hc.trans (hall j)
      · exact False.elim (‹¬ _ ≤ d› le_rfl)
    have hd_any : (Q.any fun row => !ops.isZero (row.getD d ops.zero)) = true :=
      (any_not_isZero_iff_exists_coeff_ne_zero h Q d).mpr hnz
    obtain ⟨r, hr, hrz⟩ := List.any_eq_true.mp hd_any
    have hd_lt_r : d < r.length := by
      by_contra hge
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hge),
        Bool.not_eq_true', (h.isZero_eq_true_iff _).mpr h.toRing_zero] at hrz
      exact Bool.noConfusion hrz
    have hd_lt : d < maxRowLen Q := hd_lt_r.trans_le (le_maxRowLen_of_mem hr)
    have hlt_false : ∀ i < d, (!(Q.any fun row => !ops.isZero (row.getD i ops.zero))) = true := by
      intro i hi
      rw [Bool.not_eq_true']
      by_contra htr
      obtain ⟨j, hj⟩ := (any_not_isZero_iff_exists_coeff_ne_zero h Q i).mp (by simpa using htr)
      have hc := congrArg (fun p : F[X] => p.coeff i)
        (congrArg (fun P : F[X][Y] => P.coeff j)
          (Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX (bivOfList toField Q)))
      rw [coeff_C_mul, coeff_X_pow_mul'] at hc
      split_ifs at hc
      · exact absurd hi (not_lt.mpr ‹_›)
      · exact hj hc.symm
    rw [xVal, List.find?_range_eq_some.2 ⟨hd_any, List.mem_range.2 hd_lt, hlt_false⟩,
      Option.getD_some]

/-- `ops.stripX Q` represents `Cslib.Code.RothRuckenstein.stripX (bivOfList toField Q)`. -/
theorem bivOfList_stripX (h : ops.Lawful toField q) (Q : List (List α)) :
    bivOfList toField (ops.stripX Q) =
      Cslib.Code.RothRuckenstein.stripX (bivOfList toField Q) := by
  by_cases hQ : bivOfList toField Q = 0
  · have hQ_zero : ops.bivIsZero Q = true := (h.bivIsZero_eq_true_iff Q).mpr hQ
    have hst_zero : ops.bivIsZero (ops.stripX Q) = true := by
      refine List.all_eq_true.mpr fun r hr => List.all_eq_true.mpr fun a ha => ?_
      obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hr
      exact List.all_eq_true.mp (List.all_eq_true.mp hQ_zero orig horig) a
        (List.mem_of_mem_drop ha)
    have hleft : bivOfList toField (ops.stripX Q) = 0 :=
      (h.bivIsZero_eq_true_iff _).mp hst_zero
    have hmul0 := Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX (bivOfList toField Q)
    rw [hQ, mul_eq_zero] at hmul0
    have hright : Cslib.Code.RothRuckenstein.stripX (bivOfList toField Q) = 0 := by
      rw [hQ]
      exact hmul0.resolve_left (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero))
    exact hleft.trans hright.symm
  · have hmul : C (X ^ ops.xVal Q) * bivOfList toField (ops.stripX Q) = bivOfList toField Q := by
      ext j i
      rw [coeff_C_mul, coeff_X_pow_mul']
      split_ifs with hi
      · rw [coeff_coeff_bivOfList _ ops.zero h.toRing_zero,
          coeff_coeff_bivOfList _ ops.zero h.toRing_zero]
        dsimp only [stripX]
        rw [List.getD_eq_getElem?_getD, @List.getD_eq_getElem?_getD _ (Q.map _), List.getElem?_map]
        cases hq : Q[j]? with
        | none =>
          simp only [Option.map_none, List.getElem?_nil, Option.getD_none,
            List.getD_eq_getElem?_getD, hq]
        | some r =>
          simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, hq,
            List.getElem?_drop, Nat.add_sub_of_le hi]
      · have hc : ((bivOfList toField Q).coeff j).coeff i = 0 := by
          rw [← Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX (bivOfList toField Q), coeff_C_mul,
            coeff_X_pow_mul', ← h.xVal_eq Q]
          by_cases hle : ops.xVal Q ≤ i
          · exact False.elim (hi hle)
          · simp only [hle, ↓reduceIte]
        exact hc.symm
    have hmul' : C (X ^ ops.xVal Q) *
        Cslib.Code.RothRuckenstein.stripX (bivOfList toField Q) = bivOfList toField Q := by
      rw [h.xVal_eq Q, Cslib.Code.RothRuckenstein.C_X_pow_mul_stripX]
    exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ X_ne_zero)) (hmul.trans hmul'.symm)

/-- `ops.rrLevels` maps elementwise to `Cslib.Code.RothRuckenstein.rrLevels`. -/
theorem rrLevels_map [DecidableEq F] (h : ops.Lawful toField q) (enum : List α)
    (Q : List (List α)) (s : ℕ) :
    (ops.rrLevels enum Q s).map (fun p => (p.1.map toField, bivOfList toField p.2)) =
      Cslib.Code.RothRuckenstein.rrLevels (enum.map toField) (bivOfList toField Q) s := by
  induction s with
  | zero =>
    rw [rrLevels, Function.iterate_zero, id_eq, Cslib.Code.RothRuckenstein.rrLevels_zero]
    by_cases hz : ops.bivIsZero Q = true
    · rw [ite_eq_left hz, ite_eq_left ((h.bivIsZero_eq_true_iff Q).mp hz)]
      rfl
    · have hne : bivOfList toField Q ≠ 0 := fun h0 => hz ((h.bivIsZero_eq_true_iff Q).mpr h0)
      rw [ite_eq_right hz, ite_eq_right hne, List.map_singleton, List.map_nil,
        h.bivOfList_stripX Q]
  | succ s ih =>
    rw [rrLevels, Function.iterate_succ_apply', ← rrLevels,
      Cslib.Code.RothRuckenstein.rrLevels_succ, ← ih, rrStep, List.map_flatMap, List.flatMap_map]
    refine List.flatMap_congr fun p hp => ?_
    rw [List.map_map]
    have hpred : ∀ β, ops.isZero (ops.peval (ops.evalZeroPoly p.2) β) =
        decide ((Cslib.Code.RothRuckenstein.evalZeroPoly (bivOfList toField p.2)).eval
          (toField β) = 0) := fun β => by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, h.isZero_eq_true_iff, h.toRingLawful.toRing_peval,
        h.toRingLawful.ofCoeffList_evalZeroPoly]
    have hact : ∀ β, (fun x : List α × List (List α) =>
          (x.1.map toField, bivOfList toField x.2))
          (p.1 ++ [β], ops.stripX (ops.shiftY p.2 β)) =
        (p.1.map toField ++ [toField β],
          Cslib.Code.RothRuckenstein.stripX
            (Cslib.Code.RothRuckenstein.shiftY (bivOfList toField p.2) (toField β))) := fun β => by
      simp only [List.map_append, List.map_singleton, h.bivOfList_stripX,
        h.toRingLawful.bivOfList_shiftY]
    clear hp ih
    induction enum with
    | nil => rfl
    | cons β bs ihb =>
      rw [List.filter_cons, List.map_cons, List.filter_cons, hpred β]
      cases decide ((Cslib.Code.RothRuckenstein.evalZeroPoly (bivOfList toField p.2)).eval
          (toField β) = 0)
      · simp only [Bool.false_eq_true, ↓reduceIte, ihb]
      · simp only [↓reduceIte, List.map_cons, Function.comp_apply, hact β, ihb]

/-- `ops.rrRoots` maps elementwise to `Cslib.Code.RothRuckenstein.rrRoots`. -/
theorem rrRoots_map [DecidableEq F] (h : ops.Lawful toField q) (enum : List α)
    (Q : List (List α)) (k : ℕ) :
    (ops.rrRoots enum Q k).map (List.map toField) =
      Cslib.Code.RothRuckenstein.rrRoots (enum.map toField) (bivOfList toField Q) k := by
  rw [rrRoots, Cslib.Code.RothRuckenstein.rrRoots_eq, ← h.rrLevels_map enum Q k]
  have hfilter : ∀ (L : List (List α × List (List α))),
      ((L.filter fun p => ops.rowIsZero (p.2.getD 0 [])).map Prod.fst).map (List.map toField) =
        ((L.map fun p => (p.1.map toField, bivOfList toField p.2)).filter fun p =>
          decide (p.2.coeff 0 = 0)).map Prod.fst := by
    intro L
    induction L with
    | nil => rfl
    | cons p ps ihp =>
      have heq : ops.rowIsZero (p.2.getD 0 []) =
          decide ((bivOfList toField p.2).coeff 0 = 0) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, h.rowIsZero_eq_true_iff, coeff_bivOfList]
      simp only [List.filter_cons, List.map_cons, heq]
      split_ifs <;> simp only [List.map_cons, ihp]
  exact hfilter _

/-- Frontier-size bound: at every step `s ≥ 1`,
`(ops.rrLevels enum Q s).length ≤ (bivOfList toField Q).natDegree`. -/
theorem length_rrLevels_le (h : ops.Lawful toField q) {enum : List α}
    (hnodup : (enum.map toField).Nodup) (Q : List (List α)) {s : ℕ} (hs : 1 ≤ s) :
    (ops.rrLevels enum Q s).length ≤ (bivOfList toField Q).natDegree := by
  let := Classical.decEq F
  have heq := congrArg List.length (h.rrLevels_map enum Q s)
  rw [List.length_map] at heq
  rw [heq]
  exact Cslib.Code.RothRuckenstein.length_rrLevels_le hnodup (bivOfList toField Q) hs

/-- Output list-size bound: when `enum.map toField` is duplicate-free, `ops.rrRoots enum Q k`
contains at most `(bivOfList toField Q).natDegree` candidate roots. -/
theorem length_rrRoots_le (h : ops.Lawful toField q) {enum : List α}
    (hnodup : (enum.map toField).Nodup) (Q : List (List α)) (k : ℕ) :
    (ops.rrRoots enum Q k).length ≤ (bivOfList toField Q).natDegree := by
  let := Classical.decEq F
  have heq := congrArg List.length (h.rrRoots_map enum Q k)
  rw [List.length_map] at heq
  rw [heq]
  exact Cslib.Code.RothRuckenstein.length_rrRoots_le hnodup (bivOfList toField Q) k

private theorem rrLevels_sound (h : ops.Lawful toField q) {enum : List α}
    {Q : List (List α)} (s : ℕ) {p : List α × List (List α)}
    (hp : p ∈ ops.rrLevels enum Q s) :
    p.1.length = s ∧
      ∀ P₁ : F[X], (bivOfList toField p.2).eval P₁ = 0 ↔
        (bivOfList toField Q).eval
          (ofCoeffList (p.1.map toField) + X ^ s * P₁) = 0 := by
  induction s generalizing p with
  | zero =>
    rw [rrLevels, Function.iterate_zero, id_eq] at hp
    split_ifs at hp
    · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton] at hp
      subst hp
      refine ⟨rfl, fun P₁ => ?_⟩
      rw [h.bivOfList_stripX Q, Cslib.Code.RothRuckenstein.stripX_eval_eq_zero_iff]
      simp only [List.map_nil, ofCoeffList_nil, pow_zero, one_mul, zero_add]
  | succ s ih =>
    rw [rrLevels, Function.iterate_succ_apply', ← rrLevels, rrStep] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    obtain ⟨prev, hprev, β, _, rfl⟩ := hp
    obtain ⟨hlen, heval⟩ := ih hprev
    refine ⟨by simp only [List.length_append, List.length_singleton, hlen], fun P₁ => ?_⟩
    rw [h.bivOfList_stripX, Cslib.Code.RothRuckenstein.stripX_eval_eq_zero_iff,
      h.toRingLawful.bivOfList_shiftY, Cslib.Code.RothRuckenstein.eval_shiftY,
      heval (C (toField β) + X * P₁), List.map_append, List.map_singleton,
      ofCoeffList_append, List.length_map, hlen, ofCoeffList_cons, ofCoeffList_nil, mul_zero,
      add_zero]
    have hassoc : ofCoeffList (prev.1.map toField) + X ^ s * C (toField β) + X ^ (s + 1) * P₁ =
        ofCoeffList (prev.1.map toField) + X ^ s * (C (toField β) + X * P₁) := by
      rw [pow_succ]
      ring
    rw [hassoc]

/-- **Unconditional soundness of `ops.rrRoots`**: every `cs ∈ ops.rrRoots enum Q k` has
length `k` and represents `P = ofCoeffList (cs.map toField)` of degree `< k` satisfying
`(bivOfList toField Q).eval P = 0`. -/
theorem eval_eq_zero_of_mem_rrRoots (h : ops.Lawful toField q) {enum : List α}
    {Q : List (List α)} {k : ℕ} {cs : List α} (hcs : cs ∈ ops.rrRoots enum Q k) :
    cs.length = k ∧
      (ofCoeffList (cs.map toField)).degree < k ∧
      (bivOfList toField Q).eval (ofCoeffList (cs.map toField)) = 0 := by
  simp only [rrRoots, List.mem_map, List.mem_filter] at hcs
  obtain ⟨p, ⟨hp_mem, hp_zero⟩, rfl⟩ := hcs
  obtain ⟨hlen, heval⟩ := rrLevels_sound h k hp_mem
  have hrow0 : (bivOfList toField p.2).coeff 0 = 0 := by
    rw [coeff_bivOfList]
    exact (h.rowIsZero_eq_true_iff _).mp hp_zero
  have hdeg : (ofCoeffList (p.1.map toField)).degree < k :=
    (degree_ofCoeffList_lt _).trans_le (by
      rw [List.length_map, hlen])
  have hev0 : (bivOfList toField p.2).eval (0 : F[X]) = 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact hrow0
  refine ⟨hlen, hdeg, ?_⟩
  simpa only [mul_zero, add_zero] using (heval 0).mp hev0

/-- **Unconditional divisibility soundness**: every `cs ∈ ops.rrRoots enum Q k` yields a linear
factor `Y - C (ofCoeffList (cs.map toField))` dividing `bivOfList toField Q`. -/
theorem X_sub_C_dvd_of_mem_rrRoots (h : ops.Lawful toField q) {enum : List α}
    {Q : List (List α)} {k : ℕ} {cs : List α} (hcs : cs ∈ ops.rrRoots enum Q k) :
    (Y - C (ofCoeffList (cs.map toField))) ∣ bivOfList toField Q :=
  dvd_iff_isRoot.2 (h.eval_eq_zero_of_mem_rrRoots hcs).2.2

/-- **Soundness and completeness of `ops.rrRoots`** over any exhaustive candidate list `enum`:
`cs.map toField` appears in `(ops.rrRoots enum Q k).map (List.map toField)` iff `cs.length = k`
and `(bivOfList toField Q).eval (ofCoeffList (cs.map toField)) = 0`. -/
theorem mem_rrRoots_iff (h : ops.Lawful toField q) {enum : List α}
    (hfull : ∀ β : F, β ∈ enum.map toField) {Q : List (List α)} (hQ : bivOfList toField Q ≠ 0)
    (k : ℕ) (cs : List α) :
    cs.map toField ∈ (ops.rrRoots enum Q k).map (List.map toField) ↔
      cs.length = k ∧ (bivOfList toField Q).eval (ofCoeffList (cs.map toField)) = 0 := by
  let := Classical.decEq F
  rw [h.rrRoots_map enum Q k, Cslib.Code.RothRuckenstein.mem_rrRoots_iff hfull hQ,
    Cslib.Code.RothRuckenstein.polyOfCoeffs_eq_ofCoeffList, List.length_map]

/-- **Completeness against bivariate root evaluation**: if `P : F[X]` has `P.degree < k` and
`(bivOfList toField Q).eval P = 0` (with `bivOfList toField Q ≠ 0` and `enum` exhaustive), then
some `cs ∈ ops.rrRoots enum Q k` of length `k` decodes to `P`. -/
theorem exists_mem_rrRoots_of_eval_eq_zero (h : ops.Lawful toField q) {enum : List α}
    (hfull : ∀ β : F, β ∈ enum.map toField) {Q : List (List α)} (hQ : bivOfList toField Q ≠ 0)
    {k : ℕ} {P : F[X]} (hP_deg : P.degree < k) (hP_eval : (bivOfList toField Q).eval P = 0) :
    ∃ cs ∈ ops.rrRoots enum Q k, cs.length = k ∧ ofCoeffList (cs.map toField) = P := by
  let := Classical.decEq F
  have hmemF : (List.ofFn fun i : Fin k => P.coeff i.val) ∈
      Cslib.Code.RothRuckenstein.rrRoots (enum.map toField) (bivOfList toField Q) k := by
    rw [Cslib.Code.RothRuckenstein.mem_rrRoots_iff hfull hQ, List.length_ofFn]
    refine ⟨rfl, ?_⟩
    rwa [Cslib.Code.RothRuckenstein.polyOfCoeffs_ofFn_coeff hP_deg]
  rw [← h.rrRoots_map enum Q k, List.mem_map] at hmemF
  obtain ⟨cs, hcs_mem, hcs_eq⟩ := hmemF
  refine ⟨cs, hcs_mem, (h.eval_eq_zero_of_mem_rrRoots hcs_mem).1, ?_⟩
  rw [hcs_eq, ← Cslib.Code.RothRuckenstein.polyOfCoeffs_eq_ofCoeffList,
    Cslib.Code.RothRuckenstein.polyOfCoeffs_ofFn_coeff hP_deg]

/-- **Completeness against `(Y - C P) ∣ Q` divisibility**: if `P : F[X]` has `P.degree < k` and
`Y - C P ∣ bivOfList toField Q` (with `bivOfList toField Q ≠ 0` and `enum` exhaustive), then
some `cs ∈ ops.rrRoots enum Q k` of length `k` decodes to `P`. -/
theorem exists_mem_rrRoots_of_dvd (h : ops.Lawful toField q) {enum : List α}
    (hfull : ∀ β : F, β ∈ enum.map toField) {Q : List (List α)} (hQ : bivOfList toField Q ≠ 0)
    {k : ℕ} {P : F[X]} (hP_deg : P.degree < k) (hP_dvd : (Y - C P) ∣ bivOfList toField Q) :
    ∃ cs ∈ ops.rrRoots enum Q k, cs.length = k ∧ ofCoeffList (cs.map toField) = P :=
  h.exists_mem_rrRoots_of_eval_eq_zero hfull hQ hP_deg (dvd_iff_isRoot.1 hP_dvd)

end Lawful

end FieldAlgebraic

section NodeEnumAlgebraic

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

/-- Decoded elements of `ops.nodeEnum q` are pairwise distinct under `ops.Lawful toField q`. -/
theorem Lawful.nodup_map_nodeEnum (h : ops.Lawful toField q) :
    ((ops.nodeEnum q).map toField).Nodup := by
  rw [nodeEnum, List.map_map]
  exact List.nodup_range.map_on fun i hi j hj heq =>
    h.node_injOn (Finset.mem_range.2 (List.mem_range.1 hi))
      (Finset.mem_range.2 (List.mem_range.1 hj)) heq

/-- For a finite field `F` of cardinality `q`, `ops.nodeEnum q` enumerates every element of `F`. -/
theorem Lawful.mem_map_nodeEnum [Fintype F] (h : ops.Lawful toField q) (hq : Fintype.card F = q)
    (β : F) : β ∈ (ops.nodeEnum q).map toField := by
  let := Classical.decEq F
  have huniv : ((ops.nodeEnum q).map toField).toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup h.nodup_map_nodeEnum, List.length_map, nodeEnum,
      List.length_map, List.length_range, hq]
  exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ β)

/-- `ops.rrRoots (ops.nodeEnum q) Q k` characterizes roots over any `F` with `|F| = q`. -/
theorem Lawful.mem_rrRoots_nodeEnum_iff [DecidableEq α] [Fintype F] (h : ops.Lawful toField q)
    (hq : Fintype.card F = q) {Q : List (List α)} (hQ : bivOfList toField Q ≠ 0)
    (k : ℕ) (cs : List α) :
    cs.map toField ∈ (ops.rrRoots (ops.nodeEnum q) Q k).map (List.map toField) ↔
      cs.length = k ∧ (Y - C (ofCoeffList (cs.map toField))) ∣ bivOfList toField Q := by
  rw [h.mem_rrRoots_iff (h.mem_map_nodeEnum hq) hQ k cs, dvd_iff_isRoot]
  rfl

/-- Completeness of `ops.rrRoots (ops.nodeEnum q) Q k` against `(Y - C P) ∣ Q` when `|F| = q`. -/
theorem Lawful.exists_mem_rrRoots_nodeEnum_of_dvd [DecidableEq α] [Fintype F]
    (h : ops.Lawful toField q) (hq : Fintype.card F = q) {Q : List (List α)}
    (hQ : bivOfList toField Q ≠ 0) {k : ℕ} {P : F[X]} (hP_deg : P.degree < k)
    (hP_dvd : (Y - C P) ∣ bivOfList toField Q) :
    ∃ cs ∈ ops.rrRoots (ops.nodeEnum q) Q k,
      cs.length = k ∧ ofCoeffList (cs.map toField) = P :=
  h.exists_mem_rrRoots_of_dvd (h.mem_map_nodeEnum hq) hQ hP_deg hP_dvd

end NodeEnumAlgebraic

/-- Encoding of a two-level coefficient table (bivariate polynomial coefficients or list of
univariate polynomial coefficient lists) over element encoding `encα`, `encList`-framed at both
the outer and inner levels (`encList (encList encα)`). -/
abbrev encCoeffTable {α : Type} (encα : α ↪ List Bool) :
    List (List α) ↪ List Bool :=
  encList (encList encα)

namespace IsPolyTime

open ComputableInPolyTime

section PolyTimeCore

variable {π α γ : Type} {ops : π → FieldOps α}
variable {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm add padd psmul peval node

private theorem decide_isZero [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).isZero (a x)) encIn encBool := by
  unfold FieldOps.isZero
  exact (decide_eq' (h.norm hs ha) (h.norm hs (h.zero hs))).of_enc_eq fun _ => rfl

attribute [local fun_prop] decide_isZero

private theorem rowIsZero_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {r : γ → List α} (hs : ComputableInPolyTime s encIn encπ)
    (hr : ComputableInPolyTime r encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).rowIsZero (r x)) encIn encBool := by
  unfold FieldOps.rowIsZero
  polytime

attribute [local fun_prop] rowIsZero_pt

private theorem bivIsZero_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).bivIsZero (Q x)) encIn encBool := by
  unfold FieldOps.bivIsZero
  polytime

attribute [local fun_prop] bivIsZero_pt

private theorem evalZeroPoly_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).evalZeroPoly (Q x)) encIn (encList encα) := by
  unfold FieldOps.evalZeroPoly
  polytime

attribute [local fun_prop] evalZeroPoly_pt

private theorem maxRowLen_pt {Q : γ → List (List α)}
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => maxRowLen (Q x)) encIn encUnary := by
  have hfold := foldl' (encA := encList encα) (encL := encList (encList encα))
    (encB := encUnary) (list := Q) (init := fun _ => 0)
    (step := fun acc row => max acc row.length) hQ (by polytime) (by polytime)
    (B := fun x => (encList (encList encα) (Q x)).length) hQ.polyBounded_length
    (fun x i _ => by
      simp only [encUnary_apply, List.length_replicate]
      refine maxRowLen_le fun row hrow => ?_
      have hmem : row ∈ Q x := List.mem_of_mem_take hrow
      exact (SizedListEncoding.length_le (encA := encα) row).trans
        (SizedListEncoding.length_elem_le (encA := encList encα) (Q x) row hmem))
  exact hfold.of_enc_eq fun _ => rfl

attribute [local fun_prop] maxRowLen_pt

private theorem xVal_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).xVal (Q x)) encIn encUnary := by
  unfold FieldOps.xVal
  polytime

attribute [local fun_prop] xVal_pt

private theorem stripX_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).stripX (Q x)) encIn (encList (encList encα)) := by
  unfold FieldOps.stripX
  polytime

attribute [local fun_prop] stripX_pt

private theorem shiftYStep_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {β : γ → α} {c : γ → List α} {R : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ) (hβ : ComputableInPolyTime β encIn encα)
    (hc : ComputableInPolyTime c encIn (encList encα))
    (hR : ComputableInPolyTime R encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).shiftYStep (β x) (c x) (R x))
      encIn (encList (encList encα)) := by
  unfold FieldOps.shiftYStep
  polytime

attribute [local fun_prop] shiftYStep_pt

private theorem mem_shiftYStep_add (ops : FieldOps α) (β : α) (c : List α)
    (R : List (List α)) {row : List α} (hrow : row ∈ ops.shiftYStep β c R)
    {P : α → Prop} (hadd : ∀ u v, P (ops.add u v)) {a : α} (ha : a ∈ row) : P a := by
  rcases List.mem_cons.mp hrow with rfl | htail
  · exact ops.mem_padd_closed hadd _ _ ha
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
    exact ops.mem_padd_closed hadd _ _ ha

private theorem shiftY_pt (h : IsPolyTime ops encπ encα)
    {s : γ → π} {Q : γ → List (List α)} {β : γ → α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encα)))
    (hβ : ComputableInPolyTime β encIn encα) :
    ComputableInPolyTime (fun x => (ops (s x)).shiftY (Q x) (β x))
      encIn (encList (encList encα)) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encList encα)
    (encB := encList (encList encα)) (encL := encList (encList encα))
    (encP := encProd encπ encα) (par := fun x => (s x, β x)) (list := fun x => (Q x).reverse)
    (init := fun _ => []) (step := fun sb R c => (ops sb.1).shiftYStep sb.2 c R)
    (hs.prod hβ) ((listReverse (encList encα)).comp hQ) (const []) (by polytime)
    (fun x consumed st =>
      (∀ row ∈ st, ∀ a ∈ row, (encα a).length ≤ B (s x)) ∧
        st.length = consumed.length ∧
        maxRowLen st ≤ maxRowLen (Q x) + consumed.length)
    (fun _ => ⟨fun _ hr => absurd hr List.not_mem_nil, rfl, by
      simp only [List.length_nil, Nat.add_zero]
      exact Nat.zero_le _⟩)
    (fun x consumed st c hc hinv => by
      have hc_in : c ∈ Q x :=
        List.mem_reverse.mp (hc.mem (List.mem_append_right consumed (List.mem_singleton_self c)))
      have hc_le : c.length ≤ maxRowLen (Q x) := le_maxRowLen_of_mem hc_in
      refine ⟨fun row hrow a ha =>
        mem_shiftYStep_add (P := fun a => (encα a).length ≤ B (s x)) _ _ _ _ hrow
          (hadd_le (s x)) ha, ?_, ?_⟩
      · simp only [length_shiftYStep, hinv.2.1, List.length_append, List.length_singleton]
      · have hs1 := maxRowLen_shiftYStep (ops (s x)) (β x) c st
        rw [List.length_append, List.length_singleton]
        exact hs1.trans (max_le (hc_le.trans (Nat.le_add_right _ _)) (by omega)))
    (size := fun x => (encList (encList encα) (Q x)).length *
      (2 * ((2 * (encList (encList encα) (Q x)).length) * (2 * B (s x) + 1)) + 1))
    (by
      have hB' := hB.comp hs.polyBounded_length
      growth_poly)
    (fun x consumed st hpref hinv => by
      have hlen_c : consumed.length ≤ (Q x).length := by
        simpa only [List.length_reverse] using hpref.length_le
      have hQ_len : (Q x).length ≤ (encList (encList encα) (Q x)).length :=
        SizedListEncoding.length_le (encA := encList encα) (Q x)
      have hmax_le : maxRowLen (Q x) ≤ (encList (encList encα) (Q x)).length :=
        maxRowLen_le fun r hr => (SizedListEncoding.length_le (encA := encα) r).trans
          (SizedListEncoding.length_elem_le (encA := encList encα) (Q x) r hr)
      refine (length_encList_le (encList encα) st fun row hrow => ?_).trans
        (Nat.mul_le_mul_right _ (hinv.2.1 ▸ hlen_c.trans hQ_len))
      have hrow_len : row.length ≤ 2 * (encList (encList encα) (Q x)).length :=
        (le_maxRowLen_of_mem hrow).trans (hinv.2.2.trans (by omega))
      exact (length_encList_le encα row (hinv.1 row hrow)).trans
        (Nat.mul_le_mul_right _ hrow_len))).1
  exact hfold.of_enc_eq fun _ => rfl

attribute [local fun_prop] shiftY_pt

private theorem rrStep_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {L : γ → List (List α × List (List α))}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hL : ComputableInPolyTime L encIn
      (encList (encProd (encList encα) (encList (encList encα))))) :
    ComputableInPolyTime (fun x => (ops (s x)).rrStep (enum x) (L x)) encIn
      (encList (encProd (encList encα) (encList (encList encα)))) := by
  unfold FieldOps.rrStep
  polytime

attribute [local fun_prop] rrStep_pt

private theorem mem_stripX_iff [DecidableEq α] (ops : FieldOps α) (Q : List (List α))
    {row : List α} (hrow : row ∈ ops.stripX Q) : ∃ orig ∈ Q, orig.drop (ops.xVal Q) = row :=
  List.mem_map.mp hrow

private theorem rrLevels_invariants [DecidableEq α] (ops : FieldOps α) (enum : List α)
    (Q : List (List α)) (s : ℕ) (P : α → Prop)
    (hadd : ∀ u v, P (ops.add u v)) (hQ : ∀ row ∈ Q, ∀ a ∈ row, P a)
    {p : List α × List (List α)} (hp : p ∈ ops.rrLevels enum Q s) :
    (∀ β ∈ p.1, β ∈ enum) ∧ p.1.length = s ∧
      p.2.length ≤ Q.length ∧ maxRowLen p.2 ≤ maxRowLen Q + s * Q.length ∧
      ∀ row ∈ p.2, ∀ a ∈ row, P a := by
  induction s generalizing p with
  | zero =>
    rw [rrLevels, Function.iterate_zero, id_eq] at hp
    split_ifs at hp
    · exact absurd hp List.not_mem_nil
    · rw [List.mem_singleton] at hp
      subst hp
      refine ⟨fun _ h => absurd h List.not_mem_nil, rfl, (length_stripX ops Q).le,
        (maxRowLen_stripX_le ops Q).trans (by omega), fun row hrow a ha => ?_⟩
      obtain ⟨orig, horig, rfl⟩ := mem_stripX_iff ops Q hrow
      exact hQ orig horig a (List.mem_of_mem_drop ha)
  | succ s ih =>
    rw [rrLevels, Function.iterate_succ_apply', ← rrLevels, rrStep] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hp
    obtain ⟨prev, hprev, β, hβ, rfl⟩ := hp
    obtain ⟨h1, h2, h3, h4, _⟩ := ih hprev
    refine ⟨fun x hx => ?_, ?_, ?_, ?_, fun row hrow a ha => ?_⟩
    · rcases List.mem_append.mp hx with hmem | hmem
      · exact h1 x hmem
      · rw [List.mem_singleton.mp hmem]
        exact hβ.1
    · simp only [List.length_append, List.length_singleton, h2]
    · exact (length_stripX ops _).trans_le ((length_shiftY ops prev.2 β).le.trans h3)
    · have hm := (maxRowLen_stripX_le ops _).trans (maxRowLen_shiftY ops prev.2 β)
      calc maxRowLen (ops.stripX (ops.shiftY prev.2 β))
          ≤ maxRowLen prev.2 + prev.2.length := hm
        _ ≤ (maxRowLen Q + s * Q.length) + Q.length := Nat.add_le_add h4 h3
        _ = maxRowLen Q + (s + 1) * Q.length := by
          rw [Nat.succ_mul]
          omega
    · obtain ⟨orig, horig, rfl⟩ := mem_stripX_iff ops _ hrow
      have ha' := List.mem_of_mem_drop ha
      dsimp only [shiftY] at horig
      exact (prev.2.reverse.foldlRecOn (motive := fun R => ∀ r ∈ R, ∀ u ∈ r, P u)
        _ (fun _ h => absurd h List.not_mem_nil) fun _ _ _ _ =>
          fun r hr u hu => mem_shiftYStep_add _ _ _ _ hr hadd hu) orig horig a ha'

private abbrev rrLevelsSize (qLen eLen kVal bVal : ℕ) : ℕ :=
  (qLen + 1) *
    (2 * (2 * (kVal * (2 * eLen + 1)) +
      (qLen * (2 * ((qLen + kVal * qLen) * (2 * (bVal + qLen) + 1)) + 1)) + 2) + 1)

private theorem encList_rrLevels_le [DecidableEq α] {ops : π → FieldOps α}
    {s : γ → π} {enum : γ → List α} {k : γ → ℕ}
    {Q : γ → List (List α)} {B : π → ℕ}
    (hadd_le : ∀ sp a b, (encα ((ops sp).add a b)).length ≤ B sp)
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      (ops (s x)).Lawful toField q ∧ ((enum x).map toField).Nodup)
    {x : γ} {i : ℕ} (hi : i ≤ k x) :
    (encList (encProd (encList encα) (encList (encList encα)))
      ((ops (s x)).rrLevels (enum x) (Q x) i)).length ≤
      rrLevelsSize (encList (encList encα) (Q x)).length
        (encList encα (enum x)).length (k x) (B (s x)) := by
  let encItem := encProd (encList encα) (encList (encList encα))
  have hlen : ((ops (s x)).rrLevels (enum x) (Q x) i).length ≤ (Q x).length + 1 := by
    cases i with
    | zero =>
      rw [rrLevels, Function.iterate_zero, id_eq]
      split_ifs <;> simp only [List.length_nil, List.length_singleton, le_add_self]
    | succ i =>
      obtain ⟨F, _, toField, q, hL, hnodup⟩ := hLaw x
      exact (Lawful.length_rrLevels_le hL hnodup (Q x) (Nat.succ_pos i)).trans
        ((natDegree_bivOfList_le toField (Q x)).trans ((Nat.sub_le _ _).trans (Nat.le_succ _)))
  have hQ_len : (Q x).length ≤ (encList (encList encα) (Q x)).length :=
    SizedListEncoding.length_le (encA := encList encα) (Q x)
  have hmax_le : maxRowLen (Q x) ≤ (encList (encList encα) (Q x)).length :=
    maxRowLen_le fun r hr => (SizedListEncoding.length_le (encA := encα) r).trans
      (SizedListEncoding.length_elem_le (encA := encList encα) (Q x) r hr)
  refine (length_encList_le encItem ((ops (s x)).rrLevels (enum x) (Q x) i)
    fun item hitem => ?_).trans
      (Nat.mul_le_mul_right _ (hlen.trans (Nat.add_le_add_right hQ_len 1)))
  obtain ⟨h1, h2, h3, h4, h5⟩ := rrLevels_invariants (ops (s x)) (enum x) (Q x) i
    (fun a => (encα a).length ≤ B (s x) + (encList (encList encα) (Q x)).length)
    (fun u v => (hadd_le (s x) u v).trans (Nat.le_add_right _ _))
    (fun r hr a ha =>
      ((SizedListEncoding.length_elem_le (encA := encα) r a ha).trans
        (SizedListEncoding.length_elem_le (encA := encList encα) (Q x) r hr)).trans
        (Nat.le_add_left _ _))
    hitem
  have hi1 : (encList encα item.1).length ≤ k x * (2 * (encList encα (enum x)).length + 1) :=
    (length_encList_le encα item.1 fun β hβ =>
      SizedListEncoding.length_elem_le (encA := encα) (enum x) β (h1 β hβ)).trans
      (Nat.mul_le_mul_right _ (h2 ▸ hi))
  have hi2 : (encList (encList encα) item.2).length ≤
      (encList (encList encα) (Q x)).length *
        (2 * (((encList (encList encα) (Q x)).length +
          k x * (encList (encList encα) (Q x)).length) *
          (2 * (B (s x) + (encList (encList encα) (Q x)).length) + 1)) + 1) := by
    refine (length_encList_le (encList encα) item.2 fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (h3.trans hQ_len))
    have hrow_len : row.length ≤ (encList (encList encα) (Q x)).length +
        k x * (encList (encList encα) (Q x)).length :=
      (le_maxRowLen_of_mem hrow).trans
        (h4.trans (Nat.add_le_add hmax_le (Nat.mul_le_mul hi hQ_len)))
    exact (length_encList_le encα row (h5 row hrow)).trans
      (Nat.mul_le_mul_right _ hrow_len)
  dsimp only [encItem]
  enc_len

/-- Compositional polynomial-time certificate for `FieldOps.rrLevels`. -/
theorem rrLevels [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {k : γ → ℕ} {Q : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      (ops (s x)).Lawful toField q ∧ ((enum x).map toField).Nodup) :
    ComputableInPolyTime (fun x => (ops (s x)).rrLevels (enum x) (Q x) (k x)) encIn
      (encList (encProd (encList encα) (encCoeffTable encα))) := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  let encL := encList (encProd (encList encα) (encList (encList encα)))
  have hinit : ComputableInPolyTime
      (fun x => if (ops (s x)).bivIsZero (Q x) then ([] : List (List α × List (List α)))
        else [([], (ops (s x)).stripX (Q x))])
      encIn encL := by polytime
  have hiter := (iterateWith_spec (encIn := encIn) (encPar := encProd encπ (encList encα))
    (encState := encL) (par := fun x => (s x, enum x)) (count := k)
    (init := fun x => if (ops (s x)).bivIsZero (Q x) then [] else [([], (ops (s x)).stripX (Q x))])
    (step := fun se L => (ops se.1).rrStep se.2 L)
    (hs.prod henum) hk hinit (by polytime)
    (fun x i L => L = (ops (s x)).rrLevels (enum x) (Q x) i)
    (fun x => by simp only [FieldOps.rrLevels, Function.iterate_zero, id_eq])
    (fun x i L _ hL => by
      subst hL
      simp only [FieldOps.rrLevels, Function.iterate_succ_apply'])
    (size := fun x => rrLevelsSize (encList (encList encα) (Q x)).length
      (encList encα (enum x)).length (k x) (B (s x)))
    (by
      have hB' := hB.comp hs.polyBounded_length
      dsimp only [rrLevelsSize]
      growth_poly)
    (fun x i L hi hL => hL ▸ encList_rrLevels_le hadd_le hLaw hi)).1
  exact hiter.of_enc_eq fun _ => rfl

attribute [local fun_prop] rrLevels

/-- Compositional polynomial-time certificate for `FieldOps.rrRoots`. -/
theorem rrRoots [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {enum : γ → List α} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ)
    (henum : ComputableInPolyTime enum encIn (encList encα))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F) (q : ℕ),
      (ops (s x)).Lawful toField q ∧ ((enum x).map toField).Nodup) :
    ComputableInPolyTime (fun x => (ops (s x)).rrRoots (enum x) (Q x) (k x))
      encIn (encCoeffTable encα) := by
  have hlev := rrLevels h hs henum hk hQ hLaw
  unfold FieldOps.rrRoots
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.nodeEnum`. -/
theorem nodeEnum (h : IsPolyTime ops encπ encα) {s : γ → π} {q : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hq : ComputableInPolyTime q encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).nodeEnum (q x)) encIn (encList encα) := by
  unfold FieldOps.nodeEnum
  polytime

/-- Compositional polynomial-time certificate for `FieldOps.rrRoots` over `FieldOps.nodeEnum`
(running in time polynomial in `q`, `|Q|`, `k`, and `(encπ s).length`). -/
theorem rrRootsNodeEnum [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {q : γ → ℕ} {Q : γ → List (List α)} {k : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hq : ComputableInPolyTime q encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encα))
    (hLaw : ∀ x, ∃ (F : Type _) (_ : Field F) (toField : α → F),
      (ops (s x)).Lawful toField (q x)) :
    ComputableInPolyTime (fun x => (ops (s x)).rrRoots ((ops (s x)).nodeEnum (q x)) (Q x) (k x))
      encIn (encCoeffTable encα) :=
  rrRoots h hs (nodeEnum h hs hq) hk hQ fun x =>
    let ⟨F, inst, toField, hL⟩ := hLaw x
    ⟨F, inst, toField, q x, hL, Lawful.nodup_map_nodeEnum hL⟩

end PolyTimeCore

end IsPolyTime

section ZModBin

/-- `nodeEnum q` for `zmodBinOps p` simplifies to `List.range q`. -/
@[simp]
theorem zmodBinOps_nodeEnum (p q : ℕ) : (zmodBinOps p).nodeEnum q = List.range q := by
  simp only [nodeEnum, zmodBinOps, zmodOps]
  exact List.map_id _

/-- Unconditional soundness of `(zmodBinOps p).rrRoots (List.range p) Q k` over `ZMod p`. -/
theorem zmodBinOps_rrRoots_sound {p : ℕ} [Fact p.Prime] {Q : List (List ℕ)} {k : ℕ}
    {cs : List ℕ} (hcs : cs ∈ (zmodBinOps p).rrRoots (List.range p) Q k) :
    cs.length = k ∧
      (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p))).degree < k ∧
      (Y - C (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p)))) ∣
        bivOfList (Nat.cast : ℕ → ZMod p) Q := by
  rw [← zmodBinOps_nodeEnum p p] at hcs
  have hs := (zmodBinOps_lawful (p := p)).eval_eq_zero_of_mem_rrRoots hcs
  exact ⟨hs.1, hs.2.1, dvd_iff_isRoot.2 hs.2.2⟩

/-- Soundness and completeness of `(zmodBinOps p).rrRoots (List.range p) Q k` over `ZMod p`. -/
theorem mem_zmodBinOps_rrRoots_iff {p : ℕ} [Fact p.Prime] {Q : List (List ℕ)}
    (hQ : bivOfList (Nat.cast : ℕ → ZMod p) Q ≠ 0) (k : ℕ) (cs : List ℕ) :
    cs.map (Nat.cast : ℕ → ZMod p) ∈
        ((zmodBinOps p).rrRoots (List.range p) Q k).map (List.map (Nat.cast : ℕ → ZMod p)) ↔
      cs.length = k ∧
        (Y - C (ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p)))) ∣
          bivOfList (Nat.cast : ℕ → ZMod p) Q := by
  rw [← zmodBinOps_nodeEnum p p]
  exact (zmodBinOps_lawful (p := p)).mem_rrRoots_nodeEnum_iff (ZMod.card p) hQ k cs

/-- Completeness of `(zmodBinOps p).rrRoots (List.range p) Q k` for every root `P : (ZMod p)[X]`
of degree `< k` with `(Y - C P) ∣ Q`. -/
theorem zmodBinOps_rrRoots_complete {p : ℕ} [Fact p.Prime] {Q : List (List ℕ)}
    (hQ : bivOfList (Nat.cast : ℕ → ZMod p) Q ≠ 0) {k : ℕ} {P : (ZMod p)[X]}
    (hP_deg : P.degree < k) (hP_dvd : (Y - C P) ∣ bivOfList (Nat.cast : ℕ → ZMod p) Q) :
    ∃ cs ∈ (zmodBinOps p).rrRoots (List.range p) Q k,
      cs.length = k ∧ ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p)) = P := by
  rw [← zmodBinOps_nodeEnum p p]
  exact (zmodBinOps_lawful (p := p)).exists_mem_rrRoots_nodeEnum_of_dvd (ZMod.card p) hQ
    hP_deg hP_dvd

/-- List-size bound on `(zmodBinOps p).rrRoots (List.range p) Q k`. -/
theorem length_zmodBinOps_rrRoots_le {p : ℕ} [Fact p.Prime] (Q : List (List ℕ)) (k : ℕ) :
    ((zmodBinOps p).rrRoots (List.range p) Q k).length ≤
      (bivOfList (Nat.cast : ℕ → ZMod p) Q).natDegree := by
  rw [← zmodBinOps_nodeEnum p p]
  exact (zmodBinOps_lawful (p := p)).length_rrRoots_le
    (zmodBinOps_lawful (p := p)).nodup_map_nodeEnum Q k

/-- Polynomial-time complexity of `(zmodBinOps p).rrRoots (List.range p) Q k` over binary
coefficient lists `encCoeffTable encNat` when `p` and `k` are unary. -/
theorem zmodBinOps_rrRoots_isPolyTime {γ : Type} {encIn : γ ↪ List Bool}
    {p : γ → ℕ} {Q : γ → List (List ℕ)} {k : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encCoeffTable encNat))
    (hp_prime : ∀ x, (p x).Prime) :
    ComputableInPolyTime (fun x => (zmodBinOps (p x)).rrRoots (List.range (p x)) (Q x) (k x))
      encIn (encCoeffTable encNat) := by
  have hres := zmodBinOps_isPolyTime.rrRootsNodeEnum
    (ComputableInPolyTime.unary_to_binary.comp hp) hp hk hQ fun x =>
      letI : Fact (p x).Prime := ⟨hp_prime x⟩
      ⟨ZMod (p x), inferInstance, Nat.cast, zmodBinOps_lawful (p := p x)⟩
  exact hres.of_enc_eq fun x => by
    simp only [nodeEnum, zmodBinOps, zmodOps]
    exact congrArg (encCoeffTable encNat)
      (congrArg (fun l => (zmodBinOps (p x)).rrRoots l (Q x) (k x)) (List.map_id _).symm)

end ZModBin

/-! ### Concrete evaluation witnesses -/

-- Over `F_7`, `Q(X, Y) = (6 + 5X) + (1 + 0X)Y = Y - (1 + 2X)` has unique root `[1, 2]`,
-- `(Y - (1 + 2X))(Y - (3 + 4X)) = (3 + 3X + X^2) + (3 + X)Y + Y^2` has `[1, 2]` and `[3, 4]`,
-- repeated root `(Y - (1 + 2X))^2 = (1 + 4X + 4X^2) + (5 + 3X)Y + Y^2` deduplicates `[1, 2]`,
-- non-normalized `(13, 12, 8)` behave identically to `(6, 5, 1)`, and `0` gives `[]`.
private example :
    (zmodBinOps 7).rrRoots (List.range 7) [[6, 5], [1]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[13, 12], [8]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[3, 3, 1], [3, 1], [1]] 2 = [[1, 2], [3, 4]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[1, 4, 4], [5, 3], [1]] 2 = [[1, 2]] ∧
    (zmodBinOps 7).rrRoots (List.range 7) [[0, 7], [7, 0]] 2 = [] := by
  decide

-- Over `F_5`, `Q = X(Y - (2 + 3X))(Y - (4 + X)) = (3X + 4X^2 + 3X^3) + (4X + X^2)Y + XY^2`
-- tests nontrivial initial `xVal = 1` stripping and multiplicity-1 splitting at `X = 0`, `Y` at
-- `k = 0` yields `[[]]`, and `p = 2` tests characteristic 2.
private example :
    (zmodBinOps 5).rrRoots (List.range 5) [[0, 3, 4, 3], [0, 4, 1], [0, 1]] 2 = [[2, 3], [4, 1]] ∧
    (zmodBinOps 5).rrRoots (List.range 5) [[1, 2], [3, 4]] 0 = [] ∧
    (zmodBinOps 5).rrRoots (List.range 5) [[0], [1]] 0 = [[]] ∧
    (zmodBinOps 2).rrRoots (List.range 2) [[1, 1], [1]] 2 = [[1, 1]] := by
  decide

end Cslib.FieldOps
