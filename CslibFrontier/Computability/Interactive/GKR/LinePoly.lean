/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Interactive.GKR.Protocol
public import CslibFrontier.Computability.Interactive.GKR.TableEvaluation
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import CslibFrontier.Tactic.PolyTime

/-!
# Division-free modular line-restriction polynomial

Shared computable builder for the `k + 1` coefficients (modulo `max p 1`) of the GKR
line-restriction polynomial `restrictLine y w (tableFn p k W)`, used by both the core GKR honest
prover (`CslibFrontier.Computability.Interactive.GKR.CoreProver`) and the repeated-squaring honest
prover (`CslibFrontier.Computability.Interactive.GKR.MatrixPowerProver`).

Each Boolean-cube indicator polynomial restricted to the line through `y` and `w` is assembled
without field division by multiplying `k` linear factors modulo `max p 1` via
`Polynomial.scaleCoeffListMod` and `Polynomial.addCoeffListMod`, and `linePolyCoeffs` sums the
first `M` table entries (defaulting to `2 ^ k`) so padded polynomial-time certificates can pass an
explicit unary bound `M`.

## Main definitions

* `Cslib.Interactive.GKR.linePolyCoeffs`: division-free `(k + 1)`-coefficient list of
  `restrictLine` modulo `max p 1`, parameterized by the summation count `M` (default `2 ^ k`).

## Main results

* `Cslib.Interactive.GKR.length_linePolyCoeffs`: `linePolyCoeffs` has length `k + 1`.
* `Cslib.Interactive.GKR.mem_linePolyCoeffs_lt`: every coefficient is strictly below `max p 1`.
* `Cslib.Interactive.GKR.ofNatCoeffList_linePolyCoeffs`: `linePolyCoeffs` computes `restrictLine`
  over `ZMod p` for every prime `p`.
* `Cslib.Interactive.GKR.linePolyCoeffs_pt`: polynomial-time certificate in binary modulus `p` and
  unary width `k` and count `M`.

## References

* [S. Goldwasser, Y. T. Kalai, G. N. Rothblum, *Delegating computation: interactive proofs for
  muggles*][GoldwasserKalaiRothblum2015]
* [J. Thaler, *Proofs, Arguments, and Zero-Knowledge*][Thaler2022]
-/

public section

namespace Cslib.Interactive.GKR

open MvPolynomial Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-- Multiply a coefficient list by the linear polynomial `c₀ + c₁ * X` modulo `max p 1`. -/
private def mulLinearMod (p c₀ c₁ : ℕ) (cs : List ℕ) : List ℕ :=
  Polynomial.addCoeffListMod p
    (Polynomial.scaleCoeffListMod p c₀ cs)
    (0 :: Polynomial.scaleCoeffListMod p c₁ cs)

/-- Coefficients of the restriction of `indicatorPoly a` to the line through `y` and `w`, modulo
`max p 1`. -/
private def lineIndicatorCoeffs (p k : ℕ) (a : List Bool) (y w : List ℕ) : List ℕ :=
  (List.range k).foldl (fun cs j =>
    let yj := y.getD j 0
    let wj := w.getD j 0
    if a.getD j false then
      mulLinearMod p yj (subModNat p wj yj) cs
    else
      mulLinearMod p (subModNat p 1 yj) (subModNat p yj wj) cs) [1 % max p 1]

/-- Compute the `k + 1` coefficients (modulo `max p 1`) of `restrictLine y w W`, summing over the
first `M` Boolean-cube indices (defaulting to `2 ^ k`). -/
def linePolyCoeffs (p k : ℕ) (W y w : List ℕ) (M : ℕ := 2 ^ k) : List ℕ :=
  (List.range M).foldl (fun acc idx =>
    Polynomial.addCoeffListMod p acc
      (Polynomial.scaleCoeffListMod p (W.getD idx 0)
        (lineIndicatorCoeffs p k (binaryWord k idx) y w)))
    (List.replicate (k + 1) 0)

private theorem length_mulLinearMod (p c₀ c₁ : ℕ) (cs : List ℕ) :
    (mulLinearMod p c₀ c₁ cs).length = cs.length + 1 := by
  simp [mulLinearMod, Polynomial.addCoeffListMod_length, Polynomial.scaleCoeffListMod_length]

private theorem mem_mulLinearMod_lt (p c₀ c₁ : ℕ) (cs : List ℕ) {v : ℕ}
    (hv : v ∈ mulLinearMod p c₀ c₁ cs) : v < max p 1 :=
  Polynomial.addCoeffListMod_lt p _ _ hv

private theorem length_lineIndicatorCoeffs (p k : ℕ) (a : List Bool) (y w : List ℕ) :
    (lineIndicatorCoeffs p k a y w).length = k + 1 := by
  unfold lineIndicatorCoeffs
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split_ifs <;> rw [length_mulLinearMod, ih]

/-- `linePolyCoeffs` produces `k + 1` coefficients for every summation count `M`. -/
theorem length_linePolyCoeffs (p k : ℕ) (W y w : List ℕ) {M : ℕ} :
    (linePolyCoeffs p k W y w M).length = k + 1 := by
  unfold linePolyCoeffs
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Polynomial.addCoeffListMod_length, ih, Polynomial.scaleCoeffListMod_length,
      length_lineIndicatorCoeffs, max_self]

/-- Every coefficient produced by `linePolyCoeffs` is strictly below `max p 1`. -/
theorem mem_linePolyCoeffs_lt (p k : ℕ) (W y w : List ℕ) {M c : ℕ}
    (hc : c ∈ linePolyCoeffs p k W y w M) : c < max p 1 := by
  unfold linePolyCoeffs at hc
  cases M with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, List.mem_replicate] at hc
    omega
  | succ M =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hc
    exact Polynomial.addCoeffListMod_lt p _ _ hc

private theorem ofNatCoeffList_mulLinearMod {p : ℕ} [NeZero p] (c₀ c₁ : ℕ) (cs : List ℕ) :
    Polynomial.ofNatCoeffList p (mulLinearMod p c₀ c₁ cs) =
      (Polynomial.C (c₀ : ZMod p) + Polynomial.C (c₁ : ZMod p) * Polynomial.X) *
        Polynomial.ofNatCoeffList p cs := by
  have hshift (xs : List ℕ) :
      Polynomial.ofNatCoeffList p (0 :: xs) = Polynomial.X * Polynomial.ofNatCoeffList p xs := by
    simp [Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_cons]
  rw [mulLinearMod, Polynomial.ofNatCoeffList_addCoeffListMod, hshift,
    Polynomial.ofNatCoeffList_scaleCoeffListMod, Polynomial.ofNatCoeffList_scaleCoeffListMod,
    Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
  ring

private theorem ofNatCoeffList_lineIndicatorCoeffs {p : ℕ} [NeZero p] (n : ℕ)
    (a : List Bool) (y w : List ℕ) :
    Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p n a y w) =
      ∏ j : Fin n,
        if a.getD j.val false then
          Polynomial.C ((w.getD j.val 0 : ZMod p) - (y.getD j.val 0 : ZMod p)) * Polynomial.X +
            Polynomial.C (y.getD j.val 0 : ZMod p)
        else
          1 - (Polynomial.C ((w.getD j.val 0 : ZMod p) - (y.getD j.val 0 : ZMod p)) *
            Polynomial.X + Polynomial.C (y.getD j.val 0 : ZMod p)) := by
  induction n with
  | zero =>
    have hmax : max p 1 = p := max_eq_left (NeZero.one_le (n := p))
    simp [lineIndicatorCoeffs, Polynomial.ofNatCoeffList, Polynomial.ofCoeffList_singleton, hmax,
      ZMod.natCast_mod]
  | succ n ih =>
    simp only [lineIndicatorCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil] at ih ⊢
    rw [Fin.prod_univ_castSucc]
    cases ha : a.getD n false
    · simp only [Bool.false_eq_true, ↓reduceIte, ofNatCoeffList_mulLinearMod, ih,
        natCast_subModNat, Nat.cast_one, Fin.val_castSucc, Fin.val_last, ha, map_sub, map_one]
      ring
    · simp only [↓reduceIte, ofNatCoeffList_mulLinearMod, ih, natCast_subModNat, Fin.val_castSucc,
        Fin.val_last, ha, map_sub]
      ring

/-- `linePolyCoeffs` computes the exact line-restriction polynomial `restrictLine` over `ZMod p`. -/
theorem ofNatCoeffList_linePolyCoeffs {p : ℕ} [Fact p.Prime] (k : ℕ) (W y w : List ℕ) :
    Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w) =
      restrictLine (vecOfList p k y) (vecOfList p k w) (tableFn p k W) := by
  have hfold : ∀ n,
      Polynomial.ofNatCoeffList p (linePolyCoeffs p k W y w n) =
        ∑ idx ∈ Finset.range n,
          Polynomial.C ((W.getD idx 0 : ℕ) : ZMod p) *
            Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k (binaryWord k idx) y w) := by
    intro n
    induction n with
    | zero => simp [linePolyCoeffs, Polynomial.ofNatCoeffList, List.map_replicate]
    | succ n ih =>
      simp only [linePolyCoeffs, List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Finset.sum_range_succ] at ih ⊢
      rw [Polynomial.ofNatCoeffList_addCoeffListMod, Polynomial.ofNatCoeffList_scaleCoeffListMod,
        Polynomial.smul_eq_C_mul, ih]
  rw [hfold]
  have hsum := sum_binaryWord k fun bits =>
    Polynomial.C ((W.getD (binaryValue bits) 0 : ℕ) : ZMod p) *
      Polynomial.ofNatCoeffList p (lineIndicatorCoeffs p k bits y w)
  simp only [binaryValue_binaryWord] at hsum
  rw [hsum, restrictLine, multilinearExtension, eval₂_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval₂_mul, eval₂_C, indicatorPoly, eval₂_prod, ofNatCoeffList_lineIndicatorCoeffs]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hbit : (List.ofFn a).getD j.val false = a j := by simp [List.getD_eq_getElem?_getD]
  rw [hbit]
  cases a j <;> simp [vecOfList]

section PolyTime

open ComputableInPolyTime

attribute [local fun_prop] binaryWord_polyTime computableInPolyTime_subModNat binary_max'

@[local fun_prop]
private lemma mulLinearMod_pt {α : Type} {enc : α ↪ List Bool} {p c₀ c₁ : α → ℕ}
    {cs : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hc₀ : ComputableInPolyTime c₀ enc encNat) (hc₁ : ComputableInPolyTime c₁ enc encNat)
    (hcs : ComputableInPolyTime cs enc encNatList) :
    ComputableInPolyTime (fun x => mulLinearMod (p x) (c₀ x) (c₁ x) (cs x)) enc encNatList := by
  unfold mulLinearMod
  polytime

@[local fun_prop]
private lemma lineIndicatorCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k : α → ℕ}
    {a : α → List Bool} {y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (ha : ComputableInPolyTime a enc encBits)
    (hy : ComputableInPolyTime y enc encNatList) (hw : ComputableInPolyTime w enc encNatList) :
    ComputableInPolyTime
      (fun x => lineIndicatorCoeffs (p x) (k x) (a x) (y x) (w x)) enc encNatList := by
  unfold lineIndicatorCoeffs
  have hQ := (show ComputableInPolyTime (fun x => max (p x) 1) enc encNat by
    polytime).polyBounded_length
  have hK := hk.polyBounded_length
  let encP := encProd (encProd encNat encBits) (encProd encNatList encNatList)
  have hpar : ComputableInPolyTime (fun x => ((p x, a x), (y x, w x))) enc encP := by polytime
  exact (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × List Bool) × (List ℕ × List ℕ)) (cs : List ℕ) (j : ℕ) =>
      let yj := par.2.1.getD j 0
      let wj := par.2.2.getD j 0
      if par.1.2.getD j false then
        mulLinearMod par.1.1 yj (subModNat par.1.1 wj yj) cs
      else
        mulLinearMod par.1.1 (subModNat par.1.1 1 yj) (subModNat par.1.1 yj wj) cs)
    hpar (range.comp hk) (by polytime)
    (by
      have hbit : ComputableInPolyTime
          (fun u : (((ℕ × List Bool) × (List ℕ × List ℕ)) × List ℕ) × ℕ =>
            u.1.1.1.2.getD u.2 false) (encProd (encProd encP encNatList) encUnary) encBool :=
        listGetDWithInput (bitsToList.comp (by polytime)) (by polytime) false
      exact hbit.ite (by polytime) (by polytime))
    (fun x pre cs => cs.length = pre.length + 1 ∧ ∀ v ∈ cs, v < max (p x) 1)
    (fun x => ⟨rfl, fun v hv => by
      simp only [List.mem_singleton] at hv
      exact hv ▸ Nat.mod_lt _ (by omega)⟩)
    (fun x pre cs j _ hinv => by
      dsimp only
      split_ifs <;> exact ⟨by
        rw [length_mulLinearMod, hinv.1, List.length_append, List.length_singleton],
        fun _ hv => mem_mulLinearMod_lt _ _ _ _ hv⟩)
    (size := fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) (by growth_poly)
    (fun x pre cs hpre hinv => by
      have hlen : cs.length ≤ k x + 1 := by
        have := hpre.sublist.length_le
        simp only [Function.comp_apply, List.length_range] at this
        omega
      exact length_encList_le_mul encNat hlen fun v hv => by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using
          Nat.size_le_size (hinv.2 v hv).le)).1

/-- `linePolyCoeffs` is polynomial-time computable in a binary modulus `p`, unary width `k`, and
unary summation count `M`. -/
lemma linePolyCoeffs_pt {α : Type} {enc : α ↪ List Bool} {p k M : α → ℕ}
    {W y w : α → List ℕ} (hp : ComputableInPolyTime p enc encNat)
    (hk : ComputableInPolyTime k enc encUnary) (hW : ComputableInPolyTime W enc encNatList)
    (hy : ComputableInPolyTime y enc encNatList) (hw : ComputableInPolyTime w enc encNatList)
    (hM : ComputableInPolyTime M enc encUnary) :
    ComputableInPolyTime
      (fun x => linePolyCoeffs (p x) (k x) (W x) (y x) (w x) (M x)) enc encNatList := by
  have hQ := (binary_max' hp (const 1)).polyBounded_length
  have hK := hk.polyBounded_length
  let encP := encProd (encProd encNat encUnary) (encProd encNatList (encProd encNatList encNatList))
  have hpar : ComputableInPolyTime (fun x => ((p x, k x), (W x, (y x, w x)))) enc encP := by
    polytime
  have hinit : ComputableInPolyTime (fun x => List.replicate (k x + 1) 0) enc encNatList :=
    replicate (encA := encNat) (by polytime) (const 0)
  have hstep : ComputableInPolyTime
      (fun u : (((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) × List ℕ) × ℕ =>
        Polynomial.addCoeffListMod u.1.1.1.1 u.1.2
          (Polynomial.scaleCoeffListMod u.1.1.1.1 (u.1.1.2.1.getD u.2 0)
            (lineIndicatorCoeffs u.1.1.1.1 u.1.1.1.2 (binaryWord u.1.1.1.2 u.2)
              u.1.1.2.2.1 u.1.1.2.2.2)))
      (encProd (encProd encP encNatList) encUnary) encNatList := by
    have _hidx : ComputableInPolyTime
        (fun u : (((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) × List ℕ) × ℕ => u.2)
        (encProd (encProd encP encNatList) encUnary) encNat :=
      unary_to_binary.comp (by polytime)
    exact addCoeffListMod (by polytime) (by polytime)
      (scaleCoeffListMod (by polytime) (by polytime)
        (lineIndicatorCoeffs_pt (by polytime) (by polytime) (by polytime) (by polytime)
          (by polytime)))
  have hfold := foldlWith_inv (encA := encUnary) (encL := encList encUnary)
    (step := fun (par : (ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) (acc : List ℕ) (idx : ℕ) =>
      Polynomial.addCoeffListMod par.1.1 acc
        (Polynomial.scaleCoeffListMod par.1.1 (par.2.1.getD idx 0)
          (lineIndicatorCoeffs par.1.1 par.1.2 (binaryWord par.1.2 idx) par.2.2.1 par.2.2.2)))
    hpar (range.comp hM) hinit hstep
    (fun x acc => acc.length = k x + 1 ∧ ∀ v ∈ acc, v < max (p x) 1)
    (fun x => ⟨List.length_replicate, fun v hv => by
      simp only [List.mem_replicate] at hv
      omega⟩)
    (fun x acc idx _ hinv => ⟨by
      rw [Polynomial.addCoeffListMod_length, hinv.1, Polynomial.scaleCoeffListMod_length,
        length_lineIndicatorCoeffs, max_self],
      fun _ hv => Polynomial.addCoeffListMod_lt _ _ _ hv⟩)
    (size := fun x => (k x + 1) * (2 * (encNat (max (p x) 1)).length + 1)) (by growth_poly)
    (fun x acc hacc => length_encList_le_mul encNat hacc.1.le fun v hv => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hacc.2 v hv).le)
  exact hfold.of_enc_eq fun _ => rfl

end PolyTime

end Cslib.Interactive.GKR
