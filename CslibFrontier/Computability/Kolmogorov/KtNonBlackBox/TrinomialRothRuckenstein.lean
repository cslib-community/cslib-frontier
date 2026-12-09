/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Kolmogorov.KtNonBlackBox.TrinomialWord
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.Data.Code.ListDecoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Foundations.Data.Code.SudanInterpolant
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Polynomial-time concatenated RS ∘ Hadamard list decoder over `Cslib.TrinomialField`

Word-level (`encNat` / `encBits` / `encUnary`) implementation and `ComputableInPolyTime`
certificates for Sudan box interpolation and Roth–Ruckenstein bivariate factorization
(`Cslib.Code.RothRuckenstein`) specialized to `Cslib.TrinomialField t`, together with the
executable encoding/decoding bridge to `Cslib.ListCode`.

## Main definitions

* `Cslib.Kolmogorov.KtNonBlackBox.hadamardDotWord`, `rsHadamardInnerPointsWord`,
  `sudanBoxRowsWord`, `bivOfBoxVecWord`, `sudanBoxBivWord`: inner Hadamard agreement filtering
  and Sudan linear-system setup on `encNat` words.
* `Cslib.Kolmogorov.KtNonBlackBox.stripXWord`, `shiftYWord`, `rrStepWord`, `rrLevelsWord`,
  `rrRootsWord`: bivariate Roth–Ruckenstein root-finding over `TrinomialField t`.
* `Cslib.Kolmogorov.KtNonBlackBox.rsHadamardEncodeWord`, `rsHadamardDecodeWord`,
  `rsHadamardListCode`: concatenated Reed–Solomon ∘ Hadamard list code and its polynomial-time
  word algorithms.

## Main results

* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardEncodeWord`: polynomial-time
  concatenated codeword evaluation.
* `Cslib.Kolmogorov.KtNonBlackBox.computableInPolyTime_rsHadamardDecodeWord`: polynomial-time
  list decoding when `(r_tr, Qsize) = (3 ^ t, 2 ^ (2 * 3 ^ t))`.
* `Cslib.Kolmogorov.KtNonBlackBox.listDecodes_rsHadamardListCode`: Sudan + Roth–Ruckenstein
  list decoding up to relative Hamming distance `1 / 2 - 1 / M`.
-/

@[expose] public section

namespace Cslib.Kolmogorov.KtNonBlackBox

open Cslib Cslib.Code.RothRuckenstein Cslib.BitString Finset
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Generic binary, list, and `TrinomialField` word bridges -/

private theorem list_filter_map_eq {α β : Type*} {l : List α} (p : α → Bool) (f : α → β) :
    (l.filter p).map f =
      l.flatMap fun a => if p a then [f a] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    cases hp : p a <;> simp [ih]

private theorem foldl_snoc_ite {α β : Type*} (l : List α) (p : α → Bool) (f : α → β)
    (init : List β) :
    l.foldl (fun acc x => if p x then acc ++ [f x] else acc) init =
      init ++ (l.filter p).map f := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases hp : p a
    · simp [ih]
    · simp [ih, List.append_assoc]

private theorem foldl_range_mul_eq {γ : Type*} (n k : ℕ) (p : ℕ → ℕ → Bool)
    (f : ℕ → ℕ → γ) (init : List γ) :
    (List.range (n * k)).foldl
        (fun acc idx => if p (idx / k) (idx % k) then acc ++ [f (idx / k) (idx % k)] else acc)
        init =
      init ++ (List.range n).flatMap (fun i =>
        ((List.range k).filter fun j => p i j).map fun j => f i j) := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.foldl_append, ih]
    have hblk :
        ((List.range k).map (n * k + ·)).foldl
            (fun acc idx =>
              if p (idx / k) (idx % k) then acc ++ [f (idx / k) (idx % k)] else acc)
            (init ++ (List.range n).flatMap fun i =>
              ((List.range k).filter fun j => p i j).map fun j => f i j) =
          (init ++ (List.range n).flatMap fun i =>
              ((List.range k).filter fun j => p i j).map fun j => f i j) ++
            ((List.range k).filter fun j => p n j).map fun j => f n j := by
      rw [List.foldl_map]
      have hcongr :
          (List.range k).foldl
              (fun acc j =>
                if p ((n * k + j) / k) ((n * k + j) % k) then
                  acc ++ [f ((n * k + j) / k) ((n * k + j) % k)]
                else acc)
              (init ++ (List.range n).flatMap fun i =>
                ((List.range k).filter fun j => p i j).map fun j => f i j) =
            (List.range k).foldl
              (fun acc j => if p n j then acc ++ [f n j] else acc)
              (init ++ (List.range n).flatMap fun i =>
                ((List.range k).filter fun j => p i j).map fun j => f i j) := by
        have hstep : ∀ (l : List ℕ) (a : List γ),
            (∀ j ∈ l, j < k) →
            l.foldl
              (fun acc j =>
                if p ((n * k + j) / k) ((n * k + j) % k) then
                  acc ++ [f ((n * k + j) / k) ((n * k + j) % k)]
                else acc) a =
            l.foldl (fun acc j => if p n j then acc ++ [f n j] else acc) a := by
          intro l a hl
          induction l generalizing a with
          | nil => rfl
          | cons j js ihj =>
            have hj : j < k := hl j List.mem_cons_self
            have hkpos : 0 < k := Nat.zero_lt_of_lt hj
            have hdiv : (n * k + j) / k = n := by
              rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hj, add_zero]
            have hmod : (n * k + j) % k = j := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
            simp only [List.foldl_cons, hdiv, hmod]
            exact ihj _ fun x hx => hl x (List.mem_cons_of_mem _ hx)
        exact hstep (List.range k) _ fun j hj => List.mem_range.mp hj
      rw [hcongr, foldl_snoc_ite]
    rw [hblk, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]

private theorem listSnocWith {α γ : Type} {encA : α ↪ List Bool} {encIn : γ ↪ List Bool}
    {list : γ → List α} {elem : γ → α}
    (hlist : ComputableInPolyTime list encIn (encList encA))
    (helem : ComputableInPolyTime elem encIn encA) :
    ComputableInPolyTime (fun x => list x ++ [elem x]) encIn (encList encA) :=
  (ComputableInDegree.snoc encA).computableInPolyTime.comp (hlist.prod helem)

private theorem nat_bit_div_two_decomp (m : ℕ) :
    Nat.bit (decide (m % 2 = 1)) (m / 2) = m := by
  by_cases hm : m % 2 = 1
  · rw [decide_eq_true hm, Nat.bit_val]
    simp only [Bool.toNat_true]
    omega
  · rw [decide_eq_false hm, Nat.bit_val]
    simp only [Bool.toNat_false, Nat.add_zero]
    omega

private theorem foldl_xor_bits_eq (k m : ℕ) (hm : m < 2 ^ k) :
    m.bits.foldl xor false = ∑ i : Fin k, m.testBit i.val := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [Nat.zero_testBit]
    rfl
  | succ k ih =>
    rcases eq_or_ne m 0 with rfl | hne
    · have hsum0 : (∑ i : Fin (k + 1), (0 : ℕ).testBit i.val) = (0 : Bool) := by
        refine Finset.sum_eq_zero fun _ _ => ?_
        simp only [Nat.zero_testBit]
        rfl
      rw [hsum0]
      rfl
    · have hhalf : m / 2 < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
        exact hm
      have hdecomp : Nat.bit (decide (m % 2 = 1)) (m / 2) = m := nat_bit_div_two_decomp m
      have hbits : m.bits = decide (m % 2 = 1) :: (m / 2).bits := by
        conv_lhs => rw [← hdecomp]
        exact Nat.bits_append_bit (m / 2) (decide (m % 2 = 1)) fun h0 => by
          rw [h0] at hdecomp
          cases hmod : m % 2 <;> simp [Nat.bit_val, hmod] at hdecomp ⊢
          · omega
          · omega
      have hfold_comm (l : List Bool) (a : Bool) :
          l.foldl xor a = xor a (l.foldl xor false) := by
        induction l generalizing a with
        | nil => simp
        | cons x xs ihx =>
          rw [List.foldl_cons, ihx (a ^^ x), List.foldl_cons, ihx (false ^^ x),
            Bool.false_xor, Bool.xor_assoc]
      rw [hbits, List.foldl_cons, hfold_comm, Bool.false_xor, ih (m / 2) hhalf,
        Fin.sum_univ_succ]
      have h0 : m.testBit 0 = decide (m % 2 = 1) := by
        conv_lhs => rw [← hdecomp]
        rw [Nat.testBit_bit_zero]
      have hs : ∀ i : Fin k, m.testBit (i.val + 1) = (m / 2).testBit i.val := fun i => by
        conv_lhs => rw [← hdecomp]
        exact Nat.testBit_bit_succ i.val (decide (m % 2 = 1)) (m / 2)
      simp_rw [Fin.val_zero, Fin.val_succ, h0]
      change xor (decide (m % 2 = 1)) (∑ i : Fin k, (m / 2).testBit i.val) =
        decide (m % 2 = 1) + ∑ i : Fin k, m.testBit (i.val + 1)
      have hsum : (∑ i : Fin k, m.testBit (i.val + 1)) = ∑ i : Fin k, (m / 2).testBit i.val :=
        Finset.sum_congr rfl fun i _ => hs i
      rw [hsum]
      rfl

private theorem sum_testBit_toNat_two_pow (w n : ℕ) (hn : n < 2 ^ w) :
    (∑ j : Fin w, (n.testBit j.val).toNat * 2 ^ j.val) = n := by
  induction w generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    simp [hn0]
  | succ w ih =>
    have hhalf : n / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact hn
    have hdecomp : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := nat_bit_div_two_decomp n
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have h0 : n.testBit 0 = decide (n % 2 = 1) := by
      conv_lhs => rw [← hdecomp]
      rw [Nat.testBit_bit_zero]
    have hs : ∀ j : Fin w, n.testBit (j.val + 1) = (n / 2).testBit j.val := fun j => by
      conv_lhs => rw [← hdecomp]
      exact Nat.testBit_bit_succ j.val (decide (n % 2 = 1)) (n / 2)
    have htail :
        (∑ j : Fin w, (n.testBit (j.val + 1)).toNat * 2 ^ (j.val + 1)) = 2 * (n / 2) := by
      have hcongr :
          (∑ j : Fin w, (n.testBit (j.val + 1)).toNat * 2 ^ (j.val + 1)) =
            ∑ j : Fin w, 2 * (((n / 2).testBit j.val).toNat * 2 ^ j.val) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs j, pow_succ]
        ring
      rw [hcongr, ← Finset.mul_sum, ih (n / 2) hhalf]
    rw [h0, htail]
    cases hmod : n % 2 with
    | zero =>
      simp only [zero_ne_one, decide_false, Bool.toNat_false, zero_add]
      omega
    | succ r =>
      have hr : r = 0 := by omega
      subst hr
      simp only [decide_true, Bool.toNat_true]
      omega

private theorem equivFin_symm_apply_testBit {w n : ℕ} (hn : n < 2 ^ w) (i : Fin w) :
    ((BitString.equivFin w).symm ⟨n, hn⟩) i = n.testBit i.val := by
  have heq : BitString.equivFin w (fun j : Fin w => n.testBit j.val) = ⟨n, hn⟩ := by
    apply Fin.ext
    rw [BitString.val_equivFin_eq_sum]
    exact sum_testBit_toNat_two_pow w n hn
  have hinj := congrArg (BitString.equivFin w).symm heq
  rw [Equiv.symm_apply_apply] at hinj
  exact congrFun hinj.symm i

private theorem block_blocksEquiv_symm {m k : ℕ} (g : Fin m → BitString k) (i : Fin m)
    (j : Fin k) :
    BitString.block ((BitString.blocksEquiv (m := m) (k := k)).symm g) i j = g i j := by
  change ((BitString.blocksEquiv (m := m) (k := k))
    ((BitString.blocksEquiv (m := m) (k := k)).symm g)) i j = g i j
  rw [Equiv.apply_symm_apply]

private theorem equivFin_symm_equivFin (t : ℕ) (x : TrinomialField t) :
    (BitString.equivFin (2 * 3 ^ t)).symm (TrinomialField.equivFin t x) =
      TrinomialField.equivBits t x :=
  (BitString.equivFin (2 * 3 ^ t)).symm_apply_apply (TrinomialField.equivBits t x)

private theorem equivFin_symm_val_equivFin (t : ℕ) (x : TrinomialField t) :
    (BitString.equivFin (2 * 3 ^ t)).symm
      ⟨(TrinomialField.equivFin t x).val, (TrinomialField.equivFin t x).isLt⟩ =
      TrinomialField.equivBits t x :=
  equivFin_symm_equivFin t x

private theorem val_equivFin_equivBits_symm (t : ℕ) (v : BitString (2 * 3 ^ t)) :
    (TrinomialField.equivFin t ((TrinomialField.equivBits t).symm v)).val =
      (BitString.equivFin (2 * 3 ^ t) v).val := by
  simp [TrinomialField.equivFin]

private theorem val_equivFin_two_mul {w : ℕ} (z : BitString (2 * w)) :
    (BitString.equivFin (2 * w) z).val =
      (BitString.equivFin w (BitString.block z 0)).val +
        (BitString.equivFin w (BitString.block z 1)).val * 2 ^ w := by
  rw [BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum, BitString.val_equivFin_eq_sum]
  have hsum :
      (∑ i : Fin (2 * w), (z i).toNat * 2 ^ i.val) =
        ∑ p : Fin 2 × Fin w, (z (finProdFinEquiv p)).toNat * 2 ^ (finProdFinEquiv p).val :=
    (Fintype.sum_equiv (finProdFinEquiv : Fin 2 × Fin w ≃ Fin (2 * w)) _ _ (fun _ => rfl)).symm
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_mul]
  have h0 :
      (∑ j : Fin w, (z (finProdFinEquiv ((0 : Fin 2), j))).toNat *
          2 ^ (finProdFinEquiv ((0 : Fin 2), j)).val) =
        ∑ j : Fin w, (BitString.block z 0 j).toNat * 2 ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (finProdFinEquiv ((0 : Fin 2), j)).val = j.val := by simp [finProdFinEquiv]
    have hblk : BitString.block z 0 j = z (finProdFinEquiv (0, j)) := rfl
    rw [hidx, hblk]
  have h1 :
      (∑ j : Fin w, (z (finProdFinEquiv ((1 : Fin 2), j))).toNat *
          2 ^ (finProdFinEquiv ((1 : Fin 2), j)).val) =
        ∑ j : Fin w, (BitString.block z 1 j).toNat * 2 ^ j.val * 2 ^ w := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (finProdFinEquiv ((1 : Fin 2), j)).val = j.val + w := by
      simp [finProdFinEquiv]
    have hblk : BitString.block z 1 j = z (finProdFinEquiv (1, j)) := rfl
    rw [hidx, pow_add, hblk]
    ring
  rw [h0, h1]

private theorem val_equivFin_pair_blocks {w α β : ℕ} (hα : α < 2 ^ w) (hβ : β < 2 ^ w) :
    let u₀ : BitString w := (BitString.equivFin w).symm ⟨α, hα⟩
    let u₁ : BitString w := (BitString.equivFin w).symm ⟨β, hβ⟩
    let z : BitString (2 * w) :=
      (BitString.blocksEquiv (m := 2) (k := w)).symm fun i => if i = 0 then u₀ else u₁
    BitString.block z 0 = u₀ ∧
      BitString.block z 1 = u₁ ∧
      (BitString.equivFin (2 * w) z).val = α + β * 2 ^ w := by
  intro u₀ u₁ z
  have h0 : BitString.block z 0 = u₀ := by
    ext j
    change (BitString.blocksEquiv (m := 2) (k := w) z) 0 j = u₀ j
    rw [Equiv.apply_symm_apply]
    simp
  have h1 : BitString.block z 1 = u₁ := by
    ext j
    change (BitString.blocksEquiv (m := 2) (k := w) z) 1 j = u₁ j
    rw [Equiv.apply_symm_apply]
    simp
  refine ⟨h0, h1, ?_⟩
  rw [val_equivFin_two_mul z, h0, h1]
  simp [u₀, u₁]

private theorem ofBits_take_drop_eq_val_equivFin (k_rs w : ℕ) (xBits : List Bool)
    {i : ℕ} (hi : i < k_rs) :
    Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w) =
      (BitString.equivFin w
        (BitString.block (BitString.ofList (k_rs * w) xBits) ⟨i, hi⟩)).val := by
  let x := BitString.ofList (k_rs * w) xBits
  let blk := BitString.block x ⟨i, hi⟩
  have hsum :
      (BitString.equivFin w blk).val =
        ∑ j : Fin w, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val := by
    rw [BitString.val_equivFin_eq_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hblk : blk j = xBits.getD (i * w + j.val) false := by
      change BitString.ofList (k_rs * w) xBits (finProdFinEquiv (⟨i, hi⟩, j)) = _
      simp [BitString.ofList, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
    rw [hblk, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hof :
      ∀ l : List Bool,
        Turing.MultiTapeTM.ofBits l =
          ∑ j : Fin l.length, (l.getD j.val false).toNat * 2 ^ j.val := by
    intro l
    induction l with
    | nil => simp [Turing.MultiTapeTM.ofBits]
    | cons b l ih =>
      have hof_cons : Turing.MultiTapeTM.ofBits (b :: l) =
          2 * Turing.MultiTapeTM.ofBits l + b.toNat := by
        simp [Turing.MultiTapeTM.ofBits, Nat.bit_val]
      rw [hof_cons, ih, Nat.add_comm (2 * _)]
      conv_rhs => rw [List.length_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, pow_succ]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  set sl := (xBits.drop (i * w)).take w
  have hsl_len : sl.length ≤ w := List.length_take_le w (xBits.drop (i * w))
  have hcongr :
      (∑ j : Fin sl.length, (sl.getD j.val false).toNat * 2 ^ j.val) =
        ∑ j : Fin sl.length, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hjw : j.val < w := j.isLt.trans_le hsl_len
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hjw]
  have hsplit :=
    Fin.sum_univ_add (a := sl.length) (b := w - sl.length)
      (fun j : Fin (sl.length + (w - sl.length)) =>
        ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val)
  have hzero :
      (∑ j : Fin (w - sl.length),
        ((xBits.drop (i * w)).getD (sl.length + j.val) false).toNat *
          2 ^ (sl.length + j.val)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hge : (xBits.drop (i * w)).length ≤ sl.length + j.val := by
      have : sl.length = min w (xBits.drop (i * w)).length := List.length_take
      have hjw : sl.length + j.val < w := by omega
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    simp
  have hw_eq : sl.length + (w - sl.length) = w := by omega
  have hsum2 :
      (∑ j : Fin w, ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val) =
        ∑ j : Fin (sl.length + (w - sl.length)),
          ((xBits.drop (i * w)).getD j.val false).toNat * 2 ^ j.val :=
    Fintype.sum_equiv (finCongr hw_eq) _ _ (fun _ => rfl) |>.symm
  rw [hof sl, hcongr, hsum, hsum2, hsplit]
  simp only [Fin.val_castAdd, Fin.val_natAdd, hzero, add_zero]

/-- Maximum row length of a list of rows (`0` if empty). -/
def maxRowLen (Q : List (List ℕ)) : ℕ :=
  Q.foldl (fun m row => max m row.length) 0

theorem le_maxRowLen_of_mem {Q : List (List ℕ)} {row : List ℕ} (h : row ∈ Q) :
    row.length ≤ maxRowLen Q := by
  have hgen : ∀ (l : List (List ℕ)) (m : ℕ),
      (row ∈ l → row.length ≤ l.foldl (fun acc r => max acc r.length) m) ∧
        m ≤ l.foldl (fun acc r => max acc r.length) m := by
    intro l
    induction l with
    | nil =>
      intro m
      exact ⟨fun hmem => absurd hmem (List.not_mem_nil), le_rfl⟩
    | cons r rs ih =>
      intro m
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with rfl | hrs
        · exact (le_max_right m row.length).trans (ih (max m row.length)).2
        · exact (ih (max m r.length)).1 hrs
      · exact (le_max_left m r.length).trans (ih (max m r.length)).2
  exact (hgen Q 0).1 h

theorem maxRowLen_le {Q : List (List ℕ)} {W : ℕ} (h : ∀ row ∈ Q, row.length ≤ W) :
    maxRowLen Q ≤ W := by
  have hgen : ∀ (l : List (List ℕ)) (m : ℕ),
      m ≤ W → (∀ row ∈ l, row.length ≤ W) →
        l.foldl (fun acc r => max acc r.length) m ≤ W := by
    intro l
    induction l with
    | nil => intro m hm _; exact hm
    | cons r rs ih =>
      intro m hm hrows
      exact ih (max m r.length) (max_le hm (hrows r List.mem_cons_self))
        fun row hmem => hrows row (List.mem_cons_of_mem _ hmem)
  exact hgen Q 0 (Nat.zero_le W) h

private theorem row_len_le_encList_len (Q : List (List ℕ)) {row : List ℕ} (hrow : row ∈ Q) :
    row.length ≤ (encList (encList encNat) Q).length := by
  have h1 : row.length ≤ (encList encNat row).length :=
    SizedListEncoding.length_le encNat row
  have h2 : (encList encNat row).length ≤ (encList (encList encNat) Q).length :=
    SizedListEncoding.length_elem_le Q row hrow
  exact h1.trans h2

private theorem q_len_le_encList_len (Q : List (List ℕ)) :
    Q.length ≤ (encList (encList encNat) Q).length :=
  SizedListEncoding.length_le (encList encNat) Q

private theorem computableInPolyTime_maxRowLen :
    ComputableInPolyTime maxRowLen (encList (encList encNat)) encUnary := by
  have hstep : ComputableInPolyTime (fun p : ℕ × List ℕ => max p.1 p.2.length)
      (encProd encUnary (encList encNat)) encUnary := by
    have hm := fst encUnary (encList encNat)
    have hr := (length_list encNat).comp (snd encUnary (encList encNat))
    exact unary_max.comp (hm.prod hr)
  have hfold := foldl' (encA := encList encNat) (encL := encList (encList encNat))
    (encB := encUnary) (list := id) (step := fun acc row => max acc row.length)
    id' (const 0) hstep (B := fun Q => (encList (encList encNat) Q).length)
    .self (fun Q i _ => by
      simp only [encUnary_apply, List.length_replicate]
      exact maxRowLen_le fun row hrow =>
        row_len_le_encList_len Q (List.mem_of_mem_take hrow))
  exact hfold.of_enc_eq fun _ => rfl

/-! ### 2. Inner Hadamard filtering and Sudan box linear system -/

/-- Boolean inner product `y ⬝ᵥ β` in `GF(2)` over binary `encNat` words. -/
def hadamardDotWord (y β : ℕ) : Bool :=
  (y &&& β).bits.foldl xor false

theorem hadamardDotWord_eq {w y β : ℕ} (hy : y < 2 ^ w) (hβ : β < 2 ^ w) :
    hadamardDotWord y β =
      BitString.hadamardCode ((BitString.equivFin w).symm ⟨y, hy⟩)
        ((BitString.equivFin w).symm ⟨β, hβ⟩) := by
  dsimp only [hadamardDotWord]
  have hm : y &&& β < 2 ^ w := Nat.and_le_left.trans_lt hy
  rw [foldl_xor_bits_eq w (y &&& β) hm, BitString.hadamardCode_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [equivFin_symm_apply_testBit hy i, equivFin_symm_apply_testBit hβ i, Nat.testBit_and]
  rfl

theorem computableInPolyTime_hadamardDotWord :
    ComputableInPolyTime (fun p : ℕ × ℕ => hadamardDotWord p.1 p.2)
      (encProd encNat encNat) encBool := by
  have hbits : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
      (encProd encNat encNat) encBits :=
    (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp binary_and
  have hstep : ComputableInPolyTime (fun q : Bool × Bool => xor q.1 q.2)
      (encProd encBool encBool) encBool :=
    of_finite _
  have hfold := foldl' (encA := encBool) (encL := encBits) (encB := encBool)
    (list := fun p : ℕ × ℕ => (p.1 &&& p.2).bits)
    (step := fun acc bit => xor acc bit) hbits (const false) hstep
    (B := fun _ => 1) (.const 1) (fun _ _ _ => by simp [encBool_apply])
  exact hfold.of_enc_eq fun _ => rfl

/-- Agreement count of `table[α + β * Qsize]` with `hadamardDotWord y β` over `β < Qsize`. -/
def hadamardAgreeWord (Qsize α : ℕ) (table : List Bool) (y : ℕ) : ℕ :=
  (List.range Qsize).countP fun β =>
    table.getD (α + β * Qsize) false == hadamardDotWord y β

theorem hadamardAgreeWord_eq (t : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩))
    (α : TrinomialField t) (y : TrinomialField t) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    hadamardAgreeWord (2 ^ w) (TrinomialField.equivFin t α).val table
        (TrinomialField.equivFin t y).val =
      hadamardAgreeCount (g α) (TrinomialField.equivBits t y) := by
  intro w g
  have hα : (TrinomialField.equivFin t α).val < 2 ^ w := (TrinomialField.equivFin t α).isLt
  have hy : (TrinomialField.equivFin t y).val < 2 ^ w := (TrinomialField.equivFin t y).isLt
  rw [hadamardAgreeWord, hadamardAgreeCount, List.countP_eq_length_filter]
  set filt := (List.range (2 ^ w)).filter fun β =>
    table.getD ((TrinomialField.equivFin t α).val + β * 2 ^ w) false ==
      hadamardDotWord (TrinomialField.equivFin t y).val β
  have hnd : filt.Nodup := List.pairwise_lt_range.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun b _ => (BitString.equivFin w b).val)
    (fun b hb => ?_) (fun b₁ _ b₂ _ h => ?_) (fun β hβ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rw [List.mem_toFinset]
    simp only [filt, List.mem_filter, List.mem_range, beq_iff_eq]
    have hblt : (BitString.equivFin w b).val < 2 ^ w := (BitString.equivFin w b).isLt
    have hb_eq : (BitString.equivFin w).symm ⟨(BitString.equivFin w b).val, hblt⟩ = b :=
      (BitString.equivFin w).symm_apply_apply b
    have ht_eq := htable (TrinomialField.equivFin t α).val (BitString.equivFin w b).val hα hblt
    have hdot := hadamardDotWord_eq hy hblt
    refine ⟨hblt, ?_⟩
    rw [ht_eq, hdot, hb_eq]
    simpa [g, w, equivFin_symm_equivFin] using hb
  · exact (BitString.equivFin w).injective (Fin.ext h)
  · rw [List.mem_toFinset] at hβ
    simp only [filt, List.mem_filter, List.mem_range, beq_iff_eq] at hβ
    rcases hβ with ⟨hβlt, hagree⟩
    refine ⟨(BitString.equivFin w).symm ⟨β, hβlt⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht_eq := htable (TrinomialField.equivFin t α).val β hα hβlt
    have hdot := hadamardDotWord_eq hy hβlt
    rw [ht_eq] at hagree
    rw [hdot] at hagree
    simpa [g, w, equivFin_symm_equivFin] using hagree

private theorem computableInPolyTime_hadamardAgreeWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ => hadamardAgreeWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encBits) encNat) encUnary := by
  let encQ := encProd encUnary encUnary
  let encQT := encProd encQ encBits
  let encIn := encProd encQT encNat
  have hp := fst encQT encNat
  have hqt := fst encQ encBits
  have hQsize := (fst encUnary encUnary).comp (hqt.comp hp)
  have hr := range.comp hQsize
  refine (countPWithInput hr ?_).of_enc_eq fun _ => rfl
  have hin := fst encIn encUnary
  have hβ := snd encIn encUnary
  have hp' := (fst encQT encNat).comp hin
  have hy := (snd encQT encNat).comp hin
  have hQsize' := ((fst encUnary encUnary).comp hqt).comp hp'
  have hα' := ((snd encUnary encUnary).comp hqt).comp hp'
  have htbl := (snd encQ encBits).comp hp'
  have hidx := unary_add.comp (hα'.prod (unary_mul.comp (hβ.prod hQsize')))
  have hlhs := bitsGetDWithInput htbl hidx false
  have hβn := unary_to_binary.comp hβ
  have hrhs := (computableInPolyTime_hadamardDotWord.comp (hy.prod hβn)).of_enc_eq fun _ => rfl
  have hbeq : ComputableInPolyTime (fun p : Bool × Bool => p.1 == p.2)
      (encProd encBool encBool) encBool := of_finite _
  exact (hbeq.comp (hlhs.prod hrhs)).of_enc_eq fun _ => rfl

/-- Word-level Sudan candidate inner points `(α, y)` matching `rsHadamardInnerPoints`. -/
def rsHadamardInnerPointsWord (Qsize M : ℕ) (table : List Bool) : List (ℕ × ℕ) :=
  (List.range (Qsize * Qsize)).foldl (fun acc idx =>
    let α := idx / Qsize
    let y := idx % Qsize
    if (M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y then
      acc ++ [(α, y)]
    else acc) []

theorem rsHadamardInnerPointsWord_eq_flatMap (Qsize M : ℕ) (table : List Bool) :
    rsHadamardInnerPointsWord Qsize M table =
      (List.range Qsize).flatMap fun α =>
        ((List.range Qsize).filter fun y =>
          decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y)).map fun y =>
            (α, y) := by
  simpa [rsHadamardInnerPointsWord, decide_eq_true_eq] using
    foldl_range_mul_eq Qsize Qsize
      (fun α y => decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y))
      (fun α y => (α, y)) []

theorem rsHadamardInnerPointsWord_lt {Qsize M : ℕ} {table : List Bool}
    {p : ℕ × ℕ} (hp : p ∈ rsHadamardInnerPointsWord Qsize M table) :
    p.1 < Qsize ∧ p.2 < Qsize := by
  rw [rsHadamardInnerPointsWord_eq_flatMap] at hp
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hp
  rcases hp with ⟨α, hα, y, ⟨hy, _⟩, rfl⟩
  exact ⟨hα, hy⟩

theorem length_rsHadamardInnerPointsWord_le (Qsize M : ℕ) (table : List Bool) :
    (rsHadamardInnerPointsWord Qsize M table).length ≤ Qsize * Qsize := by
  rw [rsHadamardInnerPointsWord_eq_flatMap, List.length_flatMap]
  have hle : ∀ α ∈ List.range Qsize,
      (((List.range Qsize).filter fun y =>
        decide ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeWord Qsize α table y)).map
          fun y => (α, y)).length ≤ Qsize := fun α _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hsum : ∀ (l : List ℕ) (g : ℕ → ℕ), (∀ x ∈ l, g x ≤ Qsize) →
      (l.map g).sum ≤ l.length * Qsize := by
    intro l g hg
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc g a + (l.map g).sum
          ≤ Qsize + l.length * Qsize :=
            Nat.add_le_add (hg a List.mem_cons_self)
              (ih fun x hx => hg x (List.mem_cons_of_mem _ hx))
        _ = (l.length + 1) * Qsize := by rw [Nat.succ_mul, Nat.add_comm]
  simpa [List.length_range] using hsum (List.range Qsize) _ hle

theorem rsHadamardInnerPointsWord_equiv (t M : ℕ) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩)) :
    let w := 2 * 3 ^ t
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    rsHadamardInnerPointsWord (2 ^ w) M table =
      (rsHadamardInnerPoints (TrinomialField.equivBits t) (enumTrinomialField t) M g).map fun p =>
        ((TrinomialField.equivFin t p.1).val, (TrinomialField.equivFin t p.2).val) := by
  intro w g
  rw [rsHadamardInnerPointsWord_eq_flatMap]
  dsimp only [rsHadamardInnerPoints, enumTrinomialField, w]
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun α hαmem => ?_
  have hα : α < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hαmem
  rw [list_filter_map_eq, List.map_map, list_filter_map_eq, List.flatMap_map]
  refine List.flatMap_congr fun y hymem => ?_
  have hy : y < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hymem
  simp only [Function.comp_def, hα, hy, ↓reduceDIte, Equiv.apply_symm_apply]
  have hagree := hadamardAgreeWord_eq t f table htable
    ((TrinomialField.equivFin t).symm ⟨α, hα⟩)
    ((TrinomialField.equivFin t).symm ⟨y, hy⟩)
  simp only [Equiv.apply_symm_apply] at hagree
  rw [hagree]
  rfl

private theorem computableInPolyTime_rsHadamardInnerPointsWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => rsHadamardInnerPointsWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encBits)
      (encList (encProd encUnary encUnary)) := by
  let encQM := encProd encUnary encUnary
  let encIn := encProd encQM encBits
  let encB := encList (encProd encUnary encUnary)
  have hqm := fst encQM encBits
  have hQ := (fst encUnary encUnary).comp hqm
  have hlist := range.comp (unary_mul.comp (hQ.prod hQ))
  let step : ((ℕ × ℕ) × List Bool) → List (ℕ × ℕ) → ℕ → List (ℕ × ℕ) :=
    fun p acc idx =>
      let α := idx / p.1.1
      let y := idx % p.1.1
      if (p.1.2 + 1) * p.1.1 ≤ 2 * p.1.2 * hadamardAgreeWord p.1.1 α p.2 y then
        acc ++ [(α, y)]
      else acc
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List Bool) × List (ℕ × ℕ)) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd encIn encB) encUnary) encB := by
    have hq := fst (encProd encIn encB) encUnary
    have hidx := snd (encProd encIn encB) encUnary
    have hin := (fst encIn encB).comp hq
    have hacc := (snd encIn encB).comp hq
    have hqm' := (fst encQM encBits).comp hin
    have htbl' := (snd encQM encBits).comp hin
    have hQ' := (fst encUnary encUnary).comp hqm'
    have hM' := (snd encUnary encUnary).comp hqm'
    have hα := unary_div.comp (hidx.prod hQ')
    have hy := unary_mod.comp (hidx.prod hQ')
    have hlhs := unary_mul.comp ((unary_add.comp (hM'.prod (const 1))).prod hQ')
    have hagree := (computableInPolyTime_hadamardAgreeWord.comp
      ((hQ'.prod hα).prod htbl' |>.prod (unary_to_binary.comp hy))).of_enc_eq fun _ => rfl
    have hrhs := unary_mul.comp ((unary_mul.comp ((const 2).prod hM')).prod hagree)
    have hcond := unary_le.comp (hlhs.prod hrhs)
    have hsnoc := listSnocWith hacc (hα.prod hy)
    exact (ite_decide hcond hsnoc hacc).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encB)
    (encL := encList encUnary) (encP := encIn)
    (par := id) (list := fun p => List.range (p.1.1 * p.1.1))
    (init := fun _ => []) (step := step)
    id' hlist (const []) hstep
    (fun p l st =>
      st.length ≤ l.length ∧
        ∀ ab ∈ st, ab.1 < max 1 p.1.1 ∧ ab.2 < max 1 p.1.1)
    (fun _ => ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩)
    (fun p l st idx hidx_mem hinv => by
      dsimp only [step]
      obtain ⟨tl, htl⟩ := hidx_mem
      have hidx_lt : idx < p.1.1 * p.1.1 := by
        have hmem : idx ∈ List.range (p.1.1 * p.1.1) := by
          rw [← htl]; simp
        exact List.mem_range.mp hmem
      have hQpos : 0 < p.1.1 := by
        by_contra h0
        have h0' : p.1.1 = 0 := by omega
        simp [h0'] at hidx_lt
      have hαlt : idx / p.1.1 < max 1 p.1.1 := by
        rw [Nat.div_lt_iff_lt_mul hQpos]
        exact hidx_lt.trans_le (Nat.mul_le_mul_right _ (le_max_right 1 _))
      have hylt : idx % p.1.1 < max 1 p.1.1 :=
        (Nat.mod_lt idx hQpos).trans_le (le_max_right 1 _)
      split_ifs
      · refine ⟨by simp; omega, fun ab hab => ?_⟩
        rcases List.mem_append.mp hab with hst | hnew
        · exact hinv.2 ab hst
        · rw [List.mem_singleton] at hnew
          subst hnew
          exact ⟨hαlt, hylt⟩
      · exact ⟨by simp; omega, hinv.2⟩)
    (size := fun p =>
      p.1.1 * p.1.1 * (2 * (3 * (p.1.1 + 1) + 2) + 1))
    ((hQ.polyBounded.mul hQ.polyBounded).mul
      ((PolyBounded.const 2).mul
        (((PolyBounded.const 3).mul (hQ.polyBounded.add (PolyBounded.const 1))).add
          (PolyBounded.const 2))
        |>.add (PolyBounded.const 1)))
    (fun p l st hlen_l hinv => by
      have hlen_st : st.length ≤ p.1.1 * p.1.1 :=
        hinv.1.trans (hlen_l.length_le.trans (by simp))
      have hsz := length_encList_le (encProd encUnary encUnary) st
        (b := 3 * (p.1.1 + 1) + 2) fun ab hab => by
          have hab' := hinv.2 ab hab
          simp only [length_encProd, encUnary_apply, List.length_replicate]
          omega
      exact hsz.trans (Nat.mul_le_mul_right _ hlen_st))).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Rows of the Sudan box interpolation matrix on word-encoded `(α, y)` candidate points. -/
def sudanBoxRowsWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  let cols := A_X * B_Y
  (rsHadamardInnerPointsWord Qsize M table).map fun p =>
    (List.range cols).map fun col =>
      trinomialMul r_tr (gfPowWord r_tr p.1 (col % A_X)) (gfPowWord r_tr p.2 (col / A_X))

/-- Reconstruct bivariate coefficient rows (`B_Y` rows of `A_X` words) from flattened vector. -/
def bivOfBoxVecWord (A_X B_Y : ℕ) (vec : List ℕ) : List (List ℕ) :=
  (List.range B_Y).map fun b =>
    (List.range A_X).map fun a => vec.getD (b * A_X + a) 0

/-- Bivariate Sudan box interpolant computed via `kernelVecWord`. -/
def sudanBoxBivWord (r_tr Qsize M : ℕ) (table : List Bool) : List (List ℕ) :=
  let A_X := Qsize / (2 * M)
  let B_Y := 4 * M ^ 3
  bivOfBoxVecWord A_X B_Y
    (kernelVecWord r_tr (A_X * B_Y) (sudanBoxRowsWord r_tr Qsize M table))

private theorem computableInPolyTime_sudanBoxRowsWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => sudanBoxRowsWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encBits)
      (encList (encList encNat)) := by
  let encRQ := encProd encUnary encUnary
  let encRQM := encProd encRQ encUnary
  let encIn := encProd encRQM encBits
  have hrqm := fst encRQM encBits
  have htbl := snd encRQM encBits
  have hrq := (fst encRQ encUnary).comp hrqm
  have hM := (snd encRQ encUnary).comp hrqm
  have hQ := (snd encUnary encUnary).comp hrq
  have hpts := (computableInPolyTime_rsHadamardInnerPointsWord.comp
    ((hQ.prod hM).prod htbl)).of_enc_eq fun _ => rfl
  refine (mapWithInput hpts ?_).of_enc_eq fun _ => rfl
  have hin := fst encIn (encProd encUnary encUnary)
  have hrqm' := (fst encRQM encBits).comp hin
  have hrq' := (fst encRQ encUnary).comp hrqm'
  have hQ' := (snd encUnary encUnary).comp hrq'
  have hM' := (snd encRQ encUnary).comp hrqm'
  have hAX := unary_div.comp (hQ'.prod (unary_mul.comp ((const 2).prod hM')))
  have hBY := unary_mul.comp ((const 4).prod ((unary_pow 3).comp hM'))
  have hcols := range.comp (unary_mul.comp (hAX.prod hBY))
  refine (mapWithInput hcols ?_).of_enc_eq fun _ => rfl
  have houter := fst (encProd encIn (encProd encUnary encUnary)) encUnary
  have hcol := snd (encProd encIn (encProd encUnary encUnary)) encUnary
  have hin2 := (fst encIn (encProd encUnary encUnary)).comp houter
  have hpt2 := (snd encIn (encProd encUnary encUnary)).comp houter
  have hrqm2 := (fst encRQM encBits).comp hin2
  have hrq2 := (fst encRQ encUnary).comp hrqm2
  have hr2 := (fst encUnary encUnary).comp hrq2
  have hQ2 := (snd encUnary encUnary).comp hrq2
  have hM2 := (snd encRQ encUnary).comp hrqm2
  have hAX2 := unary_div.comp (hQ2.prod (unary_mul.comp ((const 2).prod hM2)))
  have hαn := unary_to_binary.comp ((fst encUnary encUnary).comp hpt2)
  have hyn := unary_to_binary.comp ((snd encUnary encUnary).comp hpt2)
  have ha := unary_mod.comp (hcol.prod hAX2)
  have hb := unary_div.comp (hcol.prod hAX2)
  have hpx := (computableInPolyTime_gfPowWord.comp ((hr2.prod hαn).prod ha)).of_enc_eq fun _ => rfl
  have hpy := (computableInPolyTime_gfPowWord.comp ((hr2.prod hyn).prod hb)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_trinomialMul.comp (hr2.prod (hpx.prod hpy))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bivOfBoxVecWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => bivOfBoxVecWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat))
      (encList (encList encNat)) := by
  let encAB := encProd encUnary encUnary
  let encIn := encProd encAB (encList encNat)
  have hBY := (snd encUnary encUnary).comp (fst encAB (encList encNat))
  refine (mapWithInput (range.comp hBY) ?_).of_enc_eq fun _ => rfl
  have hin := fst encIn encUnary
  have hAX := (fst encUnary encUnary).comp ((fst encAB (encList encNat)).comp hin)
  refine (mapWithInput (range.comp hAX) ?_).of_enc_eq fun _ => rfl
  have houter := fst (encProd encIn encUnary) encUnary
  have ha := snd (encProd encIn encUnary) encUnary
  have hin2 := (fst encIn encUnary).comp houter
  have hb := (snd encIn encUnary).comp houter
  have hAX2 := (fst encUnary encUnary).comp ((fst encAB (encList encNat)).comp hin2)
  have hvec := (snd encAB (encList encNat)).comp hin2
  have hidx := unary_add.comp ((unary_mul.comp (hb.prod hAX2)).prod ha)
  exact listGetDWithInput hvec hidx 0

private theorem computableInPolyTime_sudanBoxBivWord :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × List Bool => sudanBoxBivWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encBits)
      (encList (encList encNat)) := by
  let encRQ := encProd encUnary encUnary
  let encRQM := encProd encRQ encUnary
  have hrqm := fst encRQM encBits
  have hrq := (fst encRQ encUnary).comp hrqm
  have hr := (fst encUnary encUnary).comp hrq
  have hQ := (snd encUnary encUnary).comp hrq
  have hM := (snd encRQ encUnary).comp hrqm
  have hAX := unary_div.comp (hQ.prod (unary_mul.comp ((const 2).prod hM)))
  have hBY := unary_mul.comp ((const 4).prod ((unary_pow 3).comp hM))
  have hcols := unary_mul.comp (hAX.prod hBY)
  have hrows := computableInPolyTime_sudanBoxRowsWord
  have hvec := (computableInPolyTime_kernelVecWord.comp
    ((hr.prod hcols).prod hrows)).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_bivOfBoxVecWord.comp ((hAX.prod hBY).prod hvec)).of_enc_eq
    fun _ => rfl

/-! ### 3. Word bivariate polynomials and Roth–Ruckenstein solver -/

/-- Every word in `row` fits strictly below `2 ^ (2 * r_tr)`. -/
def RowBounded (r_tr : ℕ) (row : List ℕ) : Prop :=
  ∀ v ∈ row, v < 2 ^ (2 * r_tr)

/-- Every row of `Q` satisfies `RowBounded r_tr`. -/
def BivBounded (r_tr : ℕ) (Q : List (List ℕ)) : Prop :=
  ∀ row ∈ Q, RowBounded r_tr row

private theorem bivBounded_sudanBoxBivWord (r_tr Qsize M : ℕ) (table : List Bool) :
    BivBounded r_tr (sudanBoxBivWord r_tr Qsize M table) := by
  intro row hrow v hv
  dsimp only [sudanBoxBivWord, bivOfBoxVecWord] at hrow
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  set vec := kernelVecWord r_tr (Qsize / (2 * M) * (4 * M ^ 3))
    (sudanBoxRowsWord r_tr Qsize M table)
  by_cases hlt : b * (Qsize / (2 * M)) + a < vec.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact kernelVecWord_lt _ (List.getElem_mem hlt)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.two_pow_pos _

/-- Field element in `TrinomialField t` represented by masked `v`. -/
noncomputable def fieldOfWord (t v : ℕ) : TrinomialField t :=
  (TrinomialField.equivFin t).symm
    ⟨v &&& (2 ^ (2 * 3 ^ t) - 1),
      Nat.and_two_pow_sub_one_eq_mod v (2 * 3 ^ t) ▸ Nat.mod_lt v (Nat.two_pow_pos _)⟩

/-- Univariate polynomial in `(TrinomialField t)[X]` from word coefficients. -/
noncomputable def polyOfRowWord (t : ℕ) (row : List ℕ) : Polynomial (TrinomialField t) :=
  polyOfCoeffs (row.map (fieldOfWord t))

/-- Bivariate polynomial in `(TrinomialField t)[X][Y]` from word coefficient rows. -/
noncomputable def polyOfBivWord (t : ℕ) (Q : List (List ℕ)) :
    Polynomial (Polynomial (TrinomialField t)) :=
  polyOfCoeffs (Q.map (polyOfRowWord t))

private theorem fieldOfWord_zero (t : ℕ) : fieldOfWord t 0 = 0 := by
  apply (TrinomialField.equivFin t).injective
  apply Fin.ext
  simp [fieldOfWord, equivFin_zero_trinomial]

private theorem val_equivFin_fieldOfWord (t : ℕ) {v : ℕ} (hv : v < 2 ^ (2 * 3 ^ t)) :
    (TrinomialField.equivFin t (fieldOfWord t v)).val = v := by
  simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt hv]

private theorem fieldOfWord_eq_zero_iff (t : ℕ) {v : ℕ} (hv : v < 2 ^ (2 * 3 ^ t)) :
    fieldOfWord t v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hval := congrArg (fun x => (TrinomialField.equivFin t x).val) h
    rw [val_equivFin_fieldOfWord t hv, equivFin_zero_trinomial] at hval
    exact hval
  · rintro rfl
    exact fieldOfWord_zero t

private theorem coeff_polyOfRowWord (t : ℕ) (row : List ℕ) (i : ℕ) :
    (polyOfRowWord t row).coeff i = fieldOfWord t (row.getD i 0) := by
  rw [polyOfRowWord, coeff_polyOfCoeffs]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      fieldOfWord_zero]

private theorem coeff_polyOfBivWord (t : ℕ) (Q : List (List ℕ)) (j : ℕ) :
    (polyOfBivWord t Q).coeff j = polyOfRowWord t (Q.getD j []) := by
  rw [polyOfBivWord, coeff_polyOfCoeffs]
  by_cases hj : j < Q.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    simp [polyOfRowWord, polyOfCoeffs_nil]

private theorem polyOfRowWord_nil (t : ℕ) : polyOfRowWord t [] = 0 := by
  simp [polyOfRowWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_nil (t : ℕ) : polyOfBivWord t [] = 0 := by
  simp [polyOfBivWord, polyOfCoeffs_nil]

private theorem polyOfBivWord_cons (t : ℕ) (c : List ℕ) (cs : List (List ℕ)) :
    polyOfBivWord t (c :: cs) =
      Polynomial.C (polyOfRowWord t c) + Polynomial.X * polyOfBivWord t cs := by
  rw [polyOfBivWord, List.map_cons, polyOfCoeffs_cons]
  rfl

private theorem poly_eq_of_coeff_eq {R : Type*} [Semiring R] {p q : Polynomial R}
    (h : ∀ i, p.coeff i = q.coeff i) : p = q := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  congr 1
  exact Finsupp.ext h

private theorem natDegree_polyOfBivWord_le (t : ℕ) (Q : List (List ℕ)) :
    (polyOfBivWord t Q).natDegree ≤ Q.length := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  rw [coeff_polyOfBivWord, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
    Option.getD_none, polyOfRowWord_nil]

private theorem evalPolyGFWord_polyOfRowWord (t : ℕ) {row : List ℕ} (hrow : RowBounded (3 ^ t) row)
    (α : TrinomialField t) :
    evalPolyGFWord (3 ^ t) row (TrinomialField.equivFin t α).val =
      (TrinomialField.equivFin t ((polyOfRowWord t row).eval α)).val := by
  have hmap :
      (row.map (fieldOfWord t)).map (fun c => (TrinomialField.equivFin t c).val) = row := by
    rw [List.map_map]
    exact (List.map_congr_left fun v hv => val_equivFin_fieldOfWord t (hrow v hv)).trans
      (List.map_id _)
  have hev := evalPolyGFWord_equivFin t (row.map (fieldOfWord t)) α
  rw [hmap] at hev
  exact hev

/-- Check whether every masked entry in a row is zero. -/
def rowIsZeroWord (r_tr : ℕ) (row : List ℕ) : Bool :=
  row.all fun v => (v &&& (2 ^ (2 * r_tr) - 1)) == 0

/-- Check whether every masked entry in a bivariate coefficient table is zero. -/
def bivIsZeroWord (r_tr : ℕ) (Q : List (List ℕ)) : Bool :=
  Q.all (rowIsZeroWord r_tr)

private theorem polyOfRowWord_eq_zero_iff (t : ℕ) {row : List ℕ} (hrow : RowBounded (3 ^ t) row) :
    polyOfRowWord t row = 0 ↔ rowIsZeroWord (3 ^ t) row = true := by
  rw [rowIsZeroWord, List.all_eq_true]
  constructor
  · intro h v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hi' := congrArg (fun p : Polynomial (TrinomialField t) => p.coeff i) h
    rw [coeff_polyOfRowWord, List.getD_eq_getElem _ _ hi, Polynomial.coeff_zero] at hi'
    have h0 := (fieldOfWord_eq_zero_iff t (hrow _ (List.getElem_mem hi))).mp hi'
    rw [beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (hrow _ (List.getElem_mem hi)), h0]
  · intro h
    refine poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_polyOfRowWord, Polynomial.coeff_zero]
    by_cases hi : i < row.length
    · rw [List.getD_eq_getElem _ _ hi]
      have h0 := beq_iff_eq.mp (h row[i] (List.getElem_mem hi))
      rw [Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (hrow _ (List.getElem_mem hi))] at h0
      exact (fieldOfWord_eq_zero_iff t (hrow _ (List.getElem_mem hi))).mpr h0
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        fieldOfWord_zero]

private theorem polyOfBivWord_eq_zero_iff (t : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) :
    polyOfBivWord t Q = 0 ↔ bivIsZeroWord (3 ^ t) Q = true := by
  rw [bivIsZeroWord, List.all_eq_true]
  constructor
  · intro h row hrow
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hj' := congrArg (fun p : Polynomial (Polynomial (TrinomialField t)) => p.coeff j) h
    rw [coeff_polyOfBivWord, List.getD_eq_getElem _ _ hj, Polynomial.coeff_zero] at hj'
    exact (polyOfRowWord_eq_zero_iff t (hQ _ (List.getElem_mem hj))).mp hj'
  · intro h
    refine poly_eq_of_coeff_eq fun j => ?_
    rw [coeff_polyOfBivWord, Polynomial.coeff_zero]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (polyOfRowWord_eq_zero_iff t (hQ _ (List.getElem_mem hj))).mpr
        (h Q[j] (List.getElem_mem hj))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        polyOfRowWord_nil]

private theorem computableInPolyTime_rowIsZeroWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ => rowIsZeroWord p.1 p.2)
      (encProd encUnary (encList encNat)) encBool := by
  have hr := fst encUnary (encList encNat)
  have hrow := snd encUnary (encList encNat)
  refine (allWith (encA := encNat) (encP := encUnary) (test := fun q : ℕ × ℕ =>
      (q.2 &&& (2 ^ (2 * q.1) - 1)) == 0) ?_ hr hrow).of_enc_eq fun _ => rfl
  have hr' := fst encUnary encNat
  have hv := snd encUnary encNat
  have hm := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr'))) (const 1)
  have hmask := binary_and' hv hm
  exact (decide_eq' hmask (const 0)).of_enc_eq fun p => congrArg encBool (by
    dsimp only [Function.comp_apply]
    exact Bool.eq_iff_iff.mpr (by rw [beq_iff_eq, decide_eq_true_eq]))

private theorem computableInPolyTime_bivIsZeroWord :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => bivIsZeroWord p.1 p.2)
      (encProd encUnary (encList (encList encNat))) encBool := by
  have hr := fst encUnary (encList (encList encNat))
  have hQ := snd encUnary (encList (encList encNat))
  exact (allWith computableInPolyTime_rowIsZeroWord hr hQ).of_enc_eq fun _ => rfl

/-- Evaluate `Q(0, Y)` by taking the `X^0` entry of each row. -/
def evalZeroPolyWord (Q : List (List ℕ)) : List ℕ :=
  Q.map fun row => row.getD 0 0

private theorem rowBounded_evalZeroPolyWord {r_tr : ℕ} {Q : List (List ℕ)}
    (hQ : BivBounded r_tr Q) : RowBounded r_tr (evalZeroPolyWord Q) := by
  intro v hv
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
  cases row with
  | nil => exact Nat.two_pow_pos _
  | cons a _ => exact hQ _ hrow a List.mem_cons_self

private theorem evalZeroPolyWord_equiv (t : ℕ) (Q : List (List ℕ)) :
    polyOfRowWord t (evalZeroPolyWord Q) = evalZeroPoly (polyOfBivWord t Q) := by
  refine poly_eq_of_coeff_eq fun j => ?_
  rw [coeff_evalZeroPoly, coeff_polyOfRowWord, coeff_polyOfBivWord, coeff_polyOfRowWord,
    evalZeroPolyWord]
  by_cases hj : j < Q.length
  · rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getD_eq_getElem _ _ hj, List.getElem_map]
  · have hQj : Q.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      hQj, List.getD_nil]

private theorem computableInPolyTime_evalZeroPolyWord :
    ComputableInPolyTime evalZeroPolyWord (encList (encList encNat)) (encList encNat) := by
  refine (mapWithInput id' ?_).of_enc_eq fun _ => rfl
  exact listGetDWithInput (snd (encList (encList encNat)) (encList encNat)) (const 0) 0

/-- Largest common power `X^k` dividing every row of `Q` (`0` if all rows vanish). -/
def xValWord (r_tr : ℕ) (Q : List (List ℕ)) : ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  let W := maxRowLen Q
  ((List.range W).filter fun i =>
    decide (Q.any fun row => (row.getD i 0 &&& m) != 0)).headD 0

private theorem xValWord_eq_foldl (r_tr : ℕ) (Q : List (List ℕ)) :
    xValWord r_tr Q =
      let m := 2 ^ (2 * r_tr) - 1
      let W := maxRowLen Q
      let res := (List.range W).foldl
        (fun acc i => if acc == W && Q.any fun row => (row.getD i 0 &&& m) != 0 then i else acc) W
      if res == W then 0 else res := by
  dsimp only [xValWord]
  set m := 2 ^ (2 * r_tr) - 1
  set W := maxRowLen Q
  set p : ℕ → Bool := fun i => decide (Q.any fun row => (row.getD i 0 &&& m) != 0)
  have hstay : ∀ (ls : List ℕ) (a0 : ℕ), a0 < W →
      ls.foldl (fun acc i => if acc == W && p i then i else acc) a0 = a0 := by
    intro ls a0 ha0
    induction ls with
    | nil => rfl
    | cons x xs ih =>
      have hne : (a0 == W) = false := beq_false_of_ne ha0.ne
      simp only [List.foldl_cons, hne, Bool.false_and, Bool.false_eq_true, ite_false]
      exact ih
  have hgen : ∀ (l : List ℕ),
      (∀ i ∈ l, i < W) →
      let r := l.foldl (fun acc i => if acc == W && p i then i else acc) W
      (r = W → l.filter p = []) ∧
        (r ≠ W → (l.filter p).headD 0 = r) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons a l ih =>
      intro hl
      have haW : a < W := hl a List.mem_cons_self
      have hl' : ∀ i ∈ l, i < W := fun i hi => hl i (List.mem_cons_of_mem _ hi)
      simp only [List.foldl_cons, beq_self_eq_true, Bool.true_and, List.filter_cons]
      cases hpa : p a
      · simp only [Bool.false_eq_true, ite_false]
        exact ih hl'
      · simp only [ite_true, hstay l a haW]
        exact ⟨fun h => absurd h haW.ne, fun _ => List.headD_cons⟩
  have hspec := hgen (List.range W) (fun i hi => List.mem_range.mp hi)
  dsimp only at hspec
  set res := (List.range W).foldl (fun acc i => if acc == W && p i then i else acc) W
  change ((List.range W).filter p).headD 0 = if (res == W) = true then 0 else res
  by_cases hres : res = W
  · have hbeq : (res == W) = true := beq_iff_eq.mpr hres
    rw [ite_eq_left hbeq, hspec.1 hres]
    rfl
  · have hbeq : (res == W) ≠ true := fun hc => hres (beq_iff_eq.mp hc)
    rw [ite_eq_right hbeq, hspec.2 hres]

private theorem computableInPolyTime_xValWord :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => xValWord p.1 p.2)
      (encProd encUnary (encList (encList encNat))) encUnary := by
  let encIn := encProd encUnary (encList (encList encNat))
  let encP := encProd encIn encUnary
  have hQ := snd encUnary (encList (encList encNat))
  have hW : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => maxRowLen p.2) encIn encUnary :=
    computableInPolyTime_maxRowLen.comp hQ
  have hpar := id'.prod hW
  have hlist := range.comp hW
  let step : ((ℕ × List (List ℕ)) × ℕ) → ℕ → ℕ → ℕ :=
    fun pw acc i =>
      if acc == pw.2 && pw.1.2.any fun row => (row.getD i 0 &&& (2 ^ (2 * pw.1.1) - 1)) != 0 then
        i
      else acc
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd encP encUnary) encUnary) encUnary := by
    have hq := fst (encProd encP encUnary) encUnary
    have hi := snd (encProd encP encUnary) encUnary
    have hpw := (fst encP encUnary).comp hq
    have hacc := (snd encP encUnary).comp hq
    have hin' := (fst encIn encUnary).comp hpw
    have hW' := (snd encIn encUnary).comp hpw
    have hQ' := (snd encUnary (encList (encList encNat))).comp hin'
    have heqW := unary_beq hacc hW'
    have hany : ComputableInPolyTime
        (fun q : (((ℕ × List (List ℕ)) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.2.any fun row => (row.getD q.2 0 &&& (2 ^ (2 * q.1.1.1.1) - 1)) != 0)
        (encProd (encProd encP encUnary) encUnary) encBool := by
      refine anyWithInput hQ' ?_
      have houter := fst (encProd (encProd encP encUnary) encUnary) (encList encNat)
      have hrow := snd (encProd (encProd encP encUnary) encUnary) (encList encNat)
      have hi2 := (snd (encProd encP encUnary) encUnary).comp houter
      have hq2 := (fst (encProd encP encUnary) encUnary).comp houter
      have hpw2 := (fst encP encUnary).comp hq2
      have hin2 := (fst encIn encUnary).comp hpw2
      have hr2 := (fst encUnary (encList (encList encNat))).comp hin2
      have hm2 := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr2))) (const 1)
      have hval := binary_and' (listGetDWithInput hrow hi2 0) hm2
      have hzero := decide_eq' hval (const 0)
      exact (bool_not.comp hzero).of_enc_eq fun _ => rfl
    have handb : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
        (encProd encBool encBool) encBool := of_finite _
    have hand := (handb.comp (heqW.prod hany)).of_enc_eq fun _ => rfl
    exact (ite_decide hand hi hacc).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encUnary)
    (encL := encList encUnary) (encP := encP) hpar hlist hW (step := step) hstep
    (fun p _ st => st ≤ maxRowLen p.2)
    (fun _ => le_rfl)
    (fun p l st i hi_mem hst => by
      dsimp only [step]
      obtain ⟨tl, htl⟩ := hi_mem
      have hilt : i < maxRowLen p.2 := by
        have hmem : i ∈ List.range (maxRowLen p.2) := by
          change i ∈ (List.range ∘ fun q : ℕ × List (List ℕ) => maxRowLen q.2) p
          rw [← htl]
          simp
        exact List.mem_range.mp hmem
      split_ifs
      · exact hilt.le
      · exact hst)
    (size := fun p => maxRowLen p.2)
    hW.polyBounded
    (fun p _ st _ hst => by simpa [encUnary_apply, List.length_replicate] using hst)).1
  have hres := ite_decide (unary_beq hfold hW) (const 0) hfold
  exact hres.of_enc_eq fun p => congrArg encUnary (by
    rw [xValWord_eq_foldl p.1 p.2]
    dsimp only [step, Function.comp_apply]
    set lhs := (List.range (maxRowLen p.2)).foldl (fun acc i =>
      if acc == maxRowLen p.2 &&
          p.2.any fun row => (row.getD i 0 &&& (2 ^ (2 * p.1) - 1)) != 0 then i
      else acc) (maxRowLen p.2)
    by_cases h : lhs = maxRowLen p.2
    · have hb : (lhs == maxRowLen p.2) = true := beq_iff_eq.mpr h
      rw [ite_eq_left hb, ite_eq_left h]
    · have hb : (lhs == maxRowLen p.2) ≠ true := fun hc => h (beq_iff_eq.mp hc)
      rw [ite_eq_right hb, ite_eq_right h])

/-- Divide `Q(X, Y)` by `X^(xValWord r_tr Q)` (`[]` if `Q = 0`). -/
def stripXWord (r_tr : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  if bivIsZeroWord r_tr Q then []
  else
    let k := xValWord r_tr Q
    Q.map fun row => row.drop k

private theorem bivBounded_stripXWord {r_tr : ℕ} {Q : List (List ℕ)} (hQ : BivBounded r_tr Q) :
    BivBounded r_tr (stripXWord r_tr Q) := by
  dsimp only [stripXWord]
  split_ifs
  · intro _ h; exact absurd h List.not_mem_nil
  · intro row hrow v hv
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact hQ row' hrow' v (List.mem_of_mem_drop hv)

private theorem length_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    (stripXWord r_tr Q).length ≤ Q.length := by
  dsimp only [stripXWord]
  split_ifs <;> simp

private theorem maxRowLen_stripXWord_le (r_tr : ℕ) (Q : List (List ℕ)) :
    maxRowLen (stripXWord r_tr Q) ≤ maxRowLen Q := by
  dsimp only [stripXWord]
  split_ifs
  · simp [maxRowLen]
  · refine maxRowLen_le fun row hrow => ?_
    obtain ⟨row', hrow', rfl⟩ := List.mem_map.mp hrow
    exact (List.length_drop).trans_le ((Nat.sub_le _ _).trans (le_maxRowLen_of_mem hrow'))

private theorem coeff_coeff_stripX_eq {F : Type*} [Field F] (Q : Polynomial (Polynomial F))
    (j i : ℕ) :
    ((stripX Q).coeff j).coeff i = (Q.coeff j).coeff (i + xVal Q) := by
  have h := congrArg (fun R : Polynomial (Polynomial F) => (R.coeff j).coeff (i + xVal Q))
    (C_X_pow_mul_stripX Q)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left _ _),
    Nat.add_sub_cancel] at h
  exact h

private theorem coeff_coeff_eq_zero_of_lt_xVal_eq {F : Type*} [Field F]
    (Q : Polynomial (Polynomial F)) (j : ℕ) {i : ℕ} (hi : i < xVal Q) :
    (Q.coeff j).coeff i = 0 := by
  have h := congrArg (fun R : Polynomial (Polynomial F) => (R.coeff j).coeff i)
    (C_X_pow_mul_stripX Q)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)] at h
  exact h.symm

private theorem xValWord_eq_xVal (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (hne : bivIsZeroWord (3 ^ t) Q = false) :
    xValWord (3 ^ t) Q = xVal (polyOfBivWord t Q) := by
  have hQne : polyOfBivWord t Q ≠ 0 := by
    intro h0
    have htrue := (polyOfBivWord_eq_zero_iff t hQ).mp h0
    rw [htrue] at hne
    exact Bool.false_ne_true hne.symm
  let m := 2 ^ (2 * 3 ^ t) - 1
  let W := maxRowLen Q
  have hex : ∃ i < W, (Q.any fun row => (row.getD i 0 &&& m) != 0) = true := by
    by_contra hnone
    push Not at hnone
    have hzero : bivIsZeroWord (3 ^ t) Q = true := by
      rw [bivIsZeroWord, List.all_eq_true]
      intro row hrow
      rw [rowIsZeroWord, List.all_eq_true]
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
      have hiW : i < W := hi.trans_le (le_maxRowLen_of_mem hrow)
      have hfalse : ¬ (Q.any fun r => (r.getD i 0 &&& m) != 0) = true := hnone i hiW
      have hrow_f : ((row.getD i 0 &&& m) != 0) = false := by
        by_contra hne_b
        apply hfalse
        rw [List.any_eq_true]
        exact ⟨row, hrow, by simpa using hne_b⟩
      rw [List.getD_eq_getElem _ _ hi] at hrow_f
      have h0 : (row[i] &&& m) = 0 := by simpa using hrow_f
      exact beq_iff_eq.mpr h0
    rw [hzero] at hne
    exact Bool.false_ne_true hne.symm
  let k0 := Nat.find hex
  have hk0_spec : k0 < W ∧ (Q.any fun row => (row.getD k0 0 &&& m) != 0) = true :=
    Nat.find_spec hex
  have hk0_min : ∀ i < k0, decide (Q.any fun row => (row.getD i 0 &&& m) != 0) = false := by
    intro i hi
    rw [decide_eq_false_iff_not]
    intro htrue
    exact Nat.find_min hex hi ⟨hi.trans hk0_spec.1, htrue⟩
  have hhead : xValWord (3 ^ t) Q = k0 :=
    headD_filter_range_eq (fun i => decide (Q.any fun row => (row.getD i 0 &&& m) != 0))
      k0 hk0_spec.1 (decide_eq_true hk0_spec.2) hk0_min
  rw [hhead]
  have hcoeff_iff : ∀ j i, ((polyOfBivWord t Q).coeff j).coeff i = 0 ↔
      ¬(j < Q.length ∧ i < (Q.getD j []).length ∧ ((Q.getD j []).getD i 0 &&& m) ≠ 0) := by
    intro j i
    rw [coeff_polyOfBivWord, coeff_polyOfRowWord]
    by_cases hj : j < Q.length
    · rw [List.getD_eq_getElem _ _ hj]
      by_cases hi : i < Q[j].length
      · rw [List.getD_eq_getElem _ _ hi]
        have hbd : Q[j][i] < 2 ^ (2 * 3 ^ t) :=
          hQ Q[j] (List.getElem_mem hj) Q[j][i] (List.getElem_mem hi)
        rw [fieldOfWord_eq_zero_iff t hbd, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hbd]
        simp [hj, hi]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          fieldOfWord_zero]
        simp [hj, hi]
    · have hQj : Q.getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hQj, List.getD_nil, fieldOfWord_zero]
      simp [hj]
  obtain ⟨row, hrow, hnz⟩ := List.any_eq_true.mp hk0_spec.2
  obtain ⟨j0, hj0, rfl⟩ := List.mem_iff_getElem.mp hrow
  have hlt_k0 : k0 < Q[j0].length := by
    by_contra hge
    have hget : Q[j0].getD k0 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [hget] at hnz
    simp at hnz
  have hne0 : ((polyOfBivWord t Q).coeff j0).coeff k0 ≠ 0 := by
    intro hc0
    have hnot := (hcoeff_iff j0 k0).mp hc0
    apply hnot
    refine ⟨hj0, by rwa [List.getD_eq_getElem _ _ hj0], ?_⟩
    rw [List.getD_eq_getElem _ _ hj0]
    simpa [m] using hnz
  have hstrip_ne : evalZeroPoly (stripX (polyOfBivWord t Q)) ≠ 0 :=
    evalZeroPoly_stripX_ne_zero hQne
  have hx_lt_k0 : ¬ xVal (polyOfBivWord t Q) < k0 := by
    intro hx
    have hex_j : ∃ j1, (evalZeroPoly (stripX (polyOfBivWord t Q))).coeff j1 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hstrip_ne (poly_eq_of_coeff_eq fun j1 => by simpa using hall j1)
    obtain ⟨j1, hj1⟩ := hex_j
    rw [coeff_evalZeroPoly, coeff_coeff_stripX_eq, zero_add] at hj1
    have hnot := mt (hcoeff_iff j1 (xVal (polyOfBivWord t Q))).mpr hj1
    push Not at hnot
    obtain ⟨hj1_len, _, hx_nz⟩ := hnot
    have hfalse := hk0_min (xVal (polyOfBivWord t Q)) hx
    rw [decide_eq_false_iff_not] at hfalse
    apply hfalse
    rw [List.any_eq_true]
    refine ⟨Q[j1], List.getElem_mem hj1_len, ?_⟩
    rw [← List.getD_eq_getElem _ _ hj1_len]
    simpa [m] using hx_nz
  have hk0_lt_x : ¬ k0 < xVal (polyOfBivWord t Q) := by
    intro hx
    exact hne0 (coeff_coeff_eq_zero_of_lt_xVal_eq (polyOfBivWord t Q) j0 hx)
  omega

private theorem stripXWord_equiv (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q) :
    polyOfBivWord t (stripXWord (3 ^ t) Q) = stripX (polyOfBivWord t Q) := by
  dsimp only [stripXWord]
  by_cases hz : bivIsZeroWord (3 ^ t) Q = true
  · simp only [hz, ite_true, polyOfBivWord_nil]
    have hQ0 : polyOfBivWord t Q = 0 := (polyOfBivWord_eq_zero_iff t hQ).mpr hz
    rw [hQ0]
    refine poly_eq_of_coeff_eq fun j => poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_coeff_stripX_eq]
    simp
  · have hfalse : bivIsZeroWord (3 ^ t) Q = false := Bool.eq_false_iff.mpr hz
    simp only [hfalse, Bool.false_eq_true, ite_false]
    have hx := xValWord_eq_xVal t hQ hfalse
    refine poly_eq_of_coeff_eq fun j => poly_eq_of_coeff_eq fun i => ?_
    rw [coeff_coeff_stripX_eq, ← hx, coeff_polyOfBivWord, coeff_polyOfBivWord,
      coeff_polyOfRowWord, coeff_polyOfRowWord]
    set k := xValWord (3 ^ t) Q
    by_cases hj : j < Q.length
    · have hQj : (Q.map fun row => row.drop k).getD j [] = Q[j].drop k := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
      have hQjv : Q.getD j [] = Q[j] := List.getD_eq_getElem _ _ hj
      rw [hQj, hQjv]
      congr 1
      by_cases hi : i < Q[j].length - k
      · rw [List.getD_eq_getElem _ _ (by simp only [List.length_drop]; exact hi), List.getElem_drop,
          List.getD_eq_getElem _ _ (by omega)]
        congr 1
        exact (Nat.add_comm i k).symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
          Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
          Option.getD_none]
    · have hQj : (Q.map fun row => row.drop k).getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj),
          Option.getD_none]
      have hQjv : Q.getD j [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hQj, hQjv, List.getD_nil, List.getD_nil]

private theorem computableInPolyTime_stripXWord :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => stripXWord p.1 p.2)
      (encProd encUnary (encList (encList encNat))) (encList (encList encNat)) := by
  let encIn := encProd encUnary (encList (encList encNat))
  have hQ := snd encUnary (encList (encList encNat))
  have hz := computableInPolyTime_bivIsZeroWord
  have hk := computableInPolyTime_xValWord
  have hmap : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => p.2.map fun row => row.drop (xValWord p.1 p.2))
      encIn (encList (encList encNat)) := by
    refine mapWithInput hQ ?_
    have hp := fst encIn (encList encNat)
    have hrow := snd encIn (encList encNat)
    exact listDropWithInput hrow (hk.comp hp)
  exact (ite_decide hz (const []) hmap).of_enc_eq fun _ => rfl

/-- Mask every element of a row to `2 * r_tr` bits. -/
def maskRowWord (r_tr : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => v &&& (2 ^ (2 * r_tr) - 1)

/-- Add two masked polynomial coefficient rows over `TrinomialField`. -/
def addRowWord (r_tr : ℕ) (u v : List ℕ) : List ℕ :=
  let m := 2 ^ (2 * r_tr) - 1
  (List.range (max u.length v.length)).map fun i =>
    gfAddWord (u.getD i 0 &&& m) (v.getD i 0 &&& m)

/-- Multiply a polynomial row by scalar `α : TrinomialField`. -/
def scaleRowWord (r_tr α : ℕ) (row : List ℕ) : List ℕ :=
  row.map fun v => trinomialMul r_tr α v

/-- Horner step for `shiftY`: computes `c(X) + (β + X * Y) * R(X, Y)`. -/
def shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) : List (List ℕ) :=
  addRowWord r_tr c (scaleRowWord r_tr β (R.getD 0 [])) ::
    (List.range R.length).map fun j =>
      addRowWord r_tr (scaleRowWord r_tr β (R.getD (j + 1) []))
        (0 :: maskRowWord r_tr (R.getD j []))

/-- Word implementation of `RothRuckenstein.shiftY`. -/
def shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) : List (List ℕ) :=
  Q.reverse.foldl (fun R c => shiftYStepWord r_tr β c R) []

private theorem length_addRowWord (r_tr : ℕ) (u v : List ℕ) :
    (addRowWord r_tr u v).length = max u.length v.length := by
  simp [addRowWord]

private theorem rowBounded_addRowWord (r_tr : ℕ) (u v : List ℕ) :
    RowBounded r_tr (addRowWord r_tr u v) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  have hmask (w : ℕ) : w &&& (2 ^ (2 * r_tr) - 1) < 2 ^ (2 * r_tr) :=
    Nat.and_two_pow_sub_one_eq_mod w (2 * r_tr) ▸ Nat.mod_lt w (Nat.two_pow_pos _)
  exact Nat.xor_lt_two_pow (hmask _) (hmask _)

private theorem bivBounded_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    BivBounded r_tr (shiftYStepWord r_tr β c R) := by
  intro row hrow
  rcases List.mem_cons.mp hrow with rfl | htail
  · exact rowBounded_addRowWord _ _ _
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htail
    exact rowBounded_addRowWord _ _ _

private theorem bivBounded_shiftYWord (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    BivBounded r_tr (shiftYWord r_tr Q β) := by
  dsimp only [shiftYWord]
  cases hrev : Q.reverse with
  | nil =>
    intro _ h; exact absurd h List.not_mem_nil
  | cons c cs =>
    have hlast : ∀ (l R : List (List ℕ)), BivBounded r_tr R →
        BivBounded r_tr (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) := by
      intro l
      induction l with
      | nil => intro R hR; exact hR
      | cons x xs ih =>
        intro R _
        exact ih _ (bivBounded_shiftYStepWord _ _ _ _)
    rw [List.foldl_cons]
    exact hlast cs _ (bivBounded_shiftYStepWord _ _ _ _)

private theorem length_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    (shiftYStepWord r_tr β c R).length = R.length + 1 := by
  simp [shiftYStepWord]

private theorem maxRowLen_shiftYStepWord (r_tr β : ℕ) (c : List ℕ) (R : List (List ℕ)) :
    maxRowLen (shiftYStepWord r_tr β c R) ≤ max c.length (maxRowLen R + 1) := by
  refine maxRowLen_le fun row hrow => ?_
  rcases List.mem_cons.mp hrow with rfl | htail
  · rw [length_addRowWord, scaleRowWord, List.length_map]
    refine max_le (le_max_left _ _) ?_
    by_cases hR : R.length = 0
    · have hnil : R = [] := List.eq_nil_iff_length_eq_zero.mpr hR
      simp [hnil]
    · have hmem : R.getD 0 [] ∈ R := by
        rw [List.getD_eq_getElem _ _ (Nat.pos_of_ne_zero hR)]
        exact List.getElem_mem _
      exact (le_maxRowLen_of_mem hmem).trans ((Nat.le_succ _).trans (le_max_right _ _))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp htail
    have hj_lt : j < R.length := List.mem_range.mp hj
    rw [length_addRowWord, scaleRowWord, List.length_map, List.length_cons, maskRowWord,
      List.length_map]
    have hj_mem : R.getD j [] ∈ R := by
      rw [List.getD_eq_getElem _ _ hj_lt]
      exact List.getElem_mem hj_lt
    have hj1_le : (R.getD (j + 1) []).length ≤ maxRowLen R := by
      by_cases hj1 : j + 1 < R.length
      · rw [List.getD_eq_getElem _ _ hj1]
        exact le_maxRowLen_of_mem (List.getElem_mem hj1)
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
        simp
    refine max_le (hj1_le.trans ((Nat.le_succ _).trans (le_max_right _ _))) ?_
    exact (Nat.add_le_add_right (le_maxRowLen_of_mem hj_mem) 1).trans (le_max_right _ _)

private theorem shiftYWord_bounds (r_tr : ℕ) (Q : List (List ℕ)) (β : ℕ) :
    (shiftYWord r_tr Q β).length = Q.length ∧
      maxRowLen (shiftYWord r_tr Q β) ≤ maxRowLen Q + Q.length := by
  dsimp only [shiftYWord]
  have hgen : ∀ (l R : List (List ℕ)),
      (∀ c ∈ l, c.length ≤ maxRowLen Q) →
      (l.foldl (fun R c => shiftYStepWord r_tr β c R) R).length = R.length + l.length ∧
        maxRowLen (l.foldl (fun R c => shiftYStepWord r_tr β c R) R) ≤
          max (maxRowLen Q) (maxRowLen R) + l.length := by
    intro l
    induction l with
    | nil =>
      intro R _
      simp
    | cons c cs ih =>
      intro R hc
      rw [List.foldl_cons, List.length_cons]
      have hc0 := hc c List.mem_cons_self
      have hsub := ih (shiftYStepWord r_tr β c R) fun x hx => hc x (List.mem_cons_of_mem _ hx)
      rw [length_shiftYStepWord] at hsub
      refine ⟨by omega, hsub.2.trans ?_⟩
      have hstep := maxRowLen_shiftYStepWord r_tr β c R
      have hc0_le : c.length ≤ max (maxRowLen Q) (maxRowLen R) + 1 :=
        hc0.trans ((le_max_left _ (maxRowLen R)).trans (Nat.le_succ _))
      have hr_le : maxRowLen R + 1 ≤ max (maxRowLen Q) (maxRowLen R) + 1 :=
        Nat.add_le_add_right (le_max_right (maxRowLen Q) (maxRowLen R)) 1
      have hmax : max (maxRowLen Q) (maxRowLen (shiftYStepWord r_tr β c R)) ≤
          max (maxRowLen Q) (maxRowLen R) + 1 :=
        max_le ((le_max_left _ (maxRowLen R)).trans (Nat.le_succ _))
          (hstep.trans (max_le hc0_le hr_le))
      omega
  have hres := hgen Q.reverse [] fun c hc => le_maxRowLen_of_mem (List.mem_reverse.mp hc)
  simpa [maxRowLen] using hres

private theorem polyOfRowWord_maskRow (t : ℕ) (row : List ℕ) :
    polyOfRowWord t (maskRowWord (3 ^ t) row) = polyOfRowWord t row := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [coeff_polyOfRowWord, coeff_polyOfRowWord, maskRowWord]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem polyOfRowWord_addRow (t : ℕ) (u v : List ℕ) :
    polyOfRowWord t (addRowWord (3 ^ t) u v) = polyOfRowWord t u + polyOfRowWord t v := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [Polynomial.coeff_add, coeff_polyOfRowWord, coeff_polyOfRowWord, coeff_polyOfRowWord,
    addRowWord]
  have hmask_lt (x : ℕ) : x &&& (2 ^ (2 * 3 ^ t) - 1) < 2 ^ (2 * 3 ^ t) :=
    Nat.and_two_pow_sub_one_eq_mod x (2 * 3 ^ t) ▸ Nat.mod_lt x (Nat.two_pow_pos _)
  have hfield_mask (x : ℕ) : fieldOfWord t (x &&& (2 ^ (2 * 3 ^ t) - 1)) = fieldOfWord t x := by
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    simp only [fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  by_cases hi : i < max u.length v.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [TrinomialField.val_equivFin_add, gfAddWord,
      val_equivFin_fieldOfWord t (Nat.xor_lt_two_pow (hmask_lt _) (hmask_lt _)),
      ← hfield_mask (u.getD i 0), ← hfield_mask (v.getD i 0),
      val_equivFin_fieldOfWord t (hmask_lt _), val_equivFin_fieldOfWord t (hmask_lt _)]
  · have hgu : u.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hgv : v.getD i 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      hgu, hgv, fieldOfWord_zero, add_zero]

private theorem polyOfRowWord_scaleRow (t : ℕ) (β : TrinomialField t) (row : List ℕ) :
    polyOfRowWord t (scaleRowWord (3 ^ t) (TrinomialField.equivFin t β).val row) =
      Polynomial.C β * polyOfRowWord t row := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [Polynomial.coeff_C_mul, coeff_polyOfRowWord, coeff_polyOfRowWord, scaleRowWord]
  by_cases hi : i < row.length
  · rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getD_eq_getElem _ _ hi]
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [val_equivFin_fieldOfWord t (trinomialMul_lt _ _ _)]
    have hfield : trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val row[i] =
        trinomialMul (3 ^ t) (TrinomialField.equivFin t β).val
          (TrinomialField.equivFin t (fieldOfWord t row[i])).val := by
      simp only [trinomialMul, fieldOfWord, Equiv.apply_symm_apply, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod]
    rw [hfield, trinomialMul_equivFin]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
      fieldOfWord_zero, mul_zero]

private theorem polyOfBivWord_shiftYStep (t : ℕ) (β : TrinomialField t)
    (c : List ℕ) (R : List (List ℕ)) :
    polyOfBivWord t (shiftYStepWord (3 ^ t) (TrinomialField.equivFin t β).val c R) =
      Polynomial.C (polyOfRowWord t c) +
        (Polynomial.C (Polynomial.C β) + Polynomial.C Polynomial.X * Polynomial.X) *
          polyOfBivWord t R := by
  refine poly_eq_of_coeff_eq fun k => ?_
  rw [coeff_polyOfBivWord, shiftYStepWord, Polynomial.coeff_add, add_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul]
  have hmulX :
      ((Polynomial.C Polynomial.X * Polynomial.X) * polyOfBivWord t R).coeff k =
        if 0 < k then Polynomial.X * (polyOfBivWord t R).coeff (k - 1) else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul]
  rw [hmulX]
  cases k with
  | zero =>
    simp only [List.getD_cons_zero, Polynomial.coeff_C_zero, lt_self_iff_false, ite_false,
      add_zero]
    rw [polyOfRowWord_addRow, polyOfRowWord_scaleRow, coeff_polyOfBivWord]
  | succ k =>
    simp only [Nat.succ_pos', ite_true, Polynomial.coeff_C_succ, zero_add,
      List.getD_cons_succ, Nat.add_sub_cancel]
    by_cases hk : k < R.length
    · rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
      have hzero : polyOfRowWord t (0 :: maskRowWord (3 ^ t) (R.getD k [])) =
          Polynomial.X * polyOfRowWord t (R.getD k []) := by
        rw [polyOfRowWord, List.map_cons, polyOfCoeffs_cons, fieldOfWord_zero, Polynomial.C_0,
          zero_add]
        exact congrArg (Polynomial.X * ·) (polyOfRowWord_maskRow t _)
      rw [polyOfRowWord_addRow, polyOfRowWord_scaleRow, hzero,
        coeff_polyOfBivWord, coeff_polyOfBivWord]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none,
        polyOfRowWord_nil, coeff_polyOfBivWord, coeff_polyOfBivWord,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        polyOfRowWord_nil, mul_zero, mul_zero, add_zero]

private theorem shiftYWord_equiv (t : ℕ) (Q : List (List ℕ)) (β : TrinomialField t) :
    polyOfBivWord t (shiftYWord (3 ^ t) Q (TrinomialField.equivFin t β).val) =
      shiftY (polyOfBivWord t Q) β := by
  have hinf : Infinite (Polynomial (TrinomialField t)) :=
    Infinite.of_injective (fun n : ℕ => (Polynomial.X : Polynomial (TrinomialField t)) ^ n)
      fun m n h => by
        simpa using congrArg (fun p : Polynomial (TrinomialField t) => p.natDegree) h
  dsimp only [shiftYWord]
  induction Q with
  | nil =>
    rw [List.reverse_nil, List.foldl_nil, polyOfBivWord_nil]
    refine Polynomial.funext fun P => ?_
    rw [eval_shiftY, Polynomial.eval_zero, Polynomial.eval_zero]
  | cons c cs ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      polyOfBivWord_shiftYStep, ih, polyOfBivWord_cons]
    refine Polynomial.funext fun P => ?_
    simp only [eval_shiftY, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X]

private theorem computableInPolyTime_maskRowWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ => maskRowWord p.1 p.2)
      (encProd encUnary (encList encNat)) (encList encNat) := by
  have hrow := snd encUnary (encList encNat)
  refine (mapWithInput hrow ?_).of_enc_eq fun _ => rfl
  have hp := fst (encProd encUnary (encList encNat)) encNat
  have hv := snd (encProd encUnary (encList encNat)) encNat
  have hr := (fst encUnary (encList encNat)).comp hp
  have hm := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr))) (const 1)
  exact binary_and' hv hm

private theorem computableInPolyTime_addRowWord :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ => addRowWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) (encList encNat) := by
  let encP := encProd encUnary (encProd (encList encNat) (encList encNat))
  have huv := snd encUnary (encProd (encList encNat) (encList encNat))
  have hu := (fst (encList encNat) (encList encNat)).comp huv
  have hv := (snd (encList encNat) (encList encNat)).comp huv
  have hlen := unary_max.comp (((length_list encNat).comp hu).prod ((length_list encNat).comp hv))
  refine (mapWithInput (range.comp hlen) ?_).of_enc_eq fun _ => rfl
  have hin := fst encP encUnary
  have hi := snd encP encUnary
  have hr := (fst encUnary (encProd (encList encNat) (encList encNat))).comp hin
  have huv' := (snd encUnary (encProd (encList encNat) (encList encNat))).comp hin
  have hu' := (fst (encList encNat) (encList encNat)).comp huv'
  have hv' := (snd (encList encNat) (encList encNat)).comp huv'
  have hm := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr))) (const 1)
  have hgu := binary_and' (listGetDWithInput hu' hi 0) hm
  have hgv := binary_and' (listGetDWithInput hv' hi 0) hm
  exact (computableInPolyTime_gfAddWord.comp (hgu.prod hgv)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_scaleRowWord :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => scaleRowWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) (encList encNat)) (encList encNat) := by
  let encRA := encProd encUnary encNat
  let encIn := encProd encRA (encList encNat)
  have hrow := snd encRA (encList encNat)
  refine (mapWithInput hrow ?_).of_enc_eq fun _ => rfl
  have hin := fst encIn encNat
  have hv := snd encIn encNat
  have hra := (fst encRA (encList encNat)).comp hin
  have hr := (fst encUnary encNat).comp hra
  have hα := (snd encUnary encNat).comp hra
  exact (computableInPolyTime_trinomialMul.comp (hr.prod (hα.prod hv))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftYStepWord :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        shiftYStepWord q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encProd (encProd (encProd encUnary encNat) (encList (encList encNat))) (encList encNat))
      (encList (encList encNat)) := by
  let encRB := encProd encUnary encNat
  let encRBR := encProd encRB (encList (encList encNat))
  let encIn := encProd encRBR (encList encNat)
  have hq := fst encRBR (encList encNat)
  have hc := snd encRBR (encList encNat)
  have hrb := (fst encRB (encList (encList encNat))).comp hq
  have hR := (snd encRB (encList (encList encNat))).comp hq
  have hr := (fst encUnary encNat).comp hrb
  have hβ := (snd encUnary encNat).comp hrb
  have hR0 := listGetDWithInput hR (const 0) []
  have hsc0 := (computableInPolyTime_scaleRowWord.comp ((hr.prod hβ).prod hR0)).of_enc_eq
    fun _ => rfl
  have hhead := (computableInPolyTime_addRowWord.comp (hr.prod (hc.prod hsc0))).of_enc_eq
    fun _ => rfl
  have htail : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        (List.range q.1.2.length).map fun j =>
          addRowWord q.1.1.1 (scaleRowWord q.1.1.1 q.1.1.2 (q.1.2.getD (j + 1) []))
            (0 :: maskRowWord q.1.1.1 (q.1.2.getD j [])))
      encIn (encList (encList encNat)) := by
    refine (mapWithInput (range.comp ((length_list (encList encNat)).comp hR)) ?_).of_enc_eq
      fun _ => rfl
    have hin2 := fst encIn encUnary
    have hj := snd encIn encUnary
    have hq2 := (fst encRBR (encList encNat)).comp hin2
    have hrb2 := (fst encRB (encList (encList encNat))).comp hq2
    have hR2 := (snd encRB (encList (encList encNat))).comp hq2
    have hr2 := (fst encUnary encNat).comp hrb2
    have hβ2 := (snd encUnary encNat).comp hrb2
    have hj1 := unary_add.comp (hj.prod (const 1))
    have hRj1 := listGetDWithInput hR2 hj1 []
    have hRj := listGetDWithInput hR2 hj []
    have hsc := (computableInPolyTime_scaleRowWord.comp ((hr2.prod hβ2).prod hRj1)).of_enc_eq
      fun _ => rfl
    have hmask := (computableInPolyTime_maskRowWord.comp (hr2.prod hRj)).of_enc_eq fun _ => rfl
    have hsh := (const 0).cons' hmask
    exact (computableInPolyTime_addRowWord.comp (hr2.prod (hsc.prod hsh))).of_enc_eq fun _ => rfl
  exact (hhead.cons' htail).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_shiftYWord :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ℕ => shiftYWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList (encList encNat))) encNat)
      (encList (encList encNat)) := by
  let encRQ := encProd encUnary (encList (encList encNat))
  let encIn := encProd encRQ encNat
  have hrq := fst encRQ encNat
  have hr := (fst encUnary (encList (encList encNat))).comp hrq
  have hQ := (snd encUnary (encList (encList encNat))).comp hrq
  have hβ := snd encRQ encNat
  have hrev : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => p.1.2.reverse)
      encIn (encList (encList encNat)) := by
    have h1 : ComputableInPolyTime (List.reverse : List (List ℕ) → List (List ℕ))
        (encList (encList encNat)) (encList (encList encNat)) := by fun_prop
    exact h1.comp hQ
  have hmax : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => maxRowLen p.1.2)
      encIn encUnary :=
    computableInPolyTime_maxRowLen.comp hQ
  have hqlen : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => p.1.2.length)
      encIn encUnary :=
    (length_list (encList encNat)).comp hQ
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encList encNat)
    (encB := encList (encList encNat)) (encL := encList (encList encNat))
    (encP := encProd encUnary encNat)
    (par := fun p => (p.1.1, p.2)) (list := fun p => p.1.2.reverse)
    (init := fun _ => []) (step := fun rb R c => shiftYStepWord rb.1 rb.2 c R)
    (hr.prod hβ) hrev (const []) computableInPolyTime_shiftYStepWord
    (fun p l st =>
      BivBounded p.1.1 st ∧ st.length = l.length ∧
        maxRowLen st ≤ maxRowLen p.1.2 + l.length)
    (fun _ => ⟨fun _ h => absurd h List.not_mem_nil, rfl, by simp [maxRowLen]⟩)
    (fun p l st c hc_mem hinv => by
      have hc_in : c ∈ p.1.2 := by
        obtain ⟨tl, htl⟩ := hc_mem
        have hmem : c ∈ p.1.2.reverse := by
          rw [← htl]
          simp
        exact List.mem_reverse.mp hmem
      refine ⟨bivBounded_shiftYStepWord _ _ _ _, by simp [length_shiftYStepWord, hinv.2.1], ?_⟩
      have hstep := maxRowLen_shiftYStepWord p.1.1 p.2 c st
      have hc_le : c.length ≤ maxRowLen p.1.2 := le_maxRowLen_of_mem hc_in
      have hle : max c.length (maxRowLen st + 1) ≤ maxRowLen p.1.2 + (l.length + 1) :=
        max_le (hc_le.trans (by omega)) (by omega)
      simpa [List.length_append, List.length_singleton] using hstep.trans hle)
    (size := fun p =>
      p.1.2.length * (2 * ((maxRowLen p.1.2 + p.1.2.length) * (4 * p.1.1 + 1)) + 1))
    (hqlen.polyBounded.mul
      ((PolyBounded.const 2).mul
        ((hmax.polyBounded.add hqlen.polyBounded).mul
          (((PolyBounded.const 4).mul hr.polyBounded).add (PolyBounded.const 1)))
        |>.add (PolyBounded.const 1)))
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.2.length := by
        simpa using hpref.length_le
      have hsz := length_encList_le (encList encNat) st
        (b := (maxRowLen p.1.2 + p.1.2.length) * (4 * p.1.1 + 1)) fun row hrow => by
          have hrow_len : row.length ≤ maxRowLen p.1.2 + p.1.2.length :=
            (le_maxRowLen_of_mem hrow).trans (hinv.2.2.trans (Nat.add_le_add_left hlen_l _))
          have hrow_sz := length_encList_le encNat row (b := 2 * p.1.1) fun v hv => by
            have hv_sz : v.size ≤ 2 * p.1.1 := Nat.size_le.2 (hinv.1 row hrow v hv)
            simpa [encNat_apply, Nat.size_eq_bits_len] using hv_sz
          have hrow_sz' : (encList encNat row).length ≤ row.length * (4 * p.1.1 + 1) := by
            simpa [show 2 * (2 * p.1.1) + 1 = 4 * p.1.1 + 1 by omega] using hrow_sz
          exact hrow_sz'.trans (Nat.mul_le_mul_right _ hrow_len)
      rw [hinv.2.1] at hsz
      exact hsz.trans (Nat.mul_le_mul_right _ hlen_l))).1
  exact hfold.of_enc_eq fun _ => rfl

/-- Single breadth-first Roth–Ruckenstein expansion step at word level. -/
def rrStepWord (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) : List (List ℕ × List (List ℕ)) :=
  (List.range (L.length * Qsize)).foldl (fun acc idx =>
    let p := L.getD (idx / Qsize) ([], [])
    let mβ := (idx % Qsize) &&& (2 ^ (2 * r_tr) - 1)
    if evalPolyGFWord r_tr (evalZeroPolyWord p.2) mβ == 0 then
      acc ++ [(p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))]
    else acc) []

/-- Iterated `k_rs`-step Roth–Ruckenstein frontier over word pairs `(pref, Q_s)`. -/
def rrLevelsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) :
    List (List ℕ × List (List ℕ)) :=
  (rrStepWord r_tr Qsize)^[k_rs]
    (if bivIsZeroWord r_tr Q then [] else [([], stripXWord r_tr Q)])

/-- Word-level Roth–Ruckenstein roots extracted at `Y = 0` after `k_rs` steps. -/
def rrRootsWord (r_tr Qsize k_rs : ℕ) (Q : List (List ℕ)) : List (List ℕ) :=
  ((rrLevelsWord r_tr Qsize k_rs Q).filter fun p =>
    rowIsZeroWord r_tr (p.2.getD 0 [])).map Prod.fst

private theorem rrStepWord_eq_flatMap (r_tr Qsize : ℕ)
    (L : List (List ℕ × List (List ℕ))) :
    rrStepWord r_tr Qsize L =
      L.flatMap fun p =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map
            fun β =>
              let mβ := β &&& (2 ^ (2 * r_tr) - 1)
              (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ)) := by
  rw [rrStepWord]
  have h1 := foldl_range_mul_eq L.length Qsize
    (fun i β =>
      evalPolyGFWord r_tr (evalZeroPolyWord (L.getD i ([], [])).2)
        (β &&& (2 ^ (2 * r_tr) - 1)) == 0)
    (fun i β =>
      let p := L.getD i ([], [])
      let mβ := β &&& (2 ^ (2 * r_tr) - 1)
      (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) []
  rw [List.nil_append] at h1
  have hcongr :
      (List.range L.length).flatMap (fun i =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord (L.getD i ([], [])).2)
            (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map fun β =>
          let p := L.getD i ([], [])
          let mβ := β &&& (2 ^ (2 * r_tr) - 1)
          (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) =
      L.flatMap (fun p =>
        ((List.range Qsize).filter fun β =>
          evalPolyGFWord r_tr (evalZeroPolyWord p.2) (β &&& (2 ^ (2 * r_tr) - 1)) == 0).map
            fun β =>
              let mβ := β &&& (2 ^ (2 * r_tr) - 1)
              (p.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr p.2 mβ))) := by
    have hof : L = (List.range L.length).map fun i => L.getD i ([], []) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      have hilt : i < L.length := by simpa using hi
      simp only [List.getElem_map, List.getElem_range]
      exact (List.getD_eq_getElem L ([], []) hilt).symm
    conv_rhs => rw [hof, List.flatMap_map]
  exact h1.trans hcongr

private theorem rrStepWord_nil (r_tr Qsize : ℕ) : rrStepWord r_tr Qsize [] = [] := by
  simp [rrStepWord]

private theorem natDegree_stripX_le_local {F : Type*} [Field F] (Q : Polynomial (Polynomial F)) :
    (stripX Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  ext i
  rw [coeff_coeff_stripX_eq, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero,
    Polynomial.coeff_zero]

private theorem natDegree_evalZeroPoly_le_local {F : Type*} [Field F]
    (Q : Polynomial (Polynomial F)) :
    (evalZeroPoly Q).natDegree ≤ Q.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coeff_evalZeroPoly, Polynomial.coeff_eq_zero_of_natDegree_lt hj, Polynomial.coeff_zero]

private theorem polyOfRowWord_append_singleton (t : ℕ) (cs : List ℕ) (β : ℕ) :
    polyOfRowWord t (cs ++ [β]) =
      polyOfRowWord t cs + Polynomial.X ^ cs.length * Polynomial.C (fieldOfWord t β) := by
  refine poly_eq_of_coeff_eq fun i => ?_
  rw [coeff_polyOfRowWord, Polynomial.coeff_add, coeff_polyOfRowWord, Polynomial.coeff_X_pow_mul']
  by_cases hi : i < cs.length
  · rw [ite_eq_right (not_le.mpr hi), add_zero, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left hi, List.getD_eq_getElem _ _ hi]
  · have hge : cs.length ≤ i := Nat.le_of_not_lt hi
    rw [ite_eq_left hge, List.getD_eq_getElem?_getD (l := cs), List.getElem?_eq_none hge,
      Option.getD_none, fieldOfWord_zero, zero_add, Polynomial.coeff_C]
    by_cases heq : i = cs.length
    · subst heq
      simp only [Nat.sub_self, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]
      simp
    · have hne : i - cs.length ≠ 0 := by omega
      rw [ite_eq_right hne, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), Option.getD_none, fieldOfWord_zero]

private theorem evalPolyGFWord_evalZeroPolyWord_beq_zero_iff (t : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) {β : ℕ} (hβ : β < 2 ^ (2 * 3 ^ t)) :
    (evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) (β &&& (2 ^ (2 * 3 ^ t) - 1)) == 0) = true ↔
      (evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β) = 0 := by
  have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ]
  rw [hmask, beq_iff_eq]
  have hval : (TrinomialField.equivFin t (fieldOfWord t β)).val = β :=
    val_equivFin_fieldOfWord t hβ
  have hev : evalPolyGFWord (3 ^ t) (evalZeroPolyWord Q) β =
      (TrinomialField.equivFin t
        ((evalZeroPoly (polyOfBivWord t Q)).eval (fieldOfWord t β))).val := by
    conv_lhs => rw [← hval]
    rw [evalPolyGFWord_polyOfRowWord t (rowBounded_evalZeroPolyWord hQ), evalZeroPolyWord_equiv]
  rw [hev]
  constructor
  · intro h0
    apply (TrinomialField.equivFin t).injective
    apply Fin.ext
    rw [h0, equivFin_zero_trinomial]
  · intro h0
    rw [h0, equivFin_zero_trinomial]

private theorem polyOfBivWord_stripXWord_shiftYWord (t : ℕ) (Q : List (List ℕ)) {β : ℕ}
    (hβ : β < 2 ^ (2 * 3 ^ t)) :
    polyOfBivWord t
        (stripXWord (3 ^ t) (shiftYWord (3 ^ t) Q (β &&& (2 ^ (2 * 3 ^ t) - 1)))) =
      stripX (shiftY (polyOfBivWord t Q) (fieldOfWord t β)) := by
  have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ]
  rw [hmask, stripXWord_equiv t (bivBounded_shiftYWord _ _ _)]
  conv_lhs => rw [← val_equivFin_fieldOfWord t hβ]
  rw [shiftYWord_equiv]

private theorem rrStepWord_invariants (t : ℕ) (L : List (List ℕ × List (List ℕ)))
    (hbd : ∀ p ∈ L, BivBounded (3 ^ t) p.2)
    (hne : ∀ p ∈ L, evalZeroPoly (polyOfBivWord t p.2) ≠ 0) :
    (∀ p ∈ rrStepWord (3 ^ t) (2 ^ (2 * 3 ^ t)) L,
      BivBounded (3 ^ t) p.2 ∧ evalZeroPoly (polyOfBivWord t p.2) ≠ 0) ∧
    (rrStepWord (3 ^ t) (2 ^ (2 * 3 ^ t)) L).length ≤
      (L.map fun p => (evalZeroPoly (polyOfBivWord t p.2)).natDegree).sum ∧
    ((rrStepWord (3 ^ t) (2 ^ (2 * 3 ^ t)) L).map fun p =>
        (evalZeroPoly (polyOfBivWord t p.2)).natDegree).sum ≤
      (L.map fun p => (evalZeroPoly (polyOfBivWord t p.2)).natDegree).sum := by
  rw [rrStepWord_eq_flatMap]
  induction L with
  | nil => simp
  | cons a rest ih =>
    have ha_bd : BivBounded (3 ^ t) a.2 := hbd a List.mem_cons_self
    have ha_ne : evalZeroPoly (polyOfBivWord t a.2) ≠ 0 := hne a List.mem_cons_self
    obtain ⟨hrest_inv, hrest_len, hrest_sum⟩ :=
      ih (fun p hp => hbd p (List.mem_cons_of_mem a hp))
        (fun p hp => hne p (List.mem_cons_of_mem a hp))
    set q := evalZeroPoly (polyOfBivWord t a.2)
    set roots_a := (List.range (2 ^ (2 * 3 ^ t))).filter fun β =>
      evalPolyGFWord (3 ^ t) (evalZeroPolyWord a.2) (β &&& (2 ^ (2 * 3 ^ t) - 1)) == 0
    have hroots_nodup : roots_a.Nodup := List.pairwise_lt_range.nodup.filter _
    have hdrop : ∀ β ∈ roots_a,
        β < 2 ^ (2 * 3 ^ t) ∧
          evalZeroPoly (polyOfBivWord t
            (stripXWord (3 ^ t) (shiftYWord (3 ^ t) a.2 (β &&& (2 ^ (2 * 3 ^ t) - 1))))) ≠ 0 ∧
          1 ≤ q.rootMultiplicity (fieldOfWord t β) ∧
          (evalZeroPoly (polyOfBivWord t
            (stripXWord (3 ^ t)
              (shiftYWord (3 ^ t) a.2 (β &&& (2 ^ (2 * 3 ^ t) - 1)))))).natDegree ≤
            q.rootMultiplicity (fieldOfWord t β) := by
      intro β hβ
      have hβ' := List.mem_filter.mp hβ
      have hβ_lt : β < 2 ^ (2 * 3 ^ t) := List.mem_range.mp hβ'.1
      have hroot : q.IsRoot (fieldOfWord t β) :=
        (evalPolyGFWord_evalZeroPolyWord_beq_zero_iff t ha_bd hβ_lt).mp hβ'.2
      obtain ⟨hsh_ne, _, hdeg⟩ :=
        natDegree_evalZeroPoly_stripX_shiftY_le ha_ne (β := fieldOfWord t β)
      rw [polyOfBivWord_stripXWord_shiftYWord t a.2 hβ_lt]
      exact ⟨hβ_lt, evalZeroPoly_stripX_ne_zero hsh_ne,
        (Polynomial.rootMultiplicity_pos ha_ne).mpr hroot, hdeg⟩
    have hinj : Set.InjOn (fieldOfWord t) (roots_a.toFinset : Set ℕ) := by
      intro x hx y hy hxy
      have hx_lt : x < 2 ^ (2 * 3 ^ t) := (hdrop x (List.mem_toFinset.mp hx)).1
      have hy_lt : y < 2 ^ (2 * 3 ^ t) := (hdrop y (List.mem_toFinset.mp hy)).1
      have hval := congrArg (fun z => (TrinomialField.equivFin t z).val) hxy
      rwa [val_equivFin_fieldOfWord t hx_lt, val_equivFin_fieldOfWord t hy_lt] at hval
    have hmult_sum :
        ∑ β ∈ roots_a.toFinset, q.rootMultiplicity (fieldOfWord t β) ≤ q.natDegree := by
      classical
      rw [← Finset.sum_image (f := fun x => q.rootMultiplicity x) hinj]
      simp only [← Polynomial.count_roots]
      calc ∑ x ∈ roots_a.toFinset.image (fieldOfWord t), q.roots.count x
          ≤ ∑ x ∈ roots_a.toFinset.image (fieldOfWord t) ∪ q.roots.toFinset, q.roots.count x :=
            Finset.sum_le_sum_of_subset Finset.subset_union_left
        _ = q.roots.card := Multiset.sum_count_eq_card fun x hx =>
            Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hx)
        _ ≤ q.natDegree := Polynomial.card_roots' q
    have hlen_a : roots_a.length ≤ q.natDegree := by
      have hcard_eq : #roots_a.toFinset = ∑ _β ∈ roots_a.toFinset, 1 := by simp
      rw [← List.toFinset_card_of_nodup hroots_nodup, hcard_eq]
      exact (Finset.sum_le_sum fun β hβ => (hdrop β (List.mem_toFinset.mp hβ)).2.2.1).trans
        hmult_sum
    have hsum_a :
        ((roots_a.map fun β =>
            let mβ := β &&& (2 ^ (2 * 3 ^ t) - 1)
            (a.1 ++ [mβ], stripXWord (3 ^ t) (shiftYWord (3 ^ t) a.2 mβ))).map
          fun p => (evalZeroPoly (polyOfBivWord t p.2)).natDegree).sum ≤ q.natDegree := by
      rw [List.map_map, ← List.sum_toFinset _ hroots_nodup]
      exact (Finset.sum_le_sum fun β hβ =>
        (hdrop β (List.mem_toFinset.mp hβ)).2.2.2).trans hmult_sum
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [List.flatMap_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨β, hβ, rfl⟩ | hp
      · exact ⟨bivBounded_stripXWord (bivBounded_shiftYWord _ _ _), (hdrop β hβ).2.1⟩
      · exact hrest_inv p hp
    · rw [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hlen_a hrest_len
    · rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      exact Nat.add_le_add hsum_a hrest_sum

private theorem rrLevelsWord_length_le_natDegree (t : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) {s : ℕ} (hs : 1 ≤ s) :
    (rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q).length ≤ (polyOfBivWord t Q).natDegree := by
  by_cases hz : bivIsZeroWord (3 ^ t) Q = true
  · have hnil : ∀ k, rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k Q = [] := by
      intro k
      induction k with
      | zero => simp [rrLevelsWord, hz]
      | succ k ihk =>
        rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, ihk, rrStepWord_nil]
    simp [hnil s]
  · have hfalse : bivIsZeroWord (3 ^ t) Q = false := Bool.eq_false_iff.mpr hz
    have hQne : polyOfBivWord t Q ≠ 0 := fun h0 =>
      absurd ((polyOfBivWord_eq_zero_iff t hQ).mp h0) (by rw [hfalse]; exact Bool.false_ne_true)
    have hinv : ∀ k : ℕ,
        (∀ p ∈ rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k Q,
          BivBounded (3 ^ t) p.2 ∧ evalZeroPoly (polyOfBivWord t p.2) ≠ 0) ∧
        ((rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k Q).map fun p =>
            (evalZeroPoly (polyOfBivWord t p.2)).natDegree).sum ≤
          (polyOfBivWord t Q).natDegree := by
      intro k
      induction k with
      | zero =>
        simp only [rrLevelsWord, hfalse, Bool.false_eq_true, ite_false, Function.iterate_zero,
          id_eq, List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, stripXWord_equiv t hQ]
        exact ⟨⟨bivBounded_stripXWord hQ, evalZeroPoly_stripX_ne_zero hQne⟩,
          (natDegree_evalZeroPoly_le_local _).trans (natDegree_stripX_le_local _)⟩
      | succ k ih =>
        rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord]
        obtain ⟨h1, _, h3⟩ := rrStepWord_invariants t _ (fun p hp => (ih.1 p hp).1)
          (fun p hp => (ih.1 p hp).2)
        exact ⟨h1, h3.trans ih.2⟩
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord]
    obtain ⟨_, hlen, _⟩ := rrStepWord_invariants t _ (fun p hp => ((hinv k).1 p hp).1)
      (fun p hp => ((hinv k).1 p hp).2)
    exact hlen.trans (hinv k).2

private theorem rrLevelsWord_length_le (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (s : ℕ) : (rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q).length ≤ Q.length + 1 := by
  cases s with
  | zero =>
    rw [rrLevelsWord, Function.iterate_zero, id_eq]
    split_ifs <;> simp
  | succ s =>
    exact (rrLevelsWord_length_le_natDegree t hQ (Nat.succ_pos s)).trans
      ((natDegree_polyOfBivWord_le t Q).trans (by omega))

private theorem length_rrRootsWord_le (t k : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q) :
    (rrRootsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k Q).length ≤ (polyOfBivWord t Q).natDegree := by
  by_cases hk : 1 ≤ k
  · rw [rrRootsWord, List.length_map]
    exact (List.length_filter_le _ _).trans (rrLevelsWord_length_le_natDegree t hQ hk)
  · obtain rfl : k = 0 := by omega
    by_cases hz : bivIsZeroWord (3 ^ t) Q = true
    · simp [rrRootsWord, rrLevelsWord, hz]
    · have hfalse : bivIsZeroWord (3 ^ t) Q = false := Bool.eq_false_iff.mpr hz
      have hQne : polyOfBivWord t Q ≠ 0 := fun h0 =>
        absurd ((polyOfBivWord_eq_zero_iff t hQ).mp h0) (by rw [hfalse]; exact Bool.false_ne_true)
      by_cases hdeg : (polyOfBivWord t Q).natDegree = 0
      · have hstrip0 : (stripX (polyOfBivWord t Q)).coeff 0 ≠ 0 := by
          have hst_ne : stripX (polyOfBivWord t Q) ≠ 0 := fun h0 => by
            have := C_X_pow_mul_stripX (polyOfBivWord t Q)
            rw [h0, mul_zero] at this
            exact hQne this.symm
          have hst_deg : (stripX (polyOfBivWord t Q)).natDegree = 0 :=
            Nat.eq_zero_of_le_zero ((natDegree_stripX_le_local _).trans hdeg.le)
          intro hc0
          apply hst_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hst_deg, hc0, map_zero]
        have hrow_bd : RowBounded (3 ^ t) ((stripXWord (3 ^ t) Q).getD 0 []) := by
          have hb := bivBounded_stripXWord hQ
          cases hs : stripXWord (3 ^ t) Q with
          | nil => exact fun _ h => absurd h List.not_mem_nil
          | cons r rs => exact fun v hv => hb r (by rw [hs]; exact List.mem_cons_self) v hv
        have hrow_ne : rowIsZeroWord (3 ^ t) ((stripXWord (3 ^ t) Q).getD 0 []) = false := by
          rw [Bool.eq_false_iff]
          intro ht0
          have h0 := (polyOfRowWord_eq_zero_iff t hrow_bd).mpr ht0
          rw [← coeff_polyOfBivWord, stripXWord_equiv t hQ] at h0
          exact hstrip0 h0
        simp only [rrRootsWord, rrLevelsWord, hfalse, Bool.false_eq_true, ite_false,
          Function.iterate_zero, id_eq, List.filter_cons, hrow_ne, ite_false, List.filter_nil,
          List.map_nil, List.length_nil, Nat.zero_le]
      · have hle : (rrRootsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) 0 Q).length ≤ 1 := by
          rw [rrRootsWord, rrLevelsWord, hfalse, ite_eq_right Bool.false_ne_true,
            Function.iterate_zero, id_eq, List.length_map]
          exact List.length_filter_le _ _
        omega

private theorem rrLevelsWord_rowBounds (r_tr Qsize : ℕ) (Q : List (List ℕ)) (s : ℕ)
    (hQ : BivBounded r_tr Q) :
    ∀ p ∈ rrLevelsWord r_tr Qsize s Q,
      RowBounded r_tr p.1 ∧
      BivBounded r_tr p.2 ∧
      p.1.length = s ∧
      p.2.length ≤ Q.length ∧
      maxRowLen p.2 ≤ maxRowLen Q + s * Q.length := by
  induction s with
  | zero =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_zero, id_eq] at hp
    by_cases hz : bivIsZeroWord r_tr Q = true
    · simp [hz] at hp
    · simp only [hz, Bool.false_eq_true, ite_false, List.mem_singleton] at hp
      subst hp
      exact ⟨fun _ h => absurd h List.not_mem_nil, bivBounded_stripXWord hQ, rfl,
        length_stripXWord_le r_tr Q, (maxRowLen_stripXWord_le r_tr Q).trans (by simp)⟩
  | succ s ih =>
    intro p hp
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨q, hq, β, _, rfl⟩ := hp
    obtain ⟨hq1, hq2, hq1_len, hq2_len, hq2_cols⟩ := ih q hq
    refine ⟨fun v hv => ?_, bivBounded_stripXWord (bivBounded_shiftYWord _ _ _), ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hv with h1 | h2
      · exact hq1 v h1
      · rw [List.mem_singleton] at h2
        subst h2
        exact Nat.and_two_pow_sub_one_eq_mod β (2 * r_tr) ▸ Nat.mod_lt β (Nat.two_pow_pos _)
    · simp [hq1_len]
    · exact (length_stripXWord_le _ _).trans
        ((shiftYWord_bounds _ _ _).1.le.trans hq2_len)
    · have h1 := (maxRowLen_stripXWord_le r_tr _).trans
        (shiftYWord_bounds r_tr q.2 (β &&& (2 ^ (2 * r_tr) - 1))).2
      calc maxRowLen (stripXWord r_tr (shiftYWord r_tr q.2 (β &&& (2 ^ (2 * r_tr) - 1))))
          ≤ maxRowLen q.2 + q.2.length := h1
        _ ≤ (maxRowLen Q + s * Q.length) + Q.length := Nat.add_le_add hq2_cols hq2_len
        _ = maxRowLen Q + (s + 1) * Q.length := by rw [Nat.succ_mul]; omega

private theorem poly_decomp_at_local {F : Type*} [Field F] (P : Polynomial F) (s : ℕ) :
    P = polyOfCoeffs (List.ofFn fun i : Fin s => P.coeff i.val) +
      Polynomial.X ^ s * (Polynomial.C (P.coeff s) + Polynomial.X * Polynomial.divX^[s + 1] P) := by
  have hdiv : ∀ (k : ℕ) (p : Polynomial F) (i : ℕ),
      (Polynomial.divX^[k] p).coeff i = p.coeff (i + k) := by
    intro k
    induction k with
    | zero => intro p i; simp
    | succ k ih =>
      intro p i
      rw [Function.iterate_succ_apply, ih, Polynomial.coeff_divX]
      congr 1
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfCoeffs, Polynomial.coeff_X_pow_mul']
  by_cases his : i < s
  · rw [ite_eq_right (not_le.mpr his), add_zero]
    simp [List.getD_eq_getElem?_getD, his]
  · have hge : s ≤ i := Nat.le_of_not_lt his
    rw [ite_eq_left hge]
    have hpref0 : (List.ofFn fun i : Fin s => P.coeff i.val).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, his]
    rw [hpref0, zero_add, Polynomial.coeff_add, Polynomial.coeff_C]
    cases hdiff : i - s with
    | zero =>
      have his_eq : i = s := by omega
      subst his_eq
      simp
    | succ m =>
      have him : i = m + (s + 1) := by omega
      simp [Polynomial.coeff_X_mul, hdiv, him, Nat.add_assoc]

private theorem mem_rrLevelsWord_sound (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (hQne : polyOfBivWord t Q ≠ 0) (s : ℕ) {p : List ℕ × List (List ℕ)}
    (hp : p ∈ rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q) :
    p.1.length = s ∧
      ∀ P_tail : Polynomial (TrinomialField t),
        (polyOfBivWord t p.2).eval P_tail = 0 ↔
          (polyOfBivWord t Q).eval (polyOfRowWord t p.1 + Polynomial.X ^ s * P_tail) = 0 := by
  have hfalse : bivIsZeroWord (3 ^ t) Q = false := by
    rw [Bool.eq_false_iff]
    intro ht
    exact hQne ((polyOfBivWord_eq_zero_iff t hQ).mpr ht)
  induction s generalizing p with
  | zero =>
    rw [rrLevelsWord, hfalse, ite_eq_right Bool.false_ne_true, Function.iterate_zero, id_eq,
      List.mem_singleton] at hp
    subst hp
    refine ⟨rfl, fun P_tail => ?_⟩
    simp [stripXWord_equiv t hQ, polyOfRowWord_nil, stripX_eval_eq_zero_iff]
  | succ s ih =>
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at hp
    obtain ⟨q, hq, β, ⟨hβ, _⟩, rfl⟩ := hp
    obtain ⟨hlen_q, heval_q⟩ := ih hq
    have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ]
    refine ⟨by simp [hlen_q], fun P_tail => ?_⟩
    rw [polyOfBivWord_stripXWord_shiftYWord t q.2 hβ, stripX_eval_eq_zero_iff, eval_shiftY,
      heval_q, hmask, polyOfRowWord_append_singleton, hlen_q]
    have hpoly : polyOfRowWord t q.1 +
          Polynomial.X ^ s * (Polynomial.C (fieldOfWord t β) + Polynomial.X * P_tail) =
        polyOfRowWord t q.1 + Polynomial.X ^ s * Polynomial.C (fieldOfWord t β) +
          Polynomial.X ^ (s + 1) * P_tail := by
      rw [pow_succ]
      ring
    rw [hpoly]

private theorem mem_rrLevelsWord_complete (t : ℕ) {Q : List (List ℕ)} (hQ : BivBounded (3 ^ t) Q)
    (hQne : polyOfBivWord t Q ≠ 0) (s : ℕ) (P : Polynomial (TrinomialField t))
    (hP : (polyOfBivWord t Q).eval P = 0) :
    ∃ Q_s, (List.ofFn fun i : Fin s => (TrinomialField.equivFin t (P.coeff i.val)).val, Q_s) ∈
      rrLevelsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) s Q := by
  have hfalse : bivIsZeroWord (3 ^ t) Q = false := by
    rw [Bool.eq_false_iff]
    intro ht
    exact hQne ((polyOfBivWord_eq_zero_iff t hQ).mpr ht)
  induction s with
  | zero =>
    rw [rrLevelsWord, hfalse, ite_eq_right Bool.false_ne_true, Function.iterate_zero, id_eq]
    exact ⟨stripXWord (3 ^ t) Q, by simp⟩
  | succ s ih =>
    obtain ⟨Q_s, hQs⟩ := ih
    have hQs_bd : BivBounded (3 ^ t) Q_s := (rrLevelsWord_rowBounds _ _ Q s hQ _ hQs).2.1
    obtain ⟨_, heval_s⟩ := mem_rrLevelsWord_sound t hQ hQne s hQs
    let pref : List ℕ := List.ofFn fun i : Fin s => (TrinomialField.equivFin t (P.coeff i.val)).val
    let βF : TrinomialField t := P.coeff s
    let β : ℕ := (TrinomialField.equivFin t βF).val
    have hβ_lt : β < 2 ^ (2 * 3 ^ t) := (TrinomialField.equivFin t βF).isLt
    have hβ_field : fieldOfWord t β = βF := by
      apply (TrinomialField.equivFin t).injective
      apply Fin.ext
      exact val_equivFin_fieldOfWord t hβ_lt
    have hpref_poly :
        polyOfRowWord t pref = polyOfCoeffs (List.ofFn fun i : Fin s => P.coeff i.val) := by
      rw [polyOfRowWord, List.map_ofFn]
      congr 1
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Function.comp_def]
      apply (TrinomialField.equivFin t).injective
      apply Fin.ext
      exact val_equivFin_fieldOfWord t (TrinomialField.equivFin t _).isLt
    let tail : Polynomial (TrinomialField t) := Polynomial.divX^[s + 1] P
    have hQs_root : (polyOfBivWord t Q_s).eval (Polynomial.C βF + Polynomial.X * tail) = 0 := by
      dsimp only at heval_s
      rw [heval_s]
      change (polyOfBivWord t Q).eval
        (polyOfRowWord t pref + Polynomial.X ^ s * (Polynomial.C βF + Polynomial.X * tail)) = 0
      rw [hpref_poly, ← poly_decomp_at_local P s]
      exact hP
    have hβ_zero : (evalZeroPoly (polyOfBivWord t Q_s)).eval βF = 0 := by
      have h0 := congrArg (Polynomial.eval (0 : TrinomialField t)) hQs_root
      rw [Polynomial.eval_eval_eq_evalEval, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero, Polynomial.eval_zero] at h0
      rwa [eval_evalZeroPoly]
    have hmask : β &&& (2 ^ (2 * 3 ^ t) - 1) = β := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hβ_lt]
    rw [rrLevelsWord, Function.iterate_succ_apply', ← rrLevelsWord, rrStepWord_eq_flatMap]
    refine ⟨stripXWord (3 ^ t) (shiftYWord (3 ^ t) Q_s β), ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range]
    refine ⟨(pref, Q_s), hQs, β, ⟨hβ_lt, ?_⟩, Prod.ext ?_ (by rw [hmask])⟩
    · rw [evalPolyGFWord_evalZeroPolyWord_beq_zero_iff t hQs_bd hβ_lt, hβ_field]
      exact hβ_zero
    · rw [hmask]
      refine List.ext_getElem (by simp [pref]) fun i hi1 hi2 => ?_
      simp only [List.length_ofFn] at hi2
      by_cases his : i < s
      · rw [List.getElem_append_left (by simp [pref, his])]
        simp only [pref, List.getElem_ofFn]
      · have hi_eq : i = s := by omega
        subst hi_eq
        rw [List.getElem_append_right (by simp [pref])]
        simp only [pref, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
          List.getElem_ofFn, β, βF]

private theorem mem_rrRootsWord_of_eval_eq_zero (t k_rs : ℕ) {Q : List (List ℕ)}
    (hQ : BivBounded (3 ^ t) Q) (hQne : polyOfBivWord t Q ≠ 0)
    {P : Polynomial (TrinomialField t)} (hP_deg : P.degree < k_rs)
    (hP : (polyOfBivWord t Q).eval P = 0) :
    (List.ofFn fun i : Fin k_rs => (TrinomialField.equivFin t (P.coeff i.val)).val) ∈
      rrRootsWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k_rs Q := by
  obtain ⟨Q_k, hmem⟩ := mem_rrLevelsWord_complete t hQ hQne k_rs P hP
  have hQk_bd : BivBounded (3 ^ t) Q_k := (rrLevelsWord_rowBounds _ _ Q k_rs hQ _ hmem).2.1
  obtain ⟨_, heval⟩ := mem_rrLevelsWord_sound t hQ hQne k_rs hmem
  have hpref_poly :
      polyOfRowWord t (List.ofFn fun i : Fin k_rs =>
          (TrinomialField.equivFin t (P.coeff i.val)).val) = P := by
    rw [polyOfRowWord, List.map_ofFn]
    have hmap : (List.ofFn (fieldOfWord t ∘ fun i : Fin k_rs =>
        (TrinomialField.equivFin t (P.coeff i.val)).val)) =
        List.ofFn fun i : Fin k_rs => P.coeff i.val := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_ofFn, Function.comp_def]
      apply (TrinomialField.equivFin t).injective
      apply Fin.ext
      exact val_equivFin_fieldOfWord t (TrinomialField.equivFin t _).isLt
    rw [hmap, polyOfCoeffs_ofFn_coeff hP_deg]
  have hQk0 : (polyOfBivWord t Q_k).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval 0, mul_zero, add_zero, hpref_poly]
    exact hP
  have hrow_bd : RowBounded (3 ^ t) (Q_k.getD 0 []) := by
    cases h2 : Q_k with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons r rs => exact fun v hv => hQk_bd r (by rw [h2]; exact List.mem_cons_self) v hv
  have hrow0 : rowIsZeroWord (3 ^ t) (Q_k.getD 0 []) = true := by
    rw [← polyOfRowWord_eq_zero_iff t hrow_bd, ← coeff_polyOfBivWord]
    exact hQk0
  simp only [rrRootsWord, List.mem_map, List.mem_filter]
  exact ⟨(_, Q_k), ⟨hmem, hrow0⟩, rfl⟩

private def rrStepOneWord (r_tr Qsize : ℕ) (L : List (List ℕ × List (List ℕ)))
    (acc : List (List ℕ × List (List ℕ))) (idx : ℕ) : List (List ℕ × List (List ℕ)) :=
  let item := L.getD (idx / Qsize) ([], [])
  let mβ := (idx % Qsize) &&& (2 ^ (2 * r_tr) - 1)
  if evalPolyGFWord r_tr (evalZeroPolyWord item.2) mβ == 0 then
    acc ++ [(item.1 ++ [mβ], stripXWord r_tr (shiftYWord r_tr item.2 mβ))]
  else acc

private theorem computableInPolyTime_rrStepOneWord :
    ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List (List ℕ × List (List ℕ))) ×
          List (List ℕ × List (List ℕ))) × ℕ =>
        rrStepOneWord q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encProd (encProd (encProd (encProd encUnary encUnary)
        (encList (encProd (encList encNat) (encList (encList encNat)))))
        (encList (encProd (encList encNat) (encList (encList encNat))))) encUnary)
      (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encL := encList encPairItem
  let encRQ := encProd encUnary encUnary
  let encIn := encProd encRQ encL
  have hq := fst (encProd encIn encL) encUnary
  have hidx := snd (encProd encIn encL) encUnary
  have hin := (fst encIn encL).comp hq
  have hacc := (snd encIn encL).comp hq
  have hrq' := (fst encRQ encL).comp hin
  have hL' := (snd encRQ encL).comp hin
  have hr' := (fst encUnary encUnary).comp hrq'
  have hQ' := (snd encUnary encUnary).comp hrq'
  have hi := unary_div.comp (hidx.prod hQ')
  have hβ := unary_mod.comp (hidx.prod hQ')
  have hitem := listGetDWithInput hL' hi ([], [])
  have hp1 := (fst (encList encNat) (encList (encList encNat))).comp hitem
  have hp2 := (snd (encList encNat) (encList (encList encNat))).comp hitem
  have hm := binary_sub' (binary_two_pow.comp (unary_mul.comp ((const 2).prod hr'))) (const 1)
  have hmβ := binary_and' (unary_to_binary.comp hβ) hm
  have hev0 := computableInPolyTime_evalZeroPolyWord.comp hp2
  have heval := (computableInPolyTime_evalPolyGFWord.comp ((hr'.prod hmβ).prod hev0)).of_enc_eq
    fun _ => rfl
  have hcond := decide_eq' heval (const 0)
  have hp1' := listSnocWith hp1 hmβ
  have hsh := (computableInPolyTime_shiftYWord.comp ((hr'.prod hp2).prod hmβ)).of_enc_eq
    fun _ => rfl
  have hst := (computableInPolyTime_stripXWord.comp (hr'.prod hsh)).of_enc_eq fun _ => rfl
  have hsnoc := listSnocWith hacc (hp1'.prod hst)
  exact (ite_decide hcond hsnoc hacc).of_enc_eq fun x => congrArg (encList encPairItem) (by
    dsimp only [rrStepOneWord, Function.comp_apply]
    set ev := evalPolyGFWord x.1.1.1.1
      (evalZeroPolyWord (x.1.1.2.getD (x.2 / x.1.1.1.2) ([], [])).2)
      (x.2 % x.1.1.1.2 &&& (2 ^ (2 * x.1.1.1.1) - 1))
    by_cases h : ev = 0
    · have hb : (ev == 0) = true := beq_iff_eq.mpr h
      rw [ite_eq_left hb, ite_eq_left h]
    · have hb : (ev == 0) ≠ true := fun hc => h (beq_iff_eq.mp hc)
      rw [ite_eq_right hb, ite_eq_right h])

private theorem computableInPolyTime_rrStepWord :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℕ × List (List ℕ)) => rrStepWord p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary)
        (encList (encProd (encList encNat) (encList (encList encNat)))))
      (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encL := encList encPairItem
  let encRQ := encProd encUnary encUnary
  let encIn := encProd encRQ encL
  have hrq := fst encRQ encL
  have hL := snd encRQ encL
  have hQ := (snd encUnary encUnary).comp hrq
  have hr := (fst encUnary encUnary).comp hrq
  have hlenL := (length_list encPairItem).comp hL
  have hlist := range.comp (unary_mul.comp (hlenL.prod hQ))
  have hsnoc_poly :=
    ((listSnocWith (fst (encList encNat) encNat) (snd (encList encNat) encNat))).polyBounded_length
  obtain ⟨Cs, Ds, hCs⟩ := hsnoc_poly.exists_le
  have hNL : PolyBounded (fun p : (ℕ × ℕ) × List (List ℕ × List (List ℕ)) => (encIn p).length)
      (fun p => (encL p.2).length) := by
    have h0 := ((length_bits.comp (of_eq (f := encL) (encOut := encBits) fun _ => rfl)).comp
      hL).polyBounded
    exact h0
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encL)
    (encL := encList encUnary) (encP := encIn)
    (par := id) (list := fun p => List.range (p.2.length * p.1.2))
    (init := fun _ => []) (step := fun p acc idx => rrStepOneWord p.1.1 p.1.2 p.2 acc idx)
    id' hlist (const []) computableInPolyTime_rrStepOneWord
    (fun p l st =>
      st.length ≤ l.length ∧
        ∀ item ∈ st, ∃ orig ∈ p.2,
          (encList encNat item.1).length ≤
            Cs * (2 * (encList encNat orig.1).length + 2 * p.1.1 + 3) ^ Ds ∧
          BivBounded p.1.1 item.2 ∧
          item.2.length ≤ orig.2.length ∧
          maxRowLen item.2 ≤ maxRowLen orig.2 + orig.2.length)
    (fun _ => ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩)
    (fun p l st idx hidx_mem hinv => by
      dsimp only [rrStepOneWord]
      obtain ⟨tl, htl⟩ := hidx_mem
      have hidx_lt : idx < p.2.length * p.1.2 := by
        have hmem : idx ∈ List.range (p.2.length * p.1.2) := by
          rw [← htl]; simp
        exact List.mem_range.mp hmem
      have hQpos : 0 < p.1.2 := by
        by_contra h0
        have h0' : p.1.2 = 0 := by omega
        simp [h0'] at hidx_lt
      have hilt : idx / p.1.2 < p.2.length := (Nat.div_lt_iff_lt_mul hQpos).mpr hidx_lt
      split_ifs
      · refine ⟨by simp; omega, fun item hitem => ?_⟩
        rcases List.mem_append.mp hitem with hst | hnew
        · exact hinv.2 item hst
        · rw [List.mem_singleton] at hnew
          subst hnew
          have hget : p.2.getD (idx / p.1.2) ([], []) = p.2[idx / p.1.2] :=
            List.getD_eq_getElem _ _ hilt
          refine ⟨p.2[idx / p.1.2], List.getElem_mem hilt, ?_, ?_, ?_, ?_⟩
          · dsimp only [id]
            rw [hget]
            set mβ := (idx % p.1.2) &&& (2 ^ (2 * p.1.1) - 1)
            have hmβ_lt : mβ < 2 ^ (2 * p.1.1) := by
              dsimp only [mβ]
              rw [Nat.and_two_pow_sub_one_eq_mod]
              exact Nat.mod_lt _ (Nat.two_pow_pos _)
            have hmβ_sz : (encNat mβ).length ≤ 2 * p.1.1 := by
              have h1 : mβ.size ≤ 2 * p.1.1 := Nat.size_le.2 hmβ_lt
              simpa [encNat_apply, Nat.size_eq_bits_len] using h1
            have hbound := hCs (p.2[idx / p.1.2].1, mβ)
            refine hbound.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left ?_ Ds))
            simp only [length_encProd]
            omega
          · exact bivBounded_stripXWord (bivBounded_shiftYWord _ _ _)
          · dsimp only [id]
            rw [hget]
            exact (length_stripXWord_le _ _).trans (shiftYWord_bounds _ _ _).1.le
          · dsimp only [id]
            rw [hget]
            exact (maxRowLen_stripXWord_le _ _).trans (shiftYWord_bounds _ _ _).2
      · exact ⟨by simp; omega, hinv.2⟩)
    (size := fun p =>
      (encL p.2).length * p.1.2 * (2 * (2 * (Cs * (2 * (encL p.2).length + 2 * p.1.1 + 3) ^ Ds) +
        ((encL p.2).length * (2 * (((encL p.2).length + (encL p.2).length) *
          (4 * p.1.1 + 1)) + 1)) + 2) + 1))
    (by
      have h1 := ((hNL.mul hQ.polyBounded).mul
        ((PolyBounded.const 2).mul
          (((PolyBounded.const 2).mul
              ((PolyBounded.const Cs).mul
                (((((PolyBounded.const 2).mul hNL).add
                  ((PolyBounded.const 2).mul hr.polyBounded)).add
                  (PolyBounded.const 3)).pow Ds))).add
            (hNL.mul
              ((PolyBounded.const 2).mul
                ((hNL.add hNL).mul
                  (((PolyBounded.const 4).mul hr.polyBounded).add (PolyBounded.const 1)))
                |>.add (PolyBounded.const 1)))
            |>.add (PolyBounded.const 2))
          |>.add (PolyBounded.const 1)))
      exact h1)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.2.length * p.1.2 := by
        simpa using hpref.length_le
      have hNp : p.2.length ≤ (encL p.2).length := SizedListEncoding.length_le encPairItem p.2
      have hsz := length_encList_le encPairItem st
        (b := 2 * (Cs * (2 * (encL p.2).length + 2 * p.1.1 + 3) ^ Ds) +
          ((encL p.2).length * (2 * (((encL p.2).length + (encL p.2).length) *
            (4 * p.1.1 + 1)) + 1)) + 2)
        fun item hitem => by
          obtain ⟨orig, horig, h1, h2, h3, h4⟩ := hinv.2 item hitem
          have horig_sz : (encPairItem orig).length ≤ (encL p.2).length :=
            SizedListEncoding.length_elem_le p.2 orig horig
          have h1_le : (encList encNat orig.1).length ≤ (encL p.2).length := by
            have : (encList encNat orig.1).length ≤ (encPairItem orig).length := by
              simp [encPairItem]
              omega
            exact this.trans horig_sz
          have h2_le : orig.2.length ≤ (encL p.2).length := by
            have ha := q_len_le_encList_len orig.2
            have hb : (encList (encList encNat) orig.2).length ≤ (encPairItem orig).length := by
              simp [encPairItem]
            exact ha.trans (hb.trans horig_sz)
          have hmax_le : maxRowLen orig.2 ≤ (encL p.2).length := by
            have hm : maxRowLen orig.2 ≤ (encList (encList encNat) orig.2).length :=
              maxRowLen_le fun row hr => row_len_le_encList_len orig.2 hr
            have hb : (encList (encList encNat) orig.2).length ≤ (encPairItem orig).length := by
              simp [encPairItem]
            exact hm.trans (hb.trans horig_sz)
          have hitem1 : (encList encNat item.1).length ≤
              Cs * (2 * (encL p.2).length + 2 * p.1.1 + 3) ^ Ds :=
            h1.trans (Nat.mul_le_mul_left Cs (Nat.pow_le_pow_left (by omega) Ds))
          have hitem2 : (encList (encList encNat) item.2).length ≤
              (encL p.2).length * (2 * (((encL p.2).length + (encL p.2).length) *
                (4 * p.1.1 + 1)) + 1) := by
            have hs2 := length_encList_le (encList encNat) item.2
              (b := ((encL p.2).length + (encL p.2).length) * (4 * p.1.1 + 1)) fun row hr => by
                have hrl : row.length ≤ (encL p.2).length + (encL p.2).length :=
                  (le_maxRowLen_of_mem hr).trans (h4.trans (by omega))
                have hrs := length_encList_le encNat row (b := 2 * p.1.1) fun v hv => by
                  have hvs : v.size ≤ 2 * p.1.1 := Nat.size_le.2 (h2 row hr v hv)
                  simpa [encNat_apply, Nat.size_eq_bits_len] using hvs
                have hrs' : (encList encNat row).length ≤ row.length * (4 * p.1.1 + 1) := by
                  simpa [show 2 * (2 * p.1.1) + 1 = 4 * p.1.1 + 1 by omega] using hrs
                exact hrs'.trans (Nat.mul_le_mul_right _ hrl)
            exact hs2.trans (Nat.mul_le_mul_right _ (h3.trans h2_le))
          simp only [encPairItem, length_encProd]
          omega
      refine hsz.trans (Nat.mul_le_mul_right _ (hinv.1.trans (hlen_l.trans ?_)))
      exact Nat.mul_le_mul_right _ hNp)).1
  exact hfold.of_enc_eq fun p => rfl

private theorem computableInPolyTime_rrLevelsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t))
    (hBiv : ∀ a, BivBounded (r_tr a) (Q a)) :
    ComputableInPolyTime (fun a => rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encProd (encList encNat) (encList (encList encNat)))) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encL := encList encPairItem
  have hinit : ComputableInPolyTime
      (fun a => if bivIsZeroWord (r_tr a) (Q a) then [] else [([], stripXWord (r_tr a) (Q a))])
      encIn encL := by
    have hz := computableInPolyTime_bivIsZeroWord.comp (hr.prod hQ)
    have hstrip := computableInPolyTime_stripXWord.comp (hr.prod hQ)
    have hp0 : ComputableInPolyTime (fun a : γ => ([], stripXWord (r_tr a) (Q a)))
        encIn encPairItem :=
      (const (encOut := encList encNat) []).prod hstrip
    have hsingle : ComputableInPolyTime
        (fun a : γ => [([], stripXWord (r_tr a) (Q a))]) encIn encL :=
      hp0.cons' (const (encOut := encL) [])
    exact (ite_decide hz (const (encOut := encL) []) hsingle).of_enc_eq fun _ => rfl
  have hstep := computableInPolyTime_rrStepWord
  have hN := ((length_bits.comp (of_eq (f := encList (encList encNat)) (encOut := encBits)
    fun _ => rfl)).comp hQ).polyBounded
  have hiter := (iterateWith_spec (par := fun a => (r_tr a, Qsize a)) (count := k_rs)
    (init := fun a => if bivIsZeroWord (r_tr a) (Q a) then []
      else [([], stripXWord (r_tr a) (Q a))])
    (step := fun rq L => rrStepWord rq.1 rq.2 L)
    (hr.prod hQsize) hk hinit hstep
    (fun a i L => L = rrLevelsWord (r_tr a) (Qsize a) i (Q a))
    (fun a => by simp [rrLevelsWord])
    (fun a i L _ hL => by
      subst hL
      simp [rrLevelsWord, Function.iterate_succ_apply'])
    (size := fun a =>
      ((encList (encList encNat) (Q a)).length + 1) *
        (2 * (2 * (k_rs a * (4 * r_tr a + 1)) +
          ((encList (encList encNat) (Q a)).length *
            (2 * (((encList (encList encNat) (Q a)).length +
              k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1)) + 2) + 1))
    ((hN.add (PolyBounded.const 1)).mul
      ((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul
            (hk.polyBounded.mul (((PolyBounded.const 4).mul hr.polyBounded).add
              (PolyBounded.const 1)))).add
          (hN.mul
            ((PolyBounded.const 2).mul
              ((hN.add (hk.polyBounded.mul hN)).mul
                (((PolyBounded.const 4).mul hr.polyBounded).add (PolyBounded.const 1)))
              |>.add (PolyBounded.const 1)))
          |>.add (PolyBounded.const 2))
        |>.add (PolyBounded.const 1)))
    (fun a i L hi hL => by
      subst hL
      obtain ⟨t, ht_r, ht_Q⟩ := ht a
      have hBiv_t : BivBounded (3 ^ t) (Q a) := ht_r ▸ hBiv a
      have hlen : (rrLevelsWord (r_tr a) (Qsize a) i (Q a)).length ≤ (Q a).length + 1 := by
        have hlen0 := rrLevelsWord_length_le t hBiv_t i
        rwa [← ht_Q, ← ht_r] at hlen0
      have hN_len : (Q a).length ≤ (encList (encList encNat) (Q a)).length :=
        q_len_le_encList_len (Q a)
      have hM_len : maxRowLen (Q a) ≤ (encList (encList encNat) (Q a)).length :=
        maxRowLen_le fun row hrow => row_len_le_encList_len (Q a) hrow
      have hsz := length_encList_le encPairItem
        (rrLevelsWord (r_tr a) (Qsize a) i (Q a))
        (b := 2 * (k_rs a * (4 * r_tr a + 1)) +
          ((encList (encList encNat) (Q a)).length *
            (2 * (((encList (encList encNat) (Q a)).length +
              k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1)) + 2)
        fun item hitem => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := rrLevelsWord_rowBounds (r_tr a) (Qsize a) (Q a) i
            (hBiv a) item hitem
          have hi1 : (encList encNat item.1).length ≤ k_rs a * (4 * r_tr a + 1) := by
            have hs1 := length_encList_le encNat item.1 (b := 2 * r_tr a) fun v hv => by
              have hvs : v.size ≤ 2 * r_tr a := Nat.size_le.2 (h1 v hv)
              simpa [encNat_apply, Nat.size_eq_bits_len] using hvs
            have hs1' : (encList encNat item.1).length ≤ item.1.length * (4 * r_tr a + 1) := by
              simpa [show 2 * (2 * r_tr a) + 1 = 4 * r_tr a + 1 by omega] using hs1
            exact hs1'.trans (by rw [h3]; exact Nat.mul_le_mul_right _ hi)
          have hi2 : (encList (encList encNat) item.2).length ≤
              (encList (encList encNat) (Q a)).length *
                (2 * (((encList (encList encNat) (Q a)).length +
                  k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1)) + 1) := by
            have hs2 := length_encList_le (encList encNat) item.2
              (b := ((encList (encList encNat) (Q a)).length +
                k_rs a * (encList (encList encNat) (Q a)).length) * (4 * r_tr a + 1))
              fun row hr_m => by
                have hrl : row.length ≤ (encList (encList encNat) (Q a)).length +
                    k_rs a * (encList (encList encNat) (Q a)).length := by
                  have := (le_maxRowLen_of_mem hr_m).trans h5
                  exact this.trans (Nat.add_le_add hM_len (Nat.mul_le_mul hi hN_len))
                have hrs := length_encList_le encNat row (b := 2 * r_tr a) fun v hv => by
                  have hvs : v.size ≤ 2 * r_tr a := Nat.size_le.2 (h2 row hr_m v hv)
                  simpa [encNat_apply, Nat.size_eq_bits_len] using hvs
                have hrs' : (encList encNat row).length ≤ row.length * (4 * r_tr a + 1) := by
                  simpa [show 2 * (2 * r_tr a) + 1 = 4 * r_tr a + 1 by omega] using hrs
                exact hrs'.trans (Nat.mul_le_mul_right _ hrl)
            exact hs2.trans (Nat.mul_le_mul_right _ (h4.trans hN_len))
          simp only [encPairItem, length_encProd]
          omega
      exact hsz.trans (Nat.mul_le_mul_right _ (hlen.trans (Nat.add_le_add_right hN_len 1))))).1
  exact hiter.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_rrRootsWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs : γ → ℕ} {Q : γ → List (List ℕ)}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn (encList (encList encNat)))
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t))
    (hBiv : ∀ a, BivBounded (r_tr a) (Q a)) :
    ComputableInPolyTime (fun a => rrRootsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      encIn (encList (encList encNat)) := by
  let encPairItem := encProd (encList encNat) (encList (encList encNat))
  let encL := encList encPairItem
  have hlev := computableInPolyTime_rrLevelsWord hr hQsize hk hQ ht hBiv
  have hfold_eq : ∀ a, rrRootsWord (r_tr a) (Qsize a) (k_rs a) (Q a) =
      (rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a)).foldl (fun acc p =>
        if rowIsZeroWord (r_tr a) (p.2.getD 0 []) then acc ++ [p.1] else acc) [] := by
    intro a
    rw [rrRootsWord]
    symm
    exact foldl_snoc_ite (rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))
      (fun p => rowIsZeroWord (r_tr a) (p.2.getD 0 [])) Prod.fst []
  let step : ℕ → List (List ℕ) → List ℕ × List (List ℕ) → List (List ℕ) :=
    fun r acc p => if rowIsZeroWord r (p.2.getD 0 []) then acc ++ [p.1] else acc
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (List ℕ)) × (List ℕ × List (List ℕ)) => step q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList (encList encNat))) encPairItem)
      (encList (encList encNat)) := by
    have hq := fst (encProd encUnary (encList (encList encNat))) encPairItem
    have hp := snd (encProd encUnary (encList (encList encNat))) encPairItem
    have hr' := (fst encUnary (encList (encList encNat))).comp hq
    have hacc := (snd encUnary (encList (encList encNat))).comp hq
    have hp1 := (fst (encList encNat) (encList (encList encNat))).comp hp
    have hp2 := (snd (encList encNat) (encList (encList encNat))).comp hp
    have hrow0 := listGetDWithInput hp2 (const 0) []
    have hcond := computableInPolyTime_rowIsZeroWord.comp (hr'.prod hrow0)
    have hsnoc := listSnocWith hacc hp1
    exact (ite_decide hcond hsnoc hacc).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encPairItem)
    (encB := encList (encList encNat)) (encL := encL) (encP := encUnary)
    hr hlev (const []) (step := step) hstep
    (fun a l st =>
      st.length ≤ l.length ∧
        ∀ cs ∈ st, ∃ p ∈ rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a), cs = p.1)
    (fun _ => ⟨by simp, fun _ h => absurd h List.not_mem_nil⟩)
    (fun a l st p hp_mem hinv => by
      dsimp only [step]
      obtain ⟨tl, htl⟩ := hp_mem
      have hp_in : p ∈ rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a) := by
        rw [← htl]; simp
      split_ifs
      · refine ⟨by simp; omega, fun cs hcs => ?_⟩
        rcases List.mem_append.mp hcs with h1 | h2
        · exact hinv.2 cs h1
        · rw [List.mem_singleton] at h2
          exact ⟨p, hp_in, h2⟩
      · exact ⟨by simp; omega, hinv.2⟩)
    (size := fun a =>
      (encL (rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))).length *
        (2 * (encL (rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a))).length + 1))
    (by
      have hN := ((length_bits.comp (of_eq (f := encL) (encOut := encBits) fun _ => rfl)).comp
        hlev).polyBounded
      exact hN.mul (((PolyBounded.const 2).mul hN).add (PolyBounded.const 1)))
    (fun a l st hpref hinv => by
      set L := rrLevelsWord (r_tr a) (Qsize a) (k_rs a) (Q a)
      have hlen_l : l.length ≤ L.length := hpref.length_le
      have hLN : L.length ≤ (encL L).length := SizedListEncoding.length_le encPairItem L
      have hsz := length_encList_le (encList encNat) st (b := (encL L).length) fun cs hcs => by
        obtain ⟨p, hp_in, rfl⟩ := hinv.2 cs hcs
        have hp_sz : (encPairItem p).length ≤ (encL L).length :=
          SizedListEncoding.length_elem_le L p hp_in
        have hp1_sz : (encList encNat p.1).length ≤ (encPairItem p).length := by
          simp [encPairItem]; omega
        exact hp1_sz.trans hp_sz
      exact hsz.trans (Nat.mul_le_mul_right _ (hinv.1.trans (hlen_l.trans hLN))))).1
  exact hfold.of_enc_eq fun a => congrArg (encList (encList encNat)) (hfold_eq a)

/-! ### 4. Concatenated RS ∘ Hadamard encoder, decoder, and `ListDecodes` -/

/-- Word-level concatenated RS ∘ Hadamard codeword evaluation at `zBits`. -/
def rsHadamardEncodeWord (r_tr k_rs : ℕ) (xBits zBits : List Bool) : Bool :=
  let w := 2 * r_tr
  let cs := (List.range k_rs).map fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)
  let α := Turing.MultiTapeTM.ofBits (zBits.take w)
  let β := Turing.MultiTapeTM.ofBits ((zBits.drop w).take w)
  hadamardDotWord (evalPolyGFWord r_tr cs α) β

/-- Convert natural `v` into `w` LSB-first Booleans (`v.testBit 0, ..., v.testBit (w - 1)`). -/
def wordToLowBits (w v : ℕ) : List Bool :=
  (List.range w).map fun j => v.bits.getD j false

/-- Flatten `k_rs` word coefficients (`< 2 ^ w`) into `k_rs * w` LSB-first Booleans. -/
def wordsToBits (k_rs w : ℕ) (cs : List ℕ) : List Bool :=
  (List.range k_rs).foldl (fun acc i => acc ++ wordToLowBits w (cs.getD i 0)) []

/-- Word-level Sudan + Roth–Ruckenstein candidate root list. -/
def rsHadamardRootsWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) : List (List ℕ) :=
  rrRootsWord r_tr Qsize k_rs (sudanBoxBivWord r_tr Qsize M table)

/-- Word-level `k`-th decoded `k_rs * (2 * r_tr)`-bit message from `rsHadamardRootsWord`. -/
def rsHadamardDecodeWord (r_tr Qsize k_rs M : ℕ) (table : List Bool) (k : ℕ) : List Bool :=
  wordsToBits k_rs (2 * r_tr) ((rsHadamardRootsWord r_tr Qsize k_rs M table).getD k [])

private theorem computableInPolyTime_decodeNatSegments :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool =>
        (List.range p.1.1).map fun i =>
          Turing.MultiTapeTM.ofBits ((p.2.drop (i * p.1.2)).take p.1.2))
      (encProd (encProd encUnary encUnary) encBits) (encList encNat) := by
  let encKW := encProd encUnary encUnary
  let encIn := encProd encKW encBits
  have hk := (fst encUnary encUnary).comp (fst encKW encBits)
  refine (mapWithInput (range.comp hk) ?_).of_enc_eq fun _ => rfl
  have hin := fst encIn encUnary
  have hi := snd encIn encUnary
  have hw := (snd encUnary encUnary).comp ((fst encKW encBits).comp hin)
  have hbits := (snd encKW encBits).comp hin
  have hstart := unary_mul.comp (hi.prod hw)
  exact (bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hbits hstart) hw)).of_enc_eq
    fun _ => rfl

theorem computableInPolyTime_rsHadamardEncodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr k_rs : γ → ℕ} {xBits zBits : γ → List Bool}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hx : ComputableInPolyTime xBits encIn encBits)
    (hz : ComputableInPolyTime zBits encIn encBits) :
    ComputableInPolyTime
      (fun a => rsHadamardEncodeWord (r_tr a) (k_rs a) (xBits a) (zBits a))
      encIn encBool := by
  have hw := unary_mul.comp ((const 2).prod hr)
  have hcs := (computableInPolyTime_decodeNatSegments.comp
    ((hk.prod hw).prod hx)).of_enc_eq fun _ => rfl
  have hα := (bitsToNat.comp (bitsTakeWithInput hz hw)).of_enc_eq fun _ => rfl
  have hβ := (bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hz hw) hw)).of_enc_eq
    fun _ => rfl
  have hy := (computableInPolyTime_evalPolyGFWord.comp ((hr.prod hα).prod hcs)).of_enc_eq
    fun _ => rfl
  exact (computableInPolyTime_hadamardDotWord.comp (hy.prod hβ)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_wordToLowBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
      (encProd encUnary encNat) encBits := by
  let encIn := encProd encUnary encNat
  have hw := fst encUnary encNat
  have hmap : ComputableInPolyTime (fun p : ℕ × ℕ => wordToLowBits p.1 p.2)
      (encProd encUnary encNat) (encList encBool) := by
    refine (mapWithInput (range.comp hw) ?_).of_enc_eq fun _ => rfl
    have hv := (snd encUnary encNat).comp (fst encIn encUnary)
    have hj := snd encIn encUnary
    have hbits := (of_eq (f := Nat.bits) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp hv
    exact bitsGetDWithInput hbits hj false
  exact ((bits_encList_polyTime encBool).2.comp hmap).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_wordsToBits :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => wordsToBits p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encNat)) encBits := by
  let encKW := encProd encUnary encUnary
  let encIn := encProd encKW (encList encNat)
  have hkw := fst encKW (encList encNat)
  have hk := (fst encUnary encUnary).comp hkw
  have hw := (snd encUnary encUnary).comp hkw
  have hcs := snd encKW (encList encNat)
  let step : (ℕ × List ℕ) → List Bool → ℕ → List Bool :=
    fun wcs acc i => acc ++ wordToLowBits wcs.1 (wcs.2.getD i 0)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × ℕ => step q.1.1 q.1.2 q.2)
      (encProd (encProd (encProd encUnary (encList encNat)) encBits) encUnary) encBits := by
    have hq := fst (encProd (encProd encUnary (encList encNat)) encBits) encUnary
    have hi := snd (encProd (encProd encUnary (encList encNat)) encBits) encUnary
    have hwcs := (fst (encProd encUnary (encList encNat)) encBits).comp hq
    have hacc := (snd (encProd encUnary (encList encNat)) encBits).comp hq
    have hw' := (fst encUnary (encList encNat)).comp hwcs
    have hcs' := (snd encUnary (encList encNat)).comp hwcs
    have hword := (computableInPolyTime_wordToLowBits.comp
      (hw'.prod (listGetDWithInput hcs' hi 0))).of_enc_eq fun _ => rfl
    exact (bitsAppend hacc hword).of_enc_eq fun _ => rfl
  have hfold := (foldlWith_spec (encIn := encIn) (encA := encUnary) (encB := encBits)
    (encL := encList encUnary) (encP := encProd encUnary (encList encNat))
    (par := fun p => (p.1.2, p.2)) (list := fun p => List.range p.1.1)
    (init := fun _ => []) (step := step)
    (hw.prod hcs) (range.comp hk) (const []) hstep
    (fun p l st => st.length = l.length * p.1.2)
    (fun _ => by simp)
    (fun p l st i _ hst => by
      dsimp only [step]
      simp only [List.length_append, wordToLowBits, List.length_map, List.length_range,
        List.length_singleton, Nat.succ_mul]
      omega)
    (size := fun p => p.1.1 * p.1.2)
    (hk.polyBounded.mul hw.polyBounded)
    (fun p l st hpref hinv => by
      have hlen_l : l.length ≤ p.1.1 := by simpa using hpref.length_le
      simp only [encBits_apply, hinv]
      exact Nat.mul_le_mul_right _ hlen_l)).1
  exact hfold.of_enc_eq fun _ => rfl

theorem computableInPolyTime_rsHadamardDecodeWord {γ : Type} {encIn : γ ↪ List Bool}
    {r_tr Qsize k_rs M : γ → ℕ} {table : γ → List Bool} {k : γ → ℕ}
    (hr : ComputableInPolyTime r_tr encIn encUnary)
    (hQsize : ComputableInPolyTime Qsize encIn encUnary)
    (hk : ComputableInPolyTime k_rs encIn encUnary)
    (hM : ComputableInPolyTime M encIn encUnary)
    (htbl : ComputableInPolyTime table encIn encBits)
    (hkIdx : ComputableInPolyTime k encIn encUnary)
    (ht : ∀ a, ∃ t, r_tr a = 3 ^ t ∧ Qsize a = 2 ^ (2 * 3 ^ t)) :
    ComputableInPolyTime
      (fun a => rsHadamardDecodeWord (r_tr a) (Qsize a) (k_rs a) (M a) (table a) (k a))
      encIn encBits := by
  have hbiv := (computableInPolyTime_sudanBoxBivWord.comp
    (((hr.prod hQsize).prod hM).prod htbl)).of_enc_eq fun _ => rfl
  have hroots := computableInPolyTime_rrRootsWord hr hQsize hk hbiv ht
    fun a => bivBounded_sudanBoxBivWord (r_tr a) (Qsize a) (M a) (table a)
  have hcs := listGetDWithInput hroots hkIdx []
  have hw := unary_mul.comp ((const 2).prod hr)
  exact (computableInPolyTime_wordsToBits.comp ((hk.prod hw).prod hcs)).of_enc_eq fun _ => rfl

/-- Polynomial in `(TrinomialField t)[X]` associated to message `x : BitString (k_rs * w)`. -/
noncomputable def rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    Polynomial (TrinomialField t) :=
  polyOfCoeffs (List.ofFn fun i : Fin k_rs =>
    (TrinomialField.equivBits t).symm (BitString.block x i))

private theorem degree_rsPolyOfMsg_lt (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t))) :
    (rsPolyOfMsg t k_rs x).degree < k_rs := by
  rcases eq_or_ne (rsPolyOfMsg t k_rs x) 0 with h0 | hne
  · rw [h0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe k_rs
  · have hnat : (rsPolyOfMsg t k_rs x).natDegree < k_rs := by
      have hkpos : 0 < k_rs := by
        by_contra h0k
        have hk0 : k_rs = 0 := by omega
        subst hk0
        apply hne
        simp [rsPolyOfMsg, polyOfCoeffs_nil]
      have hle : (rsPolyOfMsg t k_rs x).natDegree ≤ k_rs - 1 := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
        rw [rsPolyOfMsg, coeff_polyOfCoeffs, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega), Option.getD_none]
      omega
    exact (Polynomial.natDegree_lt_iff_degree_lt hne).mp hnat

private theorem coeff_rsPolyOfMsg (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (i : Fin k_rs) :
    (rsPolyOfMsg t k_rs x).coeff i.val =
      (TrinomialField.equivBits t).symm (BitString.block x i) := by
  rw [rsPolyOfMsg, coeff_polyOfCoeffs, List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_ofFn]

/-- Concatenated RS ∘ Hadamard encoder over `TrinomialField t`. -/
noncomputable def rsHadamardEncode (t k_rs : ℕ) (x : BitString (k_rs * (2 * 3 ^ t)))
    (z : BitString (2 * (2 * 3 ^ t))) : Bool :=
  let P := rsPolyOfMsg t k_rs x
  let α := (TrinomialField.equivBits t).symm (BitString.block z 0)
  let β := BitString.block z 1
  BitString.hadamardCode (TrinomialField.equivBits t (P.eval α)) β

/-- Concatenated RS ∘ Hadamard Sudan + Roth–Ruckenstein list decoder over `TrinomialField t`. -/
noncomputable def rsHadamardDecode (t k_rs M : ℕ)
    (f : BitString (2 * (2 * 3 ^ t)) → Bool) (k : Fin (4 * M ^ 3)) :
    BitString (k_rs * (2 * 3 ^ t)) :=
  let w := 2 * 3 ^ t
  let table : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  BitString.ofList (k_rs * w) (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table k.val)

/-- Concatenated RS ∘ Hadamard `ListCode` over `TrinomialField t`. -/
noncomputable def rsHadamardListCode (t k_rs M : ℕ) :
    ListCode (BitString (k_rs * (2 * 3 ^ t))) (BitString (2 * (2 * 3 ^ t))) Bool (4 * M ^ 3) where
  encode := rsHadamardEncode t k_rs
  decode := rsHadamardDecode t k_rs M

theorem rsHadamardEncode_eq_rsHadamardEncodeWord (t k_rs : ℕ) (xBits zBits : List Bool) :
    rsHadamardEncode t k_rs (BitString.ofList (k_rs * (2 * 3 ^ t)) xBits)
        (BitString.ofList (2 * (2 * 3 ^ t)) zBits) =
      rsHadamardEncodeWord (3 ^ t) k_rs xBits zBits := by
  dsimp only [rsHadamardEncode, rsHadamardEncodeWord]
  set w := 2 * 3 ^ t
  set x := BitString.ofList (k_rs * w) xBits
  set z := BitString.ofList (2 * w) zBits
  have hcs :
      (List.range k_rs).map (fun i => Turing.MultiTapeTM.ofBits ((xBits.drop (i * w)).take w)) =
        (List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i)).map
          fun c => (TrinomialField.equivFin t c).val := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hilt : i < k_rs := by simpa using hi
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_def]
    rw [ofBits_take_drop_eq_val_equivFin k_rs w xBits hilt, val_equivFin_equivBits_symm]
  have hα_of : Turing.MultiTapeTM.ofBits (zBits.take w) =
      (TrinomialField.equivFin t
        ((TrinomialField.equivBits t).symm (BitString.block z 0))).val := by
    have h0 := ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 0) (by decide)
    simpa [Nat.zero_mul, List.drop_zero, val_equivFin_equivBits_symm, z, w] using h0
  have hβ_of : Turing.MultiTapeTM.ofBits ((zBits.drop w).take w) =
      (BitString.equivFin w (BitString.block z 1)).val := by
    have h1 := ofBits_take_drop_eq_val_equivFin 2 w zBits (i := 1) (by decide)
    simpa [Nat.one_mul, z, w] using h1
  rw [hcs, hα_of, hβ_of]
  change BitString.hadamardCode
      (TrinomialField.equivBits t
        ((rsPolyOfMsg t k_rs x).eval ((TrinomialField.equivBits t).symm (BitString.block z 0))))
      (BitString.block z 1) =
    hadamardDotWord
      (evalPolyGFWord (3 ^ t)
        ((List.ofFn fun i : Fin k_rs => (TrinomialField.equivBits t).symm (BitString.block x i)).map
          fun c => (TrinomialField.equivFin t c).val)
        (TrinomialField.equivFin t ((TrinomialField.equivBits t).symm (BitString.block z 0))).val)
      (BitString.equivFin w (BitString.block z 1)).val
  rw [evalPolyGFWord_equivFin]
  change BitString.hadamardCode
      (TrinomialField.equivBits t
        ((rsPolyOfMsg t k_rs x).eval ((TrinomialField.equivBits t).symm (BitString.block z 0))))
      (BitString.block z 1) =
    hadamardDotWord
      (TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val
      (BitString.equivFin w (BitString.block z 1)).val
  have hy_lt : (TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
      ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val < 2 ^ w :=
    (TrinomialField.equivFin t _).isLt
  have hβ_lt : (BitString.equivFin w (BitString.block z 1)).val < 2 ^ w :=
    (BitString.equivFin w _).isLt
  rw [hadamardDotWord_eq hy_lt hβ_lt]
  have hy_eq : (BitString.equivFin w).symm
      ⟨(TrinomialField.equivFin t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0)))).val, hy_lt⟩ =
      TrinomialField.equivBits t ((rsPolyOfMsg t k_rs x).eval
        ((TrinomialField.equivBits t).symm (BitString.block z 0))) :=
    equivFin_symm_val_equivFin t _
  have hβ_eq : (BitString.equivFin w).symm
      ⟨(BitString.equivFin w (BitString.block z 1)).val, hβ_lt⟩ = BitString.block z 1 :=
    (BitString.equivFin w).symm_apply_apply _
  rw [hy_eq, hβ_eq]

private theorem wordsToBits_eq_list_ofFn (k_rs w : ℕ) (cs : List ℕ) :
    wordsToBits k_rs w cs =
      List.ofFn ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i =>
        fun j => (cs.getD i.val 0).testBit j.val) := by
  dsimp only [wordsToBits]
  have hgen : ∀ n : ℕ,
      (List.range n).foldl (fun acc i => acc ++ wordToLowBits w (cs.getD i 0)) [] =
        List.ofFn (fun p : Fin (n * w) =>
          (cs.getD (p.val / w) 0).testBit (p.val % w)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      refine List.ext_getElem (by simp [wordToLowBits, Nat.succ_mul]) fun idx hidx _ => ?_
      have hlt : idx < n * w + w := by simpa [wordToLowBits, Nat.succ_mul] using hidx
      simp only [List.getElem_ofFn, wordToLowBits]
      by_cases hleft : idx < n * w
      · rw [List.getElem_append_left (by simpa using hleft)]
        simp
      · rw [List.getElem_append_right (by simpa using hleft)]
        have hwpos : 0 < w := by omega
        have hsub : idx - n * w < w := by omega
        simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
        rw [Turing.MultiTapeTM.BinarySub.bits_getD]
        have hdiv : idx / w = n := by
          have : idx = w * n + (idx - n * w) := by rw [Nat.mul_comm w n]; omega
          rw [this, Nat.mul_add_div hwpos, Nat.div_eq_of_lt hsub, add_zero]
        have hmod : idx % w = idx - n * w := by
          have : idx = w * n + (idx - n * w) := by rw [Nat.mul_comm w n]; omega
          conv_lhs => rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
        rw [hdiv, hmod]
  rw [hgen k_rs]
  refine List.ext_getElem (by simp) fun idx hidx _ => ?_
  have hlt : idx < k_rs * w := by simpa using hidx
  have hwpos : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by omega
    simp [hw0] at hlt
  simp only [List.getElem_ofFn]
  set p : Fin (k_rs * w) := ⟨idx, hlt⟩
  let i : Fin k_rs := ⟨idx / w, (Nat.div_lt_iff_lt_mul hwpos).mpr hlt⟩
  let j : Fin w := ⟨idx % w, Nat.mod_lt _ hwpos⟩
  have hp_eq : p = finProdFinEquiv (i, j) := by
    ext
    change idx = idx % w + w * (idx / w)
    rw [Nat.add_comm]
    exact (Nat.div_add_mod idx w).symm
  have hblk :
      BitString.block ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) i j =
      ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) (finProdFinEquiv (i, j)) := rfl
  rw [← hp_eq] at hblk
  have hblk_apply :
      BitString.block ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val) i j = (cs.getD i.val 0).testBit j.val := by
    change ((BitString.blocksEquiv (m := k_rs) (k := w))
      ((BitString.blocksEquiv (m := k_rs) (k := w)).symm fun i j =>
        (cs.getD i.val 0).testBit j.val)) i j = _
    rw [Equiv.apply_symm_apply]
  rw [← hblk, hblk_apply]

private theorem rsHadamardInnerPointsWord_congr_table {Qsize M : ℕ} {t₁ t₂ : List Bool}
    (h : ∀ idx < Qsize * Qsize, t₁.getD idx false = t₂.getD idx false) :
    rsHadamardInnerPointsWord Qsize M t₁ = rsHadamardInnerPointsWord Qsize M t₂ := by
  rw [rsHadamardInnerPointsWord_eq_flatMap, rsHadamardInnerPointsWord_eq_flatMap]
  refine List.flatMap_congr fun α hα => ?_
  have hα_lt : α < Qsize := List.mem_range.mp hα
  congr 1
  refine List.filter_congr fun y _ => ?_
  have hagree : hadamardAgreeWord Qsize α t₁ y = hadamardAgreeWord Qsize α t₂ y := by
    rw [hadamardAgreeWord, hadamardAgreeWord, List.countP_eq_length_filter,
      List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun β hβ => ?_
    have hβ_lt : β < Qsize := List.mem_range.mp hβ
    have hidx : α + β * Qsize < Qsize * Qsize := by
      have h1 : β + 1 ≤ Qsize := hβ_lt
      calc α + β * Qsize < Qsize + β * Qsize := Nat.add_lt_add_right hα_lt _
        _ = (β + 1) * Qsize := by ring
        _ ≤ Qsize * Qsize := Nat.mul_le_mul_right _ h1
    rw [h _ hidx]
  rw [hagree]

theorem list_ofFn_rsHadamardDecode_eq_decodeWord (t k_rs M : ℕ) (table : List Bool)
    (k : Fin (4 * M ^ 3)) :
    List.ofFn ((rsHadamardListCode t k_rs M).decode
        (fun z => table.getD (BitString.equivFin (2 * (2 * 3 ^ t)) z).val false) k) =
      rsHadamardDecodeWord (3 ^ t) (2 ^ (2 * 3 ^ t)) k_rs M table k.val := by
  dsimp only [rsHadamardListCode, rsHadamardDecode]
  set w := 2 * 3 ^ t
  let table' : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) =>
      table.getD (BitString.equivFin (2 * w) ((BitString.equivFin (2 * w)).symm i)).val false
  have hlen :
      (rsHadamardDecodeWord (3 ^ t) (2 ^ w) k_rs M table' k.val).length = k_rs * w := by
    dsimp only [rsHadamardDecodeWord]
    rw [wordsToBits_eq_list_ofFn, List.length_ofFn]
  rw [BitString.ofFn_ofList hlen]
  have hpts : rsHadamardInnerPointsWord (2 ^ w) M table' =
      rsHadamardInnerPointsWord (2 ^ w) M table := by
    refine rsHadamardInnerPointsWord_congr_table fun idx hidx => ?_
    have hlt : idx < 2 ^ (2 * w) := by
      rw [two_mul, pow_add]
      exact hidx
    dsimp only [table']
    rw [getD_ofFn_eq, dite_eq_left hlt, Equiv.apply_symm_apply]
  dsimp only [rsHadamardDecodeWord, rsHadamardRootsWord, sudanBoxBivWord, sudanBoxRowsWord]
  rw [hpts]

private theorem boxIdx_lt_local {A_X B_Y a b : ℕ} (ha : a < A_X) (hb : b < B_Y) :
    b * A_X + a < A_X * B_Y := by
  have hmul : (b + 1) * A_X ≤ B_Y * A_X := Nat.mul_le_mul_right A_X hb
  rw [Nat.mul_comm B_Y A_X] at hmul
  nlinarith

private theorem coeff_coeff_sudanBoxBivWord (t M : ℕ)
    (f : BitString (2 * (2 * 3 ^ t)) → Bool) (table : List Bool)
    (htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ (2 * 3 ^ t), ∀ hβ : β < 2 ^ (2 * 3 ^ t),
      table.getD (α + β * 2 ^ (2 * 3 ^ t)) false =
        f ((BitString.blocksEquiv (m := 2) (k := 2 * 3 ^ t)).symm fun i =>
          if i = 0 then (BitString.equivFin (2 * 3 ^ t)).symm ⟨α, hα⟩
          else (BitString.equivFin (2 * 3 ^ t)).symm ⟨β, hβ⟩))
    (a b : ℕ) :
    let w := 2 * 3 ^ t
    let A_X := 2 ^ w / (2 * M)
    let B_Y := 4 * M ^ 3
    let g : TrinomialField t → BitString w → Bool := fun a b =>
      f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t a else b)
    let pts := rsHadamardInnerPoints (TrinomialField.equivBits t) (enumTrinomialField t) M g
    let mat : Matrix (Fin pts.length) (Fin (A_X * B_Y)) (TrinomialField t) :=
      fun row col => (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X)
    ((polyOfBivWord t (sudanBoxBivWord (3 ^ t) (2 ^ w) M table)).coeff b).coeff a =
      if h : a < A_X ∧ b < B_Y then
        Cslib.LinearAlgebra.kernelVec mat ⟨b * A_X + a, boxIdx_lt_local h.1 h.2⟩
      else 0 := by
  intro w A_X B_Y g pts mat
  have hpts' :
      rsHadamardInnerPointsWord (2 ^ w) M table =
        pts.map fun p =>
          ((TrinomialField.equivFin t p.1).val, (TrinomialField.equivFin t p.2).val) :=
    rsHadamardInnerPointsWord_equiv t M f table htable
  have hrows :
      sudanBoxRowsWord (3 ^ t) (2 ^ w) M table =
        List.ofFn fun i : Fin pts.length =>
          List.ofFn fun col : Fin (A_X * B_Y) =>
            (TrinomialField.equivFin t (mat i col)).val := by
    dsimp only [sudanBoxRowsWord]
    rw [hpts']
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    refine List.ext_getElem (by simp [A_X, B_Y]) fun col hcol _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, mat]
    rw [gfPowWord_equivFin, gfPowWord_equivFin, trinomialMul_equivFin]
  have hvec :
      kernelVecWord (3 ^ t) (A_X * B_Y) (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table) =
        List.ofFn fun col : Fin (A_X * B_Y) =>
          (TrinomialField.equivFin t (Cslib.LinearAlgebra.kernelVec mat col)).val := by
    rw [hrows]
    exact kernelVecWord_equivFin mat
  rw [coeff_polyOfBivWord, coeff_polyOfRowWord, sudanBoxBivWord]
  by_cases hba : a < A_X ∧ b < B_Y
  · have hmul_lt : b * A_X + a < A_X * B_Y := boxIdx_lt_local hba.1 hba.2
    have hb_row :
        (bivOfBoxVecWord A_X B_Y
            (kernelVecWord (3 ^ t) (A_X * B_Y)
              (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table))).getD b [] =
          (List.range A_X).map fun a =>
            (kernelVecWord (3 ^ t) (A_X * B_Y)
              (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table)).getD (b * A_X + a) 0 := by
      rw [bivOfBoxVecWord, List.getD_eq_getElem _ _ (by simp [hba.2]), List.getElem_map,
        List.getElem_range]
    rw [dite_eq_left hba, hb_row, List.getD_eq_getElem _ _ (by simp [hba.1]), List.getElem_map,
      List.getElem_range, hvec, getD_ofFn_eq, dite_eq_left hmul_lt]
    simp only [fieldOfWord, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (TrinomialField.equivFin t _).isLt, Fin.eta, Equiv.symm_apply_apply]
  · rw [dite_eq_right hba]
    by_cases hb : b < B_Y
    · have ha : ¬ a < A_X := fun ha' => hba ⟨ha', hb⟩
      have hb_row :
          (bivOfBoxVecWord A_X B_Y
              (kernelVecWord (3 ^ t) (A_X * B_Y)
                (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table))).getD b [] =
            (List.range A_X).map fun a =>
              (kernelVecWord (3 ^ t) (A_X * B_Y)
                (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table)).getD (b * A_X + a) 0 := by
        rw [bivOfBoxVecWord, List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_map,
          List.getElem_range]
      rw [hb_row, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        Option.getD_none, fieldOfWord_zero]
    · have hb_nil :
          (bivOfBoxVecWord A_X B_Y
              (kernelVecWord (3 ^ t) (A_X * B_Y)
                (sudanBoxRowsWord (3 ^ t) (2 ^ w) M table))).getD b [] = [] := by
        rw [bivOfBoxVecWord, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega), Option.getD_none]
      rw [hb_nil, List.getD_nil, fieldOfWord_zero]

private theorem sudanBox_properties {F : Type*} [Field F] [DecidableEq F]
    (pts : List (F × F)) (A_X B_Y : ℕ) (hB_pos : 0 < B_Y)
    (Q : Polynomial (Polynomial F))
    (hcoeff : ∀ a b : ℕ, (Q.coeff b).coeff a =
      if h : a < A_X ∧ b < B_Y then
        Cslib.LinearAlgebra.kernelVec
          (fun (row : Fin pts.length) (col : Fin (A_X * B_Y)) =>
            (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X))
          ⟨b * A_X + a, boxIdx_lt_local h.1 h.2⟩
      else 0) :
    Q.natDegree < B_Y ∧
      (pts.length < A_X * B_Y → Q ≠ 0) ∧
      (∀ {d : ℕ} {P : Polynomial F} (_ : P.natDegree ≤ d)
        {good : Finset F} (_ : ∀ α ∈ good, (α, P.eval α) ∈ pts)
        (_ : A_X + d * (B_Y - 1) ≤ #good), Q.eval P = 0) := by
  let mat : Matrix (Fin pts.length) (Fin (A_X * B_Y)) F :=
    fun row col => (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X)
  have hQ_biv :
      Q = Cslib.Code.Sudan.bivariateOf (Finset.range A_X ×ˢ Finset.range B_Y) (fun m =>
        if h : m.1 < A_X ∧ m.2 < B_Y then
          Cslib.LinearAlgebra.kernelVec mat ⟨m.2 * A_X + m.1, boxIdx_lt_local h.1 h.2⟩
        else 0) := by
    refine poly_eq_of_coeff_eq fun b => poly_eq_of_coeff_eq fun a => ?_
    rw [hcoeff a b, Cslib.Code.Sudan.coeff_coeff_bivariateOf]
    by_cases h : a < A_X ∧ b < B_Y <;> simp [h, mat]
  have hdeg : Q.natDegree < B_Y := by
    have hle : Q.natDegree ≤ B_Y - 1 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
      ext a
      rw [hcoeff a b, dite_eq_right (by omega), Polynomial.coeff_zero]
    omega
  have hne : pts.length < A_X * B_Y → Q ≠ 0 := by
    intro hlt
    have hA_pos : 0 < A_X := by
      by_contra h0
      have hA0 : A_X = 0 := by omega
      simp [hA0] at hlt
    have hker : LinearMap.ker mat.mulVecLin ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by
        rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
          Fintype.card_fin, Fintype.card_fin])
    obtain ⟨u, hu_ker, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hker
    have hkv_ne : Cslib.LinearAlgebra.kernelVec mat ≠ 0 :=
      Cslib.LinearAlgebra.kernelVec_ne_zero _ ⟨u, hu_ne, LinearMap.mem_ker.mp hu_ker⟩
    obtain ⟨col, hcol⟩ := Function.ne_iff.mp hkv_ne
    intro hQ0
    have hc := congrArg
      (fun R : Polynomial (Polynomial F) => (R.coeff (col.val / A_X)).coeff (col.val % A_X)) hQ0
    rw [hcoeff] at hc
    have hmod : col.val % A_X < A_X := Nat.mod_lt _ hA_pos
    have hdiv : col.val / A_X < B_Y :=
      (Nat.div_lt_iff_lt_mul hA_pos).mpr (Nat.mul_comm A_X B_Y ▸ col.isLt)
    rw [dite_eq_left ⟨hmod, hdiv⟩] at hc
    have hidx : (⟨col.val / A_X * A_X + col.val % A_X, boxIdx_lt_local hmod hdiv⟩ :
        Fin (A_X * B_Y)) = col := Fin.ext (by
      dsimp only
      rw [Nat.mul_comm (col.val / A_X) A_X]
      exact Nat.div_add_mod col.val A_X)
    rw [hidx] at hc
    exact hcol (by simpa [mat] using hc)
  have heval_pt : ∀ p ∈ pts, Q.evalEval p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    by_cases hA : A_X = 0
    · have hQ0 : Q = 0 := by
        refine poly_eq_of_coeff_eq fun b => poly_eq_of_coeff_eq fun a => ?_
        rw [hcoeff a b, dite_eq_right (by omega), Polynomial.coeff_zero, Polynomial.coeff_zero]
      simp [hQ0]
    · have hA_pos : 0 < A_X := Nat.pos_of_ne_zero hA
      have hev : Q.evalEval pts[i].1 pts[i].2 =
          ∑ col : Fin (A_X * B_Y),
            (pts[i].1 ^ (col.val % A_X) * pts[i].2 ^ (col.val / A_X)) *
              Cslib.LinearAlgebra.kernelVec mat col := by
        rw [hQ_biv, Cslib.Code.Sudan.evalEval_bivariateOf, Finset.sum_product_right]
        rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range A_X, _)]
        simp_rw [← Fin.sum_univ_eq_sum_range (fun a => _)]
        let e : Fin B_Y × Fin A_X ≃ Fin (A_X * B_Y) :=
          { toFun := fun q => ⟨q.1.val * A_X + q.2.val, boxIdx_lt_local q.2.isLt q.1.isLt⟩
            invFun := fun col =>
              (⟨col.val / A_X, (Nat.div_lt_iff_lt_mul hA_pos).mpr
                  (Nat.mul_comm A_X B_Y ▸ col.isLt)⟩,
               ⟨col.val % A_X, Nat.mod_lt _ hA_pos⟩)
            left_inv := fun ⟨b, a⟩ => Prod.ext
              (Fin.ext <| by
                dsimp only
                rw [Nat.mul_comm b.val A_X, Nat.mul_add_div hA_pos,
                  Nat.div_eq_of_lt a.isLt, add_zero])
              (Fin.ext <| by
                dsimp only
                rw [Nat.mul_comm b.val A_X, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt])
            right_inv := fun col => Fin.ext (by
              dsimp only
              rw [Nat.mul_comm (col.val / A_X) A_X]
              exact Nat.div_add_mod col.val A_X) }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv e _ _ fun q => ?_
        have hdiv : (e q).val / A_X = q.1.val := by
          change (q.1.val * A_X + q.2.val) / A_X = q.1.val
          rw [Nat.mul_comm q.1.val A_X, Nat.mul_add_div hA_pos,
            Nat.div_eq_of_lt q.2.isLt, add_zero]
        have hmod : (e q).val % A_X = q.2.val := by
          change (q.1.val * A_X + q.2.val) % A_X = q.2.val
          rw [Nat.mul_comm q.1.val A_X, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.isLt]
        rw [dite_eq_left ⟨q.2.isLt, q.1.isLt⟩, hdiv, hmod]
        change Cslib.LinearAlgebra.kernelVec mat (e q) * pts[i].1 ^ q.2.val * pts[i].2 ^ q.1.val =
          pts[i].1 ^ q.2.val * pts[i].2 ^ q.1.val * Cslib.LinearAlgebra.kernelVec mat (e q)
        ring
      rw [hev]
      have hrow := congrFun (Cslib.LinearAlgebra.mulVec_kernelVec mat) ⟨i, hi⟩
      simpa only [Matrix.mulVec, dotProduct, mat, Pi.zero_apply] using hrow
  have heval_poly :
      ∀ {d : ℕ} {P : Polynomial F}, P.natDegree ≤ d →
        ∀ {good : Finset F}, (∀ α ∈ good, (α, P.eval α) ∈ pts) →
          A_X + d * (B_Y - 1) ≤ #good → Q.eval P = 0 := by
    intro d P hP good hgood hcard
    by_cases hA : A_X = 0
    · have hQ0 : Q = 0 := by
        refine poly_eq_of_coeff_eq fun b => poly_eq_of_coeff_eq fun a => ?_
        rw [hcoeff a b, dite_eq_right (by omega), Polynomial.coeff_zero, Polynomial.coeff_zero]
      simp [hQ0]
    · by_contra hQP
      have hwd : Cslib.Code.Sudan.WeightedDegreeLE d ((A_X - 1) + d * (B_Y - 1)) Q := by
        intro a b hab
        have hmem : a < A_X ∧ b < B_Y := by
          by_contra hnot
          exact hab (by rw [hcoeff a b, dite_eq_right hnot])
        have hmul : d * b ≤ d * (B_Y - 1) := Nat.mul_le_mul_left d (by omega)
        omega
      have hdeg_le : (Q.eval P).natDegree ≤ (A_X - 1) + d * (B_Y - 1) := hwd.natDegree_eval_le hP
      have hsub : good ⊆ (Q.eval P).roots.toFinset := by
        intro α hα
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQP, Polynomial.IsRoot,
          Polynomial.eval_eval_eq_evalEval]
        exact heval_pt _ (hgood α hα)
      have hroots_le : #good ≤ (Q.eval P).natDegree :=
        (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      omega
  exact ⟨hdeg, hne, heval_poly⟩

private theorem rsHadamard_good_ge_local {F : Type*} [Fintype F] {w k_rs M : ℕ}
    (hcardF : Fintype.card F = 2 ^ w) (hM : 2 ≤ M)
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ w)
    (g : F → BitString w → Bool) (h : F → BitString w)
    (hagree : (M + 2) * (2 ^ w) ^ 2 ≤ 2 * M * ∑ α : F, hadamardAgreeCount (g α) (h α)) :
    2 ^ w / (2 * M) + max 1 (k_rs - 1) * (4 * M ^ 3 - 1) ≤
      #(Finset.univ.filter fun α : F =>
        (M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (h α)) := by
  classical
  set Qsize := 2 ^ w
  set d := max 1 (k_rs - 1)
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  set good : Finset F := Finset.univ.filter fun α =>
    (M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (h α)
  have hag_le : ∀ α : F, hadamardAgreeCount (g α) (h α) ≤ Qsize := fun α => by
    simpa [hadamardAgreeCount, Qsize, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_le_univ
        (Finset.univ.filter fun β : BitString w => g α β = BitString.hadamardCode (h α) β)
  have hgood_bound : Qsize ≤ #good * (M - 1) := by
    have hsplit : ∑ α : F, hadamardAgreeCount (g α) (h α) =
        (∑ α ∈ good, hadamardAgreeCount (g α) (h α)) +
        (∑ α ∈ goodᶜ, hadamardAgreeCount (g α) (h α)) :=
      (Finset.sum_add_sum_compl good _).symm
    have h1 : 2 * M * ∑ α ∈ good, hadamardAgreeCount (g α) (h α) ≤ #good * (2 * M * Qsize) := by
      rw [Finset.mul_sum]
      calc ∑ α ∈ good, 2 * M * hadamardAgreeCount (g α) (h α)
          ≤ ∑ _α ∈ good, (2 * M * Qsize) := Finset.sum_le_sum fun α _ =>
            Nat.mul_le_mul_left (2 * M) (hag_le α)
        _ = #good * (2 * M * Qsize) := by simp
    have h2 : 2 * M * ∑ α ∈ goodᶜ, hadamardAgreeCount (g α) (h α) ≤
        #goodᶜ * ((M + 1) * Qsize) := by
      rw [Finset.mul_sum]
      calc ∑ α ∈ goodᶜ, 2 * M * hadamardAgreeCount (g α) (h α)
          ≤ ∑ _α ∈ goodᶜ, ((M + 1) * Qsize) := Finset.sum_le_sum fun α hα => by
            have hnot : ¬ ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (h α)) := by
              simpa [good] using hα
            omega
        _ = #goodᶜ * ((M + 1) * Qsize) := by simp
    have hcard_compl : #good + #goodᶜ = Qsize := by rw [Finset.card_add_card_compl, hcardF]
    have htot_g : (M + 2) * Qsize ^ 2 ≤ #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize) := by
      rw [hsplit, mul_add] at hagree
      omega
    have hM1 : 2 * M = (M + 1) + (M - 1) := by omega
    have hsimp : #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize) =
        (M + 1) * Qsize ^ 2 + #good * (M - 1) * Qsize := by
      calc #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize)
          = #good * (((M + 1) + (M - 1)) * Qsize) + #goodᶜ * ((M + 1) * Qsize) := by rw [← hM1]
        _ = (#good + #goodᶜ) * ((M + 1) * Qsize) + #good * (M - 1) * Qsize := by ring
        _ = Qsize * ((M + 1) * Qsize) + #good * (M - 1) * Qsize := by rw [hcard_compl]
        _ = (M + 1) * Qsize ^ 2 + #good * (M - 1) * Qsize := by ring
    rw [hsimp] at htot_g
    have hdiff : Qsize * Qsize ≤ #good * (M - 1) * Qsize := by
      have : (M + 2) * Qsize ^ 2 = (M + 1) * Qsize ^ 2 + Qsize * Qsize := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hdiff (Nat.two_pow_pos w)
  have h1 : 2 * M * A_X ≤ Qsize := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self Qsize (2 * M)
  have h2 : 4 * M * (d * B_Y) ≤ Qsize := by
    calc 4 * M * (d * B_Y) = 16 * d * M ^ 4 := by dsimp only [B_Y]; ring
      _ ≤ Qsize := hQ_large
  have h3 : 4 * M * (A_X + d * B_Y) ≤ 3 * Qsize := by nlinarith
  have h4 : #good * (M - 1) ≤ M * #good :=
    (Nat.mul_le_mul_left _ (Nat.sub_le M 1)).trans_eq (mul_comm _ _)
  have hM_mul : M * (A_X + d * B_Y) ≤ M * #good := by nlinarith
  have hfull_ge : A_X + d * B_Y ≤ #good := Nat.le_of_mul_le_mul_left hM_mul (by omega)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.sub_le B_Y 1)) A_X).trans hfull_ge

private theorem rsHadamard_pts_lt_local {Qsize d M npts : ℕ} (hM : 0 < M) (hd : 1 ≤ d)
    (hQ_large : 16 * d * M ^ 4 ≤ Qsize) (hnpts : npts ≤ Qsize * M ^ 2) :
    npts < (Qsize / (2 * M)) * (4 * M ^ 3) := by
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  have hdiv : Qsize < (A_X + 1) * (2 * M) := by
    have h1 : Qsize < A_X * (2 * M) + 2 * M :=
      Nat.lt_div_mul_add (a := Qsize) (b := 2 * M) (by omega)
    have h2 : (A_X + 1) * (2 * M) = A_X * (2 * M) + 2 * M := by ring
    omega
  have hmul : 2 * (Qsize * M ^ 2) < A_X * B_Y + 4 * M ^ 3 := by
    have h1 : Qsize * (2 * M ^ 2) < ((A_X + 1) * (2 * M)) * (2 * M ^ 2) :=
      Nat.mul_lt_mul_of_pos_right hdiv (by positivity)
    have hl : Qsize * (2 * M ^ 2) = 2 * (Qsize * M ^ 2) := by ring
    have hr : ((A_X + 1) * (2 * M)) * (2 * M ^ 2) = A_X * B_Y + 4 * M ^ 3 := by
      dsimp only [B_Y]; ring
    omega
  have h4M3 : 4 * M ^ 3 < Qsize * M ^ 2 := by
    have h1 : 1 ≤ d * M ^ 3 := Nat.mul_pos hd (pow_pos hM 3)
    have hM4 : 4 * M ^ 3 < 16 * d * M ^ 4 * M ^ 2 := by
      have heq : 16 * d * M ^ 4 * M ^ 2 = (16 * (d * M ^ 3)) * M ^ 3 := by ring
      rw [heq]
      nlinarith
    exact hM4.trans_le (Nat.mul_le_mul_right (M ^ 2) hQ_large)
  omega

private theorem exists_rsHadamardDecode_eq_of_agree {t k_rs M : ℕ} (hM : 2 ≤ M)
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t))
    (x : BitString (k_rs * (2 * 3 ^ t))) (f : BitString (2 * (2 * 3 ^ t)) → Bool)
    (hagree_nat :
      let w := 2 * 3 ^ t
      let g : TrinomialField t → BitString w → Bool := fun a b =>
        f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then TrinomialField.equivBits t a else b)
      (M + 2) * (2 ^ w) ^ 2 ≤
        2 * M * ∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t ((rsPolyOfMsg t k_rs x).eval α))) :
    ∃ k : Fin (4 * M ^ 3), rsHadamardDecode t k_rs M f k = x := by
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let P := rsPolyOfMsg t k_rs x
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let pts := rsHadamardInnerPoints (TrinomialField.equivBits t) (enumTrinomialField t) M g
  have hfull : ∀ β : TrinomialField t, β ∈ enumTrinomialField t := mem_enumTrinomialField t
  have hpts_len : pts.length ≤ Qsize * M ^ 2 := by
    have h := length_rsHadamardInnerPoints_le (TrinomialField.equivBits t)
      (nodup_enumTrinomialField t) M g
    rwa [length_enumTrinomialField] at h
  have hpts_lt : pts.length < (Qsize / (2 * M)) * (4 * M ^ 3) :=
    rsHadamard_pts_lt_local (by omega) (le_max_left 1 _) hQ_large hpts_len
  let table : List Bool :=
    List.ofFn fun i : Fin (2 ^ (2 * w)) => f ((BitString.equivFin (2 * w)).symm i)
  have htable : ∀ α β : ℕ, ∀ hα : α < 2 ^ w, ∀ hβ : β < 2 ^ w,
      table.getD (α + β * 2 ^ w) false =
        f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then (BitString.equivFin w).symm ⟨α, hα⟩
          else (BitString.equivFin w).symm ⟨β, hβ⟩) := by
    intro α β hα hβ
    have hp := val_equivFin_pair_blocks hα hβ
    have hlt : α + β * 2 ^ w < 2 ^ (2 * w) := by
      rw [← hp.2.2]
      exact (BitString.equivFin (2 * w) _).isLt
    dsimp only [table]
    rw [getD_ofFn_eq, dite_eq_left hlt]
    congr 1
    apply (BitString.equivFin (2 * w)).injective
    apply Fin.ext
    rw [Equiv.apply_symm_apply]
    exact hp.2.2.symm
  have hcoeff := fun a b => coeff_coeff_sudanBoxBivWord t M f table htable a b
  obtain ⟨hQ_deg, hQ_ne_of, hQ_eval_of⟩ :=
    sudanBox_properties pts (Qsize / (2 * M)) (4 * M ^ 3) (by positivity)
      (polyOfBivWord t (sudanBoxBivWord (3 ^ t) Qsize M table)) hcoeff
  have hQ_ne : polyOfBivWord t (sudanBoxBivWord (3 ^ t) Qsize M table) ≠ 0 := hQ_ne_of hpts_lt
  set d := max 1 (k_rs - 1)
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  set good : Finset (TrinomialField t) := Finset.univ.filter fun α =>
    (M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α))
  have hcardF : Fintype.card (TrinomialField t) = Qsize := by
    rw [Fintype.card_congr (TrinomialField.equivBits t).toEquiv, BitString.card]
  have hgood_ge : A_X + d * (B_Y - 1) ≤ #good :=
    rsHadamard_good_ge_local hcardF hM hQ_large g
      (fun α => TrinomialField.equivBits t (P.eval α)) hagree_nat
  have hgood_mem : ∀ α ∈ good, (α, P.eval α) ∈ pts := fun α hα => by
    simp only [pts, rsHadamardInnerPoints, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨α, hfull α, P.eval α, ⟨hfull _, (Finset.mem_filter.mp hα).2⟩, rfl⟩
  have hP_natDeg : P.natDegree ≤ d := by
    rcases eq_or_ne P 0 with h0 | hP0
    · simp [h0]
    · exact le_trans
        (Nat.le_sub_one_of_lt ((Polynomial.natDegree_lt_iff_degree_lt hP0).mpr
          (degree_rsPolyOfMsg_lt t k_rs x)))
        (le_max_right 1 _)
  have hQ_eval : (polyOfBivWord t (sudanBoxBivWord (3 ^ t) Qsize M table)).eval P = 0 :=
    hQ_eval_of hP_natDeg hgood_mem hgood_ge
  have hmem_rr :
      (List.ofFn fun i : Fin k_rs => (TrinomialField.equivFin t (P.coeff i.val)).val) ∈
        rsHadamardRootsWord (3 ^ t) Qsize k_rs M table :=
    mem_rrRootsWord_of_eval_eq_zero t k_rs (bivBounded_sudanBoxBivWord (3 ^ t) Qsize M table)
      hQ_ne (degree_rsPolyOfMsg_lt t k_rs x) hQ_eval
  have hlen_rr : (rsHadamardRootsWord (3 ^ t) Qsize k_rs M table).length < B_Y :=
    (length_rrRootsWord_le t k_rs (bivBounded_sudanBoxBivWord (3 ^ t) Qsize M table)).trans_lt
      hQ_deg
  obtain ⟨kval, hkval, hroot⟩ := List.mem_iff_getElem.mp hmem_rr
  refine ⟨⟨kval, hkval.trans hlen_rr⟩, ?_⟩
  change BitString.ofList (k_rs * w)
      (wordsToBits k_rs w ((rsHadamardRootsWord (3 ^ t) Qsize k_rs M table).getD kval [])) = x
  rw [List.getD_eq_getElem _ _ hkval, hroot, wordsToBits_eq_list_ofFn, BitString.ofList_ofFn]
  apply (BitString.blocksEquiv (m := k_rs) (k := w)).injective
  ext i j
  rw [Equiv.apply_symm_apply]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn, coeff_rsPolyOfMsg,
    val_equivFin_equivBits_symm]
  exact ((equivFin_symm_apply_testBit
      (BitString.equivFin w (BitString.block x i)).isLt j).symm).trans
    (congrFun ((BitString.equivFin w).symm_apply_apply (BitString.block x i)) j)

/-- **Concatenated RS ∘ Hadamard list decoding theorem** for `rsHadamardListCode t k_rs M` at
relative Hamming distance `1 / 2 - 1 / M`. -/
theorem listDecodes_rsHadamardListCode {t k_rs M : ℕ} (hM : 2 ≤ M)
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ (2 * 3 ^ t)) :
    (rsHadamardListCode t k_rs M).ListDecodes (1 / 2 - 1 / (M : ℝ)) := by
  intro x f hdist
  let w := 2 * 3 ^ t
  let Qsize := 2 ^ w
  let P := rsPolyOfMsg t k_rs x
  let g : TrinomialField t → BitString w → Bool := fun a b =>
    f ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
      if i = 0 then TrinomialField.equivBits t a else b)
  let ePairs : (TrinomialField t × BitString w) ≃ BitString (2 * w) :=
    { toFun := fun p => (BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
        if i = 0 then TrinomialField.equivBits t p.1 else p.2
      invFun := fun z =>
        ((TrinomialField.equivBits t).symm (BitString.block z 0), BitString.block z 1)
      left_inv := fun ⟨a, b⟩ => by
        have h0 : BitString.block ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
            if i = 0 then TrinomialField.equivBits t a else b) 0 =
            TrinomialField.equivBits t a := by
          ext j
          rw [block_blocksEquiv_symm (m := 2) (k := w)]
          rfl
        have h1 : BitString.block ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
            if i = 0 then TrinomialField.equivBits t a else b) 1 = b := by
          ext j
          rw [block_blocksEquiv_symm (m := 2) (k := w)]
          rfl
        ext j
        · simp [h0]
        · exact congrFun h1 j
      right_inv := fun z => by
        apply (BitString.blocksEquiv (m := 2) (k := w)).injective
        ext i j
        fin_cases i
        · simp [BitString.block]
        · simp [BitString.block] }
  have hagree_sum :
      ∑ α : TrinomialField t, hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) =
        (Finset.univ.filter fun z : BitString (2 * w) =>
          f z = (rsHadamardListCode t k_rs M).encode x z).card := by
    simp only [hadamardAgreeCount]
    have hcard_eq :
        ∑ α : TrinomialField t,
            (Finset.univ.filter fun β : BitString w =>
              g α β = BitString.hadamardCode (TrinomialField.equivBits t (P.eval α)) β).card =
          (Finset.univ.filter fun p : TrinomialField t × BitString w =>
            g p.1 p.2 =
              BitString.hadamardCode (TrinomialField.equivBits t (P.eval p.1)) p.2).card := by
      simp_rw [← Fintype.card_coe]
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        { toFun := fun ⟨α, ⟨β, hβ⟩⟩ =>
            ⟨(α, β), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hβ).2⟩⟩
          invFun := fun ⟨⟨α, β⟩, h⟩ =>
            ⟨α, ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩⟩⟩
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hcard_eq]
    refine Finset.card_bij (fun p _ => ePairs p) ?_ (fun _ _ _ _ h => ePairs.injective h) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h0 : BitString.block (ePairs p) 0 = TrinomialField.equivBits t p.1 := by
        ext j
        change BitString.block ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then TrinomialField.equivBits t p.1 else p.2) 0 j =
          TrinomialField.equivBits t p.1 j
        rw [block_blocksEquiv_symm (m := 2) (k := w)]
        rfl
      have h1 : BitString.block (ePairs p) 1 = p.2 := by
        ext j
        change BitString.block ((BitString.blocksEquiv (m := 2) (k := w)).symm fun i =>
          if i = 0 then TrinomialField.equivBits t p.1 else p.2) 1 j = p.2 j
        rw [block_blocksEquiv_symm (m := 2) (k := w)]
        rfl
      simpa [rsHadamardListCode, rsHadamardEncode, g, ePairs, h0, h1] using hp
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨ePairs.symm z, ?_, ePairs.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h0 : g (ePairs.symm z).1 (ePairs.symm z).2 = f z := by
        dsimp only [g]
        exact congrArg f (ePairs.apply_symm_apply z)
      have h1 : BitString.hadamardCode (TrinomialField.equivBits t (P.eval (ePairs.symm z).1))
          (ePairs.symm z).2 = (rsHadamardListCode t k_rs M).encode x z := by
        dsimp only [rsHadamardListCode, rsHadamardEncode, ePairs]
        rfl
      rw [h0, h1, hz]
  have hcard2w : Fintype.card (BitString (2 * w)) = Qsize ^ 2 := by
    dsimp only [Qsize, w]
    rw [BitString.card, two_mul, pow_add, sq]
  have htot :
      (Finset.univ.filter fun z : BitString (2 * w) =>
          f z = (rsHadamardListCode t k_rs M).encode x z).card +
        hammingDist ((rsHadamardListCode t k_rs M).encode x) f = Qsize ^ 2 := by
    rw [← hcard2w]
    have hhd : hammingDist ((rsHadamardListCode t k_rs M).encode x) f =
        (Finset.univ.filter fun z : BitString (2 * w) =>
          ¬ (f z = (rsHadamardListCode t k_rs M).encode x z)).card := by
      rw [hammingDist]
      congr 1
      ext z
      simp [eq_comm]
    rw [hhd]
    exact Finset.card_filter_add_card_filter_not _
  have hagree_real :
      ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) ≤
        (∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) : ℝ) := by
    rw [← Nat.cast_sum, hagree_sum]
    have htot_r :
        ((Finset.univ.filter fun z : BitString (2 * w) =>
            f z = (rsHadamardListCode t k_rs M).encode x z).card : ℝ) +
          (hammingDist ((rsHadamardListCode t k_rs M).encode x) f : ℝ) = (Qsize ^ 2 : ℝ) := by
      exact_mod_cast htot
    have hdist_r : (hammingDist ((rsHadamardListCode t k_rs M).encode x) f : ℝ) ≤
        (1 / 2 - 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ) := by
      dsimp only [Qsize, w]
      simpa [BitString.card, two_mul, pow_add, sq] using hdist
    linarith
  have hagree_nat :
      (M + 2) * Qsize ^ 2 ≤
        2 * M * ∑ α : TrinomialField t,
          hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hmul : (2 * (M : ℝ)) * ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) ≤
        (2 * (M : ℝ)) *
          (∑ α : TrinomialField t,
            hadamardAgreeCount (g α) (TrinomialField.equivBits t (P.eval α)) : ℝ) :=
      mul_le_mul_of_nonneg_left hagree_real (by positivity)
    have hid : (2 * (M : ℝ)) * ((1 / 2 + 1 / (M : ℝ)) * (Qsize ^ 2 : ℝ)) =
        (((M + 2) * Qsize ^ 2 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [hid] at hmul
    exact_mod_cast hmul
  exact exists_rsHadamardDecode_eq_of_agree hM hQ_large x f hagree_nat

end Cslib.Kolmogorov.KtNonBlackBox
