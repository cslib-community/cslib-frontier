/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Foundations.NumberTheory.AKS.Coefficients
import Mathlib.Tactic.Linarith

import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.UpdateSimp

/-!
# Multiplication modulo `X^r - 1` and `n` on the word RAM

Polynomials modulo `X^r - 1` with coefficients modulo `n` are stored as arrays of `r` words. The
program clears the destination array and then, for every pair `i, j < r`, adds `p i * q j` into
cell `(i + j) mod r`, reducing modulo `n` after each addition: schoolbook multiplication, with
`O(r²)` instructions. Every product and sum stays below `n² + n`. The result has the coefficients
`Cslib.AKS.mulCoeff n r p q`, so its class is the product of the classes of the factors
(`Cslib.AKS.toQuot_mulCoeff`). The factors may coincide, which is how a polynomial is squared; the
destination must be disjoint from both.

## Main definitions

* `Cslib.Algorithms.WordRAM.AKS.PolyMul.program`: the multiplication program.

## Main results

* `Cslib.Algorithms.WordRAM.AKS.PolyMul.exec`: the destination receives `Cslib.AKS.mulCoeff`
  within `14 (r + 1)²` instructions, and no other memory cell changes.

## References

* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.AKS.PolyMul

open Cslib.WordRAM Finset

/-- Base address of the first factor. -/
abbrev pa : Fin 14 := 0
/-- Base address of the second factor. -/
abbrev pb : Fin 14 := 1
/-- Base address of the product. -/
abbrev pt : Fin 14 := 2
/-- The number `r` of coefficients. -/
abbrev rr : Fin 14 := 3
/-- The modulus `n` of the coefficients. -/
abbrev nn : Fin 14 := 4
/-- Index into the first factor. -/
abbrev i : Fin 14 := 5
/-- Index into the second factor. -/
abbrev j : Fin 14 := 6
/-- Index `(i + j) mod r` into the product. -/
abbrev k : Fin 14 := 7
/-- Address scratch. -/
abbrev addr : Fin 14 := 8
/-- The coefficient `p i`. -/
abbrev u : Fin 14 := 9
/-- The product `p i * q j`. -/
abbrev v : Fin 14 := 10
/-- The updated product coefficient. -/
abbrev s : Fin 14 := 11
/-- Constant one. -/
abbrev one : Fin 14 := 12
/-- Constant zero. -/
abbrev zero : Fin 14 := 13

/-- Clear one cell of the product. -/
def clearBody : Code .standard 14 := ram[ addr ← pt + i; *addr ← zero; i ← i + one ]

/-- Form `p i * q j` and the index `(i + j) mod r`. -/
def innerProd : Code .standard 14 := ram[
  addr ← pb + j; v ← *addr; v ← u * v; k ← i + j; k ← k % rr ]

/-- Add the product into its cell, reducing modulo `n`, and advance `j`. -/
def innerAcc : Code .standard 14 := ram[
  addr ← pt + k; s ← *addr; s ← s + v; s ← s % nn; *addr ← s; j ← j + one ]

/-- Add `p i * q j` into cell `(i + j) mod r` of the product. -/
def innerBody : Code .standard 14 := .seq innerProd innerAcc

/-- Add the products of `p i` with every coefficient of `q`. -/
def outerBody : Code .standard 14 :=
  .seq (ram[ addr ← pa + i; u ← *addr; j ← #0 ])
    (.seq (.loop (.lt j rr) innerBody) (ram[ i ← i + one ]))

/-- Clear the product, then accumulate every pair of coefficients. -/
def program : Code .standard 14 :=
  .seq (ram[ one ← #1; zero ← #0; i ← #0 ]) (.seq (.loop (.lt i rr) clearBody)
    (.seq (ram[ i ← #0 ]) (.loop (.lt i rr) outerBody)))

/-- Memory holding `f` in the block `[t, t + len)` and agreeing with `m` elsewhere. -/
private def view (m : ℕ → ℕ) (t len : ℕ) (f : ℕ → ℕ) (a : ℕ) : ℕ :=
  if t ≤ a ∧ a < t + len then f (a - t) else m a

private theorem view_of_not_mem {m f : ℕ → ℕ} {t len a : ℕ} (h : ¬(t ≤ a ∧ a < t + len)) :
    view m t len f a = m a := by
  simp only [view, h, ↓reduceIte]

private theorem view_add {m f : ℕ → ℕ} {t len k₀ : ℕ} (h : k₀ < len) :
    view m t len f (t + k₀) = f k₀ := by
  simp only [view]
  split_ifs with h'
  · rw [Nat.add_sub_cancel_left]
  · omega

private theorem view_update {m f : ℕ → ℕ} {t len k₀ : ℕ} (hk₀ : k₀ < len) (val : ℕ) :
    Function.update (view m t len f) (t + k₀) val = view m t len (Function.update f k₀ val) := by
  funext a
  by_cases ha : a = t + k₀
  · subst ha; simp [view, hk₀]
  · update_simp
    simp only [view]
    split_ifs with h
    · update_simp
    · rfl

/-- The partial row sum `∑_{j' < j, (i + j') mod r = k} p i q j'`. -/
private def rowSum (p q : ℕ → ℕ) (r i j k : ℕ) : ℕ :=
  ∑ j' ∈ range j, if (i + j') % r = k then p i * q j' else 0

/-- The sum over all complete rows `i' < i` and the first `j` entries of row `i`. -/
private def partSum (p q : ℕ → ℕ) (r i j k : ℕ) : ℕ :=
  ∑ i' ∈ range i, rowSum p q r i' r k + rowSum p q r i j k

private theorem partSum_succ (p q : ℕ → ℕ) (r i j k : ℕ) :
    partSum p q r i (j + 1) k =
      partSum p q r i j k + if (i + j) % r = k then p i * q j else 0 := by
  simp only [partSum, rowSum, sum_range_succ]; ring

private theorem partSum_row (p q : ℕ → ℕ) (r i k : ℕ) :
    partSum p q r i r k = partSum p q r (i + 1) 0 k := by
  simp [partSum, rowSum, sum_range_succ]

private theorem inner_step {w a b t r n I J : ℕ} {m : ℕ → ℕ} (hn0 : 0 < n)
    (htb : t + r ≤ b ∨ b + r ≤ t) (hpa : m (a + I) < n) (hpb : m (b + J) < n)
    (hfb : Fits w (b + r)) (hft : Fits w (t + r)) (hf2 : Fits w (2 * r)) (hfn : Fits w (n * n + n))
    (hIr : I < r) (hJr : J < r) (y : Data 14) (hyb : y.regs pb = b) (hyt : y.regs pt = t)
    (hyr : y.regs rr = r) (hyn : y.regs nn = n) (hyo : y.regs one = 1) (hyi : y.regs i = I)
    (hyu : y.regs u = m (a + I)) (hJ : y.regs j = J)
    (hym : y.mem = view m t r
      (fun k' => partSum (fun i' => m (a + i')) (fun j' => m (b + j')) r I J k' % n)) :
    WP w innerBody y fun z t' => t' ≤ 11 ∧ z.regs j = J + 1 ∧
      z.mem = view m t r
        (fun k' => partSum (fun i' => m (a + i')) (fun j' => m (b + j')) r I (J + 1) k' % n) := by
  set k₀ := (I + J) % r with hk₀
  have hk₀r : k₀ < r := Nat.mod_lt _ (by omega)
  set p := m (a + I)
  set q := m (b + J)
  have hQJ : y.mem (b + J) = q := by
    rw [hym, view_of_not_mem (by rcases htb with h | h <;> omega)]
  set S := partSum (fun i' => m (a + i')) (fun j' => m (b + j')) r I J k₀ with hS
  have hSm : y.mem (t + k₀) = S % n := by rw [hym, view_add hk₀r]
  have hprod : p * q ≤ n * n := Nat.mul_le_mul hpa.le hpb.le
  have hSn : S % n < n := Nat.mod_lt _ hn0
  have hRn : (S % n + p * q) % n < n := Nat.mod_lt _ hn0
  wram_exec * [innerBody, innerProd, innerAcc, hyb, hyt, hyr, hyn, hyo, hyi, hyu, hJ, hQJ, ← hk₀,
    hSm]
  wram_simp [hJ, hym, view_update hk₀r]
  congr 1 with k' : 1
  rw [partSum_succ, Function.update_apply]
  by_cases h : k' = k₀
  · subst h
    simp [← hk₀, ← hS, p, q, Nat.mod_add_mod]
  · have h' : ¬(I + J) % r = k' := fun h' => h (hk₀ ▸ h'.symm)
    simp only [h, h', ↓reduceIte, Nat.add_zero]

/-- **Multiplication modulo `X^r - 1` and `n`.** If the product block `[t, t + r)` is disjoint
from both factor blocks, the factors' coefficients are below `n ≥ 1`, and the word size holds the
block ends, `2 r` and `n² + n`, then the product block receives the coefficients
`Cslib.AKS.mulCoeff n r p q` within `14 (r + 1)²` instructions, and no other cell changes. -/
theorem exec {w : ℕ} (x : Data 14) {a b t r n : ℕ} (ha : x.regs pa = a) (hb : x.regs pb = b)
    (ht : x.regs pt = t) (hr : x.regs rr = r) (hn : x.regs nn = n) (hn0 : 0 < n)
    (hta : t + r ≤ a ∨ a + r ≤ t) (htb : t + r ≤ b ∨ b + r ≤ t)
    (hpa : ∀ i' < r, x.mem (a + i') < n) (hpb : ∀ j' < r, x.mem (b + j') < n)
    (hfa : Fits w (a + r)) (hfb : Fits w (b + r)) (hft : Fits w (t + r)) (hf2 : Fits w (2 * r))
    (hfn : Fits w (n * n + n)) :
    ∃ y, ExecWithin w program x y (14 * (r + 1) * (r + 1)) ∧
      (∀ k' < r, y.mem (t + k') =
        Cslib.AKS.mulCoeff n r (fun i' => x.mem (a + i')) (fun j' => x.mem (b + j')) k') ∧
      (∀ a', ¬(t ≤ a' ∧ a' < t + r) → y.mem a' = x.mem a') ∧
      y.regs pa = a ∧ y.regs pb = b ∧ y.regs pt = t ∧ y.regs rr = r ∧ y.regs nn = n := by
  wram_exec * [program]
  refine WP.loop_count (N := r) (T := 3)
    (fun k z => z.mem = view x.mem t k (fun _ => 0))
    (by decide) (by wram_simp [hr]) (by wram_simp [Nat.zero_le]) ?_ ?_ ?_
  · wram_simp
    funext a'
    simp [view]
  · intro I hIr v mem hI hym
    wram_simp at hI hym
    wram_exec * [clearBody, ht, hI]
    wram_simp [hI, hym]
    funext a'
    simp only [Function.update_apply, view]
    split_ifs <;> first | rfl | omega
  · intro v₁ m₁ _ hm₁
    wram_simp at hm₁
    wram_exec *
    refine WP.loop_count (N := r) (T := 13 * r + 6)
      (fun I z => z.mem = view x.mem t r (fun k' =>
        partSum (fun i' => x.mem (a + i')) (fun j' => x.mem (b + j')) r I 0 k' % n))
      (by decide) (by wram_simp [hr]) (by wram_simp [Nat.zero_le])
      (by wram_simp [hm₁, partSum, rowSum, sum_range_zero, Nat.zero_mod]) ?_ ?_
    · intro I hIr v₂ m₂ hI hym₂
      wram_simp at hI hym₂
      have hPI : m₂ (a + I) = x.mem (a + I) := by
        rw [hym₂, view_of_not_mem (by rcases hta with h | h <;> omega)]
      wram_exec * [outerBody, ha, hI, hPI]
      refine WP.loop_count (N := r) (T := 11)
        (fun J z => z.mem = view x.mem t r (fun k' =>
          partSum (fun i' => x.mem (a + i')) (fun j' => x.mem (b + j')) r I J k' % n))
        (by decide) (by wram_simp [hr]) (by wram_simp [Nat.zero_le])
        (by wram_simp [hym₂])
        (fun J hJr v₃ m₃ hJ hym₃ => inner_step hn0 htb (hpa I hIr) (hpb J hJr) hfb hft hf2 hfn
          hIr hJr _ (by wram_simp [hb]) (by wram_simp [ht]) (by wram_simp [hr]) (by wram_simp [hn])
          (by wram_simp) (by wram_simp [hI]) (by wram_simp) hJ hym₃) ?_
      intro v₄ m₄ _ hym₄
      wram_simp at hym₄
      wram_exec * [hI]
      wram_simp [hI, hym₄, partSum_row]
    · intro v₅ m₅ _ hym₅
      wram_simp [ha, hb, ht, hr, hn] at hym₅ ⊢
      refine ⟨by nlinarith, fun k' hk' => ?_, fun a' ha' => by rw [hym₅, view_of_not_mem ha']⟩
      rw [hym₅, view_add hk']
      simp only [Cslib.AKS.mulCoeff, partSum, rowSum, sum_range_zero, add_zero]

end Cslib.Algorithms.WordRAM.AKS.PolyMul
