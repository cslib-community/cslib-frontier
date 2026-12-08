/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
public import CslibFrontier.Algorithms.WordRAM.AKS.PolyMul
public import CslibFrontier.Computability.WordRAM.Copy
public import Mathlib.Data.Nat.Size

/-!
# Powers modulo `X^r - 1` and `n` on the word RAM

Raising a polynomial modulo `X^r - 1` and `n` to the power `e` by repeated squaring: with a result
block `R`, a base block `B` and a scratch block `T`, each round multiplies `R` by `B` into `T` and
copies it back when `e` is odd, squares `B` into `T` and copies it back, and halves `e`. The class
of `R · B^e` is invariant, so when `e` reaches `0` the result block holds the class of
`R · B^e` for the original `R`, `B` and `e`. The loop makes `Nat.size e` rounds, each of `O(r²)`
instructions (`Cslib.Algorithms.WordRAM.AKS.PolyMul.program` and
`Cslib.WordRAM.ArrayCopy.program`). This is the polynomial arithmetic of step 5 of the AKS
algorithm [Agrawal, Kayal, Saxena, Section 4][AKS2004].

## Main definitions

* `Cslib.Algorithms.WordRAM.AKS.PolyPow.program`: the repeated-squaring loop.
* `Cslib.Algorithms.WordRAM.AKS.PolyPow.time`: its instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.AKS.PolyPow.exec`: the result block receives the coefficients of
  `R · B^e` within `time r e` instructions.

## References

* [M. Agrawal, N. Kayal, N. Saxena, *PRIMES is in P*][AKS2004]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.AKS.PolyPow

open Cslib.WordRAM Cslib.AKS Polynomial

/-- Base address of the result block. -/
abbrev R : Fin 21 := 0
/-- Base address of the base block. -/
abbrev B : Fin 21 := 1
/-- Base address of the scratch block. -/
abbrev T : Fin 21 := 2
/-- The number `r` of coefficients. -/
abbrev rr : Fin 21 := 3
/-- The modulus `n` of the coefficients. -/
abbrev nn : Fin 21 := 4
/-- The exponent, halved every round. -/
abbrev e : Fin 21 := 5
/-- The parity of the exponent. -/
abbrev par : Fin 21 := 6
/-- Constant two. -/
abbrev two : Fin 21 := 7
/-- Constant zero, for the loop test. -/
abbrev z : Fin 21 := 8
/-- First argument of the multiplication, and source of the copy. -/
abbrev pa : Fin 21 := 9
/-- Second argument of the multiplication, and destination of the copy. -/
abbrev pb : Fin 21 := 10
/-- Product block of the multiplication. -/
abbrev pt : Fin 21 := 11

/-- The multiplication runs on `pa`, `pb`, `pt`, `rr`, `nn` and the scratch registers `12, …, 20`.
-/
def mulMap : Fin 14 → Fin 21 := ![pa, pb, pt, rr, nn, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- The copy runs from `pa` to `pb` over `rr` words, with scratch among `12, …, 20`. -/
def copyMap : Fin 7 → Fin 21 := ![pa, pb, rr, 12, 15, 16, 19]

theorem mulMap_injective : mulMap.Injective := by decide
theorem copyMap_injective : copyMap.Injective := by decide

@[local wram_simps] private theorem map_regs :
    mulMap PolyMul.pa = pa ∧ mulMap PolyMul.pb = pb ∧ mulMap PolyMul.pt = pt ∧
    mulMap PolyMul.rr = rr ∧ mulMap PolyMul.nn = nn ∧
    copyMap ArrayCopy.src = pa ∧ copyMap ArrayCopy.dst = pb ∧ copyMap ArrayCopy.len = rr := by
  decide

/-- The multiplication touches no register below `9` other than `rr` and `nn`. -/
private theorem mulMap_ne :
    ∀ j : Fin 21, j.val < 9 → j ≠ rr → j ≠ nn → ∀ a, mulMap a ≠ j := by decide

/-- The copy touches no register below `9` other than `rr`. -/
private theorem copyMap_ne : ∀ j : Fin 21, j.val < 9 → j ≠ rr → ∀ a, copyMap a ≠ j := by decide

/-- Multiply the blocks at `x` and `y` into `T`, then copy `T` into the block at `d`. -/
def mulInto (x y d : Fin 21) : Code .standard 21 :=
  .seq (ram[ pa ← x; pb ← y; pt ← T ]) (.seq (PolyMul.program.rename mulMap)
    (.seq (ram[ pa ← T; pb ← d ]) (ArrayCopy.program.rename copyMap)))

/-- One round: multiply `R` by `B` if `e` is odd, square `B`, and halve `e`. -/
def body : Code .standard 21 := ram[
  par ← e % two; if z < par then [ ⟪mulInto R B R⟫ ] else [ par ← par ]; ⟪mulInto B B B⟫;
  e ← e / two ]

/-- Repeated squaring while the exponent is positive. -/
def program : Code .standard 21 := .seq (ram[ two ← #2; z ← #0 ]) (.loop (.lt z e) body)

/-- The instruction bound of one multiplication followed by a copy. -/
def mulTime (r : ℕ) : ℕ := 14 * (r + 1) * (r + 1) + 7 * r + 9

/-- The instruction bound of `program`: `Nat.size e` rounds of two multiplications. -/
def time (r e : ℕ) : ℕ := Nat.size e * (2 * mulTime r + 6) + 4

/-- Halving a positive number shortens its binary representation. -/
theorem size_div_two_lt {m : ℕ} (hm : 0 < m) : Nat.size (m / 2) < Nat.size m := by
  have hs : 0 < Nat.size m := Nat.size_pos.mpr hm
  have hlt : m < 2 ^ Nat.size m := Nat.lt_size_self m
  have : Nat.size (m / 2) ≤ Nat.size m - 1 := by
    rw [Nat.size_le]
    have h2 : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  omega

private theorem mulInto_exec {w : ℕ} (X : Data 21) {x y d : Fin 21} (hx : x.val < 9)
    (hy : y.val < 9) (hd : d.val < 9) {a b t dd r n : ℕ} (ha : X.regs x = a) (hb : X.regs y = b)
    (ht : X.regs T = t) (hdd : X.regs d = dd) (hr : X.regs rr = r) (hn : X.regs nn = n)
    (hn0 : 0 < n) (hta : t + r ≤ a ∨ a + r ≤ t) (htb : t + r ≤ b ∨ b + r ≤ t)
    (htd : t + r ≤ dd ∨ dd + r ≤ t)
    (hpa : ∀ i < r, X.mem (a + i) < n) (hpb : ∀ j < r, X.mem (b + j) < n)
    (hfa : Fits w (a + r)) (hfb : Fits w (b + r)) (hft : Fits w (t + r)) (hfd : Fits w (dd + r))
    (hf2 : Fits w (2 * r)) (hfn : Fits w (n * n + n)) :
    ∃ Y, ExecWithin w (mulInto x y d) X Y (mulTime r) ∧
      (∀ k < r, Y.mem (dd + k) =
        mulCoeff n r (fun i => X.mem (a + i)) (fun j => X.mem (b + j)) k) ∧
      (∀ a', ¬(t ≤ a' ∧ a' < t + r) → ¬(dd ≤ a' ∧ a' < dd + r) → Y.mem a' = X.mem a') ∧
      (∀ j : Fin 21, j.val < 9 → Y.regs j = X.regs j) := by
  have hxa : x ≠ pa := fun h => by subst h; simp at hx
  have hya : y ≠ pa := fun h => by subst h; simp at hy
  have hda : d ≠ pa := fun h => by subst h; simp at hd
  have h9 (j : Fin 21) (hj : j.val < 9) : j ≠ pa ∧ j ≠ pb ∧ j ≠ pt :=
    ⟨fun h => by subst h; simp at hj, fun h => by subst h; simp at hj,
      fun h => by subst h; simp at hj⟩
  wram_exec * [mulInto, ha, hb, ht, hxa, hya]
  wram_call (PolyMul.exec (w := w) (a := a) (b := b) (t := t) (r := r) (n := n))
    renamed mulMap_injective [hr, hn, hn0, hta, htb, hpa, hpb, hfa, hfb, hft, hf2, hfn]
    with Y₁ ⟨⟨hprod, hframe, -, -, -, hY₁r, hY₁n⟩, hout₁⟩
  wram_simp at hY₁r hY₁n
  have hY₁j (j : Fin 21) (hj : j.val < 9) : Y₁.regs j = X.regs j := by
    by_cases hjr : j = rr
    · exact hjr ▸ hY₁r.trans hr.symm
    by_cases hjn : j = nn
    · exact hjn ▸ hY₁n.trans hn.symm
    have ⟨h1, h2, h3⟩ := h9 j hj
    exact (hout₁ j (mulMap_ne j hj hjr hjn)).trans (by wram_simp [h1, h2, h3])
  wram_exec * [show Y₁.regs T = t from (hY₁j T (by decide)).trans ht,
    show Y₁.regs d = dd from (hY₁j d hd).trans hdd, hda]
  wram_call (ArrayCopy.exec_of_separated_or_eq (w := w)) renamed copyMap_injective
    [hY₁r, hft, hfd, show t + r ≤ dd ∨ dd + r ≤ t ∨ t = dd by omega]
    with Y₂ ⟨⟨hY₂m, -, -, hY₂len⟩, hout₂⟩
  wram_simp [hY₁r] at hY₂m hY₂len ⊢
  refine ⟨by unfold mulTime; omega,
    fun k hk => by rw [hY₂m, ArrayCopy.copyPrefix_read hk]; exact hprod k hk,
    fun a' hat had => by rw [hY₂m, ArrayCopy.copyPrefix_outside had]; exact hframe a' hat,
    fun j hj => ?_⟩
  by_cases hjr : j = rr
  · exact hjr ▸ hY₂len.trans hr.symm
  have ⟨h1, h2, _⟩ := h9 j hj
  exact (hout₂ j (copyMap_ne j hj hjr)).trans (by wram_simp [h1, h2, hY₁j j hj])

/-- The loop invariant: the reduced blocks and the class of `R · B^e`. -/
private def Inv (a b r n e₀ : ℕ) (target : AdjoinRoot (X ^ r - 1 : (ZMod n)[X]))
    (y : Data 21) : Prop :=
  y.regs e ≤ e₀ ∧ (∀ i < r, y.mem (a + i) < n) ∧ (∀ i < r, y.mem (b + i) < n) ∧
    toQuot n r (fun i => y.mem (a + i)) * toQuot n r (fun i => y.mem (b + i)) ^ y.regs e = target

private theorem body_step {w a b t r n e₀ : ℕ} (hn0 : 0 < n) (hab : a + r ≤ b ∨ b + r ≤ a)
    (hta : t + r ≤ a ∨ a + r ≤ t) (htb : t + r ≤ b ∨ b + r ≤ t) (hfa : Fits w (a + r))
    (hfb : Fits w (b + r)) (hft : Fits w (t + r)) (hf2 : Fits w (2 * r)) (hfn : Fits w (n * n + n))
    (hfe : Fits w e₀) {target : AdjoinRoot (X ^ r - 1 : (ZMod n)[X])} (y : Data 21)
    (hyj : y.regs R = a ∧ y.regs B = b ∧ y.regs T = t ∧ y.regs rr = r ∧ y.regs nn = n)
    (h2 : y.regs two = 2) (hz₀ : y.regs z = 0) (hy : Inv a b r n e₀ target y)
    (hlt : (Cond.lt z e).Holds y) :
    WP w body y fun y' t' =>
      t' ≤ 2 * mulTime r + 4 ∧ Inv a b r n e₀ target y' ∧
        Nat.size (y'.regs e) < Nat.size (y.regs e) := by
  obtain ⟨hye, hRred, hBred, hq⟩ := hy
  set E := y.regs e with hE
  have hEpos : 0 < E := by simpa only [Cond.holds_lt, ← hE, hz₀] using hlt
  wram_exec * -split [body, ← hE, h2]
  refine WP.cut (fun y₂ T₂ => T₂ ≤ mulTime r + 2 ∧
      (∀ j : Fin 21, j.val < 9 → j ≠ par → y₂.regs j = y.regs j) ∧
      toQuot n r (fun i => y₂.mem (a + i)) =
        toQuot n r (fun i => y.mem (a + i)) * toQuot n r (fun i => y.mem (b + i)) ^ (E % 2) ∧
      (∀ i < r, y₂.mem (a + i) < n) ∧ (∀ i < r, y₂.mem (b + i) = y.mem (b + i))) ?_ ?_
  · rcases Nat.mod_two_eq_zero_or_one E with hpar | hpar
    · wram_exec * [hz₀, hpar]
      refine ⟨by unfold mulTime; omega, fun j _ hjp => by wram_simp [hjp],
        by simp [hpar], hRred, fun _ _ => rfl⟩
    · wram_exec * [hz₀, hpar]
      wram_call (mulInto_exec (w := w) _ (x := R) (y := B) (d := R) (by decide) (by decide)
        (by decide) (by wram_simp [hyj.1]) (by wram_simp [hyj.2.1]) (by wram_simp [hyj.2.2.1])
        (by wram_simp [hyj.1]) (by wram_simp [hyj.2.2.2.1]) (by wram_simp [hyj.2.2.2.2])
        hn0 hta htb hta hRred hBred hfa hfb hft hfa hf2 hfn) with Y ⟨hprod, hframe, hregs⟩
      refine ⟨by omega, fun j hj hjp => (hregs j hj).trans (by wram_simp [hjp]),
        by rw [toQuot_congr hprod, toQuot_mulCoeff, hpar, pow_one]; rfl,
        fun i hi => by rw [hprod i hi]; exact mulCoeff_lt hn0 _ _ _,
        fun i hi => hframe _ (by rcases htb with h | h <;> omega)
          (by rcases hab with h | h <;> omega)⟩
  · rintro y₂ T₂ ⟨hT₂, hy₂j, hy₂R, hy₂Rred, hy₂B⟩
    have hB₂ : y₂.regs B = b := (hy₂j B (by decide) (by decide)).trans hyj.2.1
    refine WP.seq ?_
    wram_call (mulInto_exec (w := w) y₂ (x := B) (y := B) (d := B) (by decide) (by decide)
      (by decide) hB₂ hB₂ ((hy₂j T (by decide) (by decide)).trans hyj.2.2.1) hB₂
      ((hy₂j rr (by decide) (by decide)).trans hyj.2.2.2.1)
      ((hy₂j nn (by decide) (by decide)).trans hyj.2.2.2.2)
      hn0 htb htb htb (fun i hi => (hy₂B i hi).trans_lt (hBred i hi))
      (fun i hi => (hy₂B i hi).trans_lt (hBred i hi))
      hfb hfb hft hfb hf2 hfn) with y₃ ⟨hprod₃, hframe₃, hregs₃⟩
    have hy₃R (i : ℕ) (hi : i < r) : y₃.mem (a + i) = y₂.mem (a + i) :=
      hframe₃ _ (by rcases hta with h | h <;> omega) (by rcases hab with h | h <;> omega)
    wram_exec * [show y₃.regs e = E from
      (hregs₃ e (by decide)).trans ((hy₂j e (by decide) (by decide)).trans hE.symm),
      show y₃.regs two = 2 from
      (hregs₃ two (by decide)).trans ((hy₂j two (by decide) (by decide)).trans h2)]
    dsimp only [Inv]
    wram_simp [← hE]
    refine ⟨⟨(Nat.div_le_self E 2).trans hye,
      fun i hi => (hy₃R i hi).trans_lt (hy₂Rred i hi),
      fun i hi => (hprod₃ i hi).trans_lt (mulCoeff_lt hn0 _ _ _), ?_⟩, size_div_two_lt hEpos⟩
    rw [toQuot_congr hy₃R, toQuot_congr hprod₃, toQuot_mulCoeff, toQuot_congr hy₂B, hy₂R, ← hq,
      ← sq, ← pow_mul, mul_assoc, ← pow_add, Nat.mod_add_div]

/-- **Powers modulo `X^r - 1` and `n`.** If the result, base and scratch blocks `[a, a + r)`,
`[b, b + r)` and `[t, t + r)` are pairwise disjoint, the result and base coefficients are below
`n ≥ 1`, and the word size holds the block ends, `2 r`, `n² + n` and the exponent `e`, then within
`time r e` instructions the result block receives reduced coefficients whose class is that of
`R · B^e`. -/
theorem exec {w : ℕ} (x : Data 21) {a b t r n : ℕ} (ha : x.regs R = a) (hb : x.regs B = b)
    (ht : x.regs T = t) (hr : x.regs rr = r) (hn : x.regs nn = n) (hn0 : 0 < n)
    (hab : a + r ≤ b ∨ b + r ≤ a) (hta : t + r ≤ a ∨ a + r ≤ t) (htb : t + r ≤ b ∨ b + r ≤ t)
    (hpa : ∀ i < r, x.mem (a + i) < n) (hpb : ∀ i < r, x.mem (b + i) < n)
    (hfa : Fits w (a + r)) (hfb : Fits w (b + r)) (hft : Fits w (t + r)) (hf2 : Fits w (2 * r))
    (hfn : Fits w (n * n + n)) (hfe : Fits w (x.regs e)) :
    ∃ y, ExecWithin w program x y (time r (x.regs e)) ∧
      toQuot n r (fun i => y.mem (a + i)) =
        toQuot n r (fun i => x.mem (a + i)) * toQuot n r (fun i => x.mem (b + i)) ^ x.regs e ∧
      (∀ i < r, y.mem (a + i) < n) ∧ y.regs R = a ∧ y.regs B = b ∧ y.regs T = t ∧
      y.regs rr = r ∧ y.regs nn = n := by
  set e₀ := x.regs e
  set target := toQuot n r (fun i => x.mem (a + i)) * toQuot n r (fun i => x.mem (b + i)) ^ e₀
  wram_exec * [program]
  refine WP.loop_invariant (T := 2 * mulTime r + 4) (Inv a b r n e₀ target)
    (fun y => Nat.size (y.regs e)) ?_
    (fun v mem hy hlt => body_step hn0 hab hta htb hfa hfb hft hf2 hfn hfe _
      (by wram_simp [ha, hb, ht, hr, hn]) (by wram_simp) (by wram_simp) hy hlt) ?_
  · dsimp only [Inv]
    wram_simp
    exact ⟨le_rfl, hpa, hpb, rfl⟩
  · rintro v mem ⟨-, hRred, -, hq⟩ hc
    set y := Data.havoc body ((x.set two 2).set z 0) v mem
    have hy0 : y.regs e = 0 := by
      have hne : ¬0 < y.regs e := by
        simpa only [Cond.holds_lt, show y.regs z = 0 by wram_simp [y]] using hc
      omega
    wram_simp [y, ha, hb, ht, hr, hn] at hRred hq hy0 ⊢
    refine ⟨?_, ?_, hRred⟩
    · rw [show 2 * mulTime r + 4 + 2 = 2 * mulTime r + 6 by ring]
      unfold time
      dsimp only [e₀]
      omega
    · rw [← hq, hy0, pow_zero, mul_one]

end Cslib.Algorithms.WordRAM.AKS.PolyPow
