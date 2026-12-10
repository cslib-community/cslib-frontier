/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding Border and Uniformity of Nearest-Integer Modulus Switching

This module establishes the finite combinatorics, decidability, and uniformity bounds underlying
the secret-agnostic LWE-to-LWR reduction of [BanerjeePeikertRosen2012] (Section 3.1, printed
pp. 12–13 / PDF pp. 12–13):

* `IsRoundingBorder q p B x`: `x : ZMod q` lies within `B` steps of a jump of
  `ZMod.modulusSwitch p`.
* `lwrIsBorderBool q p B x`: executable polynomial-time Boolean decision test for
  `IsRoundingBorder` when `0 < p ≤ q` (`lwrIsBorderBool_eq_true_iff`,
  `ComputableInPolyTime.lwrIsBorderBool`).
* `isRoundingBorder_of_add_modulusSwitch_ne`: if `|e| ≤ B` and `x + e` changes
  `ZMod.modulusSwitch p`, then `x + e` already lies on the `B`-rounding border.
* `card_isRoundingBorder_le`: at most `2 * B * p` elements of `ZMod q` lie on the `B`-border
  when `0 < p ≤ q`.
* `dist_modulusSwitch_uniform_eq_zero`, `dist_modulusSwitch_uniform_le`,
  `dist_modulusSwitch_uniform_ite_le`: pushforward of uniform `ZMod q` under `ZMod.modulusSwitch p`
  has total variation distance `0` when `p ∣ q` and at most `p / q` in general.

## Main definitions

* `Cslib.Crypto.lwrRoundInt`: integer nearest-rounding for `ZMod.modulusSwitch`.
* `Cslib.Crypto.IsRoundingBorder`, `Cslib.Crypto.lwrIsBorderBool`: `B`-rounding border and its
  executable Boolean test.

## Main results

* `Cslib.Crypto.lwrIsBorderBool_eq_true_iff`,
  `Turing.MultiTapeTM.ComputableInPolyTime.lwrIsBorderBool`: characterization and polynomial-time
  computability of `lwrIsBorderBool`.
* `Cslib.Crypto.isRoundingBorder_of_add_modulusSwitch_ne`: `B`-border membership after a
  `B`-bounded modulus-switching jump.
* `Cslib.Crypto.card_isRoundingBorder_le`: rounding-border cardinality bound `≤ 2 * B * p`.
* `Cslib.Crypto.dist_modulusSwitch_uniform_eq_zero`, `Cslib.Crypto.dist_modulusSwitch_uniform_le`,
  `Cslib.Crypto.dist_modulusSwitch_uniform_ite_le`: uniformity of nearest-integer modulus switching.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Section 3.1, printed pp. 12–13 (PDF pp. 12–13 in the
  September 29, 2011 version).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped ENNReal Cslib.Probability.PMF

/-- Integer-only nearest-integer scaling `round ((p / q) * a)` for `0 < q`. -/
@[expose] def lwrRoundInt (q p : ℕ) (a : ℤ) : ℤ :=
  (2 * (p : ℤ) * a + q) / (2 * (q : ℤ))

/-- Left integer endpoint of the fiber `{a : ℤ | lwrRoundInt q p a = k}`. -/
private def lwrFiberLeft (q p : ℕ) (k : ℤ) : ℤ :=
  ((2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1) / (2 * (p : ℤ))

private theorem modulusSwitch_intCast_eq_lwrRoundInt {q : ℕ} (hq : 0 < q) (p : ℕ) (a : ℤ) :
    ZMod.modulusSwitch p (a : ZMod q) = (lwrRoundInt q p a : ZMod p) := by
  rw [ZMod.modulusSwitch_intCast hq.ne', ZMod.round_scale_eq_div hq p a]
  rfl

private theorem lwrRoundInt_add_mul_q {q : ℕ} (hq : 0 < q) (p : ℕ) (a k : ℤ) :
    lwrRoundInt q p (a + q * k) = lwrRoundInt q p a + p * k := by
  unfold lwrRoundInt
  rw [show 2 * (p : ℤ) * (a + q * k) + q = (2 * (p : ℤ) * a + q) + (2 * (q : ℤ)) * (p * k)
    by ring, Int.add_mul_ediv_left _ _ (by omega)]

private theorem lwrRoundInt_mono {q p : ℕ} (hq : 0 < q) {a b : ℤ} (hab : a ≤ b) :
    lwrRoundInt q p a ≤ lwrRoundInt q p b :=
  Int.ediv_le_ediv (by omega) (by nlinarith)

private theorem lwrRoundInt_succ_le {q p : ℕ} (hq : 0 < q) (hpq : p ≤ q) (a : ℤ) :
    lwrRoundInt q p (a + 1) ≤ lwrRoundInt q p a + 1 := by
  have h := Int.ediv_le_ediv (c := 2 * (q : ℤ)) (by omega)
    (show 2 * (p : ℤ) * (a + 1) + q ≤ (2 * (p : ℤ) * a + q) + 2 * (q : ℤ) * 1 by nlinarith)
  rwa [Int.add_mul_ediv_left _ _ (by omega)] at h

private theorem lwrRoundInt_zero {q : ℕ} (hq : 0 < q) (p : ℕ) : lwrRoundInt q p 0 = 0 := by
  simpa [lwrRoundInt] using Int.ediv_eq_zero_of_lt (a := (q : ℤ)) (b := 2 * q) (by omega) (by omega)

private theorem lwrRoundInt_step_eq_one {q p : ℕ} (hq : 0 < q) (hpq : p ≤ q) (a : ℤ)
    (hne : lwrRoundInt q p (a + 1) ≠ lwrRoundInt q p a) :
    lwrRoundInt q p (a + 1) = lwrRoundInt q p a + 1 := by
  have := lwrRoundInt_mono (p := p) hq (a := a) (b := a + 1) (by omega)
  have := lwrRoundInt_succ_le hq hpq a
  omega

private theorem lwrRoundInt_exists_jump_nat {q p : ℕ} (a : ℤ) {k : ℕ}
    (h : lwrRoundInt q p (a + k) ≠ lwrRoundInt q p a) :
    ∃ j < k, lwrRoundInt q p (a + j) = lwrRoundInt q p a ∧
      lwrRoundInt q p (a + j + 1) ≠ lwrRoundInt q p (a + j) := by
  have hex : ∃ n : ℕ, lwrRoundInt q p (a + n) ≠ lwrRoundInt q p a := ⟨k, h⟩
  set n := Nat.find hex
  have hn : lwrRoundInt q p (a + n) ≠ lwrRoundInt q p a := Nat.find_spec hex
  have hnk : n ≤ k := Nat.find_min' hex h
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => hn (by simp [hz])
  have hprev : lwrRoundInt q p (a + (n - 1 : ℕ)) = lwrRoundInt q p a :=
    not_not.mp (Nat.find_min hex (by omega))
  exact ⟨n - 1, by omega, hprev, by rwa [hprev, show a + ((n - 1 : ℕ) : ℤ) + 1 = a + n by omega]⟩

/-- A residue `x : ZMod q` lies on the `B`-rounding border for modulus switching `q → p` if some
integer perturbation `e` with `|e| ≤ B` changes `ZMod.modulusSwitch p`. -/
@[expose] def IsRoundingBorder (q p B : ℕ) (x : ZMod q) : Prop :=
  ∃ e : ℤ, |e| ≤ B ∧ ZMod.modulusSwitch p (x + (e : ZMod q)) ≠ ZMod.modulusSwitch p x

/-- Executable constant-time Boolean test for `IsRoundingBorder q p B` for `0 < p ≤ q`. -/
@[expose] def lwrIsBorderBool (q p B : ℕ) (x : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (decide (lwrRoundInt q p ((x : ℤ) + B) ≠ lwrRoundInt q p x) ||
      decide (lwrRoundInt q p ((x : ℤ) - B) ≠ lwrRoundInt q p x))

private theorem zmod_add_one_ne_self {p : ℕ} (hp2 : 2 ≤ p) (k : ℤ) :
    ((k + 1 : ℤ) : ZMod p) ≠ (k : ZMod p) := fun hmod => by
  have h1 : ((1 : ℤ) : ZMod p) = 0 := by
    simpa [Int.cast_add] using congrArg (· - (k : ZMod p)) hmod
  have := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp (by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp h1))
  omega

/-- For `0 < p ≤ q`, `lwrIsBorderBool q p B x.val` decides `IsRoundingBorder q p B x`. -/
theorem lwrIsBorderBool_eq_true_iff {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) (x : ZMod q) :
    lwrIsBorderBool q p B x.val = true ↔ IsRoundingBorder q p B x := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have : NeZero q := ⟨hq.ne'⟩
  have hx : ((x.val : ℤ) : ZMod q) = x := by simp
  simp only [lwrIsBorderBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hp2, hpos | hneg⟩
    · obtain ⟨j, hj, heq, hstep⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) x.val hpos
      refine ⟨((j + 1 : ℕ) : ℤ), by rw [Nat.abs_cast]; omega, ?_⟩
      rw [← hx, ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
        modulusSwitch_intCast_eq_lwrRoundInt hq,
        show (x.val : ℤ) + ((j + 1 : ℕ) : ℤ) = (x.val : ℤ) + j + 1 by push_cast; ring,
        lwrRoundInt_step_eq_one hq hpq _ hstep, heq]
      exact zmod_add_one_ne_self hp2 _
    · have hex : ∃ n : ℕ, lwrRoundInt q p ((x.val : ℤ) - n) ≠ lwrRoundInt q p x.val := ⟨B, hneg⟩
      set n := Nat.find hex
      have hn : lwrRoundInt q p ((x.val : ℤ) - n) ≠ lwrRoundInt q p x.val := Nat.find_spec hex
      have hnb : n ≤ B := Nat.find_min' hex hneg
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => hn (by simp [hz])
      have hprev : lwrRoundInt q p ((x.val : ℤ) - (n - 1 : ℕ)) = lwrRoundInt q p x.val :=
        not_not.mp (Nat.find_min hex (by omega))
      have hsub : (x.val : ℤ) - n + 1 = (x.val : ℤ) - (n - 1 : ℕ) := by omega
      have hstep := lwrRoundInt_step_eq_one hq hpq ((x.val : ℤ) - n) (by rwa [hsub, hprev, ne_comm])
      rw [hsub, hprev] at hstep
      refine ⟨-(n : ℤ), by simp [hnb], ?_⟩
      rw [← hx, ← Int.cast_add, show (x.val : ℤ) + -(n : ℤ) = (x.val : ℤ) - n by ring,
        modulusSwitch_intCast_eq_lwrRoundInt hq, modulusSwitch_intCast_eq_lwrRoundInt hq, hstep]
      exact (zmod_add_one_ne_self hp2 _).symm
  · rintro ⟨e, he, hne⟩
    refine ⟨by by_contra hlt; have hp1 : p = 1 := by omega
               subst hp1; exact hne (Subsingleton.elim _ _), ?_⟩
    have hne_int : lwrRoundInt q p ((x.val : ℤ) + e) ≠ lwrRoundInt q p x.val := fun heq => hne <| by
      rw [← hx, ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
        modulusSwitch_intCast_eq_lwrRoundInt hq, heq]
    rcases le_or_gt 0 e with h0 | h0
    · left
      have := lwrRoundInt_mono (p := p) hq (a := x.val) (b := (x.val : ℤ) + e) (by omega)
      have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) + e) (b := (x.val : ℤ) + B)
        (by rw [abs_le] at he; omega)
      omega
    · right
      have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) - B) (b := (x.val : ℤ) + e)
        (by rw [abs_le] at he; omega)
      have := lwrRoundInt_mono (p := p) hq (a := (x.val : ℤ) + e) (b := x.val) (by omega)
      omega

/-- If a `B`-bounded perturbation `e` changes `ZMod.modulusSwitch p`, then `x + e` already lies
on the `B`-rounding border `IsRoundingBorder q p B`. -/
theorem isRoundingBorder_of_add_modulusSwitch_ne {q p B : ℕ} {x e : ZMod q}
    (he : |e.valMinAbs| ≤ B) (hne : ZMod.modulusSwitch p (x + e) ≠ ZMod.modulusSwitch p x) :
    IsRoundingBorder q p B (x + e) :=
  ⟨-e.valMinAbs, by simpa only [abs_neg] using he, by
    rw [Int.cast_neg, ZMod.coe_valMinAbs, add_neg_cancel_right]
    exact hne.symm⟩

private theorem card_lwrJumpSet {q p : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    ((Finset.univ : Finset (ZMod q)).filter
      (fun y : ZMod q => lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val)).card = p := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let : NeZero q := ⟨hq.ne'⟩
  have htele (n : ℕ) : ∑ k ∈ Finset.range n, (lwrRoundInt q p ((k : ℤ) + 1) - lwrRoundInt q p k) =
      lwrRoundInt q p n - lwrRoundInt q p 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) = (p : ℤ) := by
    have hfin : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) =
        ∑ k ∈ Finset.range q, (lwrRoundInt q p (k + 1) - lwrRoundInt q p k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        lwrRoundInt q p ((k : ℤ) + 1) - lwrRoundInt q p k) q]
      refine (Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun i => ?_).symm
      have hi : ((ZMod.finEquiv q) i).val = i.val := by cases q with | zero => omega | succ _ => rfl
      simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hi]
    have hqval : lwrRoundInt q p q = p := by
      simpa [lwrRoundInt_zero hq p] using lwrRoundInt_add_mul_q hq p 0 1
    rw [hfin, htele q, hqval, lwrRoundInt_zero hq p, sub_zero]
  have hboole : ∑ y : ZMod q, (lwrRoundInt q p (y.val + 1) - lwrRoundInt q p y.val) =
      (((Finset.univ : Finset (ZMod q)).filter
        (fun y : ZMod q => lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val
    · rw [ite_eq_left h, lwrRoundInt_step_eq_one hq hpq y.val h]; simp
    · push Not at h; rw [ite_eq_right (not_not.mpr h), h]; simp
  omega

private theorem mem_jump_image_of_isRoundingBorder {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    {x : ZMod q} (hx : IsRoundingBorder q p B x) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    ∃ y : ZMod q, lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val ∧
      ∃ δ ∈ Finset.Ioc (-(B : ℤ)) (B : ℤ), y + (δ : ZMod q) = x := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  let : NeZero q := ⟨hq.ne'⟩
  obtain ⟨e, he, hne⟩ := hx
  have hne_int : lwrRoundInt q p ((x.val : ℤ) + e) ≠ lwrRoundInt q p x.val := fun heq => hne <| by
    have hx' : ((x.val : ℤ) : ZMod q) = x := by simp
    rw [← hx', ← Int.cast_add, modulusSwitch_intCast_eq_lwrRoundInt hq,
      modulusSwitch_intCast_eq_lwrRoundInt hq, heq]
  have jump_mod (t : ℤ) (ht : lwrRoundInt q p (t + 1) ≠ lwrRoundInt q p t) :
      lwrRoundInt q p (((t : ZMod q).val : ℤ) + 1) ≠ lwrRoundInt q p (t : ZMod q).val := by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp
      (by simp : (((t : ZMod q).val : ℤ) : ZMod q) = (t : ZMod q))
    intro heq
    apply ht
    rw [show t = ((t : ZMod q).val : ℤ) + q * k by linarith,
      show ((t : ZMod q).val : ℤ) + q * k + 1 = (((t : ZMod q).val : ℤ) + 1) + q * k by ring,
      lwrRoundInt_add_mul_q hq, lwrRoundInt_add_mul_q hq, heq]
  rcases le_or_gt 0 e with h0 | h0
  · obtain ⟨j, hj, _, hjump⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) x.val (k := e.toNat)
      (by rwa [Int.toNat_of_nonneg h0])
    have : j < B := by rw [abs_le] at he; omega
    exact ⟨(((x.val : ℤ) + j : ℤ) : ZMod q), jump_mod _ hjump, -(j : ℤ),
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by push_cast; simp⟩
  · let k : ℕ := (-e).toNat
    have hk : (k : ℤ) = -e := Int.toNat_of_nonneg (by omega)
    obtain ⟨j, hj, _, hjump⟩ := lwrRoundInt_exists_jump_nat (q := q) (p := p) ((x.val : ℤ) + e)
      (k := k) (by rw [show (x.val : ℤ) + e + k = x.val by omega]; exact Ne.symm hne_int)
    have : k ≤ B := by rw [abs_le] at he; omega
    refine ⟨(((x.val : ℤ) + e + j : ℤ) : ZMod q), jump_mod _ hjump, (k - j : ℤ),
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← Int.cast_add, show (x.val : ℤ) + e + j + (k - j) = x.val by omega]
    simp

/-- **Border cardinality bound**: for `0 < p ≤ q` and error bound `B`, at most `2 * B * p`
residues in `ZMod q` lie on the `B`-rounding border for `ZMod.modulusSwitch p`. -/
theorem card_isRoundingBorder_le {q p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    letI : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
    letI := Classical.decPred (IsRoundingBorder q p B)
    (Finset.univ.filter (IsRoundingBorder q p B)).card ≤ 2 * B * p := by
  let : NeZero q := ⟨(lt_of_lt_of_le hp hpq).ne'⟩
  classical
  let J := (Finset.univ : Finset (ZMod q)).filter fun y =>
    lwrRoundInt q p (y.val + 1) ≠ lwrRoundInt q p y.val
  let S : Finset ℤ := Finset.Ioc (-(B : ℤ)) (B : ℤ)
  have hsub : Finset.univ.filter (IsRoundingBorder q p B) ⊆
      (J ×ˢ S).image (fun u : ZMod q × ℤ => u.1 + (u.2 : ZMod q)) := fun x hx => by
    obtain ⟨y, hy, δ, hδ, hxy⟩ :=
      mem_jump_image_of_isRoundingBorder hp hpq (Finset.mem_filter.mp hx).2
    exact Finset.mem_image.mpr ⟨(y, δ), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, hδ⟩, hxy⟩
  exact (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <| by
    rw [Finset.card_product, card_lwrJumpSet hp hpq, show S.card = 2 * B by
      simp only [S, Int.card_Ioc]; omega, Nat.mul_comm]

/-! #### Fiber Sizes and Uniformity under Modulus Switching -/

private theorem lwrFiberLeft_mul_bounds {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    (2 * k - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * lwrFiberLeft q p k ∧
      2 * (p : ℤ) * lwrFiberLeft q p k < (2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) := by
  unfold lwrFiberLeft
  set num := (2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1
  have := Int.emod_nonneg num (by omega : 2 * (p : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos num (by omega : (0 : ℤ) < 2 * (p : ℤ))
  have := Int.mul_ediv_add_emod num (2 * (p : ℤ))
  constructor <;> linarith

private theorem lwrFiberLeft_le_iff {q p : ℕ} (hp : 0 < p) (k a : ℤ) :
    lwrFiberLeft q p k ≤ a ↔ (2 * k - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * a := by
  have := lwrFiberLeft_mul_bounds (q := q) hp k
  constructor <;> intro h <;> nlinarith

private theorem lwrRoundInt_eq_iff {q p : ℕ} (hq : 0 < q) (hp : 0 < p) (a k : ℤ) :
    lwrRoundInt q p a = k ↔ lwrFiberLeft q p k ≤ a ∧ a < lwrFiberLeft q p (k + 1) := by
  have := Int.emod_nonneg (2 * (p : ℤ) * a + q) (by omega : 2 * (q : ℤ) ≠ 0)
  have := Int.emod_lt_of_pos (2 * (p : ℤ) * a + q) (by omega : (0 : ℤ) < 2 * (q : ℤ))
  have hdiv := Int.mul_ediv_add_emod (2 * (p : ℤ) * a + q) (2 * (q : ℤ))
  have h1 := lwrFiberLeft_le_iff (q := q) hp k a
  have h2 := lwrFiberLeft_le_iff (q := q) hp (k + 1) a
  unfold lwrRoundInt
  constructor
  · intro heq
    rw [heq] at hdiv
    exact ⟨h1.mpr (by nlinarith), not_le.mp fun h => by have := h2.mp h; nlinarith⟩
  · rintro ⟨hlo, hhi⟩
    have := h1.mp hlo
    have : ¬ (2 * (k + 1) - 1) * (q : ℤ) ≤ 2 * (p : ℤ) * a := fun h => not_lt.mpr (h2.mpr h) hhi
    nlinarith

private theorem lwrFiberLeft_add_p {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    lwrFiberLeft q p (k + p) = lwrFiberLeft q p k + q := by
  unfold lwrFiberLeft
  rw [show (2 * (k + p) - 1) * (q : ℤ) + 2 * (p : ℤ) - 1 =
      ((2 * k - 1) * (q : ℤ) + 2 * (p : ℤ) - 1) + (2 * (p : ℤ)) * q by ring,
    Int.add_mul_ediv_left _ _ (by omega)]

private theorem lwrFiberLeft_mono {q p : ℕ} (hp : 0 < p) {k₁ k₂ : ℤ} (h : k₁ ≤ k₂) :
    lwrFiberLeft q p k₁ ≤ lwrFiberLeft q p k₂ :=
  Int.ediv_le_ediv (by omega) (by nlinarith)

private theorem lwrFiber_mul_bounds {q p : ℕ} (hp : 0 < p) (k : ℤ) :
    (q : ℤ) - p < (p : ℤ) * (lwrFiberLeft q p (k + 1) - lwrFiberLeft q p k) ∧
      (p : ℤ) * (lwrFiberLeft q p (k + 1) - lwrFiberLeft q p k) < (q : ℤ) + p := by
  have := lwrFiberLeft_mul_bounds (q := q) hp k
  have := lwrFiberLeft_mul_bounds (q := q) hp (k + 1)
  constructor <;> nlinarith

private theorem card_modulusSwitch_fiber {q p : ℕ} [NeZero q] [NeZero p] (y : ZMod p) :
    ((Finset.univ : Finset (ZMod q)).filter (fun x => ZMod.modulusSwitch p x = y)).card =
      (lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val).toNat := by
  have hq : 0 < q := NeZero.pos q
  have hp : 0 < p := NeZero.pos p
  let L0 : ℤ := lwrFiberLeft q p 0
  have hper : lwrFiberLeft q p p = L0 + q := by simpa [L0] using lwrFiberLeft_add_p (q := q) hp 0
  rw [← Int.card_Ico (lwrFiberLeft q p y.val) (lwrFiberLeft q p (y.val + 1))]
  refine (Finset.card_bij
    (s := Finset.Ico (lwrFiberLeft q p y.val) (lwrFiberLeft q p (y.val + 1)))
    (t := (Finset.univ : Finset (ZMod q)).filter (fun x => ZMod.modulusSwitch p x = y))
    (fun a _ => (a : ZMod q)) ?_ ?_ ?_).symm
  · intro a ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [modulusSwitch_intCast_eq_lwrRoundInt hq,
      (lwrRoundInt_eq_iff hq hp a y.val).mpr (Finset.mem_Ico.mp ha), Int.cast_natCast,
      ZMod.natCast_zmod_val]
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_Ico] at ha₁ ha₂
    have hlo := lwrFiberLeft_mono (q := q) hp (k₁ := 0) (k₂ := y.val) (by omega)
    have hhi := (lwrFiberLeft_mono (q := q) hp (k₁ := y.val + 1) (k₂ := p)
      (by have := y.val_lt; omega)).trans hper.le
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a₁ a₂ q).mp heq
    have hk0 : k = 0 := by nlinarith
    subst hk0
    linarith
  · intro x hx
    let a : ℤ := L0 + (x.val - L0) % (q : ℤ)
    have hr0 := Int.emod_nonneg (x.val - L0) (by omega : (q : ℤ) ≠ 0)
    have hrq := Int.emod_lt_of_pos (x.val - L0) (by omega : (0 : ℤ) < q)
    have ha_cast : (a : ZMod q) = x := by
      simpa using ((ZMod.intCast_eq_intCast_iff_dvd_sub x.val a q).mpr
        ⟨-((x.val - L0) / (q : ℤ)), by
          have := Int.mul_ediv_add_emod (x.val - L0) (q : ℤ); linarith⟩).symm
    have h1 := (lwrRoundInt_eq_iff hq hp a (lwrRoundInt q p a)).mp rfl
    have hge : 0 ≤ lwrRoundInt q p a := by
      by_contra h
      have := lwrFiberLeft_mono (q := q) hp (k₁ := lwrRoundInt q p a + 1) (k₂ := 0) (by omega)
      omega
    have hlt : lwrRoundInt q p a < p := by
      by_contra h
      have := lwrFiberLeft_mono (q := q) hp (k₁ := p) (k₂ := lwrRoundInt q p a) (by omega)
      omega
    have hval : lwrRoundInt q p a = y.val := by
      have hnat : ((lwrRoundInt q p a).toNat : ZMod p) = y := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hge, ← modulusSwitch_intCast_eq_lwrRoundInt hq,
          ha_cast, (Finset.mem_filter.mp hx).2]
      have := congrArg ZMod.val hnat
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
      omega
    exact ⟨a, Finset.mem_Ico.mpr ((lwrRoundInt_eq_iff hq hp a y.val).mp hval), ha_cast⟩

private theorem toReal_map_modulusSwitch_apply {q p : ℕ} [NeZero q] [NeZero p] (y : ZMod p) :
    (((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p)) y).toReal =
      ((lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val : ℤ) : ℝ) / q := by
  have hmono := sub_nonneg.mpr (lwrFiberLeft_mono (q := q) (NeZero.pos p)
    (k₁ := y.val) (k₂ := y.val + 1) (by omega))
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ => by
      split <;> simp [PMF.uniformOfFintype_apply, NeZero.ne q],
    show ((lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val : ℤ) : ℝ) / q =
      (((Finset.univ : Finset (ZMod q)).filter
        (fun x => ZMod.modulusSwitch p x = y)).card : ℝ) / q by
      rw [card_modulusSwitch_fiber y]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hmono).symm,
    Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ZMod.modulusSwitch p x = y
  · simp [h, PMF.uniformOfFintype_apply, div_eq_mul_inv]
  · simp [h, Ne.symm h]

/-- When `p ∣ q`, nearest-integer modulus switching maps uniform `ZMod q` to uniform `ZMod p`. -/
theorem dist_modulusSwitch_uniform_eq_zero {q p : ℕ} [NeZero q] [NeZero p] (hdvd : p ∣ q) :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) = 0 := by
  obtain ⟨t, ht⟩ := hdvd
  rw [dist_eq_zero]
  ext y
  have hfiber : lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val = t := by
    have ⟨hlo, hhi⟩ := lwrFiber_mul_bounds (q := q) (NeZero.pos p) y.val
    rw [show (q : ℤ) = (p : ℤ) * t by exact_mod_cast ht] at hlo hhi
    nlinarith
  ennreal_to_real
  rw [toReal_map_modulusSwitch_apply, hfiber, PMF.uniformOfFintype_apply, ZMod.card,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have ht0 : (t : ℝ) ≠ 0 := by
    exact_mod_cast (show t ≠ 0 by rintro rfl; exact NeZero.ne q (by simpa using ht))
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [show (q : ℝ) = (p : ℝ) * t by exact_mod_cast ht]
  push_cast
  field_simp

/-- **Modulus-switching uniformity bound**: pushforward of uniform `ZMod q` under
`ZMod.modulusSwitch p` has statistical distance at most `p / q` from uniform `ZMod p`. -/
theorem dist_modulusSwitch_uniform_le {q p : ℕ} [NeZero q] [NeZero p] :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) ≤ (p : ℝ) / q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hterm (y : ZMod p) :
      |(((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p)) y).toReal -
        (PMF.uniformOfFintype (ZMod p) y).toReal| ≤ 1 / (q : ℝ) := by
    rw [toReal_map_modulusSwitch_apply, PMF.uniformOfFintype_apply, ZMod.card,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, abs_le]
    set c : ℤ := lwrFiberLeft q p (y.val + 1) - lwrFiberLeft q p y.val
    have ⟨hlo, hhi⟩ := lwrFiber_mul_bounds (q := q) (NeZero.pos p) y.val
    have hloR : (q : ℝ) - p < (p : ℝ) * c := by exact_mod_cast hlo
    have hhiR : (p : ℝ) * c < (q : ℝ) + p := by exact_mod_cast hhi
    have hmul : ((c : ℝ) / q - (p : ℝ)⁻¹) * ((p : ℝ) * q) = (p : ℝ) * c - q := by field_simp
    have hbd : (1 / (q : ℝ)) * ((p : ℝ) * q) = (p : ℝ) := by field_simp
    refine ⟨le_of_mul_le_mul_right ?_ (mul_pos hp hq), le_of_mul_le_mul_right ?_ (mul_pos hp hq)⟩
    · rw [neg_mul, hbd, hmul]; linarith
    · rw [hbd, hmul]; linarith
  rw [Cslib.Probability.PMF.dist_eq]
  have hle : (∑ y : ZMod p, |(((PMF.uniformOfFintype (ZMod q)).map
      (ZMod.modulusSwitch p)) y).toReal - (PMF.uniformOfFintype (ZMod p) y).toReal|) / 2 ≤
      ((p : ℝ) / q) / 2 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hterm y) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one_div])
  linarith [show (0 : ℝ) ≤ (p : ℝ) / q by positivity]

/-- Unified uniformity bound: `0` when `p ∣ q`, and `p / q` otherwise. -/
theorem dist_modulusSwitch_uniform_ite_le {q p : ℕ} [NeZero q] [NeZero p] :
    dist ((PMF.uniformOfFintype (ZMod q)).map (ZMod.modulusSwitch p))
      (PMF.uniformOfFintype (ZMod p)) ≤ if p ∣ q then 0 else (p : ℝ) / q := by
  split_ifs with h
  · exact (dist_modulusSwitch_uniform_eq_zero h).le
  · exact dist_modulusSwitch_uniform_le

end Cslib.Crypto

namespace Turing.MultiTapeTM.ComputableInPolyTime

open Cslib.Crypto

@[local fun_prop]
private theorem lwrRoundInt_polyTime :
    ComputableInPolyTime (fun a : (ℕ × ℕ) × ℤ => lwrRoundInt a.1.1 a.1.2 a.2)
      (encProd (encProd encNat encNat) encIntBin) encIntBin := by
  refine intBin_roundScale.of_enc_eq fun a => congrArg encIntBin ?_
  rcases Nat.eq_zero_or_pos a.1.1 with hq | hq
  · simp [lwrRoundInt, hq]
  · exact (ZMod.round_scale_eq_div hq a.1.2 a.2).symm

@[local fun_prop]
private theorem intBin_ne' {α : Type} {enc : α ↪ List Bool} {f g : α → ℤ}
    (hf : ComputableInPolyTime f enc encIntBin) (hg : ComputableInPolyTime g enc encIntBin) :
    ComputableInPolyTime (fun a => decide (f a ≠ g a)) enc encBool :=
  ((of_finite (encIn := encProd encBool encBool) (encOut := encBool) fun b => b.1 || b.2).comp
    ((intBin_lt' hf hg).prod (intBin_lt' hg hf))).of_enc_eq fun a => congrArg encBool (by
      rcases lt_trichotomy (f a) (g a) with h | h | h <;> simp [h, ne_of_lt, ne_of_gt])

/-- Binary polynomial-time certificate for the rounding-border test `lwrIsBorderBool`. -/
@[fun_prop]
theorem lwrIsBorderBool {α : Type} {enc : α ↪ List Bool}
    {q p B x : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hp : ComputableInPolyTime p enc encNat) (hB : ComputableInPolyTime B enc encNat)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => Cslib.Crypto.lwrIsBorderBool (q a) (p a) (B a) (x a))
      enc encBool := by
  realize_ppt [Cslib.Crypto.lwrIsBorderBool]

end Turing.MultiTapeTM.ComputableInPolyTime
