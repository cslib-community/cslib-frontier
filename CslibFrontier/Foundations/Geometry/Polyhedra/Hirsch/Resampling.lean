/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Thinning

/-!
# Hirsch construction: `Resampling`

Formalizes the `Resampling` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `tensor`, `Table`, `Reads`, `replace`, `swap`, `Coins`, and 6 further entries.

## Main results

* `tensor_mean`, `tensor_prob`, `tensor_both`, `tensor_first`, `preserve`, `event_loss`, and 10
  further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Resampling` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

namespace Law

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] (p : Law Ω) (q : Law Γ)

open Classical in
/-- Definition `tensor` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def tensor : Law (Ω × Γ) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum, total]

open Classical in
/-- Theorem `tensor_mean` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem tensor_mean (f : Ω × Γ → ℝ) :
    (p.tensor q).mean f = p.mean (fun x => q.mean (fun y => f (x, y))) := by
  simp only [mean, Fintype.sum_prod_type, Finset.mul_sum, tensor, mul_assoc]

open Classical in
/-- Theorem `tensor_prob` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem tensor_prob (e : Ω × Γ → Prop) :
    (p.tensor q).prob e = p.mean (fun x => q.prob (fun y => e (x, y))) := by
  simp only [← mean_ind, tensor_mean]

open Classical in
/-- Theorem `tensor_both` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem tensor_both (e : Ω → Prop) (f : Γ → Prop) :
    (p.tensor q).prob (fun x => e x.1 ∧ f x.2) = p.prob e * q.prob f := by
  rw [← mean_ind, tensor_mean]
  simp only [← ind_mul, mean_scale, mean_ind]
  simp_rw [mul_comm _ (q.prob f)]
  rw [mean_scale, mean_ind]

open Classical in
/-- Theorem `tensor_first` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem tensor_first (e : Ω → Prop) : (p.tensor q).prob (fun x => e x.1) = p.prob e := by
  rw [← mean_ind, tensor_mean]
  simp only [mean_const, mean_ind]

open Classical in
/-- Theorem `preserve` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem preserve (f : Ω ≃ Ω) (hf : ∀ x, p.mass (f x) = p.mass x) (e : Ω → Prop) :
    p.prob (fun x => e (f x)) = p.prob e := by
  simpa only [prob, hf] using Equiv.sum_comp f (fun x => if e x then p.mass x else 0)

open Classical in
/-- Theorem `event_loss` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem event_loss (start stop fail : Ω → Prop) (hh : ∀ x, start x → stop x ∨ fail x) :
    p.prob start - p.prob fail ≤ p.prob stop :=
      sub_le_iff_le_add.mpr ((p.mono hh).trans (p.either ..))

end Law

open Classical in
/-- Definition `Table` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
abbrev Table (Bit : Type*) := Bit → Bool

namespace Table

variable {Bit Y : Type*}

open Classical in
/-- Definition `Reads` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def Reads (s : Set Bit) (f : Table Bit → Y) := ∀ x y, Set.EqOn x y s → f x = f y

open Classical in
/-- Theorem `Reads.mono` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem Reads.mono {s t : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (hs : s ⊆ t) :
    Reads t f := fun _ _ h => hf _ _ (h.mono hs)

open Classical in
/-- Definition `replace` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def replace (s : Set Bit) (x y : Table Bit) : Table Bit := fun b => if b ∈ s then y b else x b

open Classical in
/-- Theorem `Reads.replace` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem Reads.replace {s : Set Bit} {f : Table Bit → Y} (hf : Reads s f) (x y) :
    f (Table.replace s x y) = f y := hf _ _ (fun _ h => by simp [Table.replace, h])

open Classical in
/-- Theorem `Reads.keep` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem Reads.keep {s : Set Bit} {f : Table Bit → Y} (hf : Reads sᶜ f) (x y) :
    f (Table.replace s x y) = f x := hf _ _ (fun b h => by simp [Table.replace, show b ∉ s from h])

open Classical in
/-- Definition `swap` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def swap (s : Set Bit) (x : Table Bit × Table Bit) := (replace s x.1 x.2, replace s x.2 x.1)

open Classical in
/-- Theorem `involution` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem involution (s : Set Bit) : Function.Involutive (swap s) := by
  intro x
  ext b <;> by_cases h : b ∈ s <;> simp [swap, replace, h]

end Table

open Classical in
/-- `Coins` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
structure Coins (Bit : Type*) where
  /-- Field `bias` of `Coins`. -/
  bias : Bit → ℝ
  /-- Field `pos` of `Coins`. -/
  pos : ∀ b, 0 < bias b
  /-- Field `le_one` of `Coins`. -/
  le_one : ∀ b, bias b ≤ 1

namespace Coins

open Table

variable {Bit : Type*} [Fintype Bit] [DecidableEq Bit] (coin : Coins Bit)

open Classical in
/-- Definition `bit` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def bit (b : Bit) : Law Bool where
  mass x := if x then coin.bias b else 1 - coin.bias b
  nonneg := by rintro (_ | _) <;> simp [coin.le_one, (coin.pos _).le]
  total := by simp

open Classical in
/-- Definition `law` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def law : Law (Table Bit) := Law.product coin.bit

open Classical in
/-- Definition `two` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
abbrev two := coin.law.tensor coin.law

open Classical in
/-- Definition `swapped` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def swapped (s : Set Bit) := (involution s).toPerm (swap s)

open Classical in
/-- Theorem `preserve` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem preserve (s : Set Bit) (e : Table Bit × Table Bit → Prop) :
    coin.two.prob (fun x => e (swap s x)) = coin.two.prob e := by
  apply coin.two.preserve (swapped s) _ e
  intro x
  change (∏ b, (coin.bit b).mass (Table.replace s x.1 x.2 b)) *
    (∏ b, (coin.bit b).mass (Table.replace s x.2 x.1 b)) =
    (∏ b, (coin.bit b).mass (x.1 b)) * (∏ b, (coin.bit b).mass (x.2 b))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun b _ =>
    by by_cases h : b ∈ s <;> simp [Table.replace, h, mul_comm])

open Classical in
/-- Theorem `marginal` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem marginal (s : Set Bit) (e : Table Bit → Prop) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2)) = coin.law.prob e :=
  (coin.preserve s (fun x => e x.1)).trans (coin.law.tensor_first _ e)

open Classical in
/-- Theorem `independent` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem independent {s : Set Bit} {e f : Table Bit → Prop}
    (he : Reads sᶜ e) (hf : Reads s f) : coin.law.Independent e f := by
  unfold Law.Independent
  rw [← coin.marginal s (fun x => e x ∧ f x)]
  simp only [he.keep, hf.replace]
  exact coin.law.tensor_both _ _ _

open Classical in
/-- Theorem `resample_both` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem resample_both (s : Set Bit) {e f : Table Bit → Prop} (hf : Reads s f) :
    coin.two.prob (fun x => e (Table.replace s x.1 x.2) ∧ f x.1) = coin.law.prob e *
      coin.law.prob f := by
  rw [← coin.law.tensor_both, ← coin.preserve s (fun x => e x.1 ∧ f x.2)]
  simp only [swap, hf.replace]

open Classical in
/-- Definition `All` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def All (s : Finset Bit) (x : Table Bit) := ∀ b ∈ s, x b = true

open Classical in
omit [Fintype Bit] [DecidableEq Bit] in
/-- Theorem `reads_all` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem reads_all (s : Finset Bit) : Reads (↑s) (All s) := fun _ _ he => propext
  ⟨fun h b hb => (he hb).symm.trans (h b hb), fun h b hb => (he hb).trans (h b hb)⟩

open Classical in
/-- Definition `weight` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
def weight (s : Finset Bit) := ∏ b ∈ s, coin.bias b

open Classical in
/-- Theorem `all_prob` in the `Resampling` stage of [OpenAI2026Hirsch]. -/
theorem all_prob (s : Finset Bit) : coin.law.prob (All s) = coin.weight s := by
  unfold law All
  rw [Law.independent coin.bit (fun b x => b ∈ s → x = true)]
  have he : ∀ b,
    (coin.bit b).prob (fun x => b ∈ s → x = true) = if b ∈ s then coin.bias b else 1 := by
    intro b
    by_cases hb : b ∈ s <;> simp [hb, bit, Law.prob]
  simp [he, weight]

end Coins
end Cslib.Polyhedra.Hirsch.Layer
