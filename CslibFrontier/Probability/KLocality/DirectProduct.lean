/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Probability.KLocality.Exposure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Direct products from pairwise marginals

Two pairs of Boolean words with the same XOR determine four rows. In each column
where the first pair agrees, the second pair also agrees. Swap the pairs in just
these columns. Every two-column table is unchanged, since in each unswapped
column both pairs contain one zero and one one.

For a pairwise local lift, the support is closed under this exchange. Hence if
two visible pairs have the same XOR but exchanging them leaves the support,
the XORs of their hidden extensions must be different. One register of `m` bits
can supply at most `2 ^ m` such differences, even though each pair uses two extensions.

## Main results

* `IsKLocal.exchange_mem_support` proves the four-row closure property.
* `exists_exchange_coloring` groups pairs by their hidden differences.
* `card_le_two_pow_of_exchange` counts distinguishable visible pairs.
* `prod_card_le_two_pow_of_exchange` multiplies these bounds on separate blocks.
  The joint support can lie between two products, and the lift may couple all blocks.

We use the hidden-bit complexity of [Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

variable {ι : Type*} {p : PMF (ι → Bool)} {m : ℕ}

/-- Use the value from `c` wherever the two entries of the pair `(a, b)` agree. -/
@[expose] def pairExchange (a b c : ι → Bool) (i : ι) : Bool :=
  if a i = b i then c i else a i

private theorem two_columns (a b c d e f g h : Bool)
    (h₁ : (a ^^ b) = (c ^^ d)) (h₂ : (e ^^ f) = (g ^^ h)) :
    a.toNat * e.toNat + b.toNat * f.toNat + c.toNat * g.toNat + d.toNat * h.toNat =
    (if a = b then c else a).toNat * (if e = f then g else e).toNat +
    (if b = a then c else b).toNat * (if f = e then g else f).toNat +
    (if c = d then a else c).toNat * (if g = h then e else g).toNat +
    (if d = c then a else d).toNat * (if h = g then e else h).toNat := by
  decide +revert

private theorem quadratic_exchange {a b c d : ι → Bool} (h : ∀ i, (a i ^^ b i) = (c i ^^ d i))
    {E : (ι → Bool) → ℝ} (hE : E ∈ lowDegree ℝ ι 2) :
    E a + E b + E c + E d = E (pairExchange a b c) + E (pairExchange b a c) +
      E (pairExchange c d a) + E (pairExchange d c a) := by
  classical
  induction hE using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s, hs, rfl⟩ := hf
    change s.card ≤ 2 at hs
    have cast (b : Bool) : (b.toNat : ℝ) = bitVal ℝ b := by cases b <;> simp
    have pair (i j : ι) := congrArg (Nat.cast : ℕ → ℝ) (two_columns _ _ _ _ _ _ _ _ (h i) (h j))
    simp only [Nat.cast_add, Nat.cast_mul, cast] at pair
    have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hcases with n | n | n
    · rw [Finset.card_eq_zero.mp n]
      simp
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp n
      have idem (b : Bool) : bitVal ℝ b * bitVal ℝ b = bitVal ℝ b := by cases b <;> simp
      simpa only [monomial_singleton, pairExchange, idem] using pair i i
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp n
      simpa only [monomial, Finset.prod_pair hij, pairExchange] using pair i j
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [Pi.add_apply]
    linear_combination hf + hg
  | smul r f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination r * hf

/-- Swapping the two pairs on every constant pair of entries preserves support.
The four words and the resulting words need not be distinct. -/
theorem IsKLocal.exchange_mem_support [Finite ι] (hp : IsKLocal 2 p) {a b c d : ι → Bool}
    (ha : a ∈ p.support) (hb : b ∈ p.support) (hc : c ∈ p.support) (hd : d ∈ p.support)
    (h : ∀ i, (a i ^^ b i) = (c i ^^ d i)) : pairExchange a b c ∈ p.support := by
  obtain ⟨E, hE, hn, hz, _⟩ := hp.exists_support_energy
  have he := quadratic_exchange h hE
  rw [(hz _).mpr ha, (hz _).mpr hb, (hz _).mpr hc, (hz _).mpr hd] at he
  apply (hz _).mp
  linarith only [he, hn (pairExchange a b c), hn (pairExchange b a c),
    hn (pairExchange c d a), hn (pairExchange d c a)]

/-- Each visible pair gets a color, the XOR of two hidden strings in a lift. For pairs
with common visible XOR, crossing the endpoints of equally colored pairs stays in support. -/
theorem exists_exchange_coloring [Finite ι] {U : Type*}
    (a b : U → ι → Bool) (ha : ∀ u, a u ∈ p.support) (hb : ∀ u, b u ∈ p.support)
    (hx : ∀ u v i, (a u i ^^ b u i) = (a v i ^^ b v i))
    (h : localizationComplexity 2 p ≤ m) :
    ∃ l ≤ m, ∃ f : U → BitString l,
      ∀ u v, f u = f v → pairExchange (a u) (b u) (a v) ∈ p.support := by
  classical
  obtain ⟨l, hl, q, hq, rfl⟩ := localizationComplexity_le_iff.mp h
  simp only [PMF.support_map, Set.mem_image] at ha hb
  choose A hA eA using ha
  choose B hB eB using hb
  let f (u : U) (i : Fin l) := A u (.inr i) ^^ B u (.inr i)
  refine ⟨l, hl, f, ?_⟩
  intro u v he
  rw [PMF.support_map, ← eA u, ← eB u, ← eA v]
  refine ⟨pairExchange (A u) (B u) (A v),
    hq.exchange_mem_support (hA u) (hB u) (hA v) (hB v) ?_, rfl⟩
  rintro (i | i)
  · simpa only [← eA, ← eB, Function.comp_apply] using hx u v i
  exact congrFun he i

/-- A family of supported pairs with common XOR gives a hidden-bit lower bound
if exchanging any two distinct pairs produces a missing word in at least one direction.
There is no restriction on the positive masses or on the choice of hidden extensions. -/
theorem card_le_two_pow_of_exchange [Finite ι] {U : Type*} [Fintype U]
    (a b : U → ι → Bool) (ha : ∀ u, a u ∈ p.support) (hb : ∀ u, b u ∈ p.support)
    (hx : ∀ u v i, (a u i ^^ b u i) = (a v i ^^ b v i))
    (hsep : ∀ u v, pairExchange (a u) (b u) (a v) ∈ p.support →
      pairExchange (a v) (b v) (a u) ∈ p.support → u = v)
    (h : localizationComplexity 2 p ≤ m) : Fintype.card U ≤ 2 ^ m := by
  obtain ⟨l, hl, f, swap⟩ := exists_exchange_coloring a b ha hb hx h
  have hinj : Function.Injective f :=
    fun u v he => hsep u v (swap u v he) (swap v u he.symm)
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hl)

/-- **Direct product bound.** Multiply the numbers of distinguishable pairs across
blocks. Only two families of global words need positive mass. Every supported word must
obey the local constraints `S`, but the coordinates and the blocks may be dependent. -/
theorem prod_card_le_two_pow_of_exchange {J : Type*} [Fintype J] [Finite ι]
    {p : PMF (J × ι → Bool)} {U : J → Type*} [∀ j, Fintype (U j)]
    (S : J → Set (ι → Bool)) (a b : ∀ j, U j → ι → Bool)
    (ha : ∀ u : ∀ j, U j, (fun ji : J × ι => a ji.1 (u ji.1) ji.2) ∈ p.support)
    (hb : ∀ u : ∀ j, U j, (fun ji : J × ι => b ji.1 (u ji.1) ji.2) ∈ p.support)
    (hs : ∀ x ∈ p.support, ∀ j, (fun i => x (j, i)) ∈ S j)
    (hx : ∀ j u v i, (a j u i ^^ b j u i) = (a j v i ^^ b j v i))
    (hsep : ∀ j u v, pairExchange (a j u) (b j u) (a j v) ∈ S j →
      pairExchange (a j v) (b j v) (a j u) ∈ S j → u = v)
    (h : localizationComplexity 2 p ≤ m) : ∏ j, Fintype.card (U j) ≤ 2 ^ m := by
  classical
  rw [← Fintype.card_pi]
  refine card_le_two_pow_of_exchange _ _ ha hb (fun u v ji => hx ji.1 _ _ ji.2) ?_ h
  exact fun u v h₁ h₂ => funext fun j => hsep j (u j) (v j) (hs _ h₁ j) (hs _ h₂ j)

end Cslib.BitString
