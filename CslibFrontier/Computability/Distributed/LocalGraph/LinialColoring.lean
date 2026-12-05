/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.LocalGraph.Coloring
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.NumberTheory.Bertrand

/-!
# Linial's `O(Δ²)` Coloring and Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-Coloring

Deterministic synchronous `LOCAL` vertex-coloring protocols (`BroadcastProtocol`) on finite simple
graphs `G : SimpleGraph V` of maximum degree `G.maxDegree ≤ Δ` with injective initial node
identifiers below `C` (`#7505`, after [Linial][Linial1992] and
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Theorem 5.1 & Corollary 5.2, pp. 12–13).

1. **One-round Linial polynomial cover-free step (`linialStepProtocol`):** using Bertrand's
   postulate (`linialPrimeOf`), each color `c < p ^ (d + 1)` encodes a degree-`≤ d` polynomial
   over `ZMod p`. When `Δ * d < p`, any vertex has at least one `a < p` whose evaluation
   `(a, f_c(a))` avoids all `≤ Δ` neighbors' polynomials (`linialStepProtocol_run`), reducing
   `m` colors in one broadcast round to `p ^ 2` (`O(Δ² log² m)`, and `≤ 64 * Δ²` once
   `m ≤ (4 * Δ + 1) ^ 5`).
2. **Iterated Linial `O(Δ²)` coloring (`linialColoring`):** running `linialRounds C`
   (`= 2 * Nat.logStar C + 4`) rounds of `linialStepColor` reduces unique identifiers `< C` to
   a proper coloring in `< max 1 (64 * Δ²)` colors (`linialColoring_isProperColoring`).
3. **Iterated Kuhn–Wattenhofer compression & `(Δ + 1)`-coloring (`kwDeltaPlusOneColoring`):**
   iterating `kwCompressProtocol` from `Coloring.lean` halves the excess `m - (Δ + 1)` every
   `Δ + 1` rounds, reducing any proper `m`-coloring to `Δ + 1` colors in
   `(Δ + 1) * Nat.clog 2 (m - Δ)` rounds. Composing `linialColoring` with `kwCompress` yields a
   proper `Fin (Δ + 1)`-coloring in `O(Δ log Δ + log* C)` rounds
   (`kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneRounds_le`), matching Corollary 5.2
   of [Kuhn and Wattenhofer][KuhnWattenhofer2006].

## Main definitions

* `Cslib.Distributed.LocalGraph.linialDeg`, `linialPrimeOf`, `linialNextPalette`, `linialEval`,
  `linialStepColor`, `linialStepProtocol`: one-round Bertrand-prime `ZMod p` polynomial cover-free
  color reduction protocol.
* `Cslib.Distributed.LocalGraph.linialRounds`, `KWColoringState`, `kwStep`, `linialColoring`:
  iterated `O(log* C)`-round `O(Δ²)`-coloring protocol.
* `Cslib.Distributed.LocalGraph.kwCompressRounds`, `kwPhaseRounds`, `kwDeltaPlusOneRounds`,
  `kwDeltaPlusOneColoring`: Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-coloring protocol.

## Main results

* `Cslib.Distributed.LocalGraph.linialNextPalette_le`, `linialStepProtocol_run`: one-round palette
  shrinkage and properness of Linial's cover-free step.
* `Cslib.Distributed.LocalGraph.linialColoring_isProperColoring`: `2 * Nat.logStar C + 4`-round
  proper `O(Δ²)` coloring.
* `Cslib.Distributed.LocalGraph.kwDeltaPlusOneRounds_le`,
  `kwDeltaPlusOneColoring_isProperColoring`, `kwDeltaPlusOneGraphColoring`: explicit
  `O(Δ log Δ + log* C)` round bound, proper `Fin (Δ + 1)`-coloring correctness, and bundled
  `G.Coloring (Fin (Δ + 1))` constructor (after `[KuhnWattenhofer2006]`, §5, Corollary 5.2).

## References

* [F. Kuhn and R. Wattenhofer, *On the complexity of distributed graph
  coloring*][KuhnWattenhofer2006], §5, Theorem 5.1 & Corollary 5.2 (pp. 12–13)
* [N. Linial, *Locality in distributed graph algorithms*][Linial1992]
-/

public section

namespace Cslib.Distributed.LocalGraph

open Polynomial

/-! ### `ZMod p` polynomial evaluation and digits -/

/-- Evaluate the base-`p` degree-`d` polynomial of color `c` at `a` modulo `p`. -/
@[expose] def linialEval (p d c a : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (d + 1), ((c / p ^ i) % p) * a ^ i) % p

private theorem linialEval_lt {p d c a : ℕ} (hp : 0 < p) : linialEval p d c a < p :=
  Nat.mod_lt _ hp

private theorem eq_of_div_pow_mod_eq {p : ℕ} (hp : 0 < p) :
    ∀ {d c₁ c₂ : ℕ}, c₁ < p ^ d → c₂ < p ^ d →
      (∀ i < d, (c₁ / p ^ i) % p = (c₂ / p ^ i) % p) → c₁ = c₂
  | 0, _, _, h1, h2, _ => by simp only [Nat.pow_zero] at h1 h2; omega
  | d + 1, c₁, c₂, h1, h2, h => by
    have h0 := h 0 (Nat.zero_lt_succ d)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : c₁ / p = c₂ / p := by
      refine eq_of_div_pow_mod_eq hp (d := d) (Nat.div_lt_of_lt_mul ?_)
        (Nat.div_lt_of_lt_mul ?_) fun i hi => ?_
      · rwa [Nat.mul_comm, ← Nat.pow_succ]
      · rwa [Nat.mul_comm, ← Nat.pow_succ]
      · simpa only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] using h (i + 1) (Nat.succ_lt_succ hi)
    rw [← Nat.div_add_mod c₁ p, ← Nat.div_add_mod c₂ p, h0, hdiv]

private noncomputable def linialPoly (p d c : ℕ) : (ZMod p)[X] :=
  ∑ i ∈ Finset.range (d + 1), C (((c / p ^ i) % p : ℕ) : ZMod p) * X ^ i

private theorem linialEval_cast_eq_eval (p d c a : ℕ) :
    ((linialEval p d c a : ℕ) : ZMod p) = (linialPoly p d c).eval (a : ZMod p) := by
  rw [linialEval, ZMod.natCast_mod, linialPoly, ← coe_evalRingHom, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]

private theorem linialPoly_natDegree_le (p d c : ℕ) : (linialPoly p d c).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi_le : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact (natDegree_C_mul_X_pow_le _ _).trans hi_le

private theorem linialPoly_ne_of_ne {p d c₁ c₂ : ℕ} (hp : 1 < p)
    (hc₁ : c₁ < p ^ (d + 1)) (hc₂ : c₂ < p ^ (d + 1)) (hne : c₁ ≠ c₂) :
    linialPoly p d c₁ ≠ linialPoly p d c₂ := by
  have : NeZero p := ⟨by omega⟩
  intro heq
  apply hne
  refine eq_of_div_pow_mod_eq (by omega) hc₁ hc₂ fun i hi => ?_
  have hcoeff := congrArg (fun f => f.coeff i) heq
  have hsum_coeff : ∀ (s : Finset ℕ) (g : ℕ → ZMod p),
      (∑ j ∈ s, C (g j) * X ^ j).coeff i = if i ∈ s then g i else 0 := by
    intro s g
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty, coeff_zero, Finset.notMem_empty, ↓reduceIte]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, coeff_add, coeff_C_mul_X_pow, Finset.mem_insert, ih]
      by_cases hi_a : i = a
      · subst hi_a; simp only [↓reduceIte, ha, or_false, add_zero]
      · simp only [hi_a, ↓reduceIte, false_or, zero_add]
  have hid : i ∈ Finset.range (d + 1) := Finset.mem_range.2 hi
  simp only [linialPoly, hsum_coeff, hid, ↓reduceIte] at hcoeff
  have hval := congrArg ZMod.val hcoeff
  rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
    ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega))] at hval

private theorem card_linialEval_eq_le {p d c₁ c₂ : ℕ} (hp : Nat.Prime p)
    (hc₁ : c₁ < p ^ (d + 1)) (hc₂ : c₂ < p ^ (d + 1)) (hne : c₁ ≠ c₂) :
    ((Finset.range p).filter fun a => linialEval p d c₁ a = linialEval p d c₂ a).card ≤ d := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := linialPoly p d c₁ - linialPoly p d c₂
  have hf_ne : f ≠ 0 := sub_ne_zero.2 (linialPoly_ne_of_ne hp.one_lt hc₁ hc₂ hne)
  have hf_deg : f.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (linialPoly_natDegree_le p d c₁)
      (linialPoly_natDegree_le p d c₂))
  refine le_trans ?_ ((Multiset.toFinset_card_le f.roots).trans ((card_roots' f).trans hf_deg))
  refine Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod p)) ?_ ?_
  · intro a ha
    obtain ⟨_, ha_eq⟩ := Finset.mem_filter.1 ha
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def, eval_sub,
      ← linialEval_cast_eq_eval, ← linialEval_cast_eq_eval, ha_eq, sub_self]
  · intro a ha b hb hab
    have hva := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 ha).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hb).1)] at hva

/-! ### One-round Linial polynomial cover-free step -/

/-- Polynomial degree used by one Linial step from `m` colors on a graph of max degree `≤ Δ`. -/
@[expose] def linialDeg (Δ m : ℕ) : ℕ :=
  if m ≤ (4 * Δ + 1) ^ 5 then 4 else Nat.clog 2 m

/-- Prime field size chosen by one Linial step from `m` colors on a graph of max degree `≤ Δ`,
using Bertrand's postulate (`p ∈ (n, 2 * n]` for `n = Δ * linialDeg Δ m`). -/
@[expose] def linialPrimeOf (Δ m : ℕ) : ℕ :=
  if Δ = 0 then 1
  else
    let n := Δ * linialDeg Δ m
    ((List.range (2 * n + 1)).find? fun p => decide (Nat.Prime p ∧ n < p)).getD (2 * n)

/-- Output palette bound `p ^ 2` of one Linial step from `m` colors (or `1` when `Δ = 0`). -/
@[expose] def linialNextPalette (Δ m : ℕ) : ℕ :=
  (linialPrimeOf Δ m) ^ 2

private theorem linialPrimeOf_spec {Δ m : ℕ} (hΔ : 1 ≤ Δ) :
    Nat.Prime (linialPrimeOf Δ m) ∧ Δ * linialDeg Δ m < linialPrimeOf Δ m ∧
      linialPrimeOf Δ m ≤ 2 * (Δ * linialDeg Δ m) ∧
      m ≤ (linialPrimeOf Δ m) ^ (linialDeg Δ m + 1) := by
  have hΔ0 : Δ ≠ 0 := by omega
  have hdeg_pos : 0 < linialDeg Δ m := by
    unfold linialDeg
    split_ifs with hm
    · exact Nat.succ_pos 3
    · have : 1 ≤ (4 * Δ + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      exact Nat.clog_pos one_lt_two (by omega)
  have hmul_ne : Δ * linialDeg Δ m ≠ 0 := Nat.mul_ne_zero hΔ0 (by omega)
  obtain ⟨p₀, hp₀_prime, hnp₀, hp₀_le⟩ := Nat.exists_prime_lt_and_le_two_mul _ hmul_ne
  have hspec : Nat.Prime (linialPrimeOf Δ m) ∧ Δ * linialDeg Δ m < linialPrimeOf Δ m ∧
      linialPrimeOf Δ m ≤ 2 * (Δ * linialDeg Δ m) := by
    simp only [linialPrimeOf, hΔ0, ↓reduceIte]
    cases h : (List.range (2 * (Δ * linialDeg Δ m) + 1)).find?
        fun p => decide (Nat.Prime p ∧ Δ * linialDeg Δ m < p) with
    | none =>
      have hfalse := List.find?_eq_none.1 h p₀ (List.mem_range.2 (by omega))
      simp only [decide_eq_true_eq, not_and, not_lt] at hfalse
      exact absurd hnp₀ (not_lt_of_ge (hfalse hp₀_prime))
    | some p =>
      have hp_mem : p ∈ List.range (2 * (Δ * linialDeg Δ m) + 1) := List.mem_of_find?_eq_some h
      have hp_spec : Nat.Prime p ∧ Δ * linialDeg Δ m < p := by
        have htrue := List.find?_some h
        simpa only [decide_eq_true_eq] using htrue
      exact ⟨hp_spec.1, hp_spec.2, Nat.lt_succ_iff.1 (List.mem_range.1 hp_mem)⟩
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, ?_⟩
  by_cases hm : m ≤ (4 * Δ + 1) ^ 5
  · have hd : linialDeg Δ m = 4 := by simp only [linialDeg, hm, ↓reduceIte]
    rw [hd] at hspec ⊢
    exact hm.trans (Nat.pow_le_pow_left (by omega) 5)
  · have hd : linialDeg Δ m = Nat.clog 2 m := by simp only [linialDeg, hm, ↓reduceIte]
    rw [hd] at hspec ⊢
    exact (Nat.le_pow_clog one_lt_two m).trans
      ((Nat.pow_le_pow_left hspec.1.two_le _).trans
        (Nat.pow_le_pow_right hspec.1.pos (Nat.le_succ _)))

/-- When `1 ≤ Δ`, `linialNextPalette Δ m` shrinks to `≤ 64 * Δ²` once `m ≤ (4 * Δ + 1) ^ 5`,
and satisfies `linialNextPalette Δ m ≤ (2 * Δ * Nat.clog 2 m) ^ 2` above that threshold. -/
theorem linialNextPalette_le {Δ m : ℕ} (hΔ : 1 ≤ Δ) :
    (m ≤ (4 * Δ + 1) ^ 5 → linialNextPalette Δ m ≤ 64 * Δ ^ 2) ∧
      ((4 * Δ + 1) ^ 5 < m → linialNextPalette Δ m ≤ (2 * Δ * Nat.clog 2 m) ^ 2) := by
  obtain ⟨_, _, hle, _⟩ := linialPrimeOf_spec (m := m) hΔ
  unfold linialDeg at hle
  unfold linialNextPalette
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · simp only [hm, ↓reduceIte] at hle
    exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)
  · simp only [not_le.2 hm, ↓reduceIte] at hle
    exact (Nat.pow_le_pow_left hle 2).trans_eq (by ring)

/-- One-round local color choice for Linial's cover-free step: picks the smallest `a < p` whose
polynomial evaluation `(a, linialEval p d own a)` avoids all neighbor evaluations. -/
@[expose] def linialStepColor (Δ m own : ℕ) (nbrs : Finset ℕ) : ℕ :=
  if Δ = 0 then 0
  else
    let d := linialDeg Δ m
    let p := linialPrimeOf Δ m
    let a := ((List.range p).find? fun a =>
      decide (∀ b ∈ nbrs, b < p ^ (d + 1) → b ≠ own →
        linialEval p d own a ≠ linialEval p d b a)).getD 0
    a * p + linialEval p d own a

/-- Linial's one-round polynomial cover-free compression protocol as a `BroadcastProtocol`. -/
@[expose] def linialStepProtocol (Δ m : ℕ) : BroadcastProtocol ℕ ℕ ℕ ℕ :=
  BroadcastProtocol.fullInfo id (fun _ own ms => linialStepColor Δ m own ms.toFinset) id

private theorem linialStepColor_spec {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) :
    (∀ u v, G.Adj u v →
      linialStepColor Δ m (x u) ((G.neighborFinset u).image x) ≠
        linialStepColor Δ m (x v) ((G.neighborFinset v).image x)) ∧
      ∀ u, linialStepColor Δ m (x u) ((G.neighborFinset u).image x) < linialNextPalette Δ m := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    refine ⟨fun u v huv => ?_, fun u => by simp [linialStepColor, linialNextPalette, linialPrimeOf]⟩
    have := (G.degree_le_maxDegree u).trans hΔ
    have := (SimpleGraph.degree_pos_iff_exists_adj G u).2 ⟨v, huv⟩
    omega
  · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
    obtain ⟨hp_prime, hdp, _, hmp⟩ := linialPrimeOf_spec (m := m) hΔ1
    set d := linialDeg Δ m
    set p := linialPrimeOf Δ m
    have hp_pos : 0 < p := hp_prime.pos
    let pred (own : ℕ) (nbrs : Finset ℕ) (a : ℕ) : Bool :=
      decide (∀ b ∈ nbrs, b < p ^ (d + 1) → b ≠ own →
        linialEval p d own a ≠ linialEval p d b a)
    have hexists (u : V) : ∃ a ∈ Finset.range p,
        pred (x u) ((G.neighborFinset u).image x) a = true := by
      let bad : Finset ℕ := ((G.neighborFinset u).image x).biUnion fun b =>
        if h : b < p ^ (d + 1) ∧ b ≠ x u then
          (Finset.range p).filter fun a => linialEval p d (x u) a = linialEval p d b a
        else ∅
      have hbad_lt : bad.card < (Finset.range p).card := by
        rw [Finset.card_range]
        calc bad.card
          _ ≤ ∑ b ∈ (G.neighborFinset u).image x,
                (if h : b < p ^ (d + 1) ∧ b ≠ x u then
                  (Finset.range p).filter fun a => linialEval p d (x u) a = linialEval p d b a
                else ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ _b ∈ (G.neighborFinset u).image x, d := by
            refine Finset.sum_le_sum fun b _ => ?_
            split_ifs with hb
            · exact card_linialEval_eq_le hp_prime ((hm u).trans_le hmp) hb.1 hb.2.symm
            · simp only [Finset.card_empty, Nat.zero_le]
          _ = ((G.neighborFinset u).image x).card * d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Δ * d := Nat.mul_le_mul_right d
              (Finset.card_image_le.trans ((G.degree_le_maxDegree u).trans hΔ))
          _ < p := hdp
      have hsub : bad ⊆ Finset.range p := Finset.biUnion_subset.2 fun b _ => by
        split_ifs
        · exact Finset.filter_subset _ _
        · exact Finset.empty_subset _
      obtain ⟨a, ha_r, ha_not⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2
        ⟨hsub, fun heq => by rw [heq] at hbad_lt; omega⟩)
      refine ⟨a, ha_r, decide_eq_true fun b hb hbp hbne heval => ?_⟩
      apply ha_not
      refine Finset.mem_biUnion.2 ⟨b, hb, ?_⟩
      rw [dite_eq_left ⟨hbp, hbne⟩, Finset.mem_filter]
      exact ⟨ha_r, heval⟩
    have ha_spec (u : V) :
        let a := ((List.range p).find? (pred (x u) ((G.neighborFinset u).image x))).getD 0
        a < p ∧ ∀ b ∈ (G.neighborFinset u).image x, b < p ^ (d + 1) → b ≠ x u →
          linialEval p d (x u) a ≠ linialEval p d b a := by
      cases h : (List.range p).find? (pred (x u) ((G.neighborFinset u).image x)) with
      | none =>
        obtain ⟨a₀, ha₀_r, ha₀_p⟩ := hexists u
        exact absurd ha₀_p (List.find?_eq_none.1 h a₀
          (List.mem_range.2 (Finset.mem_range.1 ha₀_r)))
      | some a =>
        have ha_mem : a < p := List.mem_range.1 (List.mem_of_find?_eq_some h)
        have ha_pred : ∀ b ∈ (G.neighborFinset u).image x, b < p ^ (d + 1) → b ≠ x u →
            linialEval p d (x u) a ≠ linialEval p d b a := by
          have htrue := List.find?_some h
          simpa only [pred, decide_eq_true_eq] using htrue
        exact ⟨ha_mem, ha_pred⟩
    refine ⟨fun u v huv heq => ?_, fun u => ?_⟩
    · simp only [linialStepColor, hΔ0, ↓reduceIte] at heq
      obtain ⟨hau_lt, hau_ne⟩ := ha_spec u
      obtain ⟨hav_lt, _⟩ := ha_spec v
      set au := ((List.range p).find? (pred (x u) ((G.neighborFinset u).image x))).getD 0
      set av := ((List.range p).find? (pred (x v) ((G.neighborFinset v).image x))).getD 0
      have hevu := linialEval_lt (d := d) (c := x u) (a := au) hp_pos
      have hevv := linialEval_lt (d := d) (c := x v) (a := av) hp_pos
      change au * p + linialEval p d (x u) au = av * p + linialEval p d (x v) av at heq
      have hauv : au = av := by
        have hdiv := congrArg (· / p) heq
        rwa [Nat.mul_comm au p, Nat.mul_comm av p, Nat.mul_add_div hp_pos,
          Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hevu, Nat.div_eq_of_lt hevv,
          Nat.add_zero, Nat.add_zero] at hdiv
      have heval_eq : linialEval p d (x u) au = linialEval p d (x v) au := by
        rw [← hauv] at heq
        exact Nat.add_left_cancel heq
      exact hau_ne (x v) (Finset.mem_image.2 ⟨v, (G.mem_neighborFinset u v).2 huv, rfl⟩)
        ((hm v).trans_le hmp) (hx u v huv).symm heval_eq
    · simp only [linialStepColor, hΔ0, ↓reduceIte, linialNextPalette]
      obtain ⟨hau_lt, _⟩ := ha_spec u
      have hevu := linialEval_lt (d := d) (c := x u)
        (a := ((List.range p).find? (pred (x u) ((G.neighborFinset u).image x))).getD 0) hp_pos
      calc _ < _ * p + p := Nat.add_lt_add_left hevu _
        _ = (_ + 1) * p := by rw [Nat.add_one_mul]
        _ ≤ p * p := Nat.mul_le_mul_right p hau_lt
        _ = p ^ 2 := by rw [Nat.pow_two]

/-- One round of Linial's protocol (`linialStepProtocol Δ m`, after [Linial][Linial1992]): on any
finite simple graph `G` with `G.maxDegree ≤ Δ`, turns a proper `m`-coloring into a proper
`(linialNextPalette Δ m)`-coloring (`≤ 64 * Δ²` when `1 ≤ Δ` and `m ≤ (4 * Δ + 1) ^ 5`). -/
theorem linialStepProtocol_run {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ m : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : ∀ u v, G.Adj u v → x u ≠ x v) (hm : ∀ u, x u < m) :
    (∀ u v, G.Adj u v → (linialStepProtocol Δ m).run G x 1 u ≠
      (linialStepProtocol Δ m).run G x 1 v) ∧
      ∀ u, (linialStepProtocol Δ m).run G x 1 u < linialNextPalette Δ m := by
  have hrun (w) : (linialStepProtocol Δ m).run G x 1 w =
      linialStepColor Δ m (x w) ((G.neighborFinset w).image x) := by
    change linialStepColor Δ m (x w) (((G.neighborFinset w).val.map x).toFinset) = _
    rw [show ((G.neighborFinset w).val.map x).toFinset = (G.neighborFinset w).image x from
      Finset.ext fun a => by
        simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_image]]
  simp only [hrun]
  exact linialStepColor_spec G hΔ hx hm

/-! ### Iterated Linial `O(log* C)` coloring down to `O(Δ²)` colors -/

private theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem two_le_pow_clog_two_self {n : ℕ} (hn : 2 ≤ n) : 2 ^ Nat.clog 2 n < 2 * n := by
  have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < n)
  have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  calc 2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1 + 1) := by congr 1; omega
    _ = 2 * 2 ^ (Nat.clog 2 n - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ < 2 * n := Nat.mul_lt_mul_of_pos_left hlt (by decide)

private theorem linial_poly_step_bound {Δ m : ℕ} (hΔ : 1 ≤ Δ) (hm : (4 * Δ + 1) ^ 5 < m) :
    Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤
      2 * Nat.clog 2 (2 * Δ) + 2 * Nat.clog 2 (Nat.clog 2 m) := by
  rw [Function.iterate_one]
  have hpal := (linialNextPalette_le (m := m) hΔ).2 hm
  refine Nat.clog_le_of_le_pow (hpal.trans ?_)
  calc (2 * Δ * Nat.clog 2 m) ^ 2
    _ ≤ (2 ^ Nat.clog 2 (2 * Δ) * 2 ^ Nat.clog 2 (Nat.clog 2 m)) ^ 2 := by
        refine Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _)
          (Nat.le_pow_clog one_lt_two _)) 2
    _ = 2 ^ (2 * Nat.clog 2 (2 * Δ) + 2 * Nat.clog 2 (Nat.clog 2 m)) := by
        rw [← Nat.pow_add, ← Nat.pow_mul]; ring_nf

private theorem two_step_clog_drop {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hm₀ : (4 * Δ + 1) ^ 5 < m) (hm₁ : (4 * Δ + 1) ^ 5 < (linialNextPalette Δ)^[1] m)
    (hw : 2 * Nat.clog 2 (2 * Δ) + 4 ≤ Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m))) :
    Nat.logStar ((linialNextPalette Δ)^[2] m) + 1 ≤ Nat.logStar m := by
  set u := Nat.clog 2 m
  set v := Nat.clog 2 u
  set w := Nat.clog 2 v
  set L := Nat.clog 2 (2 * Δ)
  have hL : 1 ≤ L := Nat.clog_pos one_lt_two (by omega)
  have hw6 : 6 ≤ w := by omega
  have hv_gt : 2 ^ (w - 1) < v := by
    refine Nat.pow_pred_clog_lt_self 2 ?_
    by_contra h
    have : w = 0 := Nat.clog_of_right_le_one (by omega) 2
    omega
  have h3w_lt_pow : ∀ k ≥ 5, 3 * k < 2 ^ (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.add_sub_cancel, show k = k - 1 + 1 by omega, Nat.pow_succ]
      omega
  have h3w_v : 3 * w ≤ v := (h3w_lt_pow w (by omega)).le.trans hv_gt.le
  have hu₁ : Nat.clog 2 (linialNextPalette Δ m) ≤ 3 * v := by
    have h1 := linial_poly_step_bound (m := m) hΔ hm₀
    have hw_le_v : w ≤ v := clog_two_le_self v
    rw [Function.iterate_one] at h1
    dsimp only [u, v, w, L] at h1 h3w_v hw hw_le_v ⊢
    omega
  have hpal₂ := (linialNextPalette_le (m := linialNextPalette Δ m) hΔ).2 hm₁
  have hu₂ : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ v := by
    rw [Function.iterate_succ_apply']
    refine Nat.clog_le_of_le_pow (hpal₂.trans ?_)
    have hmul : 2 * Δ * Nat.clog 2 (linialNextPalette Δ m) ≤ 2 ^ 2 * 2 ^ L * 2 ^ w := by
      calc 2 * Δ * Nat.clog 2 (linialNextPalette Δ m)
        _ ≤ 2 * Δ * (3 * v) := Nat.mul_le_mul_left _ hu₁
        _ ≤ 2 ^ L * (4 * 2 ^ w) :=
            Nat.mul_le_mul (Nat.le_pow_clog one_lt_two _) (Nat.mul_le_mul (by decide)
              (Nat.le_pow_clog one_lt_two _))
        _ = 2 ^ 2 * 2 ^ L * 2 ^ w := by ring
    have hpow : (2 * Δ * Nat.clog 2 (linialNextPalette Δ m)) ^ 2 ≤
        2 ^ (4 + 2 * L + 2 * w) := by
      refine (Nat.pow_le_pow_left hmul 2).trans_eq ?_
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul]
      ring_nf
    exact hpow.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hm2 : 2 ≤ m := by
    have : 1 ≤ (4 * Δ + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    omega
  have hu2 : 2 ≤ u := by
    refine (Nat.lt_clog_iff_pow_lt one_lt_two).2 ?_
    have : 5 ^ 5 ≤ (4 * Δ + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    omega
  have hm_eq : Nat.logStar m = Nat.logStar v + 2 := by
    rw [Nat.logStar_of_two_le hm2, Nat.logStar_of_two_le hu2]
  by_cases hf2 : (linialNextPalette Δ)^[2] m ≤ 1
  · rw [Nat.logStar_of_le_one hf2, hm_eq]; omega
  · rw [Nat.logStar_of_two_le (by omega), hm_eq]
    have hmono := Nat.logStar_mono hu₂
    dsimp only [v] at hmono ⊢
    omega

private theorem tail_poly_threshold {B L : ℕ} (hB2 : 2 ≤ B) (hL : L = Nat.clog 2 B) :
    (B * (13 + 6 * L)) ^ 2 ≤ (2 * B + 1) ^ 5 := by
  by_cases hB4 : B ≤ 4
  · interval_cases B <;> rw [hL] <;> decide
  · have hB5 : 5 ≤ B := by omega
    have hL3 : 3 ≤ L := by rw [hL]; exact (Nat.lt_clog_iff_pow_lt one_lt_two).2 (by omega)
    have hpow_B : 2 ^ (L - 1) < B := by rw [hL]; exact Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2L : 2 ^ L ≤ 2 * B - 2 := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ L), Nat.pow_succ']
      omega
    have hsq4 : ∀ k ≥ 4, (13 + 6 * k) ^ 2 ≤ (2 ^ k) ^ 3 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have hstep : 13 + 6 * (k + 1) ≤ 2 * (13 + 6 * k) := by omega
        calc (13 + 6 * (k + 1)) ^ 2
          _ ≤ (2 * (13 + 6 * k)) ^ 2 := Nat.pow_le_pow_left hstep 2
          _ = 4 * (13 + 6 * k) ^ 2 := by ring
          _ ≤ 8 * (2 ^ k) ^ 3 := by nlinarith [ih]
          _ = (2 * 2 ^ k) ^ 3 := by ring
          _ = (2 ^ (k + 1)) ^ 3 := by rw [← Nat.pow_succ']
    have h3 : (13 + 6 * L) ^ 2 ≤ (2 * B + 1) ^ 3 := by
      by_cases hLeq3 : L = 3
      · subst hLeq3
        exact le_trans (by decide : (13 + 6 * 3) ^ 2 ≤ (2 * 5 + 1) ^ 3)
          (Nat.pow_le_pow_left (by omega) 3)
      · exact (hsq4 L (by omega)).trans (Nat.pow_le_pow_left (by omega) 3)
    calc (B * (13 + 6 * L)) ^ 2
      _ = B ^ 2 * (13 + 6 * L) ^ 2 := by ring
      _ ≤ (2 * B + 1) ^ 2 * (2 * B + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) h3
      _ = (2 * B + 1) ^ 5 := by ring

private theorem iterate_linialNextPalette_le_of_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hm : m ≤ (4 * Δ + 1) ^ 5) :
    ∀ t, (linialNextPalette Δ)^[t + 1] m ≤ 64 * Δ ^ 2 := by
  have h64 : 64 * Δ ^ 2 ≤ (4 * Δ + 1) ^ 5 := by
    have h1 : 64 * Δ ^ 2 ≤ 1024 * Δ ^ 5 := by nlinarith [Nat.one_le_pow 3 Δ hΔ]
    have h2 : (4 * Δ) ^ 5 ≤ (4 * Δ + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    linarith [show 1024 * Δ ^ 5 = (4 * Δ) ^ 5 by ring]
  intro t
  induction t generalizing m with
  | zero => exact (linialNextPalette_le (m := m) hΔ).1 hm
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((linialNextPalette_le (m := m) hΔ).1 hm |>.trans h64)

private theorem tail_linialNextPalette_le {Δ m : ℕ} (hΔ : 1 ≤ Δ)
    (hw : Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m)) < 2 * Nat.clog 2 (2 * Δ) + 4) :
    (linialNextPalette Δ)^[4] m ≤ 64 * Δ ^ 2 := by
  set M₀ := (4 * Δ + 1) ^ 5
  set B := 2 * Δ
  set L := Nat.clog 2 B
  by_cases hm₀ : m ≤ M₀
  · exact iterate_linialNextPalette_le_of_le hΔ hm₀ 3
  · by_cases hm₁ : (linialNextPalette Δ)^[1] m ≤ M₀
    · exact iterate_linialNextPalette_le_of_le hΔ hm₁ 2
    · by_cases hm₂ : (linialNextPalette Δ)^[2] m ≤ M₀
      · exact iterate_linialNextPalette_le_of_le hΔ hm₂ 1
      · have hB2 : 2 ≤ B := by omega
        have hv_bound : Nat.clog 2 (Nat.clog 2 m) ≤ 32 * B ^ 2 := by
          have hv1 : Nat.clog 2 (Nat.clog 2 m) ≤ 2 ^ (2 * L + 3) :=
            (Nat.clog_le_iff_le_pow one_lt_two).1 (by omega)
          have h2L : 2 ^ L < 2 * B := two_le_pow_clog_two_self hB2
          have hpow : 2 ^ (2 * L + 3) = 8 * (2 ^ L) ^ 2 := by
            calc 2 ^ (2 * L + 3) = 2 ^ (L * 2) * 2 ^ 3 := by rw [Nat.pow_add, Nat.mul_comm 2 L]
              _ = 8 * (2 ^ L) ^ 2 := by rw [Nat.pow_mul]; ring
          calc Nat.clog 2 (Nat.clog 2 m)
            _ ≤ 8 * (2 ^ L) ^ 2 := hpow ▸ hv1
            _ ≤ 8 * (2 * B) ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h2L.le 2)
            _ = 32 * B ^ 2 := by ring
        have hu₁ : Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤ 66 * B ^ 2 := by
          have h1 := linial_poly_step_bound hΔ (not_le.1 hm₀)
          have hL_le_B : L ≤ B := clog_two_le_self B
          have hB_sq : B ≤ B ^ 2 := Nat.le_self_pow (by decide) B
          dsimp only [B, L] at *
          omega
        have hu₂ : Nat.clog 2 ((linialNextPalette Δ)^[2] m) ≤ 13 + 6 * L := by
          have hpal₂ := (linialNextPalette_le (m := (linialNextPalette Δ)^[1] m) hΔ).2
            (not_le.1 hm₁)
          rw [← Function.iterate_succ_apply' (linialNextPalette Δ) 1 m] at hpal₂
          refine Nat.clog_le_of_le_pow (hpal₂.trans ?_)
          have h1 : B * Nat.clog 2 ((linialNextPalette Δ)^[1] m) ≤ 66 * B ^ 3 := by
            calc B * Nat.clog 2 ((linialNextPalette Δ)^[1] m)
              _ ≤ B * (66 * B ^ 2) := Nat.mul_le_mul_left B hu₁
              _ = 66 * B ^ 3 := by ring
          calc (B * Nat.clog 2 ((linialNextPalette Δ)^[1] m)) ^ 2
            _ ≤ (66 * B ^ 3) ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ 2 ^ 13 * (2 ^ L) ^ 6 := by
                have := Nat.mul_le_mul (by decide : 66 ^ 2 ≤ 2 ^ 13)
                  (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two B) 6)
                linarith [show (66 * B ^ 3) ^ 2 = 66 ^ 2 * B ^ 6 by ring]
            _ = 2 ^ (13 + 6 * L) := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm L 6]
        have hm₃ : (linialNextPalette Δ)^[3] m ≤ M₀ := by
          have hpal₃ := (linialNextPalette_le (m := (linialNextPalette Δ)^[2] m) hΔ).2
            (not_le.1 hm₂)
          rw [← Function.iterate_succ_apply' (linialNextPalette Δ) 2 m] at hpal₃
          have ht := tail_poly_threshold hB2 (rfl : L = Nat.clog 2 B)
          exact hpal₃.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left B hu₂) 2).trans_eq
            (by rfl) |>.trans (ht.trans_eq (by dsimp only [B, M₀]; ring_nf)))
        exact iterate_linialNextPalette_le_of_le hΔ hm₃ 0

private theorem iterate_linialNextPalette_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ k m, Nat.logStar m ≤ k → (linialNextPalette Δ)^[2 * k + 4] m ≤ 64 * Δ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hm1 : m ≤ 1 := by by_contra h; rw [Nat.logStar_of_two_le (by omega)] at hm; omega
    have hM₀ : 1 ≤ (4 * Δ + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
    exact iterate_linialNextPalette_le_of_le hΔ (hm1.trans hM₀) 3
  | succ k ih =>
    intro m hm
    set M₀ := (4 * Δ + 1) ^ 5
    by_cases hm₀ : m ≤ M₀
    · exact iterate_linialNextPalette_le_of_le hΔ hm₀ (2 * (k + 1) + 3)
    · by_cases hw : Nat.clog 2 (Nat.clog 2 (Nat.clog 2 m)) < 2 * Nat.clog 2 (2 * Δ) + 4
      · have h4 := tail_linialNextPalette_le hΔ hw
        have h64 : 64 * Δ ^ 2 ≤ M₀ := by
          have h1 : 64 * Δ ^ 2 ≤ 1024 * Δ ^ 5 := by nlinarith [Nat.one_le_pow 3 Δ hΔ]
          have h2 : (4 * Δ) ^ 5 ≤ M₀ := Nat.pow_le_pow_left (by omega) 5
          linarith [show 1024 * Δ ^ 5 = (4 * Δ) ^ 5 by ring]
        rw [show 2 * (k + 1) + 4 = (2 * k + 1 + 1) + 4 by omega, Function.iterate_add_apply]
        exact iterate_linialNextPalette_le_of_le hΔ (h4.trans h64) (2 * k + 1)
      · by_cases hm₁ : (linialNextPalette Δ)^[1] m ≤ M₀
        · rw [show 2 * (k + 1) + 4 = (2 * k + 5) + 1 by omega, Function.iterate_add_apply]
          exact iterate_linialNextPalette_le_of_le hΔ hm₁ (2 * k + 4)
        · have hdrop := two_step_clog_drop hΔ (not_le.1 hm₀) (not_le.1 hm₁) (not_lt.1 hw)
          rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, Function.iterate_add_apply]
          exact ih ((linialNextPalette Δ)^[2] m) (by omega)

/-- Round count for iterated Linial coloring from identifiers below `C`: `2 * Nat.logStar C + 4`
(`O(log* C)`). -/
@[expose] def linialRounds (C : ℕ) : ℕ :=
  2 * Nat.logStar C + 4

/-! ### Kuhn–Wattenhofer iterated palette compression and `(Δ + 1)`-coloring -/

/-- Round count for iterating `kwCompressProtocol Δ` from `m` colors down to `Δ + 1` colors:
`(Δ + 1) * Nat.clog 2 (m - Δ)` (`O(Δ log (m - Δ))`). -/
@[expose] def kwCompressRounds (Δ m : ℕ) : ℕ :=
  (Δ + 1) * Nat.clog 2 (m - Δ)

/-- Phase-2 Kuhn–Wattenhofer round count starting from Linial's `≤ max 1 (64 * Δ²)` palette: `0`
when `Δ = 0`, and `kwCompressRounds Δ (64 * Δ ^ 2)` (`O(Δ log Δ)`) when `1 ≤ Δ`. -/
@[expose] def kwPhaseRounds (Δ : ℕ) : ℕ :=
  if Δ = 0 then 0 else kwCompressRounds Δ (64 * Δ ^ 2)

/-- Total round count of `kwDeltaPlusOneColoring Δ C`: `linialRounds C + kwPhaseRounds Δ`
(`O(Δ log Δ + log* C)`). -/
@[expose] def kwDeltaPlusOneRounds (Δ C : ℕ) : ℕ :=
  linialRounds C + kwPhaseRounds Δ

/-- Explicit `O(Δ log Δ + log* C)` round bound for `kwDeltaPlusOneColoring Δ C`:
`kwDeltaPlusOneRounds Δ C ≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 7) + 2 * Nat.logStar C + 4`. -/
theorem kwDeltaPlusOneRounds_le (Δ C : ℕ) :
    kwDeltaPlusOneRounds Δ C ≤
      (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 7) + 2 * Nat.logStar C + 4 := by
  unfold kwDeltaPlusOneRounds linialRounds kwPhaseRounds kwCompressRounds
  split_ifs with h0
  · omega
  · have hclog : Nat.clog 2 (64 * Δ ^ 2 - Δ) ≤ 2 * Nat.clog 2 (Δ + 1) + 7 := by
      refine Nat.clog_le_of_le_pow ?_
      have hsq : 64 * Δ ^ 2 ≤ 128 * (Δ + 1) ^ 2 :=
        calc 64 * Δ ^ 2 ≤ 64 * (Δ + 1) ^ 2 :=
              Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.le_succ Δ) 2)
          _ ≤ 128 * (Δ + 1) ^ 2 := by omega
      calc 64 * Δ ^ 2 - Δ ≤ 64 * Δ ^ 2 := Nat.sub_le _ _
        _ ≤ 128 * (Δ + 1) ^ 2 := hsq
        _ ≤ 2 ^ 7 * (2 ^ Nat.clog 2 (Δ + 1)) ^ 2 :=
            Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two _) 2)
        _ = 2 ^ (2 * Nat.clog 2 (Δ + 1) + 7) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm _ 2, Nat.add_comm 7]
    have hmul := Nat.mul_le_mul_left (Δ + 1) hclog
    omega

private theorem kwBound_sub_eq (Δ m : ℕ) :
    kwBound Δ m - (Δ + 1) = ((m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) := by
  unfold kwBound
  by_cases hm : m ≤ Δ + 1
  · have hle : (m * (Δ + 1) + (Δ + 1)) / (Δ + 2) ≤ Δ + 1 := by
      refine Nat.div_le_of_le_mul ?_
      calc m * (Δ + 1) + (Δ + 1) ≤ (Δ + 1) * (Δ + 1) + (Δ + 1) := by nlinarith
        _ = (Δ + 2) * (Δ + 1) := by ring
    simp only [Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le hle, Nat.zero_mul, Nat.zero_div]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (not_le.1 hm))
    rw [show Δ + 1 + e - (Δ + 1) = e by omega]
    have hnum : (Δ + 1 + e) * (Δ + 1) + (Δ + 1) = e * (Δ + 1) + (Δ + 1) * (Δ + 2) := by ring
    rw [hnum, Nat.add_mul_div_right _ _ (by omega : 0 < Δ + 2), Nat.add_sub_cancel_right]

private theorem two_mul_pow_le_succ_pow (Δ : ℕ) :
    2 * (Δ + 1) ^ (Δ + 1) ≤ (Δ + 2) ^ (Δ + 1) := by
  have hgen : ∀ n : ℕ, (Δ + 1) ^ n + n * (Δ + 1) ^ (n - 1) ≤ (Δ + 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [Nat.add_sub_cancel] at ih ⊢
        calc (Δ + 1) ^ (n + 2) + (n + 2) * (Δ + 1) ^ (n + 1)
          _ ≤ (Δ + 2) * ((Δ + 1) ^ (n + 1) + (n + 1) * (Δ + 1) ^ n) := by
              rw [Nat.pow_succ (Δ + 1) (n + 1), Nat.pow_succ (Δ + 1) n]
              nlinarith [Nat.zero_le ((Δ + 1) ^ n)]
          _ ≤ (Δ + 2) * (Δ + 2) ^ (n + 1) := Nat.mul_le_mul_left (Δ + 2) ih
          _ = (Δ + 2) ^ (n + 2) := by rw [← Nat.pow_succ']
  simpa only [Nat.add_sub_cancel, ← Nat.pow_succ', two_mul] using hgen (Δ + 1)

private theorem kwBound_iterate_half (Δ m : ℕ) :
    2 * ((kwBound Δ)^[Δ + 1] m - (Δ + 1)) ≤ m - (Δ + 1) := by
  have hstep : ∀ t, ((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 2) ^ t ≤
      (m - (Δ + 1)) * (Δ + 1) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', kwBound_sub_eq]
      have hdiv : (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) * (Δ + 2) ≤
          ((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1) := Nat.div_mul_le_self _ _
      calc (((((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2)) * (Δ + 2) ^ (t + 1))
        _ = ((((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) / (Δ + 2) * (Δ + 2)) * (Δ + 2) ^ t := by
            rw [Nat.pow_succ', Nat.mul_assoc]
        _ ≤ (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 1)) * (Δ + 2) ^ t :=
            Nat.mul_le_mul_right _ hdiv
        _ = (((kwBound Δ)^[t] m - (Δ + 1)) * (Δ + 2) ^ t) * (Δ + 1) := by ring
        _ ≤ ((m - (Δ + 1)) * (Δ + 1) ^ t) * (Δ + 1) := Nat.mul_le_mul_right _ ih
        _ = (m - (Δ + 1)) * (Δ + 1) ^ (t + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
  have hle := hstep (Δ + 1)
  have h2 := Nat.mul_le_mul_left (((kwBound Δ)^[Δ + 1] m - (Δ + 1))) (two_mul_pow_le_succ_pow Δ)
  have hpos : 0 < (Δ + 1) ^ (Δ + 1) := Nat.pow_pos (Nat.succ_pos Δ)
  exact Nat.le_of_mul_le_mul_right (by linarith) hpos

private theorem kwBound_iterate_le {Δ m : ℕ} :
    (kwBound Δ)^[kwCompressRounds Δ m] m ≤ Δ + 1 := by
  unfold kwCompressRounds
  set s := Nat.clog 2 (m - Δ)
  have h2s : ∀ t n, 2 ^ t * ((kwBound Δ)^[t * (Δ + 1)] n - (Δ + 1)) ≤ n - (Δ + 1) := by
    intro t
    induction t with
    | zero => intro n; simp
    | succ t ih =>
      intro n
      rw [Nat.add_one_mul, Function.iterate_add_apply, Nat.pow_succ]
      calc 2 ^ t * 2 * ((kwBound Δ)^[t * (Δ + 1)] ((kwBound Δ)^[Δ + 1] n) - (Δ + 1))
        _ = 2 * (2 ^ t * ((kwBound Δ)^[t * (Δ + 1)] ((kwBound Δ)^[Δ + 1] n) - (Δ + 1))) := by
            ring
        _ ≤ 2 * ((kwBound Δ)^[Δ + 1] n - (Δ + 1)) := Nat.mul_le_mul_left 2 (ih _)
        _ ≤ n - (Δ + 1) := kwBound_iterate_half Δ n
  have hle := h2s s m
  rw [Nat.mul_comm s (Δ + 1)] at hle
  have hlt : m - (Δ + 1) < 2 ^ s := by
    have hpow := Nat.le_pow_clog one_lt_two (m - Δ)
    have h2pos : 0 < 2 ^ s := Nat.pow_pos Nat.two_pos
    dsimp only [s] at h2pos ⊢
    omega
  have hzero : (kwBound Δ)^[(Δ + 1) * s] m - (Δ + 1) = 0 := by
    by_contra hne
    have h1 : 1 ≤ (kwBound Δ)^[(Δ + 1) * s] m - (Δ + 1) := Nat.pos_of_ne_zero hne
    have hmul := Nat.mul_le_mul_left (2 ^ s) h1
    rw [Nat.mul_one] at hmul
    omega
  omega

/-- Local state for both `linialColoring` and `kwDeltaPlusOneColoring`: pairs the node's current
color with the common global palette upper bound `palette` (updated identically at all nodes). -/
structure KWColoringState where
  /-- Current proper color (initialized to node UID). -/
  color : ℕ
  /-- Common global upper bound on all nodes' colors. -/
  palette : ℕ
  deriving @[expose] DecidableEq

/-- Combined step function for `linialColoring` (`useKW = false`) and `kwDeltaPlusOneColoring`
(`useKW = true`). -/
@[expose] def kwStep (useKW : Bool) (Δ C r : ℕ) (s : KWColoringState)
    (msgs : Multiset KWColoringState) : KWColoringState :=
  let T₁ := linialRounds C
  if r < T₁ then
    { color := linialStepColor Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := linialNextPalette Δ s.palette }
  else if useKW ∧ r < T₁ + kwPhaseRounds Δ then
    { color := kwCompress Δ s.palette s.color (msgs.map KWColoringState.color).toFinset
      palette := kwBound Δ s.palette }
  else
    s

/-- Iterated Linial `O(log* C)`-round `O(Δ²)`-coloring protocol (`BroadcastProtocol`) from
injective node identifiers below `C` on graphs of maximum degree `≤ Δ`. -/
@[expose] def linialColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep false Δ C)
    KWColoringState.color

/-- Kuhn–Wattenhofer `O(Δ log Δ + log* C)`-round `(Δ + 1)`-coloring protocol (`BroadcastProtocol`,
[Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Corollary 5.2, pp. 12–13). -/
@[expose] def kwDeltaPlusOneColoring (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState (Fin (Δ + 1)) :=
  (BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep true Δ C)
    KWColoringState.color).mapOutput fun c => Fin.clamp c Δ

section Correctness

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev kwRawProto (useKW : Bool) (Δ C : ℕ) :
    BroadcastProtocol ℕ KWColoringState KWColoringState ℕ :=
  BroadcastProtocol.fullInfo
    (fun uid => { color := uid, palette := C })
    (kwStep useKW Δ C)
    KWColoringState.color

private theorem state_phase1 {useKW : Bool} {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C) :
    ∀ r ≤ linialRounds C,
      (∀ u, ((kwRawProto useKW Δ C).state G x r u).palette = (linialNextPalette Δ)^[r] C) ∧
      (∀ u v, G.Adj u v →
        ((kwRawProto useKW Δ C).state G x r u).color ≠
          ((kwRawProto useKW Δ C).state G x r v).color) ∧
      ∀ u, ((kwRawProto useKW Δ C).state G x r u).color < (linialNextPalette Δ)^[r] C := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨fun _ => rfl, fun u v huv heq => G.ne_of_adj huv (hx heq), hC⟩
  | succ r ih =>
    obtain ⟨ih_pal, ih_prop, ih_lt⟩ := ih (Nat.le_of_succ_le hr)
    have hr_lt : r < linialRounds C := hr
    have hst (w : V) : (kwRawProto useKW Δ C).state G x (r + 1) w =
        { color := linialStepColor Δ ((linialNextPalette Δ)^[r] C)
            ((kwRawProto useKW Δ C).state G x r w).color
            ((G.neighborFinset w).image fun z => ((kwRawProto useKW Δ C).state G x r z).color)
          palette := linialNextPalette Δ ((linialNextPalette Δ)^[r] C) } := by
      change kwStep useKW Δ C r ((kwRawProto useKW Δ C).state G x r w)
          ((G.neighborFinset w).val.map ((kwRawProto useKW Δ C).state G x r)) = _
      dsimp only [kwStep]
      simp only [hr_lt, ↓reduceIte, ih_pal w, Multiset.map_map]
      refine congrArg (fun nbrs =>
          ({ color := linialStepColor Δ ((linialNextPalette Δ)^[r] C)
              ((kwRawProto useKW Δ C).state G x r w).color nbrs
             palette := linialNextPalette Δ ((linialNextPalette Δ)^[r] C) } : KWColoringState))
        (Finset.ext fun a => ?_)
      simp only [Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val, Finset.mem_image,
        Function.comp_apply]
    have hstep := linialStepColor_spec G hΔ ih_prop ih_lt
    refine ⟨fun u => ?_, fun u v huv => ?_, fun u => ?_⟩
    · rw [hst u, Function.iterate_succ_apply']
    · rw [hst u, hst v]; exact hstep.1 u v huv
    · rw [hst u, Function.iterate_succ_apply']; exact hstep.2 u

private theorem state_phase1_bound {useKW : Bool} {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C) :
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).palette =
      (linialNextPalette Δ)^[linialRounds C] C) ∧
    (∀ u v, G.Adj u v →
      ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color ≠
        ((kwRawProto useKW Δ C).state G x (linialRounds C) v).color) ∧
    (∀ u, ((kwRawProto useKW Δ C).state G x (linialRounds C) u).color <
      max 1 (64 * Δ ^ 2)) ∧
    ((linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2)) := by
  obtain ⟨hpal, hprop, hlt⟩ := state_phase1 G (useKW := useKW) hΔ hx hC (linialRounds C) le_rfl
  have hbound : (linialNextPalette Δ)^[linialRounds C] C ≤ max 1 (64 * Δ ^ 2) := by
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      rw [linialRounds, show 2 * Nat.logStar C + 4 = (2 * Nat.logStar C + 3) + 1 by omega,
        Function.iterate_succ_apply']
      simp only [linialNextPalette, linialPrimeOf, ↓reduceIte, one_pow, le_max_iff, le_refl,
        true_or]
    · have hΔ1 : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
      exact (iterate_linialNextPalette_le hΔ1 (Nat.logStar C) C le_rfl).trans (le_max_right _ _)
  exact ⟨hpal, hprop, fun u => (hlt u).trans_le hbound, hbound⟩

private theorem linialColoring_state_add (Δ C : ℕ) (x : V → ℕ) (t : ℕ) (u : V) :
    (linialColoring Δ C).state G x (linialRounds C + t) u =
      (linialColoring Δ C).state G x (linialRounds C) u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have hnlt : ¬ linialRounds C + t < linialRounds C := by omega
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change kwStep false Δ C (linialRounds C + t) _ _ = _
    dsimp only [kwStep]
    simp only [hnlt, ↓reduceIte, Bool.false_eq_true, false_and]
    exact ih u

/-- After `r ≥ linialRounds C = 2 * Nat.logStar C + 4` rounds on a finite simple graph `G`
with `G.maxDegree ≤ Δ` and injective identifiers `< C`, `linialColoring Δ C` outputs a proper
coloring with every color strictly below `max 1 (64 * Δ²)` (`O(Δ²)`). -/
theorem linialColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : linialRounds C ≤ r) :
    (∀ u v, G.Adj u v → (linialColoring Δ C).run G x r u ≠
      (linialColoring Δ C).run G x r v) ∧
      ∀ u, (linialColoring Δ C).run G x r u < max 1 (64 * Δ ^ 2) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨_, hprop, hlt, _⟩ := state_phase1_bound G (useKW := false) hΔ hx hC
  refine ⟨fun u v huv => ?_, fun u => ?_⟩
  · change ((linialColoring Δ C).state G x (linialRounds C + t) u).color ≠
      ((linialColoring Δ C).state G x (linialRounds C + t) v).color
    rw [linialColoring_state_add G Δ C x t u, linialColoring_state_add G Δ C x t v]
    exact hprop u v huv
  · change ((linialColoring Δ C).state G x (linialRounds C + t) u).color < max 1 (64 * Δ ^ 2)
    rw [linialColoring_state_add G Δ C x t u]
    exact hlt u

private theorem state_phase2 {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C) :
    let M₁ := (linialNextPalette Δ)^[linialRounds C] C
    ∀ t ≤ kwPhaseRounds Δ,
      (∀ u, ((kwRawProto true Δ C).state G x (linialRounds C + t) u).palette =
        (kwBound Δ)^[t] M₁) ∧
      (∀ u v, G.Adj u v →
        ((kwRawProto true Δ C).state G x (linialRounds C + t) u).color ≠
          ((kwRawProto true Δ C).state G x (linialRounds C + t) v).color) ∧
      ∀ u, ((kwRawProto true Δ C).state G x (linialRounds C + t) u).color <
        (kwBound Δ)^[t] M₁ := by
  intro M₁ t ht
  obtain ⟨hpal₁, hprop₁, hlt₁⟩ :=
    state_phase1 G (useKW := true) hΔ hx hC (linialRounds C) le_rfl
  induction t with
  | zero => exact ⟨hpal₁, hprop₁, hlt₁⟩
  | succ t ih =>
    obtain ⟨ih_pal, ih_prop, ih_lt⟩ := ih (Nat.le_of_succ_le ht)
    have ht_lt : t < kwPhaseRounds Δ := ht
    have hnlt₁ : ¬ linialRounds C + t < linialRounds C := by omega
    have hlt₂ : linialRounds C + t < linialRounds C + kwPhaseRounds Δ := by omega
    let c := fun z => ((kwRawProto true Δ C).state G x (linialRounds C + t) z).color
    have hst (w : V) : (kwRawProto true Δ C).state G x (linialRounds C + (t + 1)) w =
        { color := (kwCompressProtocol Δ ((kwBound Δ)^[t] M₁)).run G c 1 w
          palette := kwBound Δ ((kwBound Δ)^[t] M₁) } := by
      rw [← Nat.add_assoc]
      change kwStep true Δ C (linialRounds C + t)
          ((kwRawProto true Δ C).state G x (linialRounds C + t) w)
          ((G.neighborFinset w).val.map
            ((kwRawProto true Δ C).state G x (linialRounds C + t))) = _
      dsimp only [kwStep]
      simp only [hnlt₁, hlt₂, and_self, ↓reduceIte, ih_pal w, Multiset.map_map]
      rfl
    have hkw := kwCompressProtocol_run G hΔ ih_prop ih_lt
    refine ⟨fun u => ?_, fun u v huv => ?_, fun u => ?_⟩
    · rw [hst u, Function.iterate_succ_apply']
    · rw [hst u, hst v]; exact hkw.1 u v huv
    · rw [hst u, Function.iterate_succ_apply']; exact hkw.2 u

private theorem kwRawProto_state_add (Δ C : ℕ) (x : V → ℕ) (t : ℕ) (u : V) :
    (kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C + t) u =
      (kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) u := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    have hnlt₁ : ¬ kwDeltaPlusOneRounds Δ C + t < linialRounds C := by
      unfold kwDeltaPlusOneRounds; omega
    have hnlt₂ : ¬ kwDeltaPlusOneRounds Δ C + t <
        linialRounds C + kwPhaseRounds Δ := by
      unfold kwDeltaPlusOneRounds; omega
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ]
    change kwStep true Δ C (kwDeltaPlusOneRounds Δ C + t) _ _ = _
    dsimp only [kwStep]
    simp only [hnlt₁, hnlt₂, and_false, ↓reduceIte]
    exact ih u

/-- **Kuhn–Wattenhofer `O(Δ log Δ + log* C)` `(Δ + 1)`-coloring**
([Kuhn and Wattenhofer][KuhnWattenhofer2006], §5, Corollary 5.2, pp. 12–13): on any finite simple
graph `G` with `G.maxDegree ≤ Δ` and injective node identifiers `x : V → ℕ` bounded below `C`,
`kwDeltaPlusOneColoring Δ C` outputs a proper `Fin (Δ + 1)`-coloring (`G.IsProperColoring`) in
every round `r ≥ kwDeltaPlusOneRounds Δ C`
(`≤ (Δ + 1) * (2 * Nat.clog 2 (Δ + 1) + 7) + 2 * Nat.logStar C + 4`). -/
theorem kwDeltaPlusOneColoring_isProperColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.IsProperColoring ((kwDeltaPlusOneColoring Δ C).run G x r) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨_, _, _, hM₁⟩ := state_phase1_bound G (useKW := true) hΔ hx hC
  obtain ⟨_, hprop₂, hlt₂⟩ := state_phase2 G hΔ hx hC (kwPhaseRounds Δ) le_rfl
  have hlt : ∀ u, ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) u).color <
      Δ + 1 := by
    intro u
    change ((kwRawProto true Δ C).state G x (linialRounds C + kwPhaseRounds Δ) u).color < Δ + 1
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      have hk0 : kwPhaseRounds 0 = 0 := by simp only [kwPhaseRounds, ↓reduceIte]
      have hM₁0 : (linialNextPalette 0)^[linialRounds C] C ≤ 1 :=
        hM₁.trans_eq (by decide)
      have hu := hlt₂ u
      rw [hk0, Function.iterate_zero_apply] at hu
      exact hu.trans_le hM₁0
    · have hk_mono : Monotone (kwBound Δ) := fun a b hab => by
        unfold kwBound
        exact Nat.div_le_div_right (by nlinarith)
      have hM₁' : (linialNextPalette Δ)^[linialRounds C] C ≤ 64 * Δ ^ 2 := by
        have : 1 ≤ 64 * Δ ^ 2 := by nlinarith [Nat.pos_of_ne_zero hΔ0]
        rwa [max_eq_right this] at hM₁
      have hiter_mono : (kwBound Δ)^[kwPhaseRounds Δ] ((linialNextPalette Δ)^[linialRounds C] C) ≤
          (kwBound Δ)^[kwPhaseRounds Δ] (64 * Δ ^ 2) :=
        hk_mono.iterate (kwPhaseRounds Δ) hM₁'
      have hkw : (kwBound Δ)^[kwPhaseRounds Δ] (64 * Δ ^ 2) ≤ Δ + 1 := by
        simp only [kwPhaseRounds, hΔ0, ↓reduceIte]
        exact kwBound_iterate_le
      exact (hlt₂ u).trans_le (hiter_mono.trans hkw)
  refine (G.isProperColoring_iff).2 fun u v huv heq => ?_
  have hrun_eq (w : V) :
      ((kwDeltaPlusOneColoring Δ C).run G x (kwDeltaPlusOneRounds Δ C + t) w).val =
        ((kwRawProto true Δ C).state G x (kwDeltaPlusOneRounds Δ C) w).color := by
    rw [kwDeltaPlusOneColoring, BroadcastProtocol.mapOutput_run]
    change (Fin.clamp ((kwRawProto true Δ C).run G x (kwDeltaPlusOneRounds Δ C + t) w) Δ).val = _
    rw [BroadcastProtocol.run, kwRawProto_state_add, Fin.coe_clamp]
    dsimp only [kwRawProto, BroadcastProtocol.fullInfo]
    exact Nat.min_eq_left (Nat.le_of_lt_succ (hlt w))
  have hval := congrArg Fin.val heq
  rw [hrun_eq u, hrun_eq v] at hval
  exact hprop₂ u v huv hval

/-- Construct a `SimpleGraph.Coloring` directly from `kwDeltaPlusOneColoring Δ C` after
`r ≥ kwDeltaPlusOneRounds Δ C` synchronous `LOCAL` rounds. -/
@[expose] def kwDeltaPlusOneGraphColoring {Δ C : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {x : V → ℕ} (hx : Function.Injective x) (hC : ∀ u, x u < C)
    {r : ℕ} (hr : kwDeltaPlusOneRounds Δ C ≤ r) :
    G.Coloring (Fin (Δ + 1)) :=
  SimpleGraph.Coloring.mk ((kwDeltaPlusOneColoring Δ C).run G x r) fun {_ _} huv =>
    (SimpleGraph.isProperColoring_iff G).1
      (kwDeltaPlusOneColoring_isProperColoring G hΔ hx hC hr) _ _ huv

end Correctness

end Cslib.Distributed.LocalGraph
