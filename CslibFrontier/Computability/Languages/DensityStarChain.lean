/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Density
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star chains and polynomial densities

A star chain is a language `x y₁* z₁ ⋯ yₘ* zₘ` for words `x, y₁, z₁, …, yₘ, zₘ`. Yu's
Theorem 3.6 characterizes the regular languages of density `O(n^k)` as the finite unions of star
chains with `k + 1` stars [Yu1997, §3.5, Theorem 3.6]. Yu states the theorem without proof and
cites [120].

A star chain with `m` stars has at most `(n + 1)^(m - 1)` words of length `n`, so a finite union of
star chains with at most `k + 1` stars each has density `O(n^k)`. The bound is proved through the
number of words of length at most `n`: the language `x y*` has at most one word of each length, so
the words of length at most `n` of `x y* K` number at most `n + 1` times those of `K`, and the
words of length exactly `n` at most as many as the words of length at most `n` of `K`.

Conversely, let a DFA with `m` states accept a language of polynomial density. Then the loops at
each useful state commute (`DFA.loops_commute_of_density_le`), so a useful state `p` has at most
one first return `c`: a word leading from `p` back to `p` without visiting `p` in between. The
words accepted from `p` along runs inside a set `S` of states are `c*` followed by the words
accepted from `p` that never return to `p`, and the latter are `ε` (if `p` is final) and the words
`a v` with `v` accepted from `p a` along runs inside `S \ {p}`. By induction on `S`, the language
is a finite union of star chains with at most `m` stars each. The run of a DFA is determined by
the word, and so is its last visit to `p`; hence the exponents of each of these star chains are
determined by its words. A star chain with `j` stars and determined exponents has `(T + 1)^j`
distinct words of length `O(T)`, while a language of density `O(n^k)` has `O(T^(k + 1))` words of
length at most `T`. So if the density is `O(n^k)`, every star chain has at most `k + 1` stars.

Yu's Theorem 3.10 follows: if the density is not `O(n^k)`, it is exponential (Theorem 3.11), or
one of these star chains has `j ≥ k + 2` stars. Choosing its exponents as multiples of the lengths
of the starred words, with a fixed sum, gives at least `(s + 1)^(j - 1)` words of each length
`c + s m`.

## Main definitions

* `Language.starChain x yz`: the language `x y₁* z₁ ⋯ yₘ* zₘ` for `yz = [(y₁, z₁), …, (yₘ, zₘ)]`.

## Main results

* `Language.density_starChain_le`: a star chain with `m` stars has density at most
  `(n + 1)^(m - 1)`.
* `Language.density_sum_starChain_le`: a finite union of star chains with at most `k + 1` stars
  each has density `O(n^k)` [Yu1997, §3.5, Theorem 3.6, "if" part].
* `DFA.exists_accepts_eq_sum_starChain`: the language of a DFA with `m` states of density `O(n^k)`
  is a finite union of star chains with at most `min (k + 1) m` stars each [Yu1997, §3.5,
  Theorem 3.6, "only if" part].
* `Language.IsRegular.density_le_iff_exists_eq_sum_starChain`: a regular language has density
  `O(n^k)` iff it is a finite union of star chains with at most `k + 1` stars each
  [Yu1997, §3.5, Theorem 3.6].
* `Language.IsRegular.density_polynomial_iff_exists_eq_sum_starChain`: a regular language has
  polynomial density iff it is a finite union of star chains.
* `Language.IsRegular.density_le_or_pow_succ_le`: a regular language has density `O(n^k)`, or
  density at least `(j + 1)^(k + 1)` at the lengths `c + j m` [Yu1997, §3.5, Theorem 3.10].
* `Language.density_exactlyOnce`, `Language.isRegular_exactlyOnce`: for each `k`, a regular
  language of density exactly `n^k` [Yu1997, §3.5, p. 82].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Language

open scoped Computability

variable {α : Type*}

/-- The star chain `x y₁* z₁ ⋯ yₘ* zₘ` for `yz = [(y₁, z₁), …, (yₘ, zₘ)]`. -/
def starChain (x : List α) : List (List α × List α) → Language α
  | [] => {x}
  | p :: yz => {x} * {p.fst}∗ * starChain p.snd yz

theorem starChain_nil (x : List α) : starChain x [] = {x} := by
  rw [starChain]

theorem starChain_cons (x : List α) (p : List α × List α) (yz : List (List α × List α)) :
    starChain x (p :: yz) = {x} * {p.fst}∗ * starChain p.snd yz := by
  rw [starChain]

/-- The number of words of length at most `n` in `L`. -/
private noncomputable def count (L : Language α) (n : ℕ) : ℕ :=
  {w | w ∈ L ∧ w.length ≤ n}.ncard

private theorem finite_le [Finite α] (L : Language α) (n : ℕ) :
    {w | w ∈ L ∧ w.length ≤ n}.Finite :=
  (List.finite_length_le α n).subset fun _ hw => hw.2

private theorem density_le_count [Finite α] (L : Language α) (n : ℕ) :
    L.density n ≤ count L n :=
  Set.ncard_le_ncard (fun _ hw => ⟨hw.1, hw.2.le⟩) (finite_le L n)

/-- The words of `{x} * {y}∗` have pairwise distinct lengths. -/
private theorem eq_of_mem_mul_kstar {x y u v : List α} (hu : u ∈ ({x} : Language α) * {y}∗)
    (hv : v ∈ ({x} : Language α) * {y}∗) (h : u.length = v.length) : u = v := by
  obtain ⟨_, rfl, u', hu', rfl⟩ := mem_mul.mp hu
  obtain ⟨_, rfl, v', hv', rfl⟩ := mem_mul.mp hv
  obtain ⟨lu, rfl, hlu⟩ := mem_kstar.mp hu'
  obtain ⟨lv, rfl, hlv⟩ := mem_kstar.mp hv'
  have hlu' : lu = List.replicate lu.length y := List.eq_replicate_iff.mpr ⟨rfl, hlu⟩
  have hlv' : lv = List.replicate lv.length y := List.eq_replicate_iff.mpr ⟨rfl, hlv⟩
  rw [hlu', hlv']
  rw [hlu', hlv'] at h
  simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
    smul_eq_mul] at h
  rcases Nat.eq_zero_or_pos y.length with hy | hy
  · rw [List.length_eq_zero_iff.mp hy]
    simp
  · have : lu.length = lv.length := Nat.eq_of_mul_eq_mul_right hy (by omega)
    rw [this]

/-- At most one word of `{x} * {y}∗` has a given length. -/
private theorem ncard_mul_kstar_le (x y : List α) (n : ℕ) :
    {w | w ∈ ({x} : Language α) * {y}∗ ∧ w.length ≤ n}.ncard ≤ n + 1 := by
  calc {w | w ∈ ({x} : Language α) * {y}∗ ∧ w.length ≤ n}.ncard
      ≤ (↑(Finset.range (n + 1)) : Set ℕ).ncard := by
        refine Set.ncard_le_ncard_of_injOn List.length
          (fun w hw => by simpa [Nat.lt_succ_iff] using hw.2) ?_ (Finset.range (n + 1)).finite_toSet
        exact fun u hu v hv h => eq_of_mem_mul_kstar hu.1 hv.1 h
    _ = n + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]

private theorem count_mul_le [Finite α] (x y : List α) (K : Language α) (n : ℕ) :
    count ({x} * {y}∗ * K) n ≤ (n + 1) * count K n := by
  have hsub : {w | w ∈ {x} * {y}∗ * K ∧ w.length ≤ n} ⊆
      (fun p : List α × List α => p.1 ++ p.2) ''
        ({w | w ∈ ({x} : Language α) * {y}∗ ∧ w.length ≤ n} ×ˢ {w | w ∈ K ∧ w.length ≤ n}) := by
    rintro _ ⟨hw, hlen⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hw
    simp only [List.length_append] at hlen
    exact ⟨(a, b), ⟨⟨ha, (by omega : a.length ≤ n)⟩, ⟨hb, (by omega : b.length ≤ n)⟩⟩, rfl⟩
  unfold count
  calc _ ≤ _ := Set.ncard_le_ncard hsub (((finite_le _ n).prod (finite_le _ n)).image _)
    _ ≤ _ := Set.ncard_image_le ((finite_le _ n).prod (finite_le _ n))
    _ = _ := Set.ncard_prod
    _ ≤ _ := Nat.mul_le_mul_right _ (ncard_mul_kstar_le x y n)

private theorem density_mul_le [Finite α] (x y : List α) (K : Language α) (n : ℕ) :
    ({x} * {y}∗ * K).density n ≤ count K n := by
  let P : Set (List α × List α) := {p | p.1 ∈ ({x} : Language α) * {y}∗ ∧ p.2 ∈ K ∧
    p.2.length ≤ n ∧ p.1.length + p.2.length = n}
  have hP : P.Finite := ((finite_le ({x} * {y}∗) n).prod (finite_le K n)).subset
    fun p hp => ⟨⟨hp.1, by have := hp.2.2.2; omega⟩, ⟨hp.2.1, hp.2.2.1⟩⟩
  have hsub : {w | w ∈ {x} * {y}∗ * K ∧ w.length = n} ⊆ (fun p => p.1 ++ p.2) '' P := by
    rintro _ ⟨hw, hlen⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hw
    simp only [List.length_append] at hlen
    exact ⟨(a, b), ⟨ha, hb, (by omega : b.length ≤ n), hlen⟩, rfl⟩
  unfold density count
  calc _ ≤ _ := Set.ncard_le_ncard hsub (hP.image _)
    _ ≤ P.ncard := Set.ncard_image_le hP
    _ ≤ _ := by
      refine Set.ncard_le_ncard_of_injOn Prod.snd (fun p hp => ⟨hp.2.1, hp.2.2.1⟩) ?_
        (finite_le K n)
      intro p hp q hq h
      have := eq_of_mem_mul_kstar hp.1 hq.1 (by
        have h1 := hp.2.2.2
        have h2 := hq.2.2.2
        rw [show p.2 = q.2 from h] at h1
        omega)
      exact Prod.ext this h

private theorem count_starChain_le [Finite α] (yz : List (List α × List α)) :
    ∀ (x : List α) (n : ℕ), count (starChain x yz) n ≤ (n + 1) ^ yz.length := by
  induction yz with
  | nil =>
    intro x n
    exact (Set.ncard_le_ncard (s := {w | w ∈ starChain x [] ∧ w.length ≤ n}) (t := {x})
      (fun w hw => hw.1) (Set.finite_singleton x)).trans (by simp)
  | cons p yz ih =>
    intro x n
    calc count (starChain x (p :: yz)) n ≤ (n + 1) * count (starChain p.snd yz) n :=
          count_mul_le x p.fst _ n
      _ ≤ (n + 1) * (n + 1) ^ yz.length := Nat.mul_le_mul_left _ (ih _ n)
      _ = (n + 1) ^ (p :: yz).length := by rw [List.length_cons, pow_succ, mul_comm]

/-- A star chain `x y₁* z₁ ⋯ yₘ* zₘ` has at most `(n + 1)^(m - 1)` words of length `n`. -/
theorem density_starChain_le [Finite α] (x : List α) (yz : List (List α × List α)) (n : ℕ) :
    (starChain x yz).density n ≤ (n + 1) ^ (yz.length - 1) := by
  cases yz with
  | nil =>
    exact (Set.ncard_le_ncard (s := {w | w ∈ starChain x [] ∧ w.length = n}) (t := {x})
      (fun w hw => hw.1) (Set.finite_singleton x)).trans (by simp)
  | cons p yz =>
    rw [starChain, List.length_cons, Nat.add_sub_cancel]
    exact (density_mul_le x p.fst _ n).trans (count_starChain_le yz p.snd n)

/-- **Star chains have polynomial density** [Yu1997, §3.5, Theorem 3.6, "if" part]: a finite
union of star chains with at most `k + 1` stars each has density `O(n^k)`. -/
theorem density_sum_starChain_le [Finite α] {k : ℕ}
    (ts : List (List α × List (List α × List α))) (hts : ∀ t ∈ ts, t.snd.length ≤ k + 1)
    (n : ℕ) :
    (ts.map fun t => starChain t.fst t.snd).sum.density n ≤ ts.length * (n + 1) ^ k := by
  induction ts with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, Nat.le_zero]
    unfold density
    rw [Set.eq_empty_of_forall_notMem (s := {w | w ∈ (0 : Language α) ∧ w.length = n})
      fun w hw => notMem_zero w hw.1, Set.ncard_empty]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h₁ : (starChain t.fst t.snd).density n ≤ (n + 1) ^ k :=
      (density_starChain_le t.fst t.snd n).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by have := hts t List.mem_cons_self; omega))
    have h₂ := ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
    have hsub : {w | w ∈ starChain t.fst t.snd + (ts.map fun t => starChain t.fst t.snd).sum ∧
        w.length = n} ⊆ {w | w ∈ starChain t.fst t.snd ∧ w.length = n} ∪
          {w | w ∈ (ts.map fun t => starChain t.fst t.snd).sum ∧ w.length = n} := by
      rintro w ⟨hw | hw, hlen⟩
      · exact Or.inl ⟨hw, hlen⟩
      · exact Or.inr ⟨hw, hlen⟩
    unfold density at h₁ h₂ ⊢
    have hfin : ∀ L : Language α, {w | w ∈ L ∧ w.length = n}.Finite := fun _ =>
      (List.finite_length_eq α n).subset fun _ hw => hw.2
    calc _ ≤ _ := Set.ncard_le_ncard hsub ((hfin _).union (hfin _))
      _ ≤ _ := Set.ncard_union_le _ _
      _ ≤ (n + 1) ^ k + ts.length * (n + 1) ^ k := Nat.add_le_add h₁ h₂
      _ = (ts.length + 1) * (n + 1) ^ k := by ring

/-! ### Regular languages of polynomial density are finite unions of star chains -/

/-- The word `x y₁^{i₁} z₁ ⋯ yₘ^{iₘ} zₘ` of a star chain for the exponents `is = [i₁, …, iₘ]`. -/
private def starWord (x : List α) : List (List α × List α) → List ℕ → List α
  | [], _ => x
  | _ :: _, [] => x
  | p :: yz, i :: is => x ++ (List.replicate i p.fst).flatten ++ starWord p.snd yz is

private theorem mem_kstar_singleton_iff {y k : List α} :
    k ∈ ({y} : Language α)∗ ↔ ∃ i, k = (List.replicate i y).flatten := by
  constructor
  · intro hk
    obtain ⟨l, rfl, hl⟩ := mem_kstar.mp hk
    exact ⟨l.length, by rw [List.eq_replicate_iff.mpr ⟨rfl, hl⟩, List.length_replicate]⟩
  · rintro ⟨i, rfl⟩
    exact mem_kstar.mpr ⟨_, rfl, fun z hz => (List.eq_of_mem_replicate hz : z = y)⟩

private theorem mem_starChain_iff {x w : List α} {yz : List (List α × List α)} :
    w ∈ starChain x yz ↔ ∃ is : List ℕ, is.length = yz.length ∧ starWord x yz is = w := by
  induction yz generalizing x w with
  | nil =>
    rw [starChain_nil]
    exact ⟨fun h => ⟨[], rfl, (h : w = x).symm⟩, fun ⟨_, _, h⟩ => (h.symm : w = x)⟩
  | cons p yz ih =>
    rw [starChain_cons]
    constructor
    · intro hw
      obtain ⟨_, hxk, v, hv, rfl⟩ := mem_mul.mp hw
      obtain ⟨_, rfl, k, hk, rfl⟩ := mem_mul.mp hxk
      obtain ⟨i, rfl⟩ := mem_kstar_singleton_iff.mp hk
      obtain ⟨is, his, rfl⟩ := ih.mp hv
      exact ⟨i :: is, by simp [his], rfl⟩
    · rintro ⟨_ | ⟨i, is⟩, his, rfl⟩
      · simp at his
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at his
        exact mem_mul.mpr ⟨x ++ (List.replicate i p.fst).flatten, mem_mul.mpr ⟨x, rfl, _,
          mem_kstar_singleton_iff.mpr ⟨i, rfl⟩, rfl⟩, _, ih.mpr ⟨is, his, rfl⟩, rfl⟩

private theorem starWord_append_left (u x : List α) (yz : List (List α × List α)) (is : List ℕ) :
    starWord (u ++ x) yz is = u ++ starWord x yz is := by
  rcases yz with _ | ⟨p, yz⟩ <;> rcases is with _ | ⟨i, is⟩ <;> simp [starWord]

/-- The exponents of a star chain are determined by its words. -/
private def ChainInj (x : List α) (yz : List (List α × List α)) : Prop :=
  ∀ is is' : List ℕ, is.length = yz.length → is'.length = yz.length →
    starWord x yz is = starWord x yz is' → is = is'

/-- The size `|x| + Σ (|yᵢ| + |zᵢ|)` of a star chain. -/
private def chainSize (x : List α) (yz : List (List α × List α)) : ℕ :=
  x.length + (yz.map fun p => p.fst.length + p.snd.length).sum

private theorem length_starWord_le (T : ℕ) :
    ∀ (x : List α) (yz : List (List α × List α)) (is : List ℕ), (∀ i ∈ is, i ≤ T) →
      (starWord x yz is).length ≤ chainSize x yz * (T + 1) := by
  intro x yz
  induction yz generalizing x with
  | nil => intro is _; simp [starWord, chainSize]; nlinarith
  | cons p yz ih =>
    rintro (_ | ⟨i, is⟩) his
    · simp only [starWord, chainSize]
      exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos T))
    · have hi : i ≤ T := his i List.mem_cons_self
      have := ih p.snd is fun j hj => his j (List.mem_cons_of_mem _ hj)
      simp only [starWord, chainSize, List.length_append, List.length_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul, List.map_cons, List.sum_cons] at this ⊢
      nlinarith

/-- The number of words of length at most `n` of a language of density `O(n^k)` is
`O(n^(k + 1))`. -/
private theorem count_le_of_density_le [Finite α] {L : Language α} {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) (n : ℕ) : count L n ≤ c * (n + 1) ^ (k + 1) := by
  have hsub : {w | w ∈ L ∧ w.length ≤ n} ⊆
      ⋃ i ∈ Finset.range (n + 1), {w | w ∈ L ∧ w.length = i} := by
    intro w hw
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨w.length, by have := hw.2; omega, hw.1, rfl⟩
  unfold count
  calc _ ≤ _ := Set.ncard_le_ncard hsub ((Finset.range (n + 1)).finite_toSet.biUnion
        fun i _ => (List.finite_length_eq α i).subset fun _ hw => hw.2)
    _ ≤ ∑ i ∈ Finset.range (n + 1), L.density i := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _i ∈ Finset.range (n + 1), c * (n + 1) ^ k := Finset.sum_le_sum fun i hi =>
        (hd i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          simp only [Finset.mem_range] at hi; omega) _))
    _ = c * (n + 1) ^ (k + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- A star chain with determined exponents inside a language of density `O(n^k)` has at most
`k + 1` stars: for each bound `T` on the exponents it has `(T + 1)^m` distinct words of length
`O(T)`. -/
private theorem length_le_of_chainInj [Finite α] {L : Language α} {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) {x : List α} {yz : List (List α × List α)}
    (hinj : ChainInj x yz) (hsub : starChain x yz ≤ L) : yz.length ≤ k + 1 := by
  by_contra hlt
  push Not at hlt
  set j := yz.length
  set D := chainSize x yz + 1
  have key : ∀ T : ℕ, (T + 1) ^ j ≤ c * (D * (T + 1)) ^ (k + 1) := by
    intro T
    let g : (Fin j → Fin (T + 1)) → List α := fun f => starWord x yz (List.ofFn fun t => (f t : ℕ))
    have hg : Function.Injective g := by
      intro f f' h
      have := hinj _ _ (by simp [j]) (by simp [j]) h
      funext t
      exact Fin.ext (congrFun (List.ofFn_injective this) t)
    have himg : Set.range g ⊆ {w | w ∈ L ∧ w.length ≤ chainSize x yz * (T + 1)} := by
      rintro _ ⟨f, rfl⟩
      refine ⟨hsub (mem_starChain_iff.mpr ⟨_, by simp [j], rfl⟩), length_starWord_le T _ _ _ ?_⟩
      intro i hi
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hi
      exact Nat.lt_succ_iff.mp (f t).isLt
    calc (T + 1) ^ j = (Set.range g).ncard := by
          rw [← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_fun,
            Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ count L (chainSize x yz * (T + 1)) := Set.ncard_le_ncard himg (finite_le L _)
      _ ≤ c * (chainSize x yz * (T + 1) + 1) ^ (k + 1) := count_le_of_density_le hd _
      _ ≤ c * (D * (T + 1)) ^ (k + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [D]; nlinarith) _)
  have hT := key (c * D ^ (k + 1))
  set T := c * D ^ (k + 1)
  have h1 : (T + 1) ^ (k + 2) ≤ (T + 1) ^ j := Nat.pow_le_pow_right (Nat.succ_pos T) hlt
  have h2 : c * (D * (T + 1)) ^ (k + 1) = T * (T + 1) ^ (k + 1) := by rw [mul_pow, ← mul_assoc]
  have h3 : T * (T + 1) ^ (k + 1) < (T + 1) * (T + 1) ^ (k + 1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self T) (pow_pos (Nat.succ_pos T) _)
  have h4 : (T + 1) * (T + 1) ^ (k + 1) = (T + 1) ^ (k + 2) := by ring
  omega

/-- A star chain with determined exponents has no empty starred word. -/
private theorem ChainInj.ne_nil {x : List α} {yz : List (List α × List α)} (h : ChainInj x yz) :
    ∀ p ∈ yz, p.fst ≠ [] := by
  induction yz generalizing x with
  | nil => simp
  | cons p yz ih =>
    have htail : ChainInj p.snd yz := fun is is' his his' heq =>
      (List.cons.inj (h (0 :: is) (0 :: is') (by simp [his]) (by simp [his'])
        (by simp [starWord, heq]))).2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hnil
      have := h (0 :: List.replicate yz.length 0) (1 :: List.replicate yz.length 0) (by simp)
        (by simp) (by simp [starWord, hnil])
      simp at this
    · exact ih htail q hq

private theorem length_starWord (x : List α) (yz : List (List α × List α))
    (e : Fin yz.length → ℕ) :
    (starWord x yz (List.ofFn e)).length =
      x.length + (yz.map fun p => p.snd.length).sum + ∑ t, e t * yz[t].fst.length := by
  induction yz generalizing x with
  | nil => simp [starWord]
  | cons p yz ih =>
    have := ih p.snd fun t => e t.succ
    simp only [List.length_cons] at e
    have hs : ∑ t : Fin (p :: yz).length, e t * (p :: yz)[t].fst.length =
        e 0 * p.fst.length + ∑ t : Fin yz.length, e t.succ * yz[t].fst.length :=
      Fin.sum_univ_succ _
    rw [List.ofFn_succ, starWord, List.length_append, List.length_append, this, hs]
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
      List.map_cons, List.sum_cons, Fin.getElem_fin]
    ring

/-- A star chain with `j ≥ 1` stars and determined exponents has at least `(s + 1)^(j - 1)` words
of length `c + s m`, for some `c` and some `m > 0`. -/
private theorem pow_le_density_starChain [Finite α] {x : List α} {yz : List (List α × List α)}
    (hinj : ChainInj x yz) {j : ℕ} (hj : yz.length = j + 1) :
    ∃ c m : ℕ, 0 < m ∧ ∀ s, (s + 1) ^ j ≤ (starChain x yz).density (c + s * m) := by
  classical
  have ha : ∀ t : Fin yz.length, 0 < yz[t].fst.length := fun t =>
    List.length_pos_iff.mpr (hinj.ne_nil _ (List.getElem_mem t.isLt))
  set A := ∏ t : Fin yz.length, yz[t].fst.length
  have hdvd : ∀ t : Fin yz.length, yz[t].fst.length ∣ A := fun t =>
    Finset.dvd_prod_of_mem _ (Finset.mem_univ t)
  have hA : 0 < A := Finset.prod_pos fun t _ => ha t
  refine ⟨x.length + (yz.map fun p => p.snd.length).sum, A * (j + 1), by positivity, fun S => ?_⟩
  -- Exponent vectors summing to `(j + 1) S`, with the first `j` entries at most `S`.
  let sv : (Fin j → Fin (S + 1)) → Fin (j + 1) → ℕ := fun f =>
    Fin.snoc (α := fun _ => ℕ) (fun t => (f t : ℕ)) ((j + 1) * S - ∑ t, (f t : ℕ))
  have hsum : ∀ f, ∑ u, sv f u = (j + 1) * S := by
    intro f
    have : ∑ t, (f t : ℕ) ≤ ∑ _t : Fin j, S :=
      Finset.sum_le_sum fun t _ => Nat.lt_succ_iff.mp (f t).isLt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [Fin.sum_univ_castSucc]
    simp only [sv, Fin.snoc_castSucc, Fin.snoc_last]
    have : j * S ≤ (j + 1) * S := Nat.mul_le_mul_right S (Nat.le_succ j)
    omega
  let g : (Fin j → Fin (S + 1)) → List α := fun f =>
    starWord x yz (List.ofFn fun t => A / yz[t].fst.length * sv f (Fin.cast hj t))
  have hg : Function.Injective g := by
    intro f f' h
    funext t
    have := congrFun (List.ofFn_injective (hinj _ _ (by simp) (by simp) h))
      (Fin.cast hj.symm t.castSucc)
    simp only [Fin.cast_cast, Fin.cast_eq_self, sv, Fin.snoc_castSucc] at this
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left
      (Nat.div_pos (Nat.le_of_dvd hA (hdvd _)) (ha _)) this)
  have hlen : ∀ f, (g f).length =
      x.length + (yz.map fun p => p.snd.length).sum + S * (A * (j + 1)) := by
    intro f
    have := Equiv.sum_comp (finCongr hj) (sv f)
    simp only [finCongr_apply] at this
    rw [length_starWord]
    congr 1
    calc _ = ∑ t : Fin yz.length, A * sv f (Fin.cast hj t) := Finset.sum_congr rfl fun t _ => by
          rw [mul_right_comm, Nat.div_mul_cancel (hdvd t)]
      _ = S * (A * (j + 1)) := by rw [← Finset.mul_sum, this, hsum]; ring
  calc (S + 1) ^ j = (Set.range g).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hg, Set.ncard_univ, Nat.card_fun,
          Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ _ := by
        refine Set.ncard_le_ncard ?_ ((List.finite_length_eq α _).subset fun _ hw => hw.2)
        rintro _ ⟨f, rfl⟩
        exact ⟨mem_starChain_iff.mpr ⟨_, by simp, rfl⟩, hlen f⟩

/-- `L` is a finite union of star chains with at most `m` stars each, whose exponents are
determined by their words. -/
private def IsChainUnion (L : Language α) (m : ℕ) : Prop :=
  ∃ ts : List (List α × List (List α × List α)), (∀ t ∈ ts, t.snd.length ≤ m) ∧
    (∀ t ∈ ts, ChainInj t.fst t.snd) ∧ L = (ts.map fun t => starChain t.fst t.snd).sum

private theorem le_sum_of_mem {ts : List (List α × List (List α × List α))} {t}
    (ht : t ∈ ts) : starChain t.fst t.snd ≤ (ts.map fun t => starChain t.fst t.snd).sum := by
  induction ts with
  | nil => simp at ht
  | cons t' ts ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact fun w hw => Or.inl hw
    · exact fun w hw => Or.inr (ih ht hw)

namespace IsChainUnion

private theorem zero (m : ℕ) : IsChainUnion (0 : Language α) m := ⟨[], by simp, by simp, by simp⟩

private theorem singleton (w : List α) (m : ℕ) : IsChainUnion ({w} : Language α) m :=
  ⟨[(w, [])], by simp, by
    simp only [List.mem_singleton, forall_eq]
    intro is is' h h' _
    rw [List.length_eq_zero_iff.mp h, List.length_eq_zero_iff.mp h'], by simp [starChain]⟩

private theorem mono {L : Language α} {m m' : ℕ} (h : IsChainUnion L m) (hm : m ≤ m') :
    IsChainUnion L m' :=
  let ⟨ts, hts, hinj, hL⟩ := h
  ⟨ts, fun t ht => (hts t ht).trans hm, hinj, hL⟩

private theorem add {L K : Language α} {m : ℕ} (hL : IsChainUnion L m) (hK : IsChainUnion K m) :
    IsChainUnion (L + K) m := by
  obtain ⟨ts, hts, hinj, rfl⟩ := hL
  obtain ⟨ts', hts', hinj', rfl⟩ := hK
  refine ⟨ts ++ ts', fun t ht => ?_, fun t ht => ?_, by simp [List.sum_append]⟩
  · rcases List.mem_append.mp ht with ht | ht
    · exact hts t ht
    · exact hts' t ht
  · rcases List.mem_append.mp ht with ht | ht
    · exact hinj t ht
    · exact hinj' t ht

private theorem iSup {ι : Type*} [Finite ι] {L : ι → Language α} {m : ℕ}
    (hL : ∀ i, IsChainUnion (L i) m) : IsChainUnion (⨆ i, L i) m := by
  classical
  cases nonempty_fintype ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.univ.induction_on (zero m) fun i _ _ ih => ?_
  rw [Finset.sup_insert]
  exact (hL i).add ih

private theorem singleton_mul_singleton (u x : List α) :
    ({u} : Language α) * {x} = {u ++ x} := by
  ext w
  constructor
  · intro hw
    obtain ⟨_, rfl, _, rfl, rfl⟩ := mem_mul.mp hw
    rfl
  · intro hw
    obtain rfl : w = u ++ x := hw
    exact mem_mul.mpr ⟨u, rfl, x, rfl, rfl⟩

private theorem singleton_mul_starChain (u x : List α) (yz : List (List α × List α)) :
    {u} * starChain x yz = starChain (u ++ x) yz := by
  cases yz with
  | nil => exact singleton_mul_singleton u x
  | cons p yz => simp only [starChain, ← mul_assoc, singleton_mul_singleton]

private theorem singleton_mul {L : Language α} {m : ℕ} (u : List α) (hL : IsChainUnion L m) :
    IsChainUnion ({u} * L) m := by
  obtain ⟨ts, hts, hinj, rfl⟩ := hL
  refine ⟨ts.map fun t => (u ++ t.fst, t.snd), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact hts t' ht'
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    intro is is' h h' heq
    simp only [starWord_append_left, List.append_cancel_left_eq] at heq
    exact hinj t' ht' is is' h h' heq
  · rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => singleton_mul_starChain u t.fst t.snd

/-- Prefixing `c*` to a union of star chains, when the number of leading copies of `c` is
determined by the word. -/
private theorem kstar_mul {L : Language α} {m : ℕ} (c : List α) (hL : IsChainUnion L m)
    (hc : ∀ u ∈ L, ∀ u' ∈ L, ∀ i i' : ℕ,
      (List.replicate i c).flatten ++ u = (List.replicate i' c).flatten ++ u' → i = i') :
    IsChainUnion ({c}∗ * L) (m + 1) := by
  obtain ⟨ts, hts, hinj, rfl⟩ := hL
  refine ⟨ts.map fun t => ([], (c, t.fst) :: t.snd), fun t ht => ?_, fun t ht => ?_, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    simpa using hts t' ht'
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    rintro (_ | ⟨i, is⟩) (_ | ⟨i', is'⟩) h h' heq
    · simp at h
    · simp at h
    · simp at h'
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at h h'
      simp only [starWord, List.nil_append] at heq
      have hmem : ∀ is'' : List ℕ, is''.length = t'.snd.length →
          starWord t'.fst t'.snd is'' ∈ (ts.map fun t => starChain t.fst t.snd).sum :=
        fun is'' h'' => le_sum_of_mem ht' (mem_starChain_iff.mpr ⟨is'', h'', rfl⟩)
      obtain rfl := hc _ (hmem is h) _ (hmem is' h') i i' heq
      rw [List.append_cancel_left_eq] at heq
      rw [hinj t' ht' is is' h h' heq]
  · rw [← List.sum_map_mul_left, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    change _ = (1 : Language α) * {c}∗ * starChain t.fst t.snd
    rw [one_mul]

end IsChainUnion

end Language

namespace DFA

open Language
open scoped Computability

variable {α σ : Type*} (M : DFA α σ)

/-- The words accepted from `p` along a run that stays in `S`. -/
private def within (S : Set σ) (p : σ) : Language α :=
  {w | M.evalFrom p w ∈ M.accept ∧ ∀ w₁, w₁ <+: w → M.evalFrom p w₁ ∈ S}

/-- The words of `M.within S p` whose run does not return to `p`. -/
private def avoid (S : Set σ) (p : σ) : Language α :=
  {w | w ∈ M.within S p ∧ ∀ w₁, w₁ <+: w → w₁ ≠ [] → M.evalFrom p w₁ ≠ p}

/-- `c` leads from `p` back to `p` within `S`, returning to `p` only at its end. -/
private def IsFirstReturn (S : Set σ) (p : σ) (c : List α) : Prop :=
  c ≠ [] ∧ M.evalFrom p c = p ∧ (∀ w₁, w₁ <+: c → M.evalFrom p w₁ ∈ S) ∧
    ∀ w₁, w₁ <+: c → w₁ ≠ [] → w₁ ≠ c → M.evalFrom p w₁ ≠ p

variable {M}

private theorem within_eq_zero_of_notMem {S : Set σ} {p : σ} (hp : p ∉ S) :
    M.within S p = 0 :=
  Set.eq_empty_of_forall_notMem fun _ hw => hp (hw.2 [] List.nil_prefix)

private theorem within_eq_zero_of_not_coreachable {S : Set σ} {p : σ}
    (hp : ¬ ∃ s, M.evalFrom p s ∈ M.accept) : M.within S p = 0 :=
  Set.eq_empty_of_forall_notMem fun w hw => hp ⟨w, hw.1⟩

open Classical in
private theorem avoid_eq {S : Set σ} {p : σ} (hp : p ∈ S) :
    M.avoid S p = (if p ∈ M.accept then 1 else 0) +
      ⨆ a, {[a]} * M.within (S \ {p}) (M.step p a) := by
  ext w
  rw [mem_add, mem_iSup]
  rcases w with _ | ⟨a, w⟩
  · have hr : ¬ ∃ a, [] ∈ ({[a]} : Language α) * M.within (S \ {p}) (M.step p a) := by
      rintro ⟨a, h⟩
      obtain ⟨_, rfl, _, _, h⟩ := mem_mul.mp h
      simp at h
    simp only [hr, or_false]
    constructor
    · rintro ⟨⟨hacc, -⟩, -⟩
      have hacc' : p ∈ M.accept := hacc
      split_ifs
      · rfl
    · intro h
      have hacc : p ∈ M.accept := by
        by_contra hacc
        split_ifs at h
        exact h
      refine ⟨⟨hacc, fun w₁ hw₁ => ?_⟩, fun w₁ hw₁ hne => (hne (List.prefix_nil.mp hw₁)).elim⟩
      rw [List.prefix_nil.mp hw₁]
      exact hp
  · have hl : a :: w ∉ (if p ∈ M.accept then 1 else 0 : Language α) := by
      split_ifs
      · exact fun h => List.cons_ne_nil a w h
      · exact notMem_zero _
    simp only [hl, false_or]
    constructor
    · rintro ⟨⟨hacc, hS⟩, hne⟩
      refine ⟨a, mem_mul.mpr ⟨[a], rfl, w, ⟨hacc, fun w₁ hw₁ => ⟨?_, ?_⟩⟩, rfl⟩⟩
      · exact hS (a :: w₁) (List.cons_prefix_cons.mpr ⟨rfl, hw₁⟩)
      · exact hne (a :: w₁) (List.cons_prefix_cons.mpr ⟨rfl, hw₁⟩) (List.cons_ne_nil _ _)
    · rintro ⟨b, h⟩
      obtain ⟨_, rfl, w', ⟨hacc, hS⟩, h⟩ := mem_mul.mp h
      simp only [List.singleton_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨hacc, fun w₁ hw₁ => ?_⟩, fun w₁ hw₁ hne => ?_⟩
      · rcases w₁ with _ | ⟨c, w₁⟩
        · exact hp
        · obtain ⟨rfl, hw₁'⟩ := List.cons_prefix_cons.mp hw₁
          exact (hS w₁ hw₁').1
      · rcases w₁ with _ | ⟨c, w₁⟩
        · exact (hne rfl).elim
        · obtain ⟨rfl, hw₁'⟩ := List.cons_prefix_cons.mp hw₁
          exact (hS w₁ hw₁').2

/-- A word of `M.within S p` whose run returns to `p` starts with a first return. -/
private theorem exists_firstReturn {S : Set σ} {p : σ} {w : List α} (hw : w ∈ M.within S p)
    (hnot : w ∉ M.avoid S p) :
    ∃ c w', M.IsFirstReturn S p c ∧ w = c ++ w' ∧ w' ∈ M.within S p := by
  classical
  have hex : ∃ i, 0 < i ∧ i ≤ w.length ∧ M.evalFrom p (w.take i) = p := by
    by_contra hno
    refine hnot ⟨hw, fun w₁ hw₁ hne hret => hno ⟨w₁.length, ?_, hw₁.length_le, ?_⟩⟩
    · exact List.length_pos_iff.mpr hne
    · rwa [← List.prefix_iff_eq_take.mp hw₁]
  obtain ⟨hi0, hiw, hret⟩ := Nat.find_spec hex
  set i := Nat.find hex
  refine ⟨w.take i, w.drop i, ⟨?_, hret, fun w₁ hw₁ => hw.2 w₁ (hw₁.trans (List.take_prefix _ _)),
    fun w₁ hw₁ hne hne' hp => ?_⟩, (List.take_append_drop i w).symm, ?_, ?_⟩
  · exact List.ne_nil_of_length_pos (by simp; omega)
  · have hlen : w₁.length < i := by
      have := hw₁.length_le
      simp only [List.length_take] at this
      refine lt_of_le_of_ne (by omega) fun h => hne' ?_
      exact hw₁.eq_of_length (by simp; omega)
    refine Nat.find_min hex hlen ⟨List.length_pos_iff.mpr hne, by omega, ?_⟩
    rwa [← List.prefix_iff_eq_take.mp (hw₁.trans (List.take_prefix _ _))]
  · rw [← hret, ← evalFrom_of_append, List.take_append_drop]
    exact hw.1
  · intro w₂ hw₂
    rw [← hret, ← evalFrom_of_append]
    exact hw.2 _ ((List.prefix_append_right_inj _).mpr hw₂ |>.trans
      (by rw [List.take_append_drop]))

/-- Prefixing a first return keeps a word in `M.within S p`. -/
private theorem append_mem_within {S : Set σ} {p : σ} {c x : List α} (hc : M.IsFirstReturn S p c)
    (hx : x ∈ M.within S p) : c ++ x ∈ M.within S p := by
  refine ⟨by rw [evalFrom_of_append, hc.2.1]; exact hx.1, fun w₁ hw₁ => ?_⟩
  rcases le_total w₁.length c.length with h | h
  · exact hc.2.2.1 w₁ (List.prefix_of_prefix_length_le hw₁ (List.prefix_append c x) h)
  · obtain ⟨x₁, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append c x) hw₁ h
    rw [evalFrom_of_append, hc.2.1]
    exact hx.2 x₁ ((List.prefix_append_right_inj c).mp hw₁)

private theorem within_eq_avoid {S : Set σ} {p : σ} (h : ∀ c, ¬ M.IsFirstReturn S p c) :
    M.within S p = M.avoid S p := by
  ext w
  refine ⟨fun hw => ?_, fun hw => hw.1⟩
  by_contra hnot
  obtain ⟨c, -, hc, -⟩ := exists_firstReturn hw hnot
  exact h c hc

private theorem within_eq_kstar_mul {S : Set σ} {p : σ} {c : List α}
    (hc : M.IsFirstReturn S p c) (huniq : ∀ c', M.IsFirstReturn S p c' → c' = c) :
    M.within S p = {c}∗ * M.avoid S p := by
  ext w
  constructor
  · intro hw
    induction hlen : w.length using Nat.strong_induction_on generalizing w with
    | _ n ih =>
    by_cases hav : w ∈ M.avoid S p
    · exact mem_mul.mpr ⟨[], nil_mem_kstar _, w, hav, rfl⟩
    · obtain ⟨c', w', hc', rfl, hw'⟩ := exists_firstReturn hw hav
      obtain rfl := huniq c' hc'
      have hlt : w'.length < n := by
        rw [← hlen, List.length_append]
        have := List.length_pos_iff.mpr hc.1
        omega
      obtain ⟨k, hk, v, hv, hkv⟩ := mem_mul.mp (ih _ hlt w' hw' rfl)
      subst hkv
      obtain ⟨l, rfl, hl⟩ := mem_kstar.mp hk
      refine mem_mul.mpr ⟨c' ++ l.flatten, mem_kstar.mpr ⟨c' :: l, by simp, ?_⟩, v, hv, by simp⟩
      rintro y (_ | ⟨_, hy⟩)
      · rfl
      · exact hl y hy
  · intro hw
    obtain ⟨k, hk, v, hv, rfl⟩ := mem_mul.mp hw
    obtain ⟨l, rfl, hl⟩ := mem_kstar.mp hk
    clear hw hk
    induction l with
    | nil => simpa using hv.1
    | cons y l ih =>
      obtain rfl : y = c := hl y List.mem_cons_self
      rw [List.flatten_cons, List.append_assoc]
      exact append_mem_within hc (ih fun z hz => hl z (List.mem_cons_of_mem _ hz))

/-- Two first returns to a state whose loops commute are equal. -/
private theorem firstReturn_unique {S : Set σ} {p : σ} {u v : List α}
    (hu : M.IsFirstReturn S p u) (hv : M.IsFirstReturn S p v) (huv : u ++ v = v ++ u) :
    u = v := by
  by_contra hne
  rcases le_total u.length v.length with h | h
  · have hpre : u <+: v := List.prefix_of_prefix_length_le (List.prefix_append u v)
      (huv ▸ List.prefix_append v u) h
    exact hv.2.2.2 u hpre hu.1 hne hu.2.1
  · have hpre : v <+: u := List.prefix_of_prefix_length_le (List.prefix_append v u)
      (huv ▸ List.prefix_append u v) h
    exact hu.2.2.2 v hpre hv.1 (Ne.symm hne) hv.2.1

/-- After `c^i`, a word of `M.avoid S p` cannot start with the first return `c`, so the number of
leading copies of `c` is determined. -/
private theorem replicate_append_avoid_inj {S : Set σ} {p : σ} {c : List α}
    (hc : M.IsFirstReturn S p c) : ∀ u ∈ M.avoid S p, ∀ u' ∈ M.avoid S p, ∀ i i' : ℕ,
      (List.replicate i c).flatten ++ u = (List.replicate i' c).flatten ++ u' → i = i' := by
  have key : ∀ u ∈ M.avoid S p, ∀ u' : List α, ∀ i d : ℕ,
      (List.replicate i c).flatten ++ u ≠ (List.replicate (i + d + 1) c).flatten ++ u' := by
    intro u hu u' i d h
    rw [show i + d + 1 = i + (d + 1) by omega, List.replicate_add, List.replicate_succ,
      List.flatten_append, List.flatten_cons,
      List.append_assoc, List.append_cancel_left_eq] at h
    exact hu.2 c ⟨_, by rw [h, List.append_assoc]⟩ hc.1 hc.2.1
  intro u hu u' hu' i i' h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨d, rfl⟩ : ∃ d, i' = i + d + 1 := ⟨i' - i - 1, by omega⟩
    exact key u hu u' i d h
  · obtain ⟨d, rfl⟩ : ∃ d, i = i' + d + 1 := ⟨i - i' - 1, by omega⟩
    exact key u' hu' u i' d h.symm

private theorem isChainUnion_within [Finite α] [Finite σ]
    (H : ∀ q, (∃ p, M.eval p = q) → (∃ s, M.evalFrom q s ∈ M.accept) →
      ∀ u v, M.evalFrom q u = q → M.evalFrom q v = q → u ++ v = v ++ u) (k : ℕ) :
    ∀ S : Set σ, S.ncard = k → ∀ p, (∃ x, M.eval x = p) → IsChainUnion (M.within S p) k := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro S hS p hreach
  by_cases hp : p ∈ S
  swap
  · rw [within_eq_zero_of_notMem hp]
    exact IsChainUnion.zero k
  by_cases hco : ∃ s, M.evalFrom p s ∈ M.accept
  swap
  · rw [within_eq_zero_of_not_coreachable hco]
    exact IsChainUnion.zero k
  have hk : (S \ {p}).ncard = k - 1 := by rw [Set.ncard_sdiff_singleton_of_mem hp, hS]
  have hk0 : 0 < k := hS ▸ (Set.ncard_pos (Set.toFinite S)).mpr ⟨p, hp⟩
  have havoid : IsChainUnion (M.avoid S p) (k - 1) := by
    rw [avoid_eq hp]
    refine IsChainUnion.add ?_ (IsChainUnion.iSup fun a => IsChainUnion.singleton_mul [a] ?_)
    · split_ifs
      · exact IsChainUnion.singleton [] _
      · exact IsChainUnion.zero _
    · obtain ⟨x, hx⟩ := hreach
      refine ihk (k - 1) (by omega) _ hk _ ⟨x ++ [a], ?_⟩
      rw [eval, evalFrom_of_append, ← eval, hx]
      rfl
  by_cases hfr : ∃ c, M.IsFirstReturn S p c
  · obtain ⟨c, hc⟩ := hfr
    rw [within_eq_kstar_mul hc fun c' hc' =>
      firstReturn_unique hc' hc (H p hreach hco c' c hc'.2.1 hc.2.1)]
    simpa [Nat.sub_add_cancel hk0] using
      IsChainUnion.kstar_mul c havoid (replicate_append_avoid_inj hc)
  · push Not at hfr
    rw [within_eq_avoid hfr]
    exact havoid.mono (Nat.sub_le k 1)

private theorem isChainUnion_accepts [Finite α] [Fintype σ] {c k : ℕ}
    (h : ∀ n, M.accepts.density n ≤ c * (n + 1) ^ k) :
    IsChainUnion M.accepts (Fintype.card σ) := by
  have hu := isChainUnion_within (M := M)
    (fun q hq hco u v hu hv => M.loops_commute_of_density_le h hq hco hu hv) _ Set.univ
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]) M.start ⟨[], rfl⟩
  have : M.within Set.univ M.start = M.accepts := by
    ext w
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, fun _ _ => Set.mem_univ _⟩⟩
  rwa [this] at hu

/-- **Regular languages of polynomial density are unions of star chains**
[Yu1997, §3.5, Theorem 3.6, "only if" part]: if the language of a DFA with `m` states over a
finite alphabet has density `O(n^k)`, it is a finite union of star chains with at most
`min (k + 1) m` stars each. -/
theorem exists_accepts_eq_sum_starChain [Finite α] [Fintype σ] {c k : ℕ}
    (h : ∀ n, M.accepts.density n ≤ c * (n + 1) ^ k) :
    ∃ ts : List (List α × List (List α × List α)),
      (∀ t ∈ ts, t.snd.length ≤ k + 1 ∧ t.snd.length ≤ Fintype.card σ) ∧
        M.accepts = (ts.map fun t => starChain t.fst t.snd).sum := by
  obtain ⟨ts, hts, hinj, hL⟩ := M.isChainUnion_accepts h
  refine ⟨ts, fun t ht => ⟨length_le_of_chainInj h (hinj t ht) ?_, hts t ht⟩, hL⟩
  rw [hL]
  exact le_sum_of_mem ht

end DFA

namespace Language

variable {α : Type*}

/-- **Regular languages of polynomial density** [Yu1997, §3.5, Theorem 3.6]: a regular language
over a finite alphabet has density `O(n^k)` iff it is a finite union of star chains
`x y₁* z₁ ⋯ yₘ* zₘ` with `m ≤ k + 1`. -/
theorem IsRegular.density_le_iff_exists_eq_sum_starChain [Finite α] {L : Language α}
    (hL : L.IsRegular) (k : ℕ) :
    (∃ c : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k) ↔
      ∃ ts : List (List α × List (List α × List α)), (∀ t ∈ ts, t.snd.length ≤ k + 1) ∧
        L = (ts.map fun t => starChain t.fst t.snd).sum := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨σ, _, M, rfl⟩ := hL
    obtain ⟨ts, hts, hL⟩ := M.exists_accepts_eq_sum_starChain h
    exact ⟨ts, fun t ht => (hts t ht).1, hL⟩
  · rintro ⟨ts, hts, rfl⟩
    exact ⟨ts.length, density_sum_starChain_le ts hts⟩

/-- A regular language over a finite alphabet has polynomial density iff it is a finite union of
star chains. -/
theorem IsRegular.density_polynomial_iff_exists_eq_sum_starChain [Finite α] {L : Language α}
    (hL : L.IsRegular) :
    (∃ c k : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k) ↔
      ∃ ts : List (List α × List (List α × List α)),
        L = (ts.map fun t => starChain t.fst t.snd).sum := by
  constructor
  · rintro ⟨c, k, h⟩
    obtain ⟨ts, -, hts⟩ := (hL.density_le_iff_exists_eq_sum_starChain k).mp ⟨c, h⟩
    exact ⟨ts, hts⟩
  · rintro ⟨ts, rfl⟩
    refine ⟨ts.length, (ts.map fun t => t.snd.length).sum, fun n => ?_⟩
    refine density_sum_starChain_le ts (fun t ht => ?_) n
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t => t.snd.length) ht)
    omega

/-- **No regular density between `n^k` and `n^(k + 1)`** [Yu1997, §3.5, Theorem 3.10]: the
density of a regular language over a finite alphabet is `O(n^k)`, or it is at least
`(j + 1)^(k + 1)` at the lengths `c + j m` for some `c` and some `m > 0`. Yu writes the second
alternative as `Ω(n^(k + 1))`; it can only hold along such lengths, since `(aa)* (bb)*` has
density `n / 2 + 1` at even `n` and no word of odd length. -/
theorem IsRegular.density_le_or_pow_succ_le [Finite α] {L : Language α} (hL : L.IsRegular)
    (k : ℕ) :
    (∃ c : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k) ∨
      ∃ c m : ℕ, 0 < m ∧ ∀ j, (j + 1) ^ (k + 1) ≤ L.density (c + j * m) := by
  by_cases hk : ∃ c : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k
  · exact Or.inl hk
  right
  rcases hL.density_polynomial_or_exponential with ⟨c, K, hK⟩ | ⟨c, m, hm, hexp⟩
  · have := Fintype.ofFinite α
    obtain ⟨σ, _, M, rfl⟩ := hL
    obtain ⟨ts, -, hinj, hL⟩ := M.isChainUnion_accepts hK
    have : ∃ t ∈ ts, k + 2 ≤ t.snd.length := by
      by_contra hall
      push Not at hall
      rw [hL] at hk
      exact hk ⟨ts.length, density_sum_starChain_le ts (fun t ht => by
        have := hall t ht; omega)⟩
    obtain ⟨t, ht, hlen⟩ := this
    obtain ⟨c', m', hm', hpow⟩ :=
      pow_le_density_starChain (hinj t ht) (j := t.snd.length - 1) (by omega)
    refine ⟨c', m', hm', fun j => ?_⟩
    calc (j + 1) ^ (k + 1) ≤ (j + 1) ^ (t.snd.length - 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos j) (by omega)
      _ ≤ (starChain t.fst t.snd).density (c' + j * m') := hpow j
      _ ≤ M.accepts.density (c' + j * m') := by
          rw [hL]
          exact Set.ncard_le_ncard (fun w hw => ⟨le_sum_of_mem ht hw.1, hw.2⟩)
            ((List.finite_length_eq α _).subset fun _ hw => hw.2)
  · refine ⟨c, m * (k + 1), by positivity, fun j => ?_⟩
    calc (j + 1) ^ (k + 1) ≤ (2 ^ j) ^ (k + 1) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
      _ = 2 ^ (j * (k + 1)) := (pow_mul 2 j (k + 1)).symm
      _ ≤ L.density (c + j * (k + 1) * m) := hexp _
      _ = L.density (c + j * (m * (k + 1))) := by ring_nf

/-- The two alternatives of `IsRegular.density_le_or_pow_succ_le` exclude each other. -/
theorem not_density_le_and_pow_succ_le {L : Language α} {c k c' m : ℕ}
    (hle : ∀ n, L.density n ≤ c * (n + 1) ^ k)
    (hge : ∀ j, (j + 1) ^ (k + 1) ≤ L.density (c' + j * m)) : False := by
  set j := c * (c' + m + 1) ^ k
  have h1 : c' + j * m + 1 ≤ (c' + m + 1) * (j + 1) := by nlinarith
  have := (hge j).trans (hle _)
  have h2 : c * (c' + j * m + 1) ^ k ≤ j * (j + 1) ^ k := by
    calc c * (c' + j * m + 1) ^ k ≤ c * ((c' + m + 1) * (j + 1)) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = j * (j + 1) ^ k := by rw [mul_pow, ← mul_assoc]
  have h3 : j * (j + 1) ^ k < (j + 1) ^ (k + 1) := by
    rw [pow_succ, mul_comm _ (j + 1)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (pow_pos (Nat.succ_pos j) _)
  omega

/-! ### Regular languages of density exactly `n^k` -/

/-- The words over the alphabet of subsets of `Fin k` in which each `t : Fin k` lies in exactly
one letter. A word of length `n` of this language is a map `Fin k → Fin n`. -/
def exactlyOnce (k : ℕ) : Language (Finset (Fin k)) :=
  {w | ∀ t, w.countP (fun a => t ∈ a) = 1}

/-- **Densities `n^k`** [Yu1997, §3.5, p. 82]: for each `k` some regular language has density
exactly `n^k`, so Theorem 3.10 cannot be improved. -/
theorem density_exactlyOnce (k n : ℕ) : (exactlyOnce k).density n = n ^ k := by
  classical
  let h : (Fin k → Fin n) → Fin n → Finset (Fin k) := fun f i => {t | f t = i}
  have hh : Function.Injective h := by
    intro f f' e
    funext t
    have : t ∈ h f' (f t) := by rw [← e]; simp [h]
    simpa [h, eq_comm] using this
  have hS : {w | w ∈ exactlyOnce k ∧ w.length = n} = Set.range (fun f => List.ofFn (h f)) := by
    ext w
    constructor
    · rintro ⟨hw, rfl⟩
      have : ∀ t, ∃ i : Fin w.length, ∀ j : Fin w.length, t ∈ w[j] ↔ j = i := by
        intro t
        have := hw t
        rw [← List.ofFn_getElem (xs := w), List.countP_ofFn, Finset.card_eq_one] at this
        obtain ⟨i, hi⟩ := this
        refine ⟨i, fun j => ?_⟩
        simpa using congrArg (j ∈ ·) hi
      choose f hf using this
      refine ⟨f, ?_⟩
      conv_rhs => rw [← List.ofFn_getElem (xs := w)]
      change List.ofFn (h f) = _
      congr 1
      funext i
      ext t
      simp only [h, Finset.mem_filter, Finset.mem_univ, true_and]
      exact eq_comm.trans (hf t i).symm
    · rintro ⟨f, rfl⟩
      refine ⟨fun t => ?_, List.length_ofFn⟩
      rw [List.countP_ofFn, Finset.card_eq_one]
      exact ⟨f t, by ext i; simp [h, eq_comm]⟩
  have hinj : Function.Injective fun f => List.ofFn (h f) := List.ofFn_injective.comp hh
  unfold density
  rw [hS, ← Set.image_univ, Set.ncard_image_of_injective _ hinj,
    Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_fin]

theorem isRegular_exactlyOnce (k : ℕ) : (exactlyOnce k).IsRegular := by
  classical
  let M : DFA (Finset (Fin k)) (Fin k → Fin 3) :=
    { step := fun s a t => if t ∈ a then (if s t = 0 then 1 else 2) else s t
      start := fun _ => 0
      accept := {s | ∀ t, s t = 1} }
  have hstep : ∀ (x : Fin 3) (b : Prop) [Decidable b],
      ((if b then (if x = 0 then 1 else 2) else x : Fin 3) : ℕ) =
        min ((x : ℕ) + if b then 1 else 0) 2 := by
    intro x b _
    fin_cases x <;> by_cases hb : b <;> simp [hb]
  have key : ∀ (w : List (Finset (Fin k))) (t : Fin k),
      (M.eval w t : ℕ) = min (w.countP (fun a => t ∈ a)) 2 := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro t; rfl
    | append_singleton w a ih =>
      intro t
      have := ih t
      rw [DFA.eval_append_singleton, List.countP_append]
      refine (hstep (M.eval w t) (t ∈ a)).trans ?_
      by_cases ht : t ∈ a <;> simp [ht] <;> omega
  refine ⟨Fin k → Fin 3, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts]
  refine forall_congr' fun t => ?_
  have := key w t
  rw [Fin.ext_iff]
  simp only [Fin.val_one]
  omega

end Language
