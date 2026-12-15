/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Languages.LanguageHom
public import CslibFrontier.Computability.Languages.DensityStarChain
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Densities under language operations

Yu's Theorem 3.8 [Yu1997, §3.5] lists how polynomial densities of regular languages behave under
operations. If `p_{L₁}(n) = Θ(n^k)` and `p_{L₂}(n) = Θ(n^l)`, then the prefixes, the infixes and the
suffixes of `L₁` have density `Θ(n^k)` (a)–(c), `L₁ ∪ L₂` has density `Θ(n^(max k l))` (d),
`L₁ ∩ L₂` has density `O(n^(min k l))` (e), `L₁ L₂` has density `O(n^(k + l + 1))` (f), morphic
images of `L₁` have density `O(n^k)` (g), and the fractional part `½(L₁)`, or more generally the
first `m`-th parts, have density `Θ(n^k)` (h).

This file proves the upper bounds of (a)–(h), and the lower bounds of (a)–(d). Each lower
bound holds because the language contains `L₁` (or `L₂`). For (a)–(c), a word of a DFA with `m`
states that leads from one state to another can be shortened to fewer than `m` letters, so each
prefix, infix or suffix of a word of `L₁` of length `n` lies in a word of `L₁` of length less than
`n + 2m`. Unions, intersections, concatenations and fractional parts are bounded by counting,
without regularity. For (g), Theorem 3.6 writes `L₁` as a finite union of star chains with at most
`k + 1` stars, and a morphism maps each chain to a chain with as many stars. The lower bound for (h)
is not proved.

## Main results

* `Language.IsRegular.density_prefixes_le`, `density_infixes_le`, `density_suffixes_le`
  [Yu1997, Theorem 3.8 (a)–(c), upper bounds]; `Language.density_le_density_prefixes`,
  `density_le_density_infixes`, `density_le_density_suffixes`: the lower bounds.
* `Language.density_add_le`, `Language.density_le_density_add_left`,
  `Language.density_le_density_add_right` [Yu1997, Theorem 3.8 (d)].
* `Language.density_inf_le_left`, `Language.density_inf_le_right` [Yu1997, Theorem 3.8 (e)].
* `Language.density_mul_le` [Yu1997, Theorem 3.8 (f)].
* `Language.IsRegular.density_image_le` [Yu1997, Theorem 3.8 (g)].
* `Language.density_fraction_le` [Yu1997, Theorem 3.8 (h), upper bound].

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace DFA

variable {α σ : Type*} (M : DFA α σ)

/-- A word leading from `p` to `q` can be shortened to fewer letters than there are states. -/
private theorem exists_short [Fintype σ] {p q : σ} {s : List α} (h : M.evalFrom p s = q) :
    ∃ s', s'.length < Fintype.card σ ∧ M.evalFrom p s' = q := by
  induction hn : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  by_cases hlt : s.length < Fintype.card σ
  · exact ⟨s, hlt, h⟩
  · obtain ⟨r, a, b, c, rfl, -, hb, ha, -, hc⟩ := M.evalFrom_split (not_lt.mp hlt) h
    refine ih (a ++ c).length ?_ (s := a ++ c) ?_ rfl
    · rw [← hn]
      simp only [List.length_append]
      have := List.length_pos_iff.mpr hb
      omega
    · rw [evalFrom_of_append, ha, hc]

end DFA

namespace Language

variable {α : Type*}

theorem density_mono [Finite α] {L K : Language α} (h : L ≤ K) (n : ℕ) :
    L.density n ≤ K.density n :=
  Set.ncard_le_ncard (fun _ hw => ⟨h hw.1, hw.2⟩)
    ((List.finite_length_eq α n).subset fun _ hw => hw.2)

private theorem finite_eq [Finite α] (L : Language α) (n : ℕ) :
    {w | w ∈ L ∧ w.length = n}.Finite :=
  (List.finite_length_eq α n).subset fun _ hw => hw.2

/-- The words of `L` with length in `[n, n + m)` number at most the sum of the densities. -/
private theorem ncard_window_le [Finite α] (L : Language α) (n m : ℕ) :
    {w | w ∈ L ∧ n ≤ w.length ∧ w.length < n + m}.ncard ≤
      ∑ j ∈ Finset.range m, L.density (n + j) := by
  have hsub : {w | w ∈ L ∧ n ≤ w.length ∧ w.length < n + m} ⊆
      ⋃ j ∈ Finset.range m, {w | w ∈ L ∧ w.length = n + j} := by
    rintro w ⟨hw, h1, h2⟩
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨w.length - n, by omega, hw, by omega⟩
  exact (Set.ncard_le_ncard hsub ((Finset.range m).finite_toSet.biUnion
    fun j _ => finite_eq L (n + j))).trans (Finset.set_ncard_biUnion_le _ _)

private theorem sum_window_le {L : Language α} {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) (n m : ℕ) :
    ∑ j ∈ Finset.range m, L.density (n + j) ≤ m * (c * m ^ k) * (n + 1) ^ k := by
  calc ∑ j ∈ Finset.range m, L.density (n + j)
      ≤ ∑ _j ∈ Finset.range m, c * m ^ k * (n + 1) ^ k := by
        refine Finset.sum_le_sum fun j hj => (hd _).trans ?_
        simp only [Finset.mem_range] at hj
        rw [mul_assoc, ← mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = m * (c * m ^ k) * (n + 1) ^ k := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- **Prefixes** [Yu1997, §3.5, Theorem 3.8 (a), upper bound]: if a regular language over a finite
alphabet has density `O(n^k)`, so do its prefixes. -/
theorem IsRegular.density_prefixes_le [Finite α] {L : Language α} (hL : L.IsRegular) {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) :
    ∃ c' : ℕ, ∀ n, density {u | ∃ v, u ++ v ∈ L} n ≤ c' * (n + 1) ^ k := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  set m := Fintype.card σ
  refine ⟨m * (c * m ^ k), fun n => ?_⟩
  have hsub : {u | u ∈ {u | ∃ v, u ++ v ∈ M.accepts} ∧ u.length = n} ⊆
      (fun w => w.take n) '' {w | w ∈ M.accepts ∧ n ≤ w.length ∧ w.length < n + m} := by
    rintro u ⟨⟨v, hv⟩, rfl⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hv
    obtain ⟨v', hv'len, hv'⟩ := M.exists_short (s := v) rfl
    refine ⟨u ++ v', ⟨?_, by simp, by simp; omega⟩, by simp⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hv']
    exact hv
  have hfin := (List.finite_length_lt α (n + m)).subset
    fun w (hw : w ∈ {w | w ∈ M.accepts ∧ n ≤ w.length ∧ w.length < n + m}) => hw.2.2
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ _ := Set.ncard_image_le hfin
    _ ≤ _ := ncard_window_le _ n m
    _ ≤ _ := sum_window_le hd n m

/-- **Suffixes** [Yu1997, §3.5, Theorem 3.8 (c), upper bound]: if a regular language over a finite
alphabet has density `O(n^k)`, so do its suffixes. -/
theorem IsRegular.density_suffixes_le [Finite α] {L : Language α} (hL : L.IsRegular) {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) :
    ∃ c' : ℕ, ∀ n, density {v | ∃ u, u ++ v ∈ L} n ≤ c' * (n + 1) ^ k := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  set m := Fintype.card σ
  refine ⟨m * (c * m ^ k), fun n => ?_⟩
  have hsub : {v | v ∈ {v | ∃ u, u ++ v ∈ M.accepts} ∧ v.length = n} ⊆
      (fun w => w.drop (w.length - n)) ''
        {w | w ∈ M.accepts ∧ n ≤ w.length ∧ w.length < n + m} := by
    rintro v ⟨⟨u, hu⟩, rfl⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hu
    obtain ⟨u', hu'len, hu'⟩ := M.exists_short (rfl : M.evalFrom M.start u = _)
    refine ⟨u' ++ v, ⟨?_, by simp, by simp; omega⟩, by simp⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hu']
    exact hu
  have hfin := (List.finite_length_lt α (n + m)).subset
    fun w (hw : w ∈ {w | w ∈ M.accepts ∧ n ≤ w.length ∧ w.length < n + m}) => hw.2.2
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ _ := Set.ncard_image_le hfin
    _ ≤ _ := ncard_window_le _ n m
    _ ≤ _ := sum_window_le hd n m

/-- **Infixes** [Yu1997, §3.5, Theorem 3.8 (b), upper bound]: if a regular language over a finite
alphabet has density `O(n^k)`, so do its infixes. -/
theorem IsRegular.density_infixes_le [Finite α] {L : Language α} (hL : L.IsRegular) {c k : ℕ}
    (hd : ∀ n, L.density n ≤ c * (n + 1) ^ k) :
    ∃ c' : ℕ, ∀ n, density {y | ∃ x z, x ++ y ++ z ∈ L} n ≤ c' * (n + 1) ^ k := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  set m := Fintype.card σ
  refine ⟨m * (2 * m * (c * (2 * m) ^ k)), fun n => ?_⟩
  let T := {w | w ∈ M.accepts ∧ n ≤ w.length ∧ w.length < n + 2 * m}
  have hsub : {y | y ∈ {y | ∃ x z, x ++ y ++ z ∈ M.accepts} ∧ y.length = n} ⊆
      (fun p : ℕ × List α => (p.2.drop p.1).take n) ''
        ((↑(Finset.range m) : Set ℕ) ×ˢ T) := by
    rintro y ⟨⟨x, z, hxyz⟩, rfl⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append] at hxyz
    obtain ⟨x', hx'len, hx'⟩ := M.exists_short (rfl : M.evalFrom M.start x = _)
    obtain ⟨z', hz'len, hz'⟩ := M.exists_short (s := z) rfl
    refine ⟨(x'.length, x' ++ y ++ z'), ⟨Finset.mem_coe.mpr (Finset.mem_range.mpr hx'len), ?_,
      by simp; omega, by simp; omega⟩, by simp⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append, hx', hz']
    exact hxyz
  have hT : T.Finite := (List.finite_length_lt α (n + 2 * m)).subset fun w hw => hw.2.2
  have hP : ((↑(Finset.range m) : Set ℕ) ×ˢ T).Finite := (Finset.range m).finite_toSet.prod hT
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub (hP.image _)
    _ ≤ _ := Set.ncard_image_le hP
    _ = (↑(Finset.range m) : Set ℕ).ncard * T.ncard := Set.ncard_prod
    _ ≤ m * (2 * m * (c * (2 * m) ^ k) * (n + 1) ^ k) := by
        rw [Set.ncard_coe_finset, Finset.card_range]
        refine Nat.mul_le_mul_left _ ((ncard_window_le _ n (2 * m)).trans ?_)
        exact sum_window_le hd n (2 * m)
    _ = m * (2 * m * (c * (2 * m) ^ k)) * (n + 1) ^ k := by ring

theorem density_le_density_prefixes [Finite α] (L : Language α) (n : ℕ) :
    L.density n ≤ density {u | ∃ v, u ++ v ∈ L} n :=
  density_mono (fun u hu => (⟨[], by rw [List.append_nil]; exact hu⟩ : ∃ v, u ++ v ∈ L)) n

theorem density_le_density_suffixes [Finite α] (L : Language α) (n : ℕ) :
    L.density n ≤ density {v | ∃ u, u ++ v ∈ L} n :=
  density_mono (fun v hv => (⟨[], by rw [List.nil_append]; exact hv⟩ : ∃ u, u ++ v ∈ L)) n

theorem density_le_density_infixes [Finite α] (L : Language α) (n : ℕ) :
    L.density n ≤ density {y | ∃ x z, x ++ y ++ z ∈ L} n :=
  density_mono (fun y hy => (⟨[], [], by rw [List.nil_append, List.append_nil]; exact hy⟩ :
    ∃ x z, x ++ y ++ z ∈ L)) n

/-- **Unions** [Yu1997, §3.5, Theorem 3.8 (d), upper bound]. -/
theorem density_add_le [Finite α] (L K : Language α) (n : ℕ) :
    (L + K).density n ≤ L.density n + K.density n := by
  have hsub : {w | w ∈ L + K ∧ w.length = n} ⊆
      {w | w ∈ L ∧ w.length = n} ∪ {w | w ∈ K ∧ w.length = n} := by
    rintro w ⟨hw | hw, hlen⟩
    · exact Or.inl ⟨hw, hlen⟩
    · exact Or.inr ⟨hw, hlen⟩
  exact (Set.ncard_le_ncard hsub ((finite_eq L n).union (finite_eq K n))).trans
    (Set.ncard_union_le _ _)

/-- [Yu1997, §3.5, Theorem 3.8 (d), lower bound]. -/
theorem density_le_density_add_left [Finite α] (L K : Language α) (n : ℕ) :
    L.density n ≤ (L + K).density n :=
  density_mono (fun _ hw => Or.inl hw) n

/-- [Yu1997, §3.5, Theorem 3.8 (d), lower bound]. -/
theorem density_le_density_add_right [Finite α] (L K : Language α) (n : ℕ) :
    K.density n ≤ (L + K).density n :=
  density_mono (fun _ hw => Or.inr hw) n

/-- **Intersections** [Yu1997, §3.5, Theorem 3.8 (e)]. -/
theorem density_inf_le_left [Finite α] (L K : Language α) (n : ℕ) :
    (L ⊓ K).density n ≤ L.density n :=
  density_mono inf_le_left n

/-- **Intersections** [Yu1997, §3.5, Theorem 3.8 (e)]. -/
theorem density_inf_le_right [Finite α] (L K : Language α) (n : ℕ) :
    (L ⊓ K).density n ≤ K.density n :=
  density_mono inf_le_right n

/-- **Concatenation** [Yu1997, §3.5, Theorem 3.8 (f)]: if `L` has density `O(n^k)` and `K` has
density `O(n^l)`, then `L K` has density `O(n^(k + l + 1))`. -/
theorem density_mul_le [Finite α] {L K : Language α} {c d k l : ℕ}
    (hL : ∀ n, L.density n ≤ c * (n + 1) ^ k) (hK : ∀ n, K.density n ≤ d * (n + 1) ^ l) (n : ℕ) :
    (L * K).density n ≤ c * d * (n + 1) ^ (k + l + 1) := by
  have hsub : {w | w ∈ L * K ∧ w.length = n} ⊆ ⋃ i ∈ Finset.range (n + 1),
      (fun p : List α × List α => p.1 ++ p.2) ''
        ({a | a ∈ L ∧ a.length = i} ×ˢ {b | b ∈ K ∧ b.length = n - i}) := by
    rintro _ ⟨hw, hlen⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hw
    simp only [List.length_append] at hlen
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨a.length, by omega, (a, b), ⟨⟨ha, rfl⟩, hb, (by omega : b.length = n - a.length)⟩, rfl⟩
  have hfin : ∀ i, ({a | a ∈ L ∧ a.length = i} ×ˢ {b | b ∈ K ∧ b.length = n - i}).Finite :=
    fun i => (finite_eq L i).prod (finite_eq K (n - i))
  calc (L * K).density n ≤ _ := Set.ncard_le_ncard hsub
        ((Finset.range (n + 1)).finite_toSet.biUnion fun i _ => (hfin i).image _)
    _ ≤ ∑ i ∈ Finset.range (n + 1), ((fun p : List α × List α => p.1 ++ p.2) ''
          ({a | a ∈ L ∧ a.length = i} ×ˢ {b | b ∈ K ∧ b.length = n - i})).ncard :=
        Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), L.density i * K.density (n - i) := by
        refine Finset.sum_le_sum fun i _ => (Set.ncard_image_le (hfin i)).trans ?_
        rw [Set.ncard_prod]
        rfl
    _ ≤ ∑ _i ∈ Finset.range (n + 1), c * (n + 1) ^ k * (d * (n + 1) ^ l) := by
        refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul ((hL i).trans ?_) ((hK _).trans ?_)
        · simp only [Finset.mem_range] at hi
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = c * d * (n + 1) ^ (k + l + 1) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

/-- **Fractional parts** [Yu1997, §3.5, Theorem 3.8 (h), upper bound]: if `L` has density
`O(n^k)`, then so has `{x₁ | x₁ ⋯ xₘ ∈ L, |x₁| = ⋯ = |xₘ|}` for `m ≥ 1`, written here as the words
`x` with `x y ∈ L` for some `y` of length `(m - 1) |x|`. -/
theorem density_fraction_le [Finite α] {L : Language α} {c k : ℕ}
    (hL : ∀ n, L.density n ≤ c * (n + 1) ^ k) {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    density {x | ∃ y, y.length = (m - 1) * x.length ∧ x ++ y ∈ L} n ≤
      c * m ^ k * (n + 1) ^ k := by
  have hsub : {x | x ∈ {x | ∃ y, y.length = (m - 1) * x.length ∧ x ++ y ∈ L} ∧ x.length = n} ⊆
      (fun w => w.take n) '' {w | w ∈ L ∧ w.length = m * n} := by
    rintro x ⟨⟨y, hy, hxy⟩, rfl⟩
    refine ⟨x ++ y, ⟨hxy, ?_⟩, by simp⟩
    rw [List.length_append, hy]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  calc density _ n ≤ _ := Set.ncard_le_ncard hsub ((finite_eq L _).image _)
    _ ≤ L.density (m * n) := Set.ncard_image_le (finite_eq L _)
    _ ≤ c * (m * n + 1) ^ k := hL _
    _ ≤ c * (m * (n + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = c * m ^ k * (n + 1) ^ k := by rw [mul_pow, mul_assoc]

/-- The image of a star chain under a word morphism is a star chain with as many stars. -/
private theorem image_starChain {β : Type*} (f : Hom α β) (x : List α)
    (yz : List (List α × List α)) :
    (starChain x yz).image f = starChain (f x) (yz.map fun p => (f p.fst, f p.snd)) := by
  induction yz generalizing x with
  | nil => rw [starChain_nil, List.map_nil, starChain_nil, image_singleton]
  | cons p yz ih =>
    rw [starChain_cons, image_mul, image_mul, image_kstar, image_singleton, image_singleton, ih,
      List.map_cons, starChain_cons]

private theorem image_sum {β : Type*} (f : List α → List β) (Ls : List (Language α)) :
    Ls.sum.image f = (Ls.map (image f)).sum := by
  induction Ls with
  | nil => rw [List.sum_nil, image_zero, List.map_nil, List.sum_nil]
  | cons L Ls ih => rw [List.sum_cons, image_add, ih, List.map_cons, List.sum_cons]

/-- **Morphic images** [Yu1997, §3.5, Theorem 3.8 (g)]: if a regular language `L` has density
`O(n^k)`, then so has its image under any word morphism, erasing or not. By Theorem 3.6, `L` is a
finite union of star chains with at most `k + 1` stars, and the morphism maps each chain to a chain
with as many stars. -/
theorem IsRegular.density_image_le [Finite α] {β : Type*} [Finite β] {L : Language α}
    (hL : L.IsRegular) (f : Hom α β) {c k : ℕ} (h : ∀ n, L.density n ≤ c * (n + 1) ^ k) :
    ∃ d : ℕ, ∀ n, (L.image f).density n ≤ d * (n + 1) ^ k := by
  obtain ⟨ts, hts, rfl⟩ := (hL.density_le_iff_exists_eq_sum_starChain k).mp ⟨c, h⟩
  let g : List α × List (List α × List α) → List β × List (List β × List β) :=
    fun t => (f t.fst, t.snd.map fun p => (f p.fst, f p.snd))
  refine ⟨(ts.map g).length, fun n => ?_⟩
  have himage : ((ts.map fun t => starChain t.fst t.snd).sum).image f =
      ((ts.map g).map fun t => starChain t.fst t.snd).sum := by
    rw [image_sum, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => image_starChain f t.fst t.snd)
  rw [himage]
  refine density_sum_starChain_le _ (fun t' ht' => ?_) n
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
  simpa [g] using hts t ht

end Language
