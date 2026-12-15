/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Computability.DFA
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Densities of regular languages

The density `p_L(n)` of a language `L` is the number of words of length `n` in `L`
[Yu1997, §3.5, p. 80]. Over a finite alphabet, the density of a regular language is either
bounded by a polynomial or exponential [Yu1997, §3.5, Theorem 3.11]: if it is not `O(n^k)` for any
`k`, it is at least `2^j` at the lengths `c + j m` for some `c` and `m > 0`.

The dichotomy is read off a DFA for the language. If some useful state `q` has two loops `u`, `v`
with `u v ≠ v u`, the `2^j` words obtained by reading `j` blocks, each `u v` or `v u`, after a word
leading to `q` and before a word accepted from `q`, are distinct and accepted. Otherwise each
useful state has at most one letter leading back into its strongly connected component, and the
number of accepted words of length `n` from a state with `m` reachable states is at most
`((|Σ| + 1) (n + 1))^(m - 1)`, by induction on `m`. Since `2^j` eventually exceeds every
polynomial, the two cases exclude each other, so a DFA with `m` states whose language has
polynomial density has density `O(n^(m - 1))` [Yu1997, §3.5, Theorem 3.7].

## Main definitions

* `Language.density L n`: the number of words of length `n` in `L`.

## Main results

* `Language.IsRegular.density_polynomial_or_exponential`: a regular language over a finite alphabet
  has density `O(n^k)` for some `k`, or density at least `2^j` at the lengths `c + j m`.
* `Language.not_density_polynomial_and_exponential`: the two alternatives exclude each other.
* `DFA.density_accepts_le_of_polynomial`: a DFA with `m` states whose language has polynomial
  density has density `O(n^(m - 1))`.
* `DFA.loops_commute_of_density_le`: if the language of a DFA has polynomial density, the loops
  at each useful state commute.

## Implementation notes

Yu writes the exponential alternative as "of the order `2^{Ω(n)}`". It holds only infinitely
often: `((a + b)(a + b))*` has density `0` at every odd length. The theorem states it at the
lengths `c + j m`.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Language

variable {α : Type*}

/-- The density `p_L(n)` of a language `L`: the number of words of length `n` in `L`
[Yu1997, §3.5, p. 80]. -/
@[expose] noncomputable def density (L : Language α) (n : ℕ) : ℕ :=
  {w | w ∈ L ∧ w.length = n}.ncard

end Language

end

namespace DFA

open Language

variable {α σ : Type*} (M : DFA α σ)

private theorem finite_words [Finite α] (L : Language α) (n : ℕ) :
    {w | w ∈ L ∧ w.length = n}.Finite :=
  (List.finite_length_eq α n).subset fun _ hw => hw.2

private theorem density_acceptsFrom_zero_le (s : σ) : (M.acceptsFrom s).density 0 ≤ 1 := by
  refine (Set.ncard_le_ncard (t := {[]}) (fun w hw => ?_) (Set.finite_singleton _)).trans
    (Set.ncard_singleton _).le
  exact List.eq_nil_of_length_eq_zero hw.2

private theorem density_acceptsFrom_succ_le [Fintype α] (s : σ) (n : ℕ) :
    (M.acceptsFrom s).density (n + 1) ≤ ∑ a, (M.acceptsFrom (M.step s a)).density n := by
  have hsub : {w | w ∈ M.acceptsFrom s ∧ w.length = n + 1} ⊆
      ⋃ a ∈ (Finset.univ : Finset α),
        List.cons a '' {w | w ∈ M.acceptsFrom (M.step s a) ∧ w.length = n} := by
    rintro (_ | ⟨a, w⟩) ⟨hw, hlen⟩
    · simp at hlen
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨a, Finset.mem_univ _, w, ⟨hw, by simpa using hlen⟩, rfl⟩
  unfold density
  refine (Set.ncard_le_ncard hsub ((Finset.univ : Finset α).finite_toSet.biUnion
    fun a _ => (finite_words _ n).image _)).trans ?_
  refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  exact Set.ncard_image_le (finite_words _ n)

/-! ### Exponential density from two non-commuting loops -/

private theorem evalFrom_flatten_of_loops {q : σ} {xs : List (List α)}
    (h : ∀ x ∈ xs, M.evalFrom q x = q) : M.evalFrom q xs.flatten = q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatten_cons, evalFrom_of_append, h x List.mem_cons_self]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem eq_of_flatten_eq {ℓ : ℕ} :
    ∀ {xs ys : List (List α)}, (∀ x ∈ xs, x.length = ℓ) → (∀ y ∈ ys, y.length = ℓ) →
      xs.length = ys.length → xs.flatten = ys.flatten → xs = ys
  | [], [], _, _, _, _ => rfl
  | x :: xs, y :: ys, hx, hy, hlen, h => by
    rw [List.flatten_cons, List.flatten_cons] at h
    obtain ⟨rfl, h'⟩ := List.append_inj h
      ((hx x List.mem_cons_self).trans (hy y List.mem_cons_self).symm)
    rw [eq_of_flatten_eq (fun z hz => hx z (List.mem_cons_of_mem _ hz))
      (fun z hz => hy z (List.mem_cons_of_mem _ hz)) (by simpa using hlen) h']

/-- Two loops `u`, `v` at a useful state with `u v ≠ v u` give at least `2^j` accepted words of
length `|p| + |s| + j (|u| + |v|)`. -/
private theorem two_pow_le_density [Finite α] {q : σ} {p s u v : List α} (hp : M.eval p = q)
    (hs : M.evalFrom q s ∈ M.accept) (hu : M.evalFrom q u = q) (hv : M.evalFrom q v = q)
    (huv : u ++ v ≠ v ++ u) (j : ℕ) :
    2 ^ j ≤ M.accepts.density (p.length + s.length + j * (u.length + v.length)) := by
  let blk : Bool → List α := fun b => if b then u ++ v else v ++ u
  have hblk : ∀ b, (blk b).length = u.length + v.length := by
    intro b; cases b <;> simp [blk, Nat.add_comm]
  let f : (Fin j → Bool) → List α := fun b => p ++ (List.ofFn fun i => blk (b i)).flatten ++ s
  have hcard : (Set.univ : Set (Fin j → Bool)).ncard = 2 ^ j := by simp
  rw [← hcard]
  unfold density
  refine Set.ncard_le_ncard_of_injOn f (fun b _ => ⟨?_, ?_⟩) (fun b _ b' _ h => ?_)
    (finite_words _ _)
  · rw [mem_accepts, eval, evalFrom_of_append, evalFrom_of_append, ← eval, hp,
      evalFrom_flatten_of_loops M]
    · exact hs
    · simp only [List.mem_ofFn, forall_exists_index]
      rintro _ i rfl
      cases b i <;> simp [blk, evalFrom_of_append, hu, hv]
  · have hl : (List.ofFn fun i => blk (b i)).flatten.length = j * (u.length + v.length) := by
      rw [List.length_flatten, List.map_ofFn,
        show (List.length ∘ fun i => blk (b i)) = fun _ => u.length + v.length from
          funext fun i => hblk _,
        List.ofFn_const, List.sum_replicate, smul_eq_mul]
    simp only [f, List.length_append, hl]
    omega
  · have h' := List.append_cancel_left (List.append_cancel_right h)
    have := List.ofFn_injective (eq_of_flatten_eq (ℓ := u.length + v.length)
      (by simp [hblk]) (by simp [hblk]) (by simp) h')
    funext i
    have hi := congrFun this i
    cases hb : b i <;> cases hb' : b' i <;> simp_all [blk, Ne.symm huv]

/-! ### Polynomial density when all loops at useful states commute -/

/-- The states reachable from `q`. -/
private def reach (q : σ) : Set σ := {p | ∃ w, M.evalFrom q w = p}

private theorem mem_reach_self (q : σ) : q ∈ M.reach q := ⟨[], rfl⟩

private theorem reach_step_subset (q : σ) (a : α) : M.reach (M.step q a) ⊆ M.reach q :=
  fun _ ⟨w, hw⟩ => ⟨a :: w, hw⟩

private theorem reach_step_eq {q : σ} {a : α} (h : q ∈ M.reach (M.step q a)) :
    M.reach (M.step q a) = M.reach q := by
  refine (M.reach_step_subset q a).antisymm fun p ⟨w, hw⟩ => ?_
  obtain ⟨w', hw'⟩ := h
  exact ⟨w' ++ w, by rw [evalFrom_of_append, hw', hw]⟩

private theorem ncard_reach_step_lt [Finite σ] {q : σ} {a : α} (h : q ∉ M.reach (M.step q a)) :
    (M.reach (M.step q a)).ncard < (M.reach q).ncard :=
  Set.ncard_lt_ncard ⟨M.reach_step_subset q a, fun hsub => h (hsub (M.mem_reach_self q))⟩

/-- The bound `((|Σ| + 1) (n + 1))^m`. -/
private theorem bound_step (A m n : ℕ) :
    ((A + 1) * (n + 1)) ^ (m + 1) + A * ((A + 1) * (n + 1)) ^ m ≤
      ((A + 1) * (n + 2)) ^ (m + 1) := by
  have h1 : ((A + 1) * (n + 1)) ^ m ≤ ((A + 1) * (n + 2)) ^ m :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  calc ((A + 1) * (n + 1)) ^ (m + 1) + A * ((A + 1) * (n + 1)) ^ m
      = ((A + 1) * (n + 1)) ^ m * ((A + 1) * (n + 1) + A) := by ring
    _ ≤ ((A + 1) * (n + 2)) ^ m * ((A + 1) * (n + 2)) :=
        Nat.mul_le_mul h1 (by nlinarith)
    _ = ((A + 1) * (n + 2)) ^ (m + 1) := by ring

/-- If all loops at useful states commute, the number of words of length `n` accepted from a
reachable state `q` is at most `((|Σ| + 1) (n + 1))^(m - 1)`, where `m` is the number of states
reachable from `q`. -/
private theorem density_acceptsFrom_le [Fintype α] [Finite σ]
    (H : ∀ q, (∃ p, M.eval p = q) → (∃ s, M.evalFrom q s ∈ M.accept) →
      ∀ u v, M.evalFrom q u = q → M.evalFrom q v = q → u ++ v = v ++ u) (k : ℕ) :
    ∀ q, (∃ p, M.eval p = q) → (M.reach q).ncard = k → ∀ n,
      (M.acceptsFrom q).density n ≤ ((Fintype.card α + 1) * (n + 1)) ^ (k - 1) := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro q hq hk n
  have hk1 : 0 < k := hk ▸ (Set.ncard_pos).mpr ⟨q, M.mem_reach_self q⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction n generalizing q with
  | zero => exact (M.density_acceptsFrom_zero_le q).trans (Nat.one_le_pow _ _ (by positivity))
  | succ n ihn =>
  by_cases hco : ∃ s, M.evalFrom q s ∈ M.accept
  swap
  · push Not at hco
    have : (M.acceptsFrom q).density (n + 1) = 0 := by
      rw [density, Set.ncard_eq_zero (finite_words _ _)]
      ext w
      exact ⟨fun hw => hco w hw.1, fun h => h.elim⟩
    omega
  obtain ⟨p, rfl⟩ := hq
  set X := (Fintype.card α + 1) * (n + 1)
  let same : Finset α := Finset.univ.filter fun a => M.eval p ∈ M.reach (M.step (M.eval p) a)
  have hsame : same.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [same, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    simpa using congrArg List.head? (H _ ⟨p, rfl⟩ hco (a :: u) (b :: v) hu hv)
  have hle : ∀ a, (M.acceptsFrom (M.step (M.eval p) a)).density n ≤
      (if a ∈ same then X ^ k else 0) + (if k = 0 then 0 else X ^ (k - 1)) := by
    intro a
    have hreach : ∃ p', M.eval p' = M.step (M.eval p) a :=
      ⟨p ++ [a], by rw [eval, evalFrom_of_append]; rfl⟩
    by_cases ha : M.eval p ∈ M.reach (M.step (M.eval p) a)
    · have := ihn _ hreach (by rw [M.reach_step_eq ha, hk])
      simp only [same, Finset.mem_filter, Finset.mem_univ, true_and, ha, ↓reduceIte]
      omega
    · have hlt := M.ncard_reach_step_lt ha
      rw [hk] at hlt
      have hpos : 0 < (M.reach (M.step (M.eval p) a)).ncard :=
        (Set.ncard_pos).mpr ⟨_, M.mem_reach_self _⟩
      have hk0 : k ≠ 0 := by omega
      simp only [same, Finset.mem_filter, Finset.mem_univ, true_and, ha, ↓reduceIte, zero_add,
        hk0]
      exact (ihk _ hlt _ hreach rfl n).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc (M.acceptsFrom (M.eval p)).density (n + 1)
      ≤ ∑ a, (M.acceptsFrom (M.step (M.eval p) a)).density n :=
        M.density_acceptsFrom_succ_le _ n
    _ ≤ ∑ a, ((if a ∈ same then X ^ k else 0) + (if k = 0 then 0 else X ^ (k - 1))) :=
        Finset.sum_le_sum fun a _ => hle a
    _ ≤ X ^ k + Fintype.card α * (if k = 0 then 0 else X ^ (k - 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ]
        exact Nat.add_le_add_right (Nat.le_trans (Nat.mul_le_mul_right _ hsame) (by simp)) _
    _ ≤ ((Fintype.card α + 1) * (n + 1 + 1)) ^ k := by
        rcases k with _ | k
        · simp
        · simpa using bound_step _ k n

/-- The dichotomy for a DFA with `m` states: density at most `(|Σ| + 1)^(m - 1) (n + 1)^(m - 1)`,
or at least `2^j` at the lengths `c + j l` for some `c` and `l > 0`. -/
private theorem density_accepts_dichotomy [Fintype α] [Fintype σ] :
    (∀ n, M.accepts.density n ≤
        (Fintype.card α + 1) ^ (Fintype.card σ - 1) * (n + 1) ^ (Fintype.card σ - 1)) ∨
      ∃ c l : ℕ, 0 < l ∧ ∀ j, 2 ^ j ≤ M.accepts.density (c + j * l) := by
  classical
  by_cases H : ∀ q, (∃ p, M.eval p = q) → (∃ s, M.evalFrom q s ∈ M.accept) →
      ∀ u v, M.evalFrom q u = q → M.evalFrom q v = q → u ++ v = v ++ u
  · refine Or.inl fun n => ?_
    have := M.density_acceptsFrom_le H _ M.start ⟨[], rfl⟩ rfl n
    rw [← mul_pow]
    refine this.trans (Nat.pow_le_pow_right (by positivity) ?_)
    have := (Set.ncard_le_card (M.reach M.start)).trans (Nat.card_eq_fintype_card (α := σ)).le
    omega
  · push Not at H
    obtain ⟨q, ⟨p, hp⟩, ⟨s, hs⟩, u, v, hu, hv, huv⟩ := H
    refine Or.inr ⟨p.length + s.length, u.length + v.length, ?_, M.two_pow_le_density hp hs hu hv
      huv⟩
    rcases Nat.eq_zero_or_pos (u.length + v.length) with h0 | h0
    · simp_all
    · exact h0

/-- `2^j` eventually exceeds `C (B (j + 1))^k`. -/
private theorem exists_lt_two_pow (C B k : ℕ) : ∃ j, C * (B * (j + 1)) ^ k < 2 ^ j := by
  set D := C * (2 * B * (k + 1)) ^ k
  refine ⟨(D + 1) * (k + 1), ?_⟩
  have hN : D + 1 < 2 ^ (D + 1) := Nat.lt_two_pow_self
  have h1 : B * ((D + 1) * (k + 1) + 1) ≤ 2 * B * (k + 1) * (D + 1) := by
    have : (D + 1) * (k + 1) + 1 ≤ 2 * (k + 1) * (D + 1) := by nlinarith
    calc B * ((D + 1) * (k + 1) + 1) ≤ B * (2 * (k + 1) * (D + 1)) := Nat.mul_le_mul_left _ this
      _ = 2 * B * (k + 1) * (D + 1) := by ring
  calc C * (B * ((D + 1) * (k + 1) + 1)) ^ k ≤ C * (2 * B * (k + 1) * (D + 1)) ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = D * (D + 1) ^ k := by rw [mul_pow]; ring
    _ < 2 ^ (D + 1) * (2 ^ (D + 1)) ^ k :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left hN.le _) (by positivity)
    _ = 2 ^ ((D + 1) * (k + 1)) := by rw [← pow_succ', ← pow_mul]

/-- No density bounded by `c (n + 1)^k` is at least `2^j` at the lengths `c' + j l`. -/
private theorem not_poly_and_exp {f : ℕ → ℕ} {c k : ℕ} (hf : ∀ n, f n ≤ c * (n + 1) ^ k)
    {c' l : ℕ} (hexp : ∀ j, 2 ^ j ≤ f (c' + j * l)) : False := by
  obtain ⟨j, hj⟩ := exists_lt_two_pow c (c' + l + 1) k
  have h1 : c' + j * l + 1 ≤ (c' + l + 1) * (j + 1) := by nlinarith
  have := (hexp j).trans ((hf _).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left h1 k)))
  omega

end DFA

public section

namespace DFA

variable {α σ : Type*}

/-- **Polynomial densities and the number of states** [Yu1997, §3.5, Theorem 3.7]: if the
language of a DFA with `m` states over a finite alphabet has polynomial density, its density is
`O(n^(m - 1))`. -/
theorem density_accepts_le_of_polynomial [Finite α] [Fintype σ] (M : DFA α σ) {c k : ℕ}
    (h : ∀ n, M.accepts.density n ≤ c * (n + 1) ^ k) :
    ∃ c' : ℕ, ∀ n, M.accepts.density n ≤ c' * (n + 1) ^ (Fintype.card σ - 1) := by
  have := Fintype.ofFinite α
  rcases M.density_accepts_dichotomy with hpoly | ⟨c', l, -, hexp⟩
  · exact ⟨_, hpoly⟩
  · exact (not_poly_and_exp h hexp).elim

/-- If the language of a DFA over a finite alphabet has polynomial density, any two loops at a
reachable state from which some word is accepted commute. -/
theorem loops_commute_of_density_le [Finite α] (M : DFA α σ) {c k : ℕ}
    (h : ∀ n, M.accepts.density n ≤ c * (n + 1) ^ k) {q : σ} (hq : ∃ p, M.eval p = q)
    (hco : ∃ s, M.evalFrom q s ∈ M.accept) {u v : List α} (hu : M.evalFrom q u = q)
    (hv : M.evalFrom q v = q) : u ++ v = v ++ u := by
  by_contra huv
  obtain ⟨p, hp⟩ := hq
  obtain ⟨s, hs⟩ := hco
  exact not_poly_and_exp h (M.two_pow_le_density hp hs hu hv huv)

end DFA

namespace Language

variable {α : Type*}

/-- **Densities of regular languages are polynomial or exponential**
[Yu1997, §3.5, Theorem 3.11]: over a finite alphabet, the density of a regular language is
`O(n^k)` for some `k`, or it is at least `2^j` at the lengths `c + j m` for some `c` and some
`m > 0`. -/
theorem IsRegular.density_polynomial_or_exponential [Finite α] {L : Language α}
    (h : L.IsRegular) :
    (∃ c k : ℕ, ∀ n, L.density n ≤ c * (n + 1) ^ k) ∨
      ∃ c m : ℕ, 0 < m ∧ ∀ j, 2 ^ j ≤ L.density (c + j * m) := by
  have := Fintype.ofFinite α
  obtain ⟨σ, _, M, rfl⟩ := h
  rcases M.density_accepts_dichotomy with hpoly | hexp
  · exact Or.inl ⟨_, _, hpoly⟩
  · exact Or.inr hexp

/-- The two alternatives of `IsRegular.density_polynomial_or_exponential` exclude each other. -/
theorem not_density_polynomial_and_exponential {L : Language α} {c k c' m : ℕ}
    (hpoly : ∀ n, L.density n ≤ c * (n + 1) ^ k) (hexp : ∀ j, 2 ^ j ≤ L.density (c' + j * m)) :
    False :=
  DFA.not_poly_and_exp hpoly hexp

end Language
