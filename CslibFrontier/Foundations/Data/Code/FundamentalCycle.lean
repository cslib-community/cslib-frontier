/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachine
public import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Fundamental cycles of a linear state machine

A fundamental cycle is a path from the zero state to itself that starts with a nonzero tag and has
no zero state strictly in between. Any path from zero to zero consists of fundamental cycles and
times at rest.

Give each edge a weight in a commutative semiring, and each path the product of the weights of its
edges. The sum over the fundamental cycles of a fixed length is an entry of a product of matrices
over the nonzero states. In power series in the length this is a closed form, the length–weight
enumerator.

## Main definitions

* `Cslib.Code.LinearStateMachine.IsFundamental`: the fundamental cycles.
* `Cslib.Code.LinearStateMachine.fundamentalSum`: the weight of the cycles of a fixed length.
* `Cslib.Code.LinearStateMachine.adjacency`: the generalized adjacency matrix.

## Main results

* `Cslib.Code.LinearStateMachine.exists_cycle`: a path from zero to zero contains a fundamental
  cycle around each time at which it is not at rest.
* `Cslib.Code.LinearStateMachine.fundamentalSum_one_add` and
  `Cslib.Code.LinearStateMachine.fundamentalSum_add_two`: the sums as products of matrices.
* `Cslib.Code.LinearStateMachine.mk_fundamentalSum`: the closed form of the enumerator.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §14.7.1, pp. 486–489, and Problem 14.25,
  p. 513][Roth2006]
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Finset

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

/-! ### Differences of paths -/

/-- The tags `c`, sent from time `a` on, with zero tags before and after. -/
@[expose] def burst [Zero F] {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) : Fin k → F :=
  if ht : a ≤ t ∧ t < a + h then c ⟨t - a, by omega⟩ else 0

section

variable [Semiring F]

/-- A path that is at zero stays there as long as its tags are zero. -/
private theorem state_zero_of_zero {v : ℕ → Fin k → F} {a b : ℕ} (hab : a ≤ b)
    (h0 : G.state 0 v a = 0) (hv : ∀ t, a ≤ t → t < b → v t = 0) : G.state 0 v b = 0 :=
  (G.state_congr_of_le hab (h0.trans (G.state_zero a).symm) hv).trans (G.state_zero b)

/-- A burst has zero tags outside its window. -/
theorem burst_eq_zero {h a t : ℕ} (c : Fin h → Fin k → F) (ht : ¬ (a ≤ t ∧ t < a + h)) :
    burst a c t = 0 := by
  simp only [burst]
  exact dite_eq_right ht

/-- A burst is at zero until it starts. -/
theorem state_burst_of_le {h a t : ℕ} (c : Fin h → Fin k → F) (ht : t ≤ a) :
    G.state 0 (burst a c) t = 0 :=
  G.state_zero_of_zero (Nat.zero_le t) rfl fun _ _ hq => burst_eq_zero c (by omega)

/-- The states of a burst do not depend on its start. -/
theorem state_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state 0 (burst a c) (a + t) = G.state 0 (burst 0 c) t := by
  rw [← G.state_shift, G.state_burst_of_le c le_rfl]
  congr 1
  funext j
  simp [burst]

/-- The labels of a burst do not depend on its start. -/
theorem output_burst {h : ℕ} (a : ℕ) (c : Fin h → Fin k → F) (t : ℕ) :
    G.output 0 (burst a c) (a + t) = G.output 0 (burst 0 c) t := by
  rw [output, output, state_burst]
  congr 1
  simp [burst]

/-- A burst that returns to zero at its end stays there. -/
theorem state_burst_of_end_le {h a t : ℕ} {c : Fin h → Fin k → F}
    (hz : G.state 0 (burst 0 c) h = 0) (ht : a + h ≤ t) : G.state 0 (burst a c) t = 0 :=
  G.state_zero_of_zero ht ((G.state_burst a c h).trans hz) fun _ hq _ => burst_eq_zero c (by omega)

/-- A burst that returns to zero at its end has zero labels outside its window. -/
theorem output_burst_eq_zero {h a t : ℕ} {c : Fin h → Fin k → F}
    (hz : G.state 0 (burst 0 c) h = 0) (ht : ¬ (a ≤ t ∧ t < a + h)) :
    G.output 0 (burst a c) t = 0 := by
  have hs : G.state 0 (burst a c) t = 0 := by
    rcases le_or_gt t a with h' | h'
    · exact G.state_burst_of_le c h'
    · exact G.state_burst_of_end_le hz (by omega)
  rw [output, hs, burst_eq_zero c ht]
  simp [label]

/-! ### Fundamental cycles -/

/-- The path with tags `c` from state `s` ends at zero and has no zero state strictly in between. -/
@[expose] def IsFirstReturn (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  (∀ t, 0 < t → t < h → G.state s (burst 0 c) t ≠ 0) ∧ G.state s (burst 0 c) h = 0

/-- The path with tags `c` from the zero state starts with a nonzero tag, ends at zero, and has no
zero state strictly in between: a fundamental cycle of [Roth2006], §14.7.1. A nonzero tag that `B`
sends to zero is a cycle of length one, which never leaves the zero state. -/
@[expose] def IsFundamental {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  burst 0 c 0 ≠ 0 ∧ G.IsFirstReturn 0 c

-- A nonzero tag that `B` sends to zero counts as a cycle, although the state never leaves zero.
private example : (⟨0, 0, 0, 0⟩ : LinearStateMachine (ZMod 2) 1 1 1).IsFundamental
    (fun _ : Fin 1 => (1 : Fin 1 → ZMod 2)) :=
  ⟨by decide, fun t h₀ h => by omega, by simp [state, nextState]⟩

variable [DecidableEq F]

/-- The Hamming weight of the word generated along `c` from state `s`. -/
@[expose] def pathWeight (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : ℕ :=
  ∑ t ∈ range h, hammingNorm (G.output s (burst 0 c) t)

/-- The weight of a fundamental cycle in a longer path that is at rest outside the cycle. -/
theorem sum_burst {h : ℕ} {a N : ℕ} (c : Fin h → Fin k → F) (hN : a + h ≤ N)
    (hc : G.IsFundamental c) :
    ∑ t ∈ range N, hammingNorm (G.output 0 (burst a c) t) = G.pathWeight 0 c := by
  rw [← sum_subset (s₁ := Ico a (a + h)) (fun t ht => mem_range.mpr (by grind))
      fun t _ ht => by rw [G.output_burst_eq_zero hc.2.2 (mem_Ico.not.mp ht), hammingNorm_zero],
    sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [output_burst, pathWeight]

omit [DecidableEq F] in
/-- A path `e` from zero to zero that is not at rest at time `i` contains a fundamental cycle
around that time. The cycle has the tag of `e` at that time. -/
theorem exists_cycle {e : ℕ → Fin k → F} {i N : ℕ} (hi : i < N)
    (hend : G.state 0 e N = 0) (hne : (G.state 0 e i, e i) ≠ (0, 0)) :
    ∃ a h, ∃ c : Fin h → Fin k → F, a ≤ i ∧ i < a + h ∧ a + h ≤ N ∧ G.IsFundamental c ∧
      (∀ t, G.output 0 (burst a c) t = if a ≤ t ∧ t < a + h then G.output 0 e t else 0) ∧
      G.state 0 (burst a c) N = 0 ∧ burst a c i = e i := by
  classical
  let a := Nat.findGreatest (fun t => G.state 0 e t = 0) i
  have ha : G.state 0 e a = 0 := Nat.findGreatest_spec (P := fun t => G.state 0 e t = 0)
    (Nat.zero_le i) rfl
  have hai : a ≤ i := Nat.findGreatest_le i
  have hleft (t : ℕ) (h₁ : a < t) (h₂ : t ≤ i) : G.state 0 e t ≠ 0 :=
    Nat.findGreatest_is_greatest h₁ h₂
  have hex : ∃ b, i < b ∧ G.state 0 e b = 0 := ⟨N, hi, hend⟩
  obtain ⟨hib, hb⟩ := Nat.find_spec hex
  have hbN : Nat.find hex ≤ N := Nat.find_min' hex ⟨hi, hend⟩
  have hright (t : ℕ) (h₁ : i < t) (h₂ : t < Nat.find hex) : G.state 0 e t ≠ 0 :=
    fun h => Nat.find_min hex h₂ ⟨h₁, h⟩
  generalize Nat.find hex = b at hib hb hbN hright
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (hai.trans hib.le)
  let c : Fin h → Fin k → F := fun j => e (a + j)
  have hc {t : ℕ} (h₁ : a ≤ t) (h₂ : t < a + h) : burst a c t = e t := by
    simp only [burst, c, h₁, h₂, and_self, dite_true, Nat.add_sub_cancel' h₁]
  have hs (t : ℕ) (ht : t ≤ h) : G.state 0 (burst a c) (a + t) = G.state 0 e (a + t) :=
    G.state_congr_of_le (Nat.le_add_right a t) ((G.state_burst_of_le c le_rfl).trans ha.symm)
      fun q h₁ _ => hc h₁ (by omega)
  have hs' (t : ℕ) (ht : t ≤ h) : G.state 0 (burst 0 c) t = G.state 0 e (a + t) :=
    (G.state_burst a c t).symm.trans (hs t ht)
  have hz := (hs' h le_rfl).trans hb
  refine ⟨a, h, c, hai, hib, hbN, ⟨?_, fun t h₁ h₂ => ?_, hz⟩, fun t => ?_,
    G.state_burst_of_end_le hz hbN, hc hai hib⟩
  · have h0 : burst 0 c 0 = e a := by simp [burst, c, show 0 < h by omega]
    rw [h0]
    intro h0
    rcases hai.eq_or_lt with h | h
    · rw [← h] at hne
      exact hne (by rw [ha, h0])
    · exact hleft (a + 1) (Nat.lt_succ_self a) h (by rw [state, ha, h0]; simp [nextState])
  · rw [hs' t h₂.le]
    rcases le_or_gt (a + t) i with h | h
    · exact hleft _ (by omega) h
    · exact hright _ h (by omega)
  · split_ifs with ht
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le ht.1
      rw [output, output, hs q (by omega), hc ht.1 ht.2]
    · exact G.output_burst_eq_zero hz ht

end

/-! ### Sums over the fundamental cycles -/

section

variable [Semiring F] (s : Fin m → F)

/-- The first tag of a path. -/
private theorem burst_cons_zero {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) :
    burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F) 0 = a := by simp [burst]

/-- The tags of a path after the first. -/
private theorem burst_cons_succ {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) (t : ℕ) :
    burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F) (t + 1) = burst 0 c t := by
  simp only [burst, Nat.zero_le, true_and, zero_add, Nat.sub_zero, Nat.add_lt_add_iff_right]
  split_ifs with ht
  · exact Fin.cons_succ (α := fun _ => Fin k → F) a c ⟨t, ht⟩
  · rfl

/-- The states of a path after the first edge. -/
private theorem state_cons {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) (t : ℕ) :
    G.state s (burst 0 (Fin.cons a c : Fin (h + 1) → Fin k → F)) (t + 1) =
      G.state (G.nextState s a) (burst 0 c) t := by
  rw [state_succ', burst_cons_zero]
  simp only [burst_cons_succ]

variable {R : Type*} [CommSemiring R] (ω : (Fin m → F) → (Fin k → F) → R)

/-- The product of the edge weights along the path with tags `c` from state `s`. -/
@[expose] def pathProd {h : ℕ} (c : Fin h → Fin k → F) : R :=
  ∏ t ∈ range h, ω (G.state s (burst 0 c) t) (burst 0 c t)

/-- The path reaches zero for the first time at its end. -/
@[expose] def IsFirstVisit (s : Fin m → F) {h : ℕ} (c : Fin h → Fin k → F) : Prop :=
  (∀ t < h, G.state s (burst 0 c) t ≠ 0) ∧ G.state s (burst 0 c) h = 0

variable [Fintype F]

open scoped Classical in
/-- The weight of the paths of length `h` from `s` that reach zero for the first time at their
end. -/
@[expose] noncomputable def homeSum (h : ℕ) : R :=
  ∑ c : Fin h → Fin k → F with G.IsFirstVisit s c, G.pathProd s ω c

open scoped Classical in
/-- The weight of the fundamental cycles of length `h`. If an edge has weight `z` to the power of
the Hamming weight of its label, this is the coefficient of `x ^ h` in the length–weight enumerator
of [Roth2006], §14.7.1, p. 487. -/
@[expose] noncomputable def fundamentalSum (h : ℕ) : R :=
  ∑ c : Fin h → Fin k → F with G.IsFundamental c, G.pathProd 0 ω c

omit [Fintype F] in
private theorem pathProd_cons {h : ℕ} (a : Fin k → F) (c : Fin h → Fin k → F) :
    G.pathProd s ω (Fin.cons a c : Fin (h + 1) → Fin k → F) =
      ω s a * G.pathProd (G.nextState s a) ω c := by
  rw [pathProd, prod_range_succ', mul_comm]
  simp only [state_cons, burst_cons_succ, burst_cons_zero]
  rfl

open scoped Classical in
/-- The first edge of a path that ends at zero and is not at zero in between. The first tag
satisfies `p`. -/
private theorem sum_first_edge (p : (Fin k → F) → Prop) (h : ℕ) :
    ∑ c : Fin (h + 1) → Fin k → F with p (burst 0 c 0) ∧ G.IsFirstReturn s c,
        G.pathProd s ω c =
      ∑ a with p a, ω s a * G.homeSum (G.nextState s a) ω h := by
  simp only [homeSum, sum_filter, mul_sum]
  rw [← (Fin.consEquiv fun _ : Fin (h + 1) => Fin k → F).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (c : Fin h → Fin k → F) :
      G.IsFirstReturn s (Fin.cons a c : Fin (h + 1) → Fin k → F) ↔
        G.IsFirstVisit (G.nextState s a) c := by
    rw [IsFirstReturn, IsFirstVisit, state_cons]
    refine and_congr_left fun _ => ⟨fun H t ht => ?_, fun H t h₀ ht => ?_⟩
    · rw [← state_cons]
      exact H _ (by omega) (by omega)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
      rw [Nat.succ_eq_add_one, state_cons]
      exact H t (by omega)
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, burst_cons_zero, e, pathProd_cons]
  by_cases ha : p a <;> simp [ha]

variable {s}

/-- A path from a nonzero state to zero starts with an edge. -/
theorem homeSum_succ (hs : s ≠ 0) (h : ℕ) :
    G.homeSum s ω (h + 1) = ∑ a, ω s a * G.homeSum (G.nextState s a) ω h := by
  classical
  have e (c : Fin (h + 1) → Fin k → F) :
      G.IsFirstVisit s c ↔ G.IsFirstReturn s c := by
    refine and_congr_left fun _ => ⟨fun H t _ => H t, fun H t ht => ?_⟩
    rcases Nat.eq_zero_or_pos t with rfl | h₀
    · exact hs
    · exact H t h₀ ht
  have key := G.sum_first_edge s ω (fun _ => True) h
  simp only [true_and, filter_true] at key
  rw [← key, homeSum]
  simp only [e]

theorem homeSum_zero_right (hs : s ≠ 0) : G.homeSum s ω 0 = 0 := by
  classical
  simp [homeSum, IsFirstVisit, state, hs]

theorem homeSum_zero_left (h : ℕ) : G.homeSum 0 ω h = if h = 0 then 1 else 0 := by
  classical
  split_ifs with hh
  · subst hh
    simp [homeSum, IsFirstVisit, state, pathProd]
  · refine sum_eq_zero fun c hc => ?_
    exact absurd rfl ((mem_filter.mp hc).2.1 0 (Nat.pos_of_ne_zero hh))

open scoped Classical in
/-- A fundamental cycle starts with an edge that has a nonzero tag. -/
theorem fundamentalSum_succ (h : ℕ) :
    G.fundamentalSum ω (h + 1) =
      ∑ a with a ≠ 0, ω 0 a * G.homeSum (G.nextState 0 a) ω h := by
  rw [fundamentalSum]
  convert G.sum_first_edge 0 ω (· ≠ 0) h
  rfl

/-- There is no fundamental cycle of length zero. -/
theorem fundamentalSum_zero : G.fundamentalSum ω 0 = 0 := by
  classical
  exact sum_eq_zero fun c hc => absurd (by simp [burst]) (mem_filter.mp hc).2.1

/-! ### The generalized adjacency matrix -/

open scoped Classical in
/-- The entry at `(s, t)` is the weight of the edges from `s` to `t`. If an edge has weight `z` to
the power of the Hamming weight of its label, this is the matrix `A(z)` of [Roth2006], §14.7.1,
p. 486. -/
@[expose] noncomputable def adjacency : Matrix (Fin m → F) (Fin m → F) R :=
  Matrix.of fun s t => ∑ a with G.nextState s a = t, ω s a

/-- The adjacency matrix of the subgraph on the nonzero states. -/
noncomputable abbrev adjacencyNe : Matrix {s : Fin m → F // s ≠ 0} {s : Fin m → F // s ≠ 0} R :=
  (G.adjacency ω).submatrix Subtype.val Subtype.val

private theorem sum_edge (s : Fin m → F) (f : (Fin m → F) → R) :
    ∑ a, ω s a * f (G.nextState s a) = ∑ t, G.adjacency ω s t * f t := by
  classical
  simp only [adjacency, Matrix.of_apply, sum_mul, sum_filter, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem homeSum_eq [DecidableEq F] (h : ℕ) (s : {s : Fin m → F // s ≠ 0}) :
    G.homeSum s ω (h + 1) =
      (G.adjacencyNe ω ^ h *ᵥ fun t : {s : Fin m → F // s ≠ 0} => G.adjacency ω t 0) s := by
  induction h generalizing s with
  | zero =>
    rw [G.homeSum_succ ω s.property, G.sum_edge ω s fun t => G.homeSum t ω 0, pow_zero, one_mulVec,
      Fintype.sum_eq_single 0 fun t ht => by rw [G.homeSum_zero_right ω ht, mul_zero]]
    simp [homeSum_zero_left]
  | succ h ih =>
    rw [G.homeSum_succ ω s.property, G.sum_edge ω s fun t => G.homeSum t ω (h + 1), pow_succ',
      ← mulVec_mulVec, ← Fintype.sum_subtype_add_sum_subtype (· ≠ (0 : Fin m → F))]
    simp only [ih]
    refine Eq.trans (congrArg (_ + ·) (sum_eq_zero fun t _ => ?_)) ((add_zero _).trans rfl)
    rw [not_ne_iff.mp t.property, homeSum_zero_left, ite_eq_right (Nat.succ_ne_zero h), mul_zero]

/-- [Roth2006], (14.31), p. 488. The fundamental cycles of length one are the nontrivial edges from
zero to itself. -/
theorem fundamentalSum_one_add : G.fundamentalSum ω 1 + ω 0 0 = G.adjacency ω 0 0 := by
  classical
  rw [fundamentalSum_succ, adjacency, Matrix.of_apply, sum_filter, sum_filter,
    ← sum_erase_add univ _ (mem_univ (0 : Fin k → F)),
    ← sum_erase_add univ (fun a => if G.nextState 0 a = 0 then ω 0 a else 0)
      (mem_univ (0 : Fin k → F))]
  have h0 : G.nextState 0 0 = 0 := by simp [nextState]
  simp only [ne_eq, not_true_eq_false, ite_false, add_zero, h0, ite_true]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [ite_eq_left (ne_of_mem_erase ha)]
  split_ifs with hz
  · rw [hz, homeSum_zero_left, ite_eq_left rfl, mul_one]
  · rw [homeSum_zero_right _ _ hz, mul_zero]

/-- [Roth2006], (14.32), p. 488. A longer fundamental cycle leaves zero, stays at nonzero states,
and returns to zero. -/
theorem fundamentalSum_add_two [DecidableEq F] (h : ℕ) :
    G.fundamentalSum ω (h + 2) =
      (fun t : {s : Fin m → F // s ≠ 0} => G.adjacency ω 0 t) ⬝ᵥ
        (G.adjacencyNe ω ^ h *ᵥ fun t : {s : Fin m → F // s ≠ 0} => G.adjacency ω t 0) := by
  classical
  have h0 : G.nextState 0 0 = 0 := by simp [nextState]
  have hz : G.homeSum 0 ω (h + 1) = 0 := by
    rw [homeSum_zero_left, ite_eq_right (Nat.succ_ne_zero h)]
  have e : ∑ a with a ≠ 0, ω 0 a * G.homeSum (G.nextState 0 a) ω (h + 1) =
      ∑ a, ω 0 a * G.homeSum (G.nextState 0 a) ω (h + 1) := by
    refine sum_subset (filter_subset _ _) fun a _ ha => ?_
    have : a = 0 := by simpa using ha
    rw [this, h0, hz, mul_zero]
  have e' : G.fundamentalSum ω (h + 2) =
      ∑ a, ω 0 a * G.homeSum (G.nextState 0 a) ω (h + 1) := by
    rw [fundamentalSum_succ]
    convert e
  rw [e', G.sum_edge ω 0 fun t => G.homeSum t ω (h + 1),
    ← Fintype.sum_subtype_add_sum_subtype (· ≠ (0 : Fin m → F))]
  simp only [homeSum_eq]
  refine Eq.trans (congrArg (_ + ·) (sum_eq_zero fun t _ => ?_)) ((add_zero _).trans rfl)
  rw [not_ne_iff.mp t.property, hz, mul_zero]

/-- [Roth2006], Problem 14.25, p. 513. A machine with a single state has only fundamental cycles of
length one, and `fundamentalSum_one_add` gives their weight. -/
theorem fundamentalSum_eq_zero_of_subsingleton [Subsingleton (Fin m → F)] {h : ℕ} (hh : h ≠ 1) :
    G.fundamentalSum ω h = 0 := by
  classical
  match h, hh with
  | 0, _ => exact G.fundamentalSum_zero ω
  | h + 2, _ =>
    rw [fundamentalSum_add_two]
    exact Fintype.sum_eq_zero _ fun t => absurd (Subsingleton.elim _ _) t.property

end

section

variable [Semiring F] [Fintype F] [DecidableEq F] {R : Type*} [CommRing R]
  (ω : (Fin m → F) → (Fin k → F) → R)

open PowerSeries in
/-- **The length–weight enumerator.** [Roth2006], (14.33)–(14.34), p. 488. The weight variable is
in the ring `R`, for example polynomials or power series over the integers. -/
theorem mk_fundamentalSum :
    PowerSeries.mk (G.fundamentalSum ω) =
      X * C (G.adjacency ω 0 0 - ω 0 0) + X ^ 2 *
        ((fun t : {s : Fin m → F // s ≠ 0} => C (G.adjacency ω 0 t)) ⬝ᵥ
          ((1 - (X : PowerSeries R) • (G.adjacencyNe ω).map C)⁻¹ *ᵥ
            fun t : {s : Fin m → F // s ≠ 0} => C (G.adjacency ω t 0))) := by
  let A := G.adjacencyNe ω
  let v : {s : Fin m → F // s ≠ 0} → R := fun t => G.adjacency ω t 0
  let M : Matrix {s : Fin m → F // s ≠ 0} {s : Fin m → F // s ≠ 0} (PowerSeries R) :=
    1 - (X : PowerSeries R) • A.map C
  have hM : IsUnit M.det := by
    have h : constantCoeff.mapMatrix ((X : PowerSeries R) • A.map C) = 0 := by
      ext
      simp [RingHom.mapMatrix_apply]
    rw [isUnit_iff_constantCoeff, RingHom.map_det, map_sub, map_one, h, sub_zero, det_one]
    exact isUnit_one
  let w : {s : Fin m → F // s ≠ 0} → PowerSeries R :=
    fun s => PowerSeries.mk fun h => (A ^ h *ᵥ v) s
  have hw : M *ᵥ w = fun t => C (v t) := by
    rw [sub_mulVec, one_mulVec, smul_mulVec]
    funext s
    refine PowerSeries.ext fun h => ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub]
    cases h with
    | zero => simp [w]
    | succ h =>
      rw [coeff_succ_X_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero h), sub_eq_zero]
      have e : (A ^ (h + 1) *ᵥ v) s = (A *ᵥ (A ^ h *ᵥ v)) s := by rw [pow_succ', mulVec_mulVec]
      simp only [w, coeff_mk, e]
      simp only [mulVec, dotProduct, map_sum, map_apply, coeff_C_mul, coeff_mk]
  have hw' : M⁻¹ *ᵥ (fun t => C (v t)) = w := by
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec]
  change _ = _ + X ^ 2 * (_ ⬝ᵥ (M⁻¹ *ᵥ fun t => C (v t)))
  rw [hw']
  refine PowerSeries.ext fun h => ?_
  rw [coeff_mk, map_add]
  match h with
  | 0 => simp [fundamentalSum_zero, pow_two, mul_assoc]
  | 1 =>
    have h₁ : coeff 1 (X * C (G.adjacency ω 0 0 - ω 0 0)) = G.adjacency ω 0 0 - ω 0 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_C]
    rw [h₁, coeff_X_pow_mul', ite_eq_right (by omega), add_zero, ← fundamentalSum_one_add,
      add_sub_cancel_right]
  | h + 2 =>
    rw [show h + 2 = h + 1 + 1 from rfl, coeff_succ_X_mul, coeff_C,
      ite_eq_right (Nat.succ_ne_zero h), zero_add, show h + 1 + 1 = h + 2 from rfl,
      coeff_X_pow_mul, fundamentalSum_add_two]
    simp only [dotProduct, map_sum, coeff_C_mul, w, coeff_mk]
    rfl

end

end Cslib.Code.LinearStateMachine
