/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Foundations.Data.Nat.Radix.Reversal
public import Mathlib.Data.Set.Card
import CslibFrontier.Computability.Pebbling.Blocking
import CslibFrontier.Computability.Pebbling.Path
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lengauer–Tarjan time–space tradeoff on the bit-reversal DAG

For `k : ℕ` with `n := 2 ^ k`, the bit-reversal DAG `BitRev_k` (`Cslib.Pebbling.bitRevDAG k`)
has `2 * n` vertices consisting of an input path `(false, 0) → ⋯ → (false, n - 1)` and an
output path `(true, 0) → ⋯ → (true, n - 1)`, together with the `n` cross-edges
`(false, bitRev k y) → (true, y)` for `y : Fin n`.

Following Lengauer and Tarjan ([LengauerTarjan1982]; see also [Savage1998]) in Nordström's
no-sliding black-pebbling model ([Nordstrom2013], Definition 2.10; [Nordstrom2015Survey],
Definition 1.1 and Proposition 2.5), we prove the universal time–space lower bound
`(2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms`
for every `k : ℕ`, every pebble budget `S : ℕ`, and every valid walk reaching the sink
`bitRevSink k = (true, n - 1)`. We also establish the matching tight endpoints: for every
`1 ≤ k`, `blackPebblingPrice (bitRevDAG k) (bitRevSink k) = 3` (with an explicit `S = 3` walk
using `n * (n + 3) / 2` placements), while `S = n + 1` pebbles suffice for a linear-time walk
using `2 * n` placements (and at `k = 0`, `BitRev_0` is a single edge of price `2`).

## Scope

This module proves the combinatorial black-pebbling time–space tradeoff and tight `S = 3` and
`S = n + 1` endpoints on `bitRevDAG k` in `Cslib.Pebbling.blackPebbleGame`. Sliding-pebble
variants and Word-RAM or Turing-machine reductions remain separate.

## Main definitions

* `Cslib.Pebbling.bitRev`: the `k`-bit reversal involution on `Fin (2 ^ k)` (built on
  `Cslib.Radix.bitRev`).
* `Cslib.Pebbling.bitRevDAG`: the `2 * 2 ^ k`-vertex bit-reversal DAG `BitRev_k`.
* `Cslib.Pebbling.bitRevSink`: the output sink `(true, 2 ^ k - 1)` of `bitRevDAG k`.
* `Cslib.Pebbling.placeCount`: number of `Move.place` steps in a move list.

## Main results

* `Cslib.Pebbling.bitRev_bitRev`: `bitRev k` is an involution on `Fin (2 ^ k)`.
* `Cslib.Pebbling.bitRev_mem_dyadicBlock_iff`: preimage of each dyadic output block is a
  stride-`2 ^ (k - a)` arithmetic progression.
* `Cslib.Pebbling.wellFounded_bitRevDAG`, `Cslib.Pebbling.bitRevDAG_indeg_le_two`: acyclicity and
  fan-in-`2` bound on `bitRevDAG k`.
* `Cslib.Pebbling.bitRevDAG_time_space_tradeoff`: universal tradeoff
  `(2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms` for all `k` and `S`.
* `Cslib.Pebbling.three_le_of_blackPebblable_bitRevDAG`: two pebbles cannot pebble `BitRev_k`
  when `1 ≤ k`.
* `Cslib.Pebbling.blackPebblingPrice_bitRevDAG`: exact black pebbling price `3` for `1 ≤ k`.
* `Cslib.Pebbling.blackPebblingPrice_bitRevDAG_zero`: base-case black pebbling price `2` at `k = 0`.
* `Cslib.Pebbling.exists_mTr_bitRevDAG_three`: explicit `S = 3` walk with `n * (n + 3) / 2` places.
* `Cslib.Pebbling.exists_mTr_bitRevDAG_linear`: explicit `S = n + 1` walk with `2 * n` places.

## References

* [T. Lengauer and R. E. Tarjan, *Asymptotically tight bounds on time-space trade-offs in a
  pebble game*][LengauerTarjan1982].
* [J. Nordström, *Pebble games, proof complexity, and time-space trade-offs*][Nordstrom2013],
  Definition 2.10.
* [J. Nordström, *New wine into old wineskins*][Nordstrom2015Survey], Definition 1.1 and
  Proposition 2.5.
* [J. E. Savage, *Models of Computation*][Savage1998].
-/

public section

namespace Cslib.Pebbling

/-! ## Bit-reversal involution and dyadic-block progression -/

/-- The `k`-bit reversal permutation on `Fin (2 ^ k)`, wrapping `Cslib.Radix.bitRev`. -/
@[expose] def bitRev (k : ℕ) (x : Fin (2 ^ k)) : Fin (2 ^ k) :=
  ⟨Cslib.Radix.bitRev k x.val, Cslib.Radix.bitRev_lt k x.val⟩

@[simp] theorem bitRev_bitRev {k : ℕ} (x : Fin (2 ^ k)) : bitRev k (bitRev k x) = x :=
  Fin.ext (Cslib.Radix.bitRev_involutive x.isLt)

private theorem bitRev_zero_arg (k : ℕ) : bitRev k 0 = 0 := by
  apply Fin.ext
  change Cslib.Radix.bitRev k 0 = 0
  induction k with
  | zero => rfl
  | succ k ih => simp only [Cslib.Radix.bitRev_succ, Nat.zero_mod, zero_mul, Nat.zero_div, ih,
      add_zero]

private theorem dyadic_index_lt {k a q r : ℕ} (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) (hr : r < 2 ^ a) :
    q * 2 ^ a + r < 2 ^ k := by
  have hmul : (q + 1) * 2 ^ a ≤ 2 ^ (k - a) * 2 ^ a := Nat.mul_le_mul_right _ hq
  have hpow : 2 ^ (k - a) * 2 ^ a = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have hq1 : (q + 1) * 2 ^ a = q * 2 ^ a + 2 ^ a := by ring
  omega

private theorem bitRev_dyadic {k a : ℕ} (ha : a ≤ k) (q : Fin (2 ^ (k - a))) (r : Fin (2 ^ a))
    {x : Fin (2 ^ k)} (hx : x.val = q.val * 2 ^ a + r.val) :
    (bitRev k x).val = (bitRev a r).val * 2 ^ (k - a) + (bitRev (k - a) q).val := by
  change Cslib.Radix.bitRev k x.val =
    Cslib.Radix.bitRev a r.val * 2 ^ (k - a) + Cslib.Radix.bitRev (k - a) q.val
  rw [hx]
  have h := Cslib.Radix.bitRev_add_mul_pow (k - a) a q.val r.val r.isLt
  rwa [Nat.add_sub_cancel' ha] at h

private theorem bitRev_dyadic_stride {k a : ℕ} (ha : a ≤ k) {q : ℕ} (hq : q < 2 ^ (k - a))
    (j : Fin (2 ^ a)) {x : Fin (2 ^ k)}
    (hx : x.val = j.val * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val) :
    (bitRev k x).val = q * 2 ^ a + (bitRev a j).val := by
  let y : Fin (2 ^ k) :=
    ⟨q * 2 ^ a + (bitRev a j).val, dyadic_index_lt ha hq (bitRev a j).isLt⟩
  have hrev := bitRev_dyadic ha ⟨q, hq⟩ (bitRev a j) (x := y) rfl
  simp only [bitRev_bitRev] at hrev
  have hxy : x = bitRev k y := Fin.ext (hx.trans hrev.symm)
  rw [hxy, bitRev_bitRev]

/-- The preimage under `bitRev k` of the `q`-th dyadic output block `[q * 2^a, (q + 1) * 2^a)` is
the stride-`2 ^ (k - a)` arithmetic progression starting at `bitRev (k - a) q`. -/
theorem bitRev_mem_dyadicBlock_iff {k a : ℕ} (ha : a ≤ k) {q : ℕ} (hq : q < 2 ^ (k - a))
    (x : Fin (2 ^ k)) :
    (q * 2 ^ a ≤ (bitRev k x).val ∧ (bitRev k x).val < (q + 1) * 2 ^ a) ↔
      ∃ j : Fin (2 ^ a), x.val = j.val * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hq1 : (q + 1) * 2 ^ a = q * 2 ^ a + 2 ^ a := by ring
    let rVal := (bitRev k x).val - q * 2 ^ a
    have hrlt : rVal < 2 ^ a := by omega
    let r : Fin (2 ^ a) := ⟨rVal, hrlt⟩
    have hy : bitRev k x = ⟨q * 2 ^ a + r.val, dyadic_index_lt ha hq hrlt⟩ := by
      apply Fin.ext
      dsimp only [r, rVal]
      omega
    have hx := congrArg (bitRev k) hy
    rw [bitRev_bitRev] at hx
    have hval := congrArg Fin.val hx
    rw [bitRev_dyadic ha ⟨q, hq⟩ r rfl] at hval
    exact ⟨bitRev a r, hval⟩
  · rintro ⟨j, hxj⟩
    rw [bitRev_dyadic_stride ha hq j hxj]
    have hjlt := (bitRev a j).isLt
    have hq1 : (q + 1) * 2 ^ a = q * 2 ^ a + 2 ^ a := by ring
    omega

/-! ## The bit-reversal DAG `BitRev_k` and placement counter -/

/-- The `2 * 2 ^ k`-vertex bit-reversal DAG `BitRev_k`: `false` indexes the input path
`I_0 → ⋯ → I_{n-1}`, `true` indexes the output path `O_0 → ⋯ → O_{n-1}`, and cross-edges
connect `(false, bitRev k y) → (true, y)`. -/
def bitRevDAG (k : ℕ) : Digraph (Bool × Fin (2 ^ k)) where
  Adj u v := match u, v with
    | (false, x), (false, x') => x.val + 1 = x'.val
    | (true, y), (true, y') => y.val + 1 = y'.val
    | (false, x), (true, y) => x = bitRev k y
    | (true, _), (false, _) => False

@[simp] theorem bitRevDAG_adj_ff {k : ℕ} {x x' : Fin (2 ^ k)} :
    (bitRevDAG k).Adj (false, x) (false, x') ↔ x.val + 1 = x'.val :=
  Iff.rfl

@[simp] theorem bitRevDAG_adj_tt {k : ℕ} {y y' : Fin (2 ^ k)} :
    (bitRevDAG k).Adj (true, y) (true, y') ↔ y.val + 1 = y'.val :=
  Iff.rfl

@[simp] theorem bitRevDAG_adj_ft {k : ℕ} {x y : Fin (2 ^ k)} :
    (bitRevDAG k).Adj (false, x) (true, y) ↔ x = bitRev k y :=
  Iff.rfl

@[simp] theorem bitRevDAG_not_adj_tf {k : ℕ} {y x : Fin (2 ^ k)} :
    ¬ (bitRevDAG k).Adj (true, y) (false, x) :=
  not_false

/-- The output sink `(true, 2 ^ k - 1)` of `bitRevDAG k`. -/
@[expose] def bitRevSink (k : ℕ) : Bool × Fin (2 ^ k) :=
  (true, ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one⟩)

/-- `bitRevDAG k` is acyclic (well-founded predecessor relation). -/
theorem wellFounded_bitRevDAG (k : ℕ) : WellFounded (bitRevDAG k).Adj := by
  let rank : Bool × Fin (2 ^ k) → ℕ := fun (b, x) => (if b then 2 ^ k else 0) + x.val
  refine Subrelation.wf (r := InvImage (· < ·) rank) ?_ (InvImage.wf rank wellFounded_lt)
  rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ hadj
  cases b₁ <;> cases b₂
  · rw [bitRevDAG_adj_ff] at hadj
    change (0 : ℕ) + x₁.val < 0 + x₂.val
    omega
  · change (0 : ℕ) + x₁.val < 2 ^ k + x₂.val
    have hx₁ := x₁.isLt
    omega
  · exact False.elim (bitRevDAG_not_adj_tf hadj)
  · rw [bitRevDAG_adj_tt] at hadj
    change 2 ^ k + x₁.val < 2 ^ k + x₂.val
    omega

/-- Every vertex of `bitRevDAG k` has in-degree at most `2`. -/
theorem bitRevDAG_indeg_le_two (k : ℕ) (v : Bool × Fin (2 ^ k)) :
    {u | (bitRevDAG k).Adj u v}.ncard ≤ 2 := by
  rcases v with ⟨b, y⟩
  cases b
  · have hsub : {u : Bool × Fin (2 ^ k) | (bitRevDAG k).Adj u (false, y)} ⊆
        ({(false, ⟨y.val - 1, by omega⟩)} : Finset (Bool × Fin (2 ^ k))) := by
      rintro ⟨b', x⟩ hx
      cases b'
      · simp only [Set.mem_ofPred_eq, bitRevDAG_adj_ff] at hx
        simp only [Finset.mem_coe, Finset.mem_singleton]
        exact Prod.ext rfl <| Fin.ext <| by
          dsimp only
          omega
      · simp only [Set.mem_ofPred_eq, bitRevDAG_not_adj_tf] at hx
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (by
        rw [Set.ncard_coe_finset, Finset.card_singleton]
        omega)
  · have hsub : {u : Bool × Fin (2 ^ k) | (bitRevDAG k).Adj u (true, y)} ⊆
        ({(true, ⟨y.val - 1, by omega⟩), (false, bitRev k y)} :
          Finset (Bool × Fin (2 ^ k))) := by
      rintro ⟨b', x⟩ hx
      cases b'
      · simp only [Set.mem_ofPred_eq, bitRevDAG_adj_ft] at hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Prod.ext rfl hx)
      · simp only [Set.mem_ofPred_eq, bitRevDAG_adj_tt] at hx
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl <| Prod.ext rfl <| Fin.ext <| by
          dsimp only
          omega
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (by
        rw [Set.ncard_coe_finset]
        exact Finset.card_le_two)

/-- Number of `Move.place` steps in a move sequence `ms`. -/
@[expose] def placeCount {V : Type*} (ms : List (Move V)) : ℕ :=
  ms.countP fun m => match m with
    | .place _ => true
    | .remove _ => false

@[simp] theorem placeCount_nil {V : Type*} : placeCount ([] : List (Move V)) = 0 :=
  rfl

@[simp] theorem placeCount_cons_place {V : Type*} (v : V) (ms : List (Move V)) :
    placeCount (.place v :: ms) = placeCount ms + 1 := by
  simp only [placeCount, List.countP_cons, ↓reduceIte]

@[simp] theorem placeCount_cons_remove {V : Type*} (v : V) (ms : List (Move V)) :
    placeCount (.remove v :: ms) = placeCount ms := by
  simp only [placeCount, List.countP_cons, Bool.false_eq_true, ↓reduceIte, add_zero]

@[simp] theorem placeCount_append {V : Type*} (ms₁ ms₂ : List (Move V)) :
    placeCount (ms₁ ++ ms₂) = placeCount ms₁ + placeCount ms₂ :=
  List.countP_append

theorem placeCount_le_length {V : Type*} (ms : List (Move V)) : placeCount ms ≤ ms.length :=
  List.countP_le_length

/-! ## Walk indexing, directed-path flooding, and monotonic output times -/

private def applyMove {V : Type*} [DecidableEq V] (C : Finset V) : Move V → Finset V
  | .place v => insert v C
  | .remove v => C.erase v

private theorem blackStep_eq_applyMove {V : Type*} [DecidableEq V] {G : Digraph V}
    {C D : Finset V} {m : Move V} (h : BlackStep G C m D) : D = applyMove C m := by
  cases h <;> rfl

private theorem blackStep_place_pred {V : Type*} [DecidableEq V] {G : Digraph V}
    {C D : Finset V} {v : V} (h : BlackStep G C (.place v) D) :
    ∀ u, G.Adj u v → u ∈ C := by
  cases h with
  | place hp => exact hp

private theorem blackStep_place_of_notMem_mem {V : Type*} [DecidableEq V] {G : Digraph V}
    {C D : Finset V} {m : Move V} {x : V} (h : BlackStep G C m D) (hxC : x ∉ C) (hxD : x ∈ D) :
    m = .place x ∧ ∀ u, G.Adj u x → u ∈ C := by
  cases h with
  | place hp =>
    rcases Finset.mem_insert.1 hxD with rfl | hx
    · exact ⟨rfl, hp⟩
    · exact absurd hx hxC
  | remove => exact absurd (Finset.mem_of_mem_erase hxD) hxC

private def configAt {V : Type*} [DecidableEq V] : Finset V → List (Move V) → ℕ → Finset V
  | C₀, _, 0 => C₀
  | C₀, [], _ + 1 => C₀
  | C₀, m :: ms, t + 1 => configAt (applyMove C₀ m) ms t

private theorem configAt_length {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {C₀ D : Finset V} {ms : List (Move V)} (h : (blackPebbleGame G S).MTr C₀ ms D) :
    configAt C₀ ms ms.length = D := by
  induction h with
  | refl => rfl
  | stepL htr _ ih =>
    rw [List.length_cons, configAt, ← blackStep_eq_applyMove htr.1]
    exact ih

private theorem tr_configAt {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {C₀ D : Finset V} {ms : List (Move V)} (h : (blackPebbleGame G S).MTr C₀ ms D)
    {t : ℕ} (ht : t < ms.length) :
    ∃ m, ms[t]? = some m ∧
      (blackPebbleGame G S).Tr (configAt C₀ ms t) m (configAt C₀ ms (t + 1)) := by
  induction h generalizing t with
  | refl => exact absurd ht (Nat.not_lt_zero _)
  | @stepL C₁ m C₂ ms' C₃ htr _ ih =>
    cases t with
    | zero =>
      refine ⟨m, rfl, ?_⟩
      simpa only [configAt, ← blackStep_eq_applyMove htr.1] using htr
    | succ t =>
      have ht' : t < ms'.length := Nat.lt_of_succ_lt_succ ht
      obtain ⟨m', hm', htr'⟩ := ih ht'
      refine ⟨m', hm', ?_⟩
      simpa only [configAt, ← blackStep_eq_applyMove htr.1] using htr'

private theorem card_configAt_le {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {ms : List (Move V)} {D : Finset V} (h : (blackPebbleGame G S).MTr ∅ ms D)
    {t : ℕ} (ht : t ≤ ms.length) : (configAt ∅ ms t).card ≤ S := by
  cases t with
  | zero => simp [configAt]
  | succ t =>
    obtain ⟨_, _, htr⟩ := tr_configAt h (Nat.lt_of_succ_le ht)
    exact htr.2

private def placeStepSet {V : Type*} (ms : List (Move V)) : Finset ℕ :=
  (Finset.range ms.length).filter fun t =>
    (match ms[t]? with
      | some (.place _) => true
      | _ => false) = true

private theorem mem_placeStepSet {V : Type*} {ms : List (Move V)} {t : ℕ} :
    t ∈ placeStepSet ms ↔ t < ms.length ∧ ∃ v, ms[t]? = some (.place v) := by
  simp only [placeStepSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ht, hm⟩
    refine ⟨ht, ?_⟩
    cases h : ms[t]? with
    | none => simp [h] at hm
    | some m =>
      cases m with
      | place v => exact ⟨v, rfl⟩
      | remove _ => simp [h] at hm
  · rintro ⟨ht, v, hv⟩
    exact ⟨ht, by simp [hv]⟩

private theorem card_placeStepSet {V : Type*} (ms : List (Move V)) :
    (placeStepSet ms).card = placeCount ms := by
  induction ms with
  | nil => simp [placeStepSet]
  | cons m ms ih =>
    have hsplit : placeStepSet (m :: ms) =
        (match m with | .place _ => {0} | .remove _ => ∅) ∪
          (placeStepSet ms).image (· + 1) := by
      ext t
      cases t with
      | zero => cases m <;> simp [mem_placeStepSet]
      | succ t => cases m <;> simp [mem_placeStepSet]
    have hdisj : Disjoint (match m with | .place _ => ({0} : Finset ℕ) | .remove _ => ∅)
        ((placeStepSet ms).image (· + 1)) := by
      cases m
      · rw [Finset.disjoint_singleton_left]
        simp
      · exact Finset.disjoint_empty_left _
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Nat.succ_injective, ih]
    cases m <;> simp [placeCount_cons_place, placeCount_cons_remove, Nat.add_comm]

private theorem exists_place_of_notMem_mem {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {ms : List (Move V)} {D : Finset V} (h : (blackPebbleGame G S).MTr ∅ ms D)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ ms.length) {v : V}
    (hv₁ : v ∉ configAt ∅ ms t₁) (hv₂ : v ∈ configAt ∅ ms t₂) :
    ∃ t, t₁ ≤ t ∧ t < t₂ ∧ ms[t]? = some (.place v) ∧ ∀ u, G.Adj u v → u ∈ configAt ∅ ms t := by
  induction t₂, ht₁₂ using Nat.le_induction with
  | base => exact absurd hv₂ hv₁
  | @succ t₂ ht ih =>
    by_cases hv_prev : v ∈ configAt ∅ ms t₂
    · obtain ⟨t, ht1, ht2, hm, hp⟩ := ih (Nat.le_of_succ_le ht₂) hv_prev
      exact ⟨t, ht1, by omega, hm, hp⟩
    · obtain ⟨m, hm, htr⟩ := tr_configAt h (Nat.lt_of_succ_le ht₂)
      obtain ⟨rfl, hp⟩ := blackStep_place_of_notMem_mem htr.1 hv_prev hv₂
      exact ⟨t₂, ht, Nat.lt_succ_self t₂, hm, hp⟩

private theorem exists_place_along_path_aux {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {ms : List (Move V)} {D : Finset V} (h : (blackPebbleGame G S).MTr ∅ ms D)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ ms.length)
    (f : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1)))
    (hnot : ∀ i, 1 ≤ i → i ≤ m → f i ∉ configAt ∅ ms t₁)
    (hmem : f m ∈ configAt ∅ ms t₂) :
    ∀ d i, i + d = m → 1 ≤ i →
      ∃ t, t₁ ≤ t ∧ t < t₂ ∧ ms[t]? = some (.place (f i)) ∧
        ∀ u, G.Adj u (f i) → u ∈ configAt ∅ ms t := by
  intro d
  induction d with
  | zero =>
    intro i hi hm
    have him : i = m := by omega
    subst him
    exact exists_place_of_notMem_mem h ht₁₂ ht₂ (hnot i hm le_rfl) hmem
  | succ d ih =>
    intro i hi h1i
    obtain ⟨t', ht1', ht2', -, hp'⟩ := ih (i + 1) (by omega) (by omega)
    have hfi_mem : f i ∈ configAt ∅ ms t' := hp' (f i) (hadj i (by omega))
    have hfi_not : f i ∉ configAt ∅ ms t₁ := hnot i h1i (by omega)
    obtain ⟨t, ht1, ht2, hm, hp⟩ :=
      exists_place_of_notMem_mem h ht1' (by omega) hfi_not hfi_mem
    exact ⟨t, ht1, by omega, hm, hp⟩

private theorem exists_place_along_path {V : Type*} [DecidableEq V] {G : Digraph V} {S : ℕ}
    {ms : List (Move V)} {D : Finset V} (h : (blackPebbleGame G S).MTr ∅ ms D)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ ms.length)
    (f : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (f i) (f (i + 1)))
    (hnot : ∀ i, 1 ≤ i → i ≤ m → f i ∉ configAt ∅ ms t₁)
    (hmem : f m ∈ configAt ∅ ms t₂) :
    ∀ i, 1 ≤ i → i ≤ m → ∃ t, t₁ ≤ t ∧ t < t₂ ∧ ms[t]? = some (.place (f i)) := by
  intro i h1i him
  obtain ⟨t, ht1, ht2, hm, -⟩ :=
    exists_place_along_path_aux h ht₁₂ ht₂ f m hadj hnot hmem (m - i) i (by omega) h1i
  exact ⟨t, ht1, ht2, hm⟩

private def outputPlaceSet {k : ℕ} (ms : List (Move (Bool × Fin (2 ^ k))))
    (y : Fin (2 ^ k)) : Finset ℕ :=
  (Finset.range ms.length).filter fun t =>
    (match ms[t]? with
      | some (.place (true, y')) => decide (y' = y)
      | _ => false) = true

private theorem mem_outputPlaceSet {k : ℕ} {ms : List (Move (Bool × Fin (2 ^ k)))}
    {y : Fin (2 ^ k)} {t : ℕ} :
    t ∈ outputPlaceSet ms y ↔ t < ms.length ∧ ms[t]? = some (.place (true, y)) := by
  simp only [outputPlaceSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨ht, hm⟩
    refine ⟨ht, ?_⟩
    cases h : ms[t]? with
    | none => simp [h] at hm
    | some m =>
      cases m with
      | place v =>
        rcases v with ⟨b, y'⟩
        cases b
        · simp [h] at hm
        · simp only [h, decide_eq_true_eq] at hm
          subst hm
          rfl
      | remove _ => simp [h] at hm
  · rintro ⟨ht, hm⟩
    exact ⟨ht, by simp [hm]⟩

private theorem outputPlaceSet_nonempty_aux {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    ∀ d (y : ℕ) (hy : y < 2 ^ k), y + d = 2 ^ k - 1 →
      ∃ t < ms.length, ms[t]? = some (.place (true, ⟨y, hy⟩)) ∧
        ∀ u, (bitRevDAG k).Adj u (true, ⟨y, hy⟩) → u ∈ configAt ∅ ms t := by
  intro d
  induction d with
  | zero =>
    intro y hy hyd
    have hy' : y = 2 ^ k - 1 := by omega
    subst hy'
    have hmem : (true, ⟨2 ^ k - 1, hy⟩) ∈ configAt ∅ ms ms.length := by
      rw [configAt_length h]
      exact hsink
    obtain ⟨t, -, ht2, hm, hp⟩ := exists_place_of_notMem_mem h (Nat.zero_le _) le_rfl
      (by simp [configAt]) hmem
    exact ⟨t, ht2, hm, hp⟩
  | succ d ih =>
    intro y hy hyd
    have hy1 : y + 1 < 2 ^ k := by omega
    obtain ⟨t', ht', -, hp'⟩ := ih (y + 1) hy1 (by omega)
    have hym : (true, ⟨y, hy⟩) ∈ configAt ∅ ms t' :=
      hp' (true, ⟨y, hy⟩) (bitRevDAG_adj_tt.2 rfl)
    obtain ⟨t, -, ht2, hm, hp⟩ := exists_place_of_notMem_mem h (Nat.zero_le _) (by omega)
      (by simp [configAt]) hym
    exact ⟨t, by omega, hm, hp⟩

private theorem outputPlaceSet_nonempty {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (y : Fin (2 ^ k)) : (outputPlaceSet ms y).Nonempty := by
  obtain ⟨t, ht, hm, -⟩ :=
    outputPlaceSet_nonempty_aux h hsink (2 ^ k - 1 - y.val) y.val y.isLt (by omega)
  exact ⟨t, mem_outputPlaceSet.2 ⟨ht, hm⟩⟩

private noncomputable def firstOutputStep {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (y : Fin (2 ^ k)) : ℕ :=
  (outputPlaceSet ms y).min' (outputPlaceSet_nonempty h hsink y)

private theorem firstOutputStep_spec {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (y : Fin (2 ^ k)) :
    firstOutputStep h hsink y < ms.length ∧
      ms[firstOutputStep h hsink y]? = some (.place (true, y)) :=
  mem_outputPlaceSet.1 (Finset.min'_mem (outputPlaceSet ms y) (outputPlaceSet_nonempty h hsink y))

private theorem input_mem_at_firstOutputStep {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (y : Fin (2 ^ k)) :
    (false, bitRev k y) ∈ configAt ∅ ms (firstOutputStep h hsink y) := by
  obtain ⟨ht, hm⟩ := firstOutputStep_spec h hsink y
  obtain ⟨m, hm', htr⟩ := tr_configAt h ht
  rw [hm] at hm'
  have hmeq : m = .place (true, y) := Option.some.inj hm'.symm
  subst hmeq
  exact blackStep_place_pred htr.1 (false, bitRev k y) (bitRevDAG_adj_ft.2 rfl)

private theorem firstOutputStep_strictMono {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    StrictMono (firstOutputStep h hsink) := by
  have hsucc : ∀ (y : ℕ) (hy : y + 1 < 2 ^ k),
      firstOutputStep h hsink ⟨y, by omega⟩ < firstOutputStep h hsink ⟨y + 1, hy⟩ := by
    intro y hy
    set t₂ := firstOutputStep h hsink ⟨y + 1, hy⟩
    obtain ⟨ht₂, hm₂⟩ := firstOutputStep_spec h hsink ⟨y + 1, hy⟩
    obtain ⟨m, hm', htr⟩ := tr_configAt h ht₂
    rw [hm₂] at hm'
    have hmeq : m = .place (true, ⟨y + 1, hy⟩) := Option.some.inj hm'.symm
    subst hmeq
    have hym : (true, ⟨y, by omega⟩) ∈ configAt ∅ ms t₂ :=
      blackStep_place_pred htr.1 (true, ⟨y, by omega⟩) (bitRevDAG_adj_tt.2 rfl)
    obtain ⟨t, -, htlt, hm, -⟩ := exists_place_of_notMem_mem h (Nat.zero_le _) (by omega)
      (by simp [configAt]) hym
    exact (Finset.min'_le _ _ (mem_outputPlaceSet.2 ⟨by omega, hm⟩)).trans_lt htlt
  intro y₁ y₂ hy
  obtain ⟨d, hd⟩ : ∃ d, y₁.val + (d + 1) = y₂.val := ⟨y₂.val - y₁.val - 1, by omega⟩
  have key : ∀ d a b (ha : a < 2 ^ k) (hb : b < 2 ^ k), a + (d + 1) = b →
      firstOutputStep h hsink ⟨a, ha⟩ < firstOutputStep h hsink ⟨b, hb⟩ := by
    intro d
    induction d with
    | zero =>
      intro a b ha hb hab
      have hba : b = a + 1 := by omega
      subst hba
      exact hsucc a hb
    | succ d ih =>
      intro a b ha hb hab
      have hba : b = a + (d + 1) + 1 := by omega
      subst hba
      exact (ih a (a + (d + 1)) ha (by omega) rfl).trans (hsucc (a + (d + 1)) hb)
  exact key d y₁.val y₂.val y₁.isLt y₂.isLt hd

/-! ## Lengauer–Tarjan universal `(2 ^ k) ^ 2 ≤ 16 * (S + 1) * T` tradeoff -/

private theorem pow_le_placeCount {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    2 ^ k ≤ placeCount ms := by
  calc
    2 ^ k = (Finset.univ : Finset (Fin (2 ^ k))).card := (Finset.card_fin (2 ^ k)).symm
    _ ≤ (placeStepSet ms).card := by
      refine Finset.card_le_card_of_injOn (firstOutputStep h hsink) ?_ ?_
      · intro y _
        obtain ⟨ht, hm⟩ := firstOutputStep_spec h hsink y
        exact mem_placeStepSet.2 ⟨ht, (true, y), hm⟩
      · intro y₁ _ y₂ _ heq
        exact (firstOutputStep_strictMono h hsink).injective heq
    _ = placeCount ms := card_placeStepSet ms

private theorem tradeoff_small_budget {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (hsmall : 2 ^ k < 4 * (S + 1)) :
    (2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms := by
  have hT := pow_le_placeCount h hsink
  calc
    (2 ^ k) ^ 2 = 2 ^ k * 2 ^ k := sq _
    _ ≤ 4 * (S + 1) * placeCount ms := Nat.mul_le_mul hsmall.le hT
    _ ≤ 16 * (S + 1) * placeCount ms := by
      gcongr
      omega

private theorem disjoint_of_lt {α : Type*} {P : ℕ → Prop} {f : ∀ n, P n → Finset α}
    (hlt : ∀ n₁ h₁ n₂ h₂, n₁ < n₂ → Disjoint (f n₁ h₁) (f n₂ h₂))
    {n₁ n₂ : ℕ} (h₁ : P n₁) (h₂ : P n₂) (hne : n₁ ≠ n₂) : Disjoint (f n₁ h₁) (f n₂ h₂) := by
  rcases lt_or_gt_of_ne hne with h12 | h21
  · exact hlt n₁ h₁ n₂ h₂ h12
  · exact (hlt n₂ h₂ n₁ h₁ h21).symm

private theorem mul_pow_lt {k a q : ℕ} (ha : a ≤ k) (hq : q < 2 ^ (k - a)) :
    q * 2 ^ a < 2 ^ k := by
  have h1 := dyadic_index_lt ha hq (Nat.two_pow_pos a)
  omega

private theorem succ_mul_pow_sub_one_lt {k a q : ℕ} (ha : a ≤ k) (hq : q < 2 ^ (k - a)) :
    (q + 1) * 2 ^ a - 1 < 2 ^ k := by
  have hmul : (q + 1) * 2 ^ a ≤ 2 ^ (k - a) * 2 ^ a := Nat.mul_le_mul_right _ hq
  have hpow : 2 ^ (k - a) * 2 ^ a = 2 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  have hpos : 0 < (q + 1) * 2 ^ a := Nat.mul_pos (Nat.succ_pos q) (Nat.two_pow_pos a)
  omega

private theorem dyadic_inputIdx_lt {k a q j i : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) (hj : j < 2 ^ a) (hi : i ≤ 2 ^ (k - a)) :
    (j - 1) * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val + i < 2 ^ k := by
  have hrq : (bitRev (k - a) ⟨q, hq⟩).val < 2 ^ (k - a) := (bitRev (k - a) ⟨q, hq⟩).isLt
  have hB_stride : 2 ^ a * 2 ^ (k - a) = 2 ^ k := by
    rw [← pow_add, Nat.add_sub_cancel' ha]
  have hB2 : 2 ≤ 2 ^ a := Nat.le_self_pow ha_pos.ne' 2
  have hmul : (j - 1 + 2) * 2 ^ (k - a) ≤ 2 ^ a * 2 ^ (k - a) :=
    Nat.mul_le_mul_right _ (by omega)
  have hexp : (j - 1 + 2) * 2 ^ (k - a) =
      (j - 1) * 2 ^ (k - a) + 2 ^ (k - a) + 2 ^ (k - a) := by ring
  omega

private def dyadicInputBlock {k a q : ℕ} (ha_pos : 0 < a) (ha : a ≤ k) (hq : q < 2 ^ (k - a))
    (j : ℕ) (hj : j < 2 ^ a) : Finset (Fin (2 ^ k)) :=
  (Finset.Icc 1 (2 ^ (k - a))).image fun i =>
    if hi : i ≤ 2 ^ (k - a) then
      ⟨(j - 1) * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val + i,
        dyadic_inputIdx_lt ha_pos ha hq hj hi⟩
    else ⟨0, Nat.two_pow_pos k⟩

private theorem card_dyadicInputBlock {k a q j : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) (hj : j < 2 ^ a) :
    (dyadicInputBlock ha_pos ha hq j hj).card = 2 ^ (k - a) := by
  dsimp only [dyadicInputBlock]
  rw [Finset.card_image_of_injOn]
  · simp
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂
    dsimp only at heq
    rw [dite_eq_left hi₁.2, dite_eq_left hi₂.2] at heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    omega

private theorem disjoint_dyadicInputBlock {k a q : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁ ∧ j₁ < 2 ^ a) (hj₂ : 1 ≤ j₂ ∧ j₂ < 2 ^ a)
    (hne : j₁ ≠ j₂) :
    Disjoint (dyadicInputBlock ha_pos ha hq j₁ hj₁.2) (dyadicInputBlock ha_pos ha hq j₂ hj₂.2) := by
  refine disjoint_of_lt (P := fun j => 1 ≤ j ∧ j < 2 ^ a)
    (f := fun j hj => dyadicInputBlock ha_pos ha hq j hj.2) ?_ hj₁ hj₂ hne
  intro n₁ hn₁ n₂ hn₂ h12
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [dyadicInputBlock, Finset.mem_image, Finset.mem_Icc] at hx₁ hx₂
  obtain ⟨i₁, hi₁, hxi₁⟩ := hx₁
  obtain ⟨i₂, hi₂, hxi₂⟩ := hx₂
  rw [dite_eq_left hi₁.2] at hxi₁
  rw [dite_eq_left hi₂.2] at hxi₂
  have hv := congrArg Fin.val (hxi₁.trans hxi₂.symm)
  dsimp only at hv
  have hmul : (n₁ - 1 + 1) * 2 ^ (k - a) ≤ (n₂ - 1) * 2 ^ (k - a) :=
    Nat.mul_le_mul_right _ (by omega)
  have hsucc : (n₁ - 1 + 1) * 2 ^ (k - a) = (n₁ - 1) * 2 ^ (k - a) + 2 ^ (k - a) := by ring
  omega

private theorem card_empty_dyadicInputBlocks_ge {k a q S : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) {C : Finset (Bool × Fin (2 ^ k))} (hC : C.card ≤ S) :
    2 ^ a - 1 - S ≤
      ((Finset.Ico 1 (2 ^ a)).filter fun j =>
        if hj : j < 2 ^ a then Disjoint ((dyadicInputBlock ha_pos ha hq j hj).image (false, ·)) C
        else False).card := by
  classical
  set emptyJ := (Finset.Ico 1 (2 ^ a)).filter fun j =>
    if hj : j < 2 ^ a then Disjoint ((dyadicInputBlock ha_pos ha hq j hj).image (false, ·)) C
    else False
  set hitJ := (Finset.Ico 1 (2 ^ a)).filter fun j =>
    if hj : j < 2 ^ a then ¬ Disjoint ((dyadicInputBlock ha_pos ha hq j hj).image (false, ·)) C
    else True
  have hhit_le : hitJ.card ≤ S := by
    refine le_trans ?_ hC
    have hex : ∀ j ∈ hitJ, ∃ p ∈ C,
        ∃ hj : j < 2 ^ a, p ∈ (dyadicInputBlock ha_pos ha hq j hj).image (false, ·) := by
      intro j hj
      simp only [hitJ, Finset.mem_filter, Finset.mem_Ico] at hj
      rw [dite_eq_left hj.1.2] at hj
      obtain ⟨p, hp1, hp2⟩ := Finset.not_disjoint_iff.1 hj.2
      exact ⟨p, hp2, hj.1.2, hp1⟩
    choose witness hw_mem hw_lt hw_blk using hex
    refine Finset.card_le_card_of_injOn (fun j =>
        if hj : j ∈ hitJ then witness j hj else (false, ⟨0, Nat.two_pow_pos k⟩))
      (fun j hj => by
        dsimp only
        rw [dite_eq_left (Finset.mem_coe.1 hj)]
        exact hw_mem j hj)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        dsimp only at heq
        rw [dite_eq_left (Finset.mem_coe.1 hj₁), dite_eq_left (Finset.mem_coe.1 hj₂)] at heq
        obtain ⟨x₁, hx₁, hpx₁⟩ := Finset.mem_image.1 (heq ▸ hw_blk j₁ hj₁)
        obtain ⟨x₂, hx₂, hpx₂⟩ := Finset.mem_image.1 (hw_blk j₂ hj₂)
        have hxeq : x₁ = x₂ := congrArg Prod.snd (hpx₁.trans hpx₂.symm)
        subst hxeq
        by_contra hne
        have hj₁_m := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₁).1
        have hj₂_m := Finset.mem_Ico.1 (Finset.mem_filter.1 hj₂).1
        exact (Finset.disjoint_left.1
          (disjoint_dyadicInputBlock ha_pos ha hq ⟨hj₁_m.1, hw_lt j₁ hj₁⟩ ⟨hj₂_m.1, hw_lt j₂ hj₂⟩
            hne) hx₁) hx₂)
  have hsum : emptyJ.card + hitJ.card = (Finset.Ico 1 (2 ^ a)).card := by
    have hunion : emptyJ ∪ hitJ = Finset.Ico 1 (2 ^ a) := by
      ext j
      simp only [emptyJ, hitJ, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
      · intro hj
        by_cases hd : Disjoint ((dyadicInputBlock ha_pos ha hq j hj.2).image (false, ·)) C
        · exact Or.inl ⟨hj, by
            rw [dite_eq_left hj.2]
            exact hd⟩
        · exact Or.inr ⟨hj, by
            rw [dite_eq_left hj.2]
            exact hd⟩
    have hdisj : Disjoint emptyJ hitJ := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      simp only [emptyJ, hitJ, Finset.mem_filter, Finset.mem_Ico] at hj₁ hj₂
      rw [dite_eq_left hj₁.1.2] at hj₁ hj₂
      exact hj₂.2 hj₁.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hico : (Finset.Ico 1 (2 ^ a)).card = 2 ^ a - 1 := Nat.card_Ico 1 (2 ^ a)
  omega

private theorem dyadicInputBlock_endpoint_mem_range {k a q S j : ℕ} (ha_pos : 0 < a)
    (ha : a ≤ k) (hq : q < 2 ^ (k - a)) (hj1 : 1 ≤ j) (hjB : j < 2 ^ a)
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    let xj : Fin (2 ^ k) :=
      ⟨(j - 1) * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val + 2 ^ (k - a),
        dyadic_inputIdx_lt ha_pos ha hq hjB le_rfl⟩
    firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩ <
        firstOutputStep h hsink (bitRev k xj) ∧
      firstOutputStep h hsink (bitRev k xj) ≤
        firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩ := by
  intro xj
  set τ := firstOutputStep h hsink
  have hτ_mono := firstOutputStep_strictMono h hsink
  have hxj_val : xj.val = j * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val := by
    have hmul : (j - 1) * 2 ^ (k - a) + 2 ^ (k - a) = j * 2 ^ (k - a) := by
      have : j = (j - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    dsimp only [xj]
    omega
  have hyj_val : (bitRev k xj).val = q * 2 ^ a + (bitRev a ⟨j, hjB⟩).val :=
    bitRev_dyadic_stride ha hq ⟨j, hjB⟩ hxj_val
  have hrev_pos : 1 ≤ (bitRev a ⟨j, hjB⟩).val := by
    by_contra h0
    have hz : bitRev a ⟨j, hjB⟩ = 0 := Fin.ext <| by
      rw [Fin.val_zero]
      omega
    have h0' :=
      (Function.Involutive.injective (@bitRev_bitRev a)) (hz.trans (bitRev_zero_arg a).symm)
    have hv0 := congrArg Fin.val h0'
    dsimp only at hv0
    omega
  have hyj_hi : (bitRev k xj).val ≤ (q + 1) * 2 ^ a - 1 := by
    have hrev_lt := (bitRev a ⟨j, hjB⟩).isLt
    have hq1 : (q + 1) * 2 ^ a = q * 2 ^ a + 2 ^ a := by ring
    omega
  refine ⟨hτ_mono (Fin.lt_def.2 <| by
      dsimp only
      rw [hyj_val]
      omega), ?_⟩
  rcases eq_or_lt_of_le hyj_hi with heq | hlt
  · have : bitRev k xj = ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩ := Fin.ext heq
    rw [this]
  · exact (hτ_mono (Fin.lt_def.2 hlt)).le

private theorem exists_place_of_mem_empty_dyadicInputBlock {k a q S j : ℕ} (ha_pos : 0 < a)
    (ha : a ≤ k) (hq : q < 2 ^ (k - a)) (hj1 : 1 ≤ j) (hjB : j < 2 ^ a)
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (hdisj : Disjoint ((dyadicInputBlock ha_pos ha hq j hjB).image (false, ·))
      (configAt ∅ ms (firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩)))
    {x : Fin (2 ^ k)} (hx : x ∈ dyadicInputBlock ha_pos ha hq j hjB) :
    ∃ t ∈ placeStepSet ms ∩
        Finset.Ico (firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩)
          (firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩),
      ms[t]? = some (.place (false, x)) := by
  set τ := firstOutputStep h hsink
  set t₀ := τ ⟨q * 2 ^ a, mul_pow_lt ha hq⟩
  set stride := 2 ^ (k - a)
  simp only [dyadicInputBlock, Finset.mem_image, Finset.mem_Icc] at hx
  obtain ⟨i, hi_icc, hxi⟩ := hx
  rw [dite_eq_left hi_icc.2] at hxi
  let xj : Fin (2 ^ k) :=
    ⟨(j - 1) * 2 ^ (k - a) + (bitRev (k - a) ⟨q, hq⟩).val + 2 ^ (k - a),
      dyadic_inputIdx_lt ha_pos ha hq hjB le_rfl⟩
  let yj := bitRev k xj
  obtain ⟨ht₀_lt, hτy_le⟩ :=
    dyadicInputBlock_endpoint_mem_range ha_pos ha hq hj1 hjB h hsink
  change t₀ < τ yj at ht₀_lt
  change τ yj ≤ _ at hτy_le
  let f : ℕ → Bool × Fin (2 ^ k) := fun s =>
    if hs : s ≤ stride then
      (false, ⟨(j - 1) * stride + (bitRev (k - a) ⟨q, hq⟩).val + s,
        dyadic_inputIdx_lt ha_pos ha hq hjB hs⟩)
    else (false, ⟨0, Nat.two_pow_pos k⟩)
  have hhadj : ∀ s < stride, (bitRevDAG k).Adj (f s) (f (s + 1)) := fun s hs => by
    dsimp only [f]
    rw [dite_eq_left hs.le, dite_eq_left (Nat.succ_le_of_lt hs), bitRevDAG_adj_ff]
    dsimp only
    omega
  have hhnot : ∀ s, 1 ≤ s → s ≤ stride → f s ∉ configAt ∅ ms t₀ := fun s hs1 hs2 => by
    dsimp only [f]
    rw [dite_eq_left hs2]
    refine Finset.disjoint_left.1 hdisj (Finset.mem_image.2 ⟨_, ?_, rfl⟩)
    exact Finset.mem_image.2 ⟨s, Finset.mem_Icc.2 ⟨hs1, hs2⟩, by rw [dite_eq_left hs2]⟩
  have hfm : f stride ∈ configAt ∅ ms (τ yj) := by
    dsimp only [f]
    rw [dite_eq_left le_rfl]
    have hmem := input_mem_at_firstOutputStep h hsink yj
    rwa [bitRev_bitRev xj] at hmem
  have ht₂_le : τ yj ≤ ms.length := (firstOutputStep_spec h hsink yj).1.le
  obtain ⟨t, ht_lo, ht_hi, hm⟩ :=
    exists_place_along_path h ht₀_lt.le ht₂_le f stride hhadj hhnot hfm i hi_icc.1 hi_icc.2
  have hfi_eq : f i = (false, x) := by
    dsimp only [f]
    rw [dite_eq_left hi_icc.2, hxi]
  rw [hfi_eq] at hm
  exact ⟨t, Finset.mem_inter.2
    ⟨mem_placeStepSet.2 ⟨by omega, (false, x), hm⟩,
      Finset.mem_Ico.2 ⟨ht_lo, lt_of_lt_of_le ht_hi hτy_le⟩⟩, hm⟩

private theorem block_place_lower_bound {k a q S : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    (hq : q < 2 ^ (k - a)) {ms : List (Move (Bool × Fin (2 ^ k)))}
    {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    (2 ^ a - 1 - S) * 2 ^ (k - a) ≤
      (placeStepSet ms ∩
        Finset.Ico (firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩)
          (firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩)).card := by
  classical
  set t₀ := firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩
  set blk := Finset.Ico t₀
    (firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩)
  set emptyJ := (Finset.Ico 1 (2 ^ a)).filter fun j =>
    if hj : j < 2 ^ a then
      Disjoint ((dyadicInputBlock ha_pos ha hq j hj).image (false, ·)) (configAt ∅ ms t₀)
    else False
  have hempty_ge : 2 ^ a - 1 - S ≤ emptyJ.card :=
    card_empty_dyadicInputBlocks_ge ha_pos ha hq
      (card_configAt_le h (firstOutputStep_spec h hsink _).1.le)
  let Vq : Finset (Fin (2 ^ k)) :=
    emptyJ.biUnion fun j => if hj : j < 2 ^ a then dyadicInputBlock ha_pos ha hq j hj else ∅
  have hVq_card : Vq.card = emptyJ.card * 2 ^ (k - a) := by
    dsimp only [Vq]
    rw [Finset.card_biUnion]
    · refine Finset.sum_const_nat fun j hj => ?_
      have hjlt : j < 2 ^ a := (Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1).2
      rw [dite_eq_left hjlt]
      exact card_dyadicInputBlock ha_pos ha hq hjlt
    · intro j₁ hj₁ j₂ hj₂ hne
      have hj₁' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)).1
      have hj₂' := Finset.mem_Ico.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hj₂)).1
      dsimp only [Function.onFun]
      rw [dite_eq_left hj₁'.2, dite_eq_left hj₂'.2]
      exact disjoint_dyadicInputBlock ha_pos ha hq hj₁' hj₂' hne
  have hex : ∀ x ∈ Vq, ∃ t ∈ placeStepSet ms ∩ blk, ms[t]? = some (.place (false, x)) := by
    intro x hxVq
    simp only [Vq, Finset.mem_biUnion] at hxVq
    obtain ⟨j, hj_mem, hx_blk⟩ := hxVq
    have hj_ico := Finset.mem_Ico.1 (Finset.mem_filter.1 hj_mem).1
    rw [dite_eq_left hj_ico.2] at hx_blk
    have hdisj_j : Disjoint ((dyadicInputBlock ha_pos ha hq j hj_ico.2).image (false, ·))
        (configAt ∅ ms t₀) := by
      have hf := (Finset.mem_filter.1 hj_mem).2
      rwa [dite_eq_left hj_ico.2] at hf
    exact exists_place_of_mem_empty_dyadicInputBlock ha_pos ha hq hj_ico.1 hj_ico.2 h hsink
      hdisj_j hx_blk
  choose stepFn hstep_mem hstep_eq using hex
  have hcard_Vq : Vq.card ≤ (placeStepSet ms ∩ blk).card := by
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ Vq then stepFn x hx else 0)
      (fun x hx => by
        dsimp only
        rw [dite_eq_left (Finset.mem_coe.1 hx)]
        exact hstep_mem x hx)
      (fun x₁ hx₁ x₂ hx₂ heq => by
        dsimp only at heq
        rw [dite_eq_left (Finset.mem_coe.1 hx₁), dite_eq_left (Finset.mem_coe.1 hx₂)] at heq
        have hmv : Move.place (false, x₁) = Move.place (false, x₂) :=
          Option.some.inj ((heq ▸ hstep_eq x₁ hx₁).symm.trans (hstep_eq x₂ hx₂))
        cases hmv
        rfl)
  exact ((Nat.mul_le_mul_right _ hempty_ge).trans_eq hVq_card.symm).trans hcard_Vq

private theorem disjoint_blockSteps {k a S : ℕ} (ha : a ≤ k)
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    {q₁ q₂ : ℕ} (hq₁ : q₁ < 2 ^ (k - a)) (hq₂ : q₂ < 2 ^ (k - a)) (hne : q₁ ≠ q₂) :
    Disjoint
      (Finset.Ico (firstOutputStep h hsink ⟨q₁ * 2 ^ a, mul_pow_lt ha hq₁⟩)
        (firstOutputStep h hsink ⟨(q₁ + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq₁⟩))
      (Finset.Ico (firstOutputStep h hsink ⟨q₂ * 2 ^ a, mul_pow_lt ha hq₂⟩)
        (firstOutputStep h hsink ⟨(q₂ + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq₂⟩)) := by
  refine disjoint_of_lt (P := fun q => q < 2 ^ (k - a))
    (f := fun q hq =>
      Finset.Ico (firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩)
        (firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩))
    ?_ hq₁ hq₂ hne
  intro n₁ hn₁ n₂ hn₂ h12
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [Finset.mem_Ico] at ht₁ ht₂
  have hmul : (n₁ + 1) * 2 ^ a ≤ n₂ * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) h12
  have hpos : 0 < (n₁ + 1) * 2 ^ a := Nat.mul_pos (Nat.succ_pos n₁) (Nat.two_pow_pos a)
  have hτlt := firstOutputStep_strictMono h hsink
    (Fin.lt_def.2 (by
        change (n₁ + 1) * 2 ^ a - 1 < n₂ * 2 ^ a
        omega) :
      (⟨(n₁ + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hn₁⟩ : Fin (2 ^ k)) <
        ⟨n₂ * 2 ^ a, mul_pow_lt ha hn₂⟩)
  omega

private theorem sum_blocks_place_lower_bound {k a S : ℕ} (ha_pos : 0 < a) (ha : a ≤ k)
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D) :
    2 ^ (k - a) * ((2 ^ a - 1 - S) * 2 ^ (k - a)) ≤ placeCount ms := by
  set stride := 2 ^ (k - a)
  let blockSteps (q : ℕ) (hq : q < stride) : Finset ℕ :=
    Finset.Ico (firstOutputStep h hsink ⟨q * 2 ^ a, mul_pow_lt ha hq⟩)
      (firstOutputStep h hsink ⟨(q + 1) * 2 ^ a - 1, succ_mul_pow_sub_one_lt ha hq⟩)
  rw [← card_placeStepSet ms]
  have hunion_sub : (Finset.range stride).biUnion
      (fun q => if hq : q < stride then placeStepSet ms ∩ blockSteps q hq else ∅) ⊆
      placeStepSet ms := by
    intro t ht
    simp only [Finset.mem_biUnion, Finset.mem_range] at ht
    obtain ⟨q, hq, htq⟩ := ht
    rw [dite_eq_left hq] at htq
    exact (Finset.mem_inter.1 htq).1
  have hcard_bi : ((Finset.range stride).biUnion
      (fun q => if hq : q < stride then placeStepSet ms ∩ blockSteps q hq else ∅)).card =
      ∑ q ∈ Finset.range stride,
        (if hq : q < stride then (placeStepSet ms ∩ blockSteps q hq).card else 0) := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.mem_range] at hq
      rw [dite_eq_left hq, dite_eq_left hq]
    · intro q₁ hq₁ q₂ hq₂ hne
      simp only [Finset.mem_coe, Finset.mem_range] at hq₁ hq₂
      dsimp only [Function.onFun]
      rw [dite_eq_left hq₁, dite_eq_left hq₂]
      exact (disjoint_blockSteps ha h hsink hq₁ hq₂ hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
  have hsum_ge : stride * ((2 ^ a - 1 - S) * stride) ≤ ∑ q ∈ Finset.range stride,
      (if hq : q < stride then (placeStepSet ms ∩ blockSteps q hq).card else 0) := by
    calc
      stride * ((2 ^ a - 1 - S) * stride) =
          ∑ _q ∈ Finset.range stride, (2 ^ a - 1 - S) * stride := by
        rw [Finset.sum_const_nat fun _ _ => rfl, Finset.card_range]
      _ ≤ ∑ q ∈ Finset.range stride,
            (if hq : q < stride then (placeStepSet ms ∩ blockSteps q hq).card else 0) := by
        refine Finset.sum_le_sum fun q hq => ?_
        rw [Finset.mem_range] at hq
        rw [dite_eq_left hq]
        exact block_place_lower_bound ha_pos ha hq h hsink
  exact hsum_ge.trans (hcard_bi ▸ Finset.card_le_card hunion_sub)

private theorem tradeoff_large_budget {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {D : Finset (Bool × Fin (2 ^ k))}
    (h : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms D) (hsink : bitRevSink k ∈ D)
    (hlarge : 4 * (S + 1) ≤ 2 ^ k) :
    (2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms := by
  set a : ℕ := Nat.clog 2 (2 * (S + 1))
  set B : ℕ := 2 ^ a
  set stride : ℕ := 2 ^ (k - a)
  have hS1_gt : 1 < 2 * (S + 1) := by omega
  have ha_pos : 0 < a := Nat.clog_pos (by omega) hS1_gt
  have hB_ge : 2 * (S + 1) ≤ B := Nat.le_pow_clog (by omega) (2 * (S + 1))
  have hB_half_lt : 2 ^ (a - 1) < 2 * (S + 1) := Nat.pow_pred_clog_lt_self 2 hS1_gt
  have hB_lt : B < 4 * (S + 1) := by
    have hpow : B = 2 * 2 ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := by omega
      change 2 ^ a = 2 * 2 ^ (a - 1)
      conv_lhs => rw [ha1, pow_succ']
    omega
  have ha_le : a ≤ k := by
    by_contra hka
    have hle : 2 ^ k ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (Nat.not_le.1 hka).le
    omega
  have hB_stride : B * stride = 2 ^ k := by
    dsimp only [B, stride]
    rw [← pow_add, Nat.add_sub_cancel' ha_le]
  have hsum_le : stride * ((B - 1 - S) * stride) ≤ placeCount ms :=
    sum_blocks_place_lower_bound ha_pos ha_le h hsink
  have hS1_le : S + 1 ≤ B - 1 - S := by omega
  have hB2_le : B ^ 2 ≤ 16 * (S + 1) ^ 2 := by
    have : B ≤ 4 * (S + 1) := hB_lt.le
    nlinarith
  have hmul : B ^ 2 * (2 ^ k) ^ 2 ≤ B ^ 2 * (16 * (S + 1) * placeCount ms) := by
    calc
      B ^ 2 * (2 ^ k) ^ 2 ≤ 16 * (S + 1) ^ 2 * (2 ^ k) ^ 2 :=
        Nat.mul_le_mul_right ((2 ^ k) ^ 2) hB2_le
      _ = B ^ 2 * (16 * (S + 1) * (stride * ((S + 1) * stride))) := by
        rw [← hB_stride]
        ring
      _ ≤ B ^ 2 * (16 * (S + 1) * (stride * ((B - 1 - S) * stride))) := by gcongr
      _ ≤ B ^ 2 * (16 * (S + 1) * placeCount ms) := by gcongr
  exact Nat.le_of_mul_le_mul_left hmul (pow_pos (by omega) 2)

/-- **Lengauer–Tarjan time–space tradeoff on `BitRev_k`** ([LengauerTarjan1982]):
for every `k : ℕ`, every pebble budget `S : ℕ`, and every valid Nordström no-sliding black
pebbling walk `ms` on `bitRevDAG k` from `∅` reaching `bitRevSink k`,
`(2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms`. -/
theorem bitRevDAG_time_space_tradeoff {k S : ℕ}
    {ms : List (Move (Bool × Fin (2 ^ k)))} {C : Finset (Bool × Fin (2 ^ k))}
    (hwalk : (blackPebbleGame (bitRevDAG k) S).MTr ∅ ms C)
    (hsink : bitRevSink k ∈ C) :
    (2 ^ k) ^ 2 ≤ 16 * (S + 1) * placeCount ms := by
  by_cases hsmall : 2 ^ k < 4 * (S + 1)
  · exact tradeoff_small_budget hwalk hsink hsmall
  · exact tradeoff_large_budget hwalk hsink (Nat.not_lt.1 hsmall)

/-! ## Tight endpoints: exact price `3` (for `1 ≤ k`), `S = 3` walk, and `S = n + 1` walk -/

/-- Two pebbles cannot black-pebble `bitRevDAG k` when `1 ≤ k`. -/
theorem three_le_of_blackPebblable_bitRevDAG {k S : ℕ} (hk : 1 ≤ k)
    (h : BlackPebblable (bitRevDAG k) S (bitRevSink k)) : 3 ≤ S := by
  have h2 : 2 ≤ 2 ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk
  let ypred : Bool × Fin (2 ^ k) := (true, ⟨2 ^ k - 2, by omega⟩)
  let xpred : Bool × Fin (2 ^ k) := (false, bitRev k ⟨2 ^ k - 1, by omega⟩)
  have hF : ForcesPebbles (bitRevDAG k) Set.univ (bitRevSink k) 3 :=
    forcesPebbles_three (y := ypred) (z := xpred)
      (by
        dsimp only [ypred, bitRevSink]
        rw [bitRevDAG_adj_tt]
        dsimp only
        omega)
      (by
        dsimp only [xpred, bitRevSink]
        exact bitRevDAG_adj_ft.2 rfl)
      (fun heq => by
        have hf : ypred.1 = xpred.1 := congrArg Prod.fst heq
        dsimp only [xpred, ypred] at hf
        exact Bool.noConfusion hf)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
  exact hF.le_of_blackPebblable (unblocked_empty (wellFounded_bitRevDAG k) _) h

private theorem blackStep_place_input {k : ℕ} {C : Finset (Bool × Fin (2 ^ k))}
    {x : Fin (2 ^ k)} (hpred : ∀ z : Fin (2 ^ k), z.val + 1 = x.val → (false, z) ∈ C) :
    BlackStep (bitRevDAG k) C (.place (false, x)) (insert (false, x) C) :=
  .place fun u hu => by
    rcases u with ⟨b, z⟩
    cases b
    · exact hpred z (bitRevDAG_adj_ff.1 hu)
    · exact False.elim (bitRevDAG_not_adj_tf hu)

private theorem blackStep_place_output {k : ℕ} {C : Finset (Bool × Fin (2 ^ k))}
    {y : Fin (2 ^ k)} (hin : (false, bitRev k y) ∈ C)
    (hprev : ∀ z : Fin (2 ^ k), z.val + 1 = y.val → (true, z) ∈ C) :
    BlackStep (bitRevDAG k) C (.place (true, y)) (insert (true, y) C) :=
  .place fun u hu => by
    rcases u with ⟨b, z⟩
    cases b
    · exact bitRevDAG_adj_ft.1 hu ▸ hin
    · exact hprev z (bitRevDAG_adj_tt.1 hu)

private theorem exists_mTr_input_with_frozen {k : ℕ} (F : Finset (Bool × Fin (2 ^ k)))
    (hF_card : F.card ≤ 1) (hF_in : ∀ x, (false, x) ∉ F) (x : ℕ) (hx : x < 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) 3).MTr F ms (insert (false, ⟨x, hx⟩) F) ∧
      placeCount ms = x + 1 := by
  induction x with
  | zero =>
    refine ⟨[.place (false, ⟨0, hx⟩)], .stepL ⟨blackStep_place_input (fun _ h => by
        dsimp only at h
        omega),
      (Finset.card_insert_le _ _).trans (by omega)⟩ .refl, by simp⟩
  | succ x ih =>
    obtain ⟨ms, hms, hcnt⟩ := ih (by omega)
    let px : Bool × Fin (2 ^ k) := (false, ⟨x, by omega⟩)
    let px1 : Bool × Fin (2 ^ k) := (false, ⟨x + 1, hx⟩)
    have hne : px1 ≠ px := fun heq => by
      have hv := congrArg (fun p => p.2.val) heq
      dsimp only [px, px1] at hv
      omega
    have hplace : (blackPebbleGame (bitRevDAG k) 3).Tr (insert px F) (.place px1)
        (insert px1 (insert px F)) :=
      ⟨blackStep_place_input fun z hz => by
          have hzx : z = ⟨x, by omega⟩ := Fin.ext <| by
            dsimp only at hz ⊢
            omega
          rw [hzx]
          exact Finset.mem_insert_self px F,
        by finset_card⟩
    have herase : (insert px1 (insert px F)).erase px = insert px1 F := by
      rw [Finset.erase_insert_of_ne hne, Finset.erase_insert (hF_in _)]
    have hrem : (blackPebbleGame (bitRevDAG k) 3).Tr (insert px1 (insert px F)) (.remove px)
        (insert px1 F) :=
      ⟨herase ▸ .remove, (Finset.card_insert_le _ _).trans (by omega)⟩
    refine ⟨ms ++ [.place px1, .remove px], hms.comp _ (.stepL hplace (.stepL hrem .refl)), ?_⟩
    rw [placeCount_append, hcnt, placeCount_cons_place, placeCount_cons_remove, placeCount_nil]

private theorem exists_mTr_output_three_zero {k : ℕ} (hm : 0 < 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) 3).MTr ∅ ms {(true, ⟨0, hm⟩)} ∧
      placeCount ms = 2 := by
  let p0 : Bool × Fin (2 ^ k) := (false, ⟨0, hm⟩)
  let q0 : Bool × Fin (2 ^ k) := (true, ⟨0, hm⟩)
  obtain ⟨ms, hms, hcnt⟩ :=
    exists_mTr_input_with_frozen (k := k) ∅ (by simp) (fun _ => Finset.notMem_empty _) 0 hm
  have hplace : (blackPebbleGame (bitRevDAG k) 3).Tr (insert p0 ∅) (.place q0) (insert q0 {p0}) :=
    ⟨blackStep_place_output
        (by
          rw [show bitRev k ⟨0, hm⟩ = ⟨0, hm⟩ from bitRev_zero_arg k]
          simp [p0])
        (fun _ h => by
          dsimp only at h
          omega),
      Finset.card_le_two.trans (by omega)⟩
  have herase : (insert q0 {p0} : Finset (Bool × Fin (2 ^ k))).erase p0 = {q0} := by
    rw [Finset.erase_insert_of_ne (by simp [q0, p0]), Finset.erase_singleton]
    rfl
  have hrem : (blackPebbleGame (bitRevDAG k) 3).Tr (insert q0 {p0}) (.remove p0) {q0} :=
    ⟨herase ▸ .remove, by simp⟩
  refine ⟨ms ++ [.place q0, .remove p0], hms.comp _ (.stepL hplace (.stepL hrem .refl)), ?_⟩
  rw [placeCount_append, hcnt, placeCount_cons_place, placeCount_cons_remove, placeCount_nil]

private theorem exists_mTr_output_three_step {k m : ℕ} (hm : m + 1 < 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) 3).MTr
        {(true, ⟨m, by omega⟩)} ms {(true, ⟨m + 1, hm⟩)} ∧
      placeCount ms = (bitRev k ⟨m + 1, hm⟩).val + 2 := by
  let F : Finset (Bool × Fin (2 ^ k)) := {(true, ⟨m, by omega⟩)}
  let ym1 : Fin (2 ^ k) := ⟨m + 1, hm⟩
  let x := bitRev k ym1
  let px : Bool × Fin (2 ^ k) := (false, x)
  let pm : Bool × Fin (2 ^ k) := (true, ⟨m, by omega⟩)
  let pm1 : Bool × Fin (2 ^ k) := (true, ym1)
  obtain ⟨ms₂, hms₂, hcnt₂⟩ :=
    exists_mTr_input_with_frozen (k := k) F (by simp [F])
      (fun z hz => by simp [F] at hz) x.val x.isLt
  have hplace : (blackPebbleGame (bitRevDAG k) 3).Tr (insert px F) (.place pm1)
      (insert pm1 (insert px F)) :=
    ⟨blackStep_place_output (Finset.mem_insert_self px F) fun z hz => by
        have hzm : z = ⟨m, by omega⟩ := Fin.ext <| by
          dsimp only [ym1] at hz ⊢
          omega
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (Prod.ext rfl hzm)),
      by
        dsimp only [F]
        finset_card⟩
  have herase1 : (insert pm1 (insert px F)).erase px = {pm1, pm} := by
    rw [Finset.erase_insert_of_ne (by simp [pm1, px]), Finset.erase_insert (by simp [F, px])]
  have hrem1 : (blackPebbleGame (bitRevDAG k) 3).Tr (insert pm1 (insert px F)) (.remove px)
      {pm1, pm} := ⟨herase1 ▸ .remove, Finset.card_le_two.trans (by omega)⟩
  have hne : pm1 ≠ pm := fun heq => by
    have hv := congrArg (fun p => p.2.val) heq
    dsimp only [pm1, ym1, pm] at hv
    omega
  have herase2 : ({pm1, pm} : Finset (Bool × Fin (2 ^ k))).erase pm = {pm1} := by
    rw [Finset.erase_insert_of_ne hne, Finset.erase_singleton]
    rfl
  have hrem2 : (blackPebbleGame (bitRevDAG k) 3).Tr {pm1, pm} (.remove pm) {pm1} :=
    ⟨herase2 ▸ .remove, by simp⟩
  refine ⟨ms₂ ++ [.place pm1, .remove px, .remove pm],
    hms₂.comp _ (.stepL hplace (.stepL hrem1 (.stepL hrem2 .refl))), ?_⟩
  rw [placeCount_append, hcnt₂, placeCount_cons_place, placeCount_cons_remove,
    placeCount_cons_remove, placeCount_nil]

private theorem exists_mTr_output_three (k m : ℕ) (hm : m < 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) 3).MTr ∅ ms {(true, ⟨m, hm⟩)} ∧
      placeCount ms =
        (∑ y ∈ Finset.range (m + 1),
          (bitRev k ⟨y % 2 ^ k, Nat.mod_lt y (Nat.two_pow_pos k)⟩).val) + 2 * (m + 1) := by
  induction m with
  | zero =>
    obtain ⟨ms, hms, hcnt⟩ := exists_mTr_output_three_zero hm
    refine ⟨ms, hms, ?_⟩
    rw [hcnt, Finset.sum_range_one]
    have h0 : (bitRev k ⟨0 % 2 ^ k, Nat.mod_lt 0 (Nat.two_pow_pos k)⟩).val = 0 :=
      congrArg Fin.val (bitRev_zero_arg k)
    omega
  | succ m ih =>
    obtain ⟨ms₁, hms₁, hcnt₁⟩ := ih (by omega)
    obtain ⟨ms₂, hms₂, hcnt₂⟩ := exists_mTr_output_three_step hm
    refine ⟨ms₁ ++ ms₂, hms₁.comp _ hms₂, ?_⟩
    rw [placeCount_append, hcnt₁, hcnt₂]
    conv_rhs => rw [Finset.sum_range_succ]
    have hxv : (bitRev k ⟨(m + 1) % 2 ^ k, Nat.mod_lt (m + 1) (Nat.two_pow_pos k)⟩).val =
        (bitRev k ⟨m + 1, hm⟩).val :=
      congrArg (fun t => (bitRev k t).val) (Fin.ext (Nat.mod_eq_of_lt hm))
    rw [hxv]
    omega

private theorem sum_bitRev_range (k : ℕ) :
    (∑ y ∈ Finset.range (2 ^ k),
      (bitRev k ⟨y % 2 ^ k, Nat.mod_lt y (Nat.two_pow_pos k)⟩).val) =
      2 ^ k * (2 ^ k - 1) / 2 := by
  have hfin : (∑ y ∈ Finset.range (2 ^ k),
      (bitRev k ⟨y % 2 ^ k, Nat.mod_lt y (Nat.two_pow_pos k)⟩).val) =
      ∑ y : Fin (2 ^ k), (bitRev k y).val := by
    rw [← Fin.sum_univ_eq_sum_range (fun y =>
      (bitRev k ⟨y % 2 ^ k, Nat.mod_lt y (Nat.two_pow_pos k)⟩).val)]
    refine Finset.sum_congr rfl fun y _ =>
      congrArg (fun t => (bitRev k t).val) (Fin.ext (Nat.mod_eq_of_lt y.isLt))
  rw [hfin]
  let e : Fin (2 ^ k) ≃ Fin (2 ^ k) := ⟨bitRev k, bitRev k, bitRev_bitRev, bitRev_bitRev⟩
  have heq : ∑ y : Fin (2 ^ k), (bitRev k y).val = ∑ y : Fin (2 ^ k), y.val :=
    Fintype.sum_equiv e _ Fin.val fun _ => rfl
  rw [heq, Fin.sum_univ_eq_sum_range (fun y : ℕ => y), Finset.sum_range_id]

private theorem mul_pred_div_two_add (n : ℕ) (hn : 1 ≤ n) :
    n * (n - 1) / 2 + 2 * n = n * (n + 3) / 2 := by
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _
    · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, Nat.mul_div_cancel_left _ (by omega)]
  have hprod : n * (n + 3) = 2 * (q + 2 * n) := by
    have hsub : n * (n - 1) + n = n * n := by
      have : (n - 1) + 1 = n := by omega
      calc
        n * (n - 1) + n = n * ((n - 1) + 1) := by ring
        _ = n * n := by rw [this]
    linarith
  rw [hprod, Nat.mul_div_cancel_left _ (by omega)]

/-- Explicit no-sliding `S = 3` black-pebbling walk on `bitRevDAG k` using `n * (n + 3) / 2`
placements. -/
theorem exists_mTr_bitRevDAG_three (k : ℕ) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) 3).MTr ∅ ms {bitRevSink k} ∧
      placeCount ms = 2 ^ k * (2 ^ k + 3) / 2 := by
  have hpos := Nat.two_pow_pos k
  obtain ⟨ms, hms, hcnt⟩ := exists_mTr_output_three k (2 ^ k - 1) (Nat.sub_lt hpos Nat.zero_lt_one)
  have hsub : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hpos
  rw [hsub, sum_bitRev_range, mul_pred_div_two_add (2 ^ k) hpos] at hcnt
  exact ⟨ms, hms, hcnt⟩

/-- Exact black pebbling price `3` on `bitRevDAG k` for every `1 ≤ k`. -/
theorem blackPebblingPrice_bitRevDAG {k : ℕ} (hk : 1 ≤ k) :
    blackPebblingPrice (bitRevDAG k) (bitRevSink k) = 3 := by
  obtain ⟨ms, hms, -⟩ := exists_mTr_bitRevDAG_three k
  exact blackPebblingPrice_eq ⟨ms, {bitRevSink k}, hms, Finset.mem_singleton_self _⟩
    fun _ hs => three_le_of_blackPebblable_bitRevDAG hk hs

/-- Base case `k = 0`: `bitRevDAG 0` is a single edge, so its black pebbling price is `2`. -/
theorem blackPebblingPrice_bitRevDAG_zero :
    blackPebblingPrice (bitRevDAG 0) (bitRevSink 0) = 2 := by
  have hadj : (bitRevDAG 0).Adj (false, 0) (bitRevSink 0) :=
    bitRevDAG_adj_ft.2 (Fin.eq_zero _)
  have h1 : (blackPebbleGame (bitRevDAG 0) 2).Tr ∅ (.place (false, 0)) {(false, 0)} :=
    ⟨blackStep_place_input fun _ h => by
        rw [Fin.val_zero] at h
        omega,
      by simp⟩
  have h2 : (blackPebbleGame (bitRevDAG 0) 2).Tr {(false, 0)} (.place (bitRevSink 0))
      {bitRevSink 0, (false, 0)} :=
    ⟨blackStep_place_output
        (by
          rw [Finset.mem_singleton]
          exact Prod.ext rfl (Fin.eq_zero _))
        (fun z h => by
          have := z.isLt
          dsimp only at h
          omega),
      Finset.card_le_two⟩
  exact blackPebblingPrice_eq
    ⟨[.place (false, 0), .place (bitRevSink 0)], {bitRevSink 0, (false, 0)},
      .stepL h1 (.stepL h2 .refl), Finset.mem_insert_self _ _⟩
    fun _ hs => hs.two_le_of_adj hadj

private def inputPrefix {k : ℕ} (m : ℕ) : Finset (Bool × Fin (2 ^ k)) :=
  Finset.univ.filter fun p => p.1 = false ∧ p.2.val < m

private def inputSuffix {k : ℕ} (y : ℕ) : Finset (Bool × Fin (2 ^ k)) :=
  Finset.univ.filter fun p => p.1 = false ∧ y ≤ (bitRev k p.2).val

private def linearState {k : ℕ} (y : ℕ) : Finset (Bool × Fin (2 ^ k)) :=
  (if hy : 0 < y ∧ y ≤ 2 ^ k then {(true, ⟨y - 1, by omega⟩)} else ∅) ∪ inputSuffix y

private theorem card_inputSuffix_le {k y : ℕ} : (inputSuffix (k := k) y).card ≤ 2 ^ k - y := by
  rw [← Nat.card_Ico y (2 ^ k)]
  refine Finset.card_le_card_of_injOn (fun p => (bitRev k p.2).val) ?_ ?_
  · intro p hp
    simp only [inputSuffix, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_Ico.2 ⟨hp.2, (bitRev k p.2).isLt⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [inputSuffix, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      at hp₁ hp₂
    exact Prod.ext (hp₁.1.trans hp₂.1.symm)
      ((Function.Involutive.injective (@bitRev_bitRev k)) (Fin.ext heq))

private theorem card_linearState_le {k y : ℕ} (hy : y ≤ 2 ^ k) :
    (linearState (k := k) y).card ≤ 2 ^ k := by
  dsimp only [linearState]
  have hle := Finset.card_union_le
    (if hy' : 0 < y ∧ y ≤ 2 ^ k then ({(true, ⟨y - 1, by omega⟩)} : Finset _) else ∅)
    (inputSuffix (k := k) y)
  have hsuf := card_inputSuffix_le (k := k) (y := y)
  by_cases hy0 : 0 < y
  · rw [dite_eq_left ⟨hy0, hy⟩] at hle ⊢
    rw [Finset.card_singleton] at hle
    omega
  · rw [dite_eq_right (by omega)] at hle ⊢
    rw [Finset.card_empty, zero_add] at hle
    omega

private theorem erase_inputSuffix {k y : ℕ} (hy : y < 2 ^ k) :
    (inputSuffix (k := k) y).erase (false, bitRev k ⟨y, hy⟩) = inputSuffix (y + 1) := by
  ext ⟨b, z⟩
  simp only [inputSuffix, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, rfl, hz⟩
    refine ⟨rfl, ?_⟩
    have hne_val : (bitRev k z).val ≠ y := fun hval => by
      have hrev : bitRev k z = ⟨y, hy⟩ := Fin.ext hval
      exact hne (Prod.ext rfl (by simpa only [bitRev_bitRev] using congrArg (bitRev k) hrev))
    omega
  · rintro ⟨rfl, hz⟩
    refine ⟨fun heq => ?_, rfl, by omega⟩
    have hzv : z = bitRev k ⟨y, hy⟩ := congrArg Prod.snd heq
    rw [hzv, bitRev_bitRev] at hz
    change y + 1 ≤ y at hz
    omega

private theorem exists_mTr_inputPrefix {k : ℕ} (m : ℕ) (hm : m ≤ 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).MTr ∅ ms (inputPrefix m) ∧
      placeCount ms = m := by
  induction m with
  | zero =>
    have h0 : inputPrefix (k := k) 0 = ∅ := by
      ext p
      simp [inputPrefix]
    exact ⟨[], h0 ▸ .refl, rfl⟩
  | succ m ih =>
    obtain ⟨ms, hms, hcnt⟩ := ih (by omega)
    let pm : Bool × Fin (2 ^ k) := (false, ⟨m, hm⟩)
    have hins : insert pm (inputPrefix m) = inputPrefix (m + 1) := by
      ext ⟨b, z⟩
      simp only [inputPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, pm]
      constructor
      · rintro (heq | ⟨rfl, hz⟩)
        · rcases Prod.ext_iff.1 heq with ⟨rfl, hz⟩
          have hzv : z.val = m := congrArg Fin.val hz
          exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hz⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hz with hlt | heq
        · exact Or.inr ⟨rfl, hlt⟩
        · exact Or.inl (Prod.ext rfl (Fin.ext heq))
    have hcard : (inputPrefix (k := k) (m + 1)).card ≤ 2 ^ k + 1 := by
      have hsub : inputPrefix (k := k) (m + 1) ⊆
          (Finset.univ : Finset (Fin (2 ^ k))).image (false, ·) := fun p hp => by
        simp only [inputPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, Prod.ext hp.1.symm rfl⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
    have hstep : (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).Tr (inputPrefix m) (.place pm)
        (inputPrefix (m + 1)) :=
      ⟨hins ▸ blackStep_place_input fun z hz => by
          simp only [inputPrefix, Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only at hz
          omega,
        hcard⟩
    refine ⟨ms ++ [.place pm], hms.stepR _ hstep, ?_⟩
    rw [placeCount_append, hcnt, placeCount_cons_place, placeCount_nil]

private theorem linearState_place_step {k y : ℕ} (hy : y < 2 ^ k) :
    (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).Tr (linearState y) (.place (true, ⟨y, hy⟩))
      (insert (true, ⟨y, hy⟩) (linearState y)) := by
  have hcard_st : (linearState (k := k) y).card ≤ 2 ^ k := card_linearState_le hy.le
  refine ⟨blackStep_place_output
      (Finset.mem_union_right _ (by
        simp only [inputSuffix, Finset.mem_filter, Finset.mem_univ, true_and, bitRev_bitRev]
        exact le_rfl))
      (fun z hz => by
        have hy0 : 0 < y := by
          dsimp only at hz
          omega
        refine Finset.mem_union_left _ ?_
        rw [dite_eq_left ⟨hy0, hy.le⟩, Finset.mem_singleton]
        exact Prod.ext rfl <| Fin.ext <| by
          dsimp only at hz ⊢
          omega),
    (Finset.card_insert_le _ _).trans (by omega)⟩

private theorem exists_mTr_linearState_step {k y : ℕ} (hy : y < 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).MTr
        (linearState y) ms (linearState (y + 1)) ∧ placeCount ms = 1 := by
  let py : Bool × Fin (2 ^ k) := (true, ⟨y, hy⟩)
  let qy : Bool × Fin (2 ^ k) := (false, bitRev k ⟨y, hy⟩)
  have hcard_st : (linearState (k := k) y).card ≤ 2 ^ k := card_linearState_le hy.le
  have hplace := linearState_place_step hy
  let mid : Finset (Bool × Fin (2 ^ k)) :=
    (if hy' : 0 < y ∧ y ≤ 2 ^ k then {(true, ⟨y - 1, by omega⟩)} else ∅) ∪
      insert py (inputSuffix (k := k) (y + 1))
  have hmid : (insert py (linearState y)).erase qy = mid := by
    ext p
    dsimp only [linearState, mid]
    rw [← erase_inputSuffix hy]
    rcases eq_or_ne p qy with rfl | hpne
    · have hU : qy ∉ (if hy' : 0 < y ∧ y ≤ 2 ^ k then ({(true, ⟨y - 1, by omega⟩)} : Finset _)
          else ∅) := by
        split_ifs <;> simp [qy]
      simp [py, qy, hU]
    · simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union]
      tauto
  have hrem1 : (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).Tr (insert py (linearState y))
      (.remove qy) mid :=
    ⟨hmid ▸ .remove, by
      rw [← hmid]
      finset_card⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hmid_eq : mid = linearState 1 := by
      dsimp only [mid, linearState]
      rw [dite_eq_right (by omega), Finset.empty_union, dite_eq_left ⟨Nat.zero_lt_one, hy⟩]
      ext ⟨b, z⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Nat.sub_self, py]
    exact ⟨[.place py, .remove qy], .stepL hplace (.stepL (hmid_eq ▸ hrem1) .refl), by simp⟩
  · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy0
    let py0 : Bool × Fin (2 ^ k) := (true, ⟨y - 1, by omega⟩)
    have hne : py ≠ py0 := fun heq => by
      have hv := congrArg (fun p => p.2.val) heq
      dsimp only [py, py0] at hv
      omega
    have herase2 : mid.erase py0 = linearState (y + 1) := by
      dsimp only [mid, linearState]
      rw [dite_eq_left ⟨hy_pos, hy.le⟩, dite_eq_left ⟨Nat.succ_pos y, hy⟩,
        Finset.erase_union_distrib, Finset.erase_singleton, Finset.empty_union,
        Finset.erase_insert_of_ne hne,
        Finset.erase_eq_of_notMem (by simp [inputSuffix, py0])]
      ext ⟨b, z⟩
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Nat.add_sub_cancel, py]
    have hrem2 : (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).Tr mid (.remove py0)
        (linearState (y + 1)) :=
      ⟨herase2 ▸ .remove, (card_linearState_le hy).trans (Nat.le_succ _)⟩
    exact ⟨[.place py, .remove qy, .remove py0],
      .stepL hplace (.stepL hrem1 (.stepL hrem2 .refl)), by simp⟩

private theorem exists_mTr_linearState {k : ℕ} (y : ℕ) (hy : y ≤ 2 ^ k) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).MTr (linearState 0) ms (linearState y) ∧
      placeCount ms = y := by
  induction y with
  | zero => exact ⟨[], .refl, rfl⟩
  | succ y ih =>
    obtain ⟨ms₁, hms₁, hcnt₁⟩ := ih (by omega)
    obtain ⟨ms₂, hms₂, hcnt₂⟩ := exists_mTr_linearState_step (k := k) (y := y) hy
    exact ⟨ms₁ ++ ms₂, hms₁.comp _ hms₂, by rw [placeCount_append, hcnt₁, hcnt₂]⟩

/-- Explicit linear-time `S = 2 ^ k + 1` black-pebbling walk on `bitRevDAG k` using `2 * 2 ^ k`
placements. -/
theorem exists_mTr_bitRevDAG_linear (k : ℕ) :
    ∃ ms, (blackPebbleGame (bitRevDAG k) (2 ^ k + 1)).MTr ∅ ms {bitRevSink k} ∧
      placeCount ms = 2 * 2 ^ k := by
  obtain ⟨ms₁, hms₁, hcnt₁⟩ := exists_mTr_inputPrefix (k := k) (2 ^ k) le_rfl
  obtain ⟨ms₂, hms₂, hcnt₂⟩ := exists_mTr_linearState (k := k) (2 ^ k) le_rfl
  have hpre : inputPrefix (k := k) (2 ^ k) = linearState 0 := by
    ext ⟨b, z⟩
    simp only [inputPrefix, linearState, inputSuffix, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.lt_irrefl, ↓reduceDIte, Finset.empty_union, Nat.zero_le, and_true]
    exact ⟨fun ⟨hb, _⟩ => hb, fun hb => ⟨hb, z.isLt⟩⟩
  have hlin : linearState (k := k) (2 ^ k) = {bitRevSink k} := by
    ext ⟨b, z⟩
    simp only [linearState, inputSuffix, bitRevSink, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [dite_eq_left ⟨Nat.two_pow_pos k, le_rfl⟩, Finset.mem_singleton]
    exact ⟨fun h => h.elim id fun ⟨_, hge⟩ => absurd hge (not_le_of_gt (bitRev k z).isLt), Or.inl⟩
  refine ⟨ms₁ ++ ms₂, (hpre ▸ hms₁).comp _ (hlin ▸ hms₂), ?_⟩
  rw [placeCount_append, hcnt₁, hcnt₂]
  ring

end Cslib.Pebbling
