/-
Copyright (c) 2026 Nissan Hajaj, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Monotone.Formula
public import CslibFrontier.Computability.Communication.KarchmerWigderson
public import CslibFrontier.Computability.Communication.Partition
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.Weight

/-!
# The Universal Relation and Monotone Universal Relation

This file formalizes the universal relation (`UniversalRel`) and its monotone counterpart
(`MonotoneUniversalRel`) in the Karchmer–Wigderson communication framework
[KarchmerWigderson1990], [KarchmerRazWigderson1995], [HastadWigderson1993].

Given two Boolean strings `x, y : α → Bool`, the **universal relation** `UniversalRel α` asks the
players to output an index `i : α` satisfying `DiffersAt x y i` whenever `x ≠ y`. The **monotone
universal relation** `MonotoneUniversalRel α` asks for an index `i : α` satisfying
`ExceedsAt x y i` whenever `∃ j, ExceedsAt x y j`.

For `2 ≤ n`, any rectangle partition solving `UniversalRel (Fin n)` has strictly more than
`2 ^ (n - 1)` pieces (`two_pow_pred_lt_size_of_universalRel`), giving the deterministic
communication lower bound `n` (`le_ecomplexity_universalRel`). An explicit protocol in which Alice
sends her first `n - 1` bits and Bob replies with a `⌈log₂ n⌉`-bit differing index achieves depth
at most `(n - 1) + Nat.clog 2 n` for `1 ≤ n` (`ecomplexity_universalRel_le`). For
`MonotoneUniversalRel (Fin n)`, counting the middle Hamming slice yields a partition lower bound of
`Nat.choose n (n / 2)` (`choose_le_size_of_monotoneUniversalRel`) and a communication lower bound
of `Nat.clog 2 (Nat.choose n (n / 2))` (`clog_choose_le_ecomplexity_monotoneUniversalRel`). By the
Karchmer–Wigderson theorems, these relations upper-bound De Morgan and monotone formula depth
respectively (`formulaDepth_le_ecomplexity_universalRel`,
`eformulaDepth_le_ecomplexity_monotoneUniversalRel`).

## Main definitions

* `Cslib.Communication.UniversalRel`: the universal relation `x ≠ y → DiffersAt x y i`.
* `Cslib.Communication.MonotoneUniversalRel`: the monotone universal relation
  `(∃ j, ExceedsAt x y j) → ExceedsAt x y i`.
* `Cslib.Communication.universalRelUpperProtocol`: an explicit protocol solving
  `UniversalRel (Fin n)` with depth at most `(n - 1) + Nat.clog 2 n` (`0` when `n = 1`).

## Main results

* `Cslib.Communication.two_pow_pred_lt_size_of_universalRel`: for `2 ≤ n`, any rectangle partition
  solving `UniversalRel (Fin n)` has strictly more than `2 ^ (n - 1)` pieces.
* `Cslib.Communication.le_ecomplexity_universalRel`: for `2 ≤ n`,
  `(n : ℕ∞) ≤ Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ`.
* `Cslib.Communication.ecomplexity_universalRel_le`: for `1 ≤ n`,
  `Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ` is at most
  `n - 1 + Nat.clog 2 n`.
* `Cslib.Communication.choose_le_size_of_monotoneUniversalRel`,
  `Cslib.Communication.clog_choose_le_ecomplexity_monotoneUniversalRel`: `Nat.choose n (n / 2)`
  partition lower bound and `Nat.clog 2 (Nat.choose n (n / 2))` depth lower bound on
  `MonotoneUniversalRel (Fin n)`.
* `Cslib.Communication.formulaDepth_le_ecomplexity_universalRel`,
  `Cslib.Communication.eformulaDepth_le_ecomplexity_monotoneUniversalRel`: De Morgan and monotone
  formula depth are bounded above by the communication complexities of `UniversalRel (Fin n)` and
  `MonotoneUniversalRel (Fin n)`.

## References

* [M. Karchmer and A. Wigderson, *Monotone circuits for connectivity require super-logarithmic
  depth*][KarchmerWigderson1990]
* [M. Karchmer, R. Raz, and A. Wigderson, *Super-logarithmic depth lower bounds via the direct
  sum in communication complexity*][KarchmerRazWigderson1995]
* [J. Håstad and A. Wigderson, *Composition of the Universal Relation*][HastadWigderson1993]
-/

public section

namespace Cslib.Communication

open Finset
open Cslib.BitString

section Core

variable {α : Type*}

/-- The universal relation on `α → Bool`: whenever `x ≠ y`, output a coordinate `i : α` where
`x i ≠ y i` (`DiffersAt x y i`). -/
def UniversalRel (α : Type*) (x y : α → Bool) (i : α) : Prop :=
  x ≠ y → DiffersAt x y i

@[simp] theorem universalRel_iff {x y : α → Bool} {i : α} :
    UniversalRel α x y i ↔ (x ≠ y → DiffersAt x y i) :=
  Iff.rfl

/-- The monotone universal relation on `α → Bool`: whenever `x` is not pointwise `≤ y`
(i.e. `∃ j, ExceedsAt x y j`), output a coordinate `i : α` with `x i = true` and `y i = false`. -/
def MonotoneUniversalRel (α : Type*) (x y : α → Bool) (i : α) : Prop :=
  (∃ j, ExceedsAt x y j) → ExceedsAt x y i

@[simp] theorem monotoneUniversalRel_iff {x y : α → Bool} {i : α} :
    MonotoneUniversalRel α x y i ↔ ((∃ j, ExceedsAt x y j) → ExceedsAt x y i) :=
  Iff.rfl

/-- On disjoint Boolean sets `A` and `B`, solving `UniversalRel α` is equivalent to solving
`DiffersAt`. -/
theorem solves_universalRel_iff_differsAt {p : Protocol (α → Bool) (α → Bool) α}
    {A B : Set (α → Bool)} (hdisj : Disjoint A B) :
    p.Solves (UniversalRel α) A B ↔ p.Solves DiffersAt A B :=
  ⟨fun hp x hx y hy => hp x hx y hy fun hxy => hdisj.le_bot ⟨hx, hxy ▸ hy⟩,
   fun hp x hx y hy _ => hp x hx y hy⟩

/-- On sets `A` and `B` where `∃ j, ExceedsAt x y j` holds on every pair in `A × B`, solving
`MonotoneUniversalRel α` is equivalent to solving `ExceedsAt`. -/
theorem solves_monotoneUniversalRel_iff_exceedsAt {p : Protocol (α → Bool) (α → Bool) α}
    {A B : Set (α → Bool)} (hsep : ∀ x ∈ A, ∀ y ∈ B, ∃ j, ExceedsAt x y j) :
    p.Solves (MonotoneUniversalRel α) A B ↔ p.Solves ExceedsAt A B :=
  ⟨fun hp x hx y hy => hp x hx y hy (hsep x hx y hy),
   fun hp x hx y hy _ => hp x hx y hy⟩

end Core

section LowerBoundUniversalRel

/-- Covering any finite set `S` of diagonal pairs `(z, z)` by the pieces of a rectangle partition
bounds `#S` by the sum of per-piece diagonal counts inside `S`. -/
private theorem card_le_sum_diagCount {X Z : Type*} (S : Finset X)
    (P : RectanglePartition X X Z)
    [∀ i, DecidablePred fun z : X => z ∈ P.alice i ∧ z ∈ P.bob i] :
    #S ≤ ∑ i : Fin P.size, #(S.filter fun z => z ∈ P.alice i ∧ z ∈ P.bob i) := by
  classical
  have hcov : S ⊆ Finset.univ.biUnion fun i : Fin P.size =>
      S.filter fun z => z ∈ P.alice i ∧ z ∈ P.bob i := fun z hz =>
    let ⟨i, hi, _⟩ := P.partition z z
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hz, hi⟩⟩
  exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le

/-- In any rectangle `A' × B'` valid for `UniversalRel (Fin n)` with output `j`, at most two
elements can belong to `A' ∩ B'`. -/
private theorem card_filter_diag_universalRel_le_two {n : ℕ} (j : Fin n)
    (A' B' : Set (Fin n → Bool)) [DecidablePred (· ∈ A')] [DecidablePred (· ∈ B')]
    (hrect : ∀ x ∈ A', ∀ y ∈ B', UniversalRel (Fin n) x y j) :
    (Finset.univ.filter fun z : Fin n → Bool => z ∈ A' ∧ z ∈ B').card ≤ 2 := by
  let s := Finset.univ.filter fun z : Fin n → Bool => z ∈ A' ∧ z ∈ B'
  have hinj : Set.InjOn (fun z : Fin n → Bool => z j) (s : Set (Fin n → Bool)) := by
    intro z₁ hz₁ z₂ hz₂ hbit
    simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    by_contra hne
    exact hrect z₁ hz₁.1 z₂ hz₂.2 hne hbit
  calc s.card = (Finset.image (fun z : Fin n → Bool => z j) s).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_univ _
    _ = 2 := Fintype.card_bool

/-- If a set `S` is separated at coordinate `j` from two distinct points `z₁, z₂` that themselves
differ at `j`, then `S ⊆ {z₁, z₂}` and hence `#(univ.filter (· ∈ S)) ≤ 2`. -/
private theorem card_filter_le_two_of_diff_two {n : ℕ} {j : Fin n}
    {S : Set (Fin n → Bool)} [DecidablePred (· ∈ S)] {z₁ z₂ : Fin n → Bool}
    (hbit : z₁ j ≠ z₂ j)
    (hdiff : ∀ x ∈ S, (x ≠ z₁ → x j ≠ z₁ j) ∧ (x ≠ z₂ → x j ≠ z₂ j)) :
    (Finset.univ.filter (· ∈ S)).card ≤ 2 := by
  have hsub : (Finset.univ.filter (· ∈ S)) ⊆ ({z₁, z₂} : Finset (Fin n → Bool)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hmem : x = z₁ ∨ x = z₂ := by
      by_contra hnot
      push Not at hnot
      have h₁ := (hdiff x hx).1 hnot.1
      have h₂ := (hdiff x hx).2 hnot.2
      cases hxbit : x j <;> cases h₁bit : z₁ j <;> cases h₂bit : z₂ j <;> simp_all
    rcases hmem with rfl | rfl <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- If a rectangle `A' × B'` valid for `UniversalRel (Fin n)` covers two distinct diagonal
elements `z₁, z₂ ∈ A' ∩ B'`, then both `A'` and `B'` have cardinality at most `2`. -/
private theorem card_filter_le_two_of_two_diag_universalRel {n : ℕ} {j : Fin n}
    {A' B' : Set (Fin n → Bool)} [DecidablePred (· ∈ A')] [DecidablePred (· ∈ B')]
    (hrect : ∀ x ∈ A', ∀ y ∈ B', UniversalRel (Fin n) x y j)
    {z₁ z₂ : Fin n → Bool} (hz : z₁ ≠ z₂) (h₁ : z₁ ∈ A' ∧ z₁ ∈ B') (h₂ : z₂ ∈ A' ∧ z₂ ∈ B') :
    (Finset.univ.filter (· ∈ A')).card ≤ 2 ∧ (Finset.univ.filter (· ∈ B')).card ≤ 2 :=
  have hbit : z₁ j ≠ z₂ j := hrect z₁ h₁.1 z₂ h₂.2 hz
  ⟨card_filter_le_two_of_diff_two hbit fun x hx =>
      ⟨fun h => hrect x hx z₁ h₁.2 h, fun h => hrect x hx z₂ h₂.2 h⟩,
   card_filter_le_two_of_diff_two hbit fun y hy =>
      ⟨fun h => (hrect z₁ h₁.1 y hy h.symm).symm, fun h => (hrect z₂ h₂.1 y hy h.symm).symm⟩⟩

/-- For `1 ≤ n`, any rectangle partition solving `UniversalRel (Fin n)` has at least `2 ^ (n - 1)`
pieces. -/
private theorem two_pow_pred_le_size_of_universalRel {n : ℕ} (hn : 1 ≤ n)
    (P : RectanglePartition (Fin n → Bool) (Fin n → Bool) (Fin n))
    (hP : ∀ i, ∀ x ∈ P.alice i, ∀ y ∈ P.bob i, UniversalRel (Fin n) x y (P.output i)) :
    2 ^ (n - 1) ≤ P.size := by
  classical
  have hcard : 2 ^ n ≤ ∑ i : Fin P.size,
      (Finset.univ.filter fun z : Fin n → Bool => z ∈ P.alice i ∧ z ∈ P.bob i).card := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      card_le_sum_diagCount (Finset.univ : Finset (Fin n → Bool)) P
  have hle : ∑ i : Fin P.size,
      (Finset.univ.filter fun z : Fin n → Bool => z ∈ P.alice i ∧ z ∈ P.bob i).card ≤
      2 * P.size :=
    (Finset.sum_le_sum fun i _ =>
      card_filter_diag_universalRel_le_two (P.output i) (P.alice i) (P.bob i) (hP i)).trans_eq
      (by simp [mul_comm])
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ k => simp [Nat.pow_succ, mul_comm]
  have hmul : 2 * 2 ^ (n - 1) ≤ 2 * P.size := hpow ▸ hcard.trans hle
  omega

/-- For `2 ≤ n`, any rectangle partition solving `UniversalRel (Fin n)` has strictly more than
`2 ^ (n - 1)` pieces. -/
theorem two_pow_pred_lt_size_of_universalRel {n : ℕ} (hn : 2 ≤ n)
    (P : RectanglePartition (Fin n → Bool) (Fin n → Bool) (Fin n))
    (hP : ∀ i, ∀ x ∈ P.alice i, ∀ y ∈ P.bob i, UniversalRel (Fin n) x y (P.output i)) :
    2 ^ (n - 1) < P.size := by
  classical
  have hge := two_pow_pred_le_size_of_universalRel (by omega) P hP
  by_contra hnot
  have heq : P.size = 2 ^ (n - 1) := by omega
  let diagCount (i : Fin P.size) : ℕ :=
    (Finset.univ.filter fun z : Fin n → Bool => z ∈ P.alice i ∧ z ∈ P.bob i).card
  have hle2 : ∀ i, diagCount i ≤ 2 := fun i =>
    card_filter_diag_universalRel_le_two (P.output i) (P.alice i) (P.bob i) (hP i)
  have hsum_ge : 2 ^ n ≤ ∑ i : Fin P.size, diagCount i := by
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      card_le_sum_diagCount (Finset.univ : Finset (Fin n → Bool)) P
  have h2 : ∑ _ : Fin P.size, 2 = 2 ^ n := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, heq]
    cases n with
    | zero => omega
    | succ m => rw [Nat.add_sub_cancel, Nat.pow_succ, mul_comm]
  have hall2 : ∀ i : Fin P.size, diagCount i = 2 := by
    intro i
    by_contra hne
    have hsum_lt := Finset.sum_lt_sum (fun j _ => hle2 j)
      ⟨i, Finset.mem_univ i, Nat.lt_of_le_of_ne (hle2 i) hne⟩
    omega
  have hrect_card : ∀ i : Fin P.size,
      (Finset.univ.filter (· ∈ P.alice i)).card *
        (Finset.univ.filter (· ∈ P.bob i)).card ≤ 4 := by
    intro i
    have htwo : 1 < diagCount i := by rw [hall2 i]; exact Nat.one_lt_two
    obtain ⟨z₁, hz₁, z₂, hz₂, hzne⟩ := Finset.one_lt_card.mp htwo
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    obtain ⟨hA, hB⟩ := card_filter_le_two_of_two_diag_universalRel (hP i) hzne hz₁ hz₂
    exact Nat.mul_le_mul hA hB
  have htotal : 2 ^ (2 * n) ≤ 4 * P.size := by
    have hsum := P.sum_eq_sum_rectangles (fun _ _ => (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    calc 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
      _ = ∑ i : Fin P.size,
            (Finset.univ.filter (· ∈ P.alice i)).card *
              (Finset.univ.filter (· ∈ P.bob i)).card := hsum
      _ ≤ ∑ _ : Fin P.size, 4 := Finset.sum_le_sum fun i _ => hrect_card i
      _ = 4 * P.size := by simp [mul_comm]
  have h4 : 4 * P.size = 2 ^ (n + 1) := by
    rw [heq, show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  have hlt_pow : 2 ^ (n + 1) < 2 ^ (2 * n) := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

/-- **Universal Relation Depth Lower Bound**: for `2 ≤ n`, the deterministic communication
complexity of `UniversalRel (Fin n)` is at least `n`. -/
theorem le_ecomplexity_universalRel {n : ℕ} (hn : 2 ≤ n) :
    (n : ℕ∞) ≤ Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  have hlt := two_pow_pred_lt_size_of_universalRel hn p.toRectanglePartition fun i x hx y hy => by
    simpa only [Protocol.toRectanglePartition] using
      hp.solves_leafOutput i x ⟨Set.mem_univ _, hx⟩ y ⟨Set.mem_univ _, hy⟩
  have hlt_exp : n - 1 < p.depth :=
    (Nat.pow_lt_pow_iff_right (by omega)).mp (hlt.trans_le p.leafCount_le_two_pow_depth)
  omega

/-- For `n = 1`, `UniversalRel (Fin 1)` is trivially solved in depth `0`. -/
theorem ecomplexity_universalRel_one :
    Protocol.ecomplexity (UniversalRel (Fin 1)) Set.univ Set.univ = 0 := by
  refine le_antisymm ?_ bot_le
  refine iInf_le_of_le ⟨Protocol.output 0, fun x _ y _ hne => ?_⟩ (by simp)
  rw [Protocol.run_output]
  intro h0
  apply hne
  ext i
  rcases Fin.eq_zero i with rfl
  exact h0

/-- For `n = 0`, `UniversalRel (Fin 0)` has no outputs, so `ecomplexity = ⊤`. -/
theorem ecomplexity_universalRel_zero :
    Protocol.ecomplexity (UniversalRel (Fin 0)) Set.univ Set.univ = ⊤ := by
  rw [eq_top_iff, Protocol.le_ecomplexity_iff]
  intro p _
  exact Fin.elim0 (p.run (Fin.elim0) (Fin.elim0))

end LowerBoundUniversalRel

section UpperBoundUniversalRel

/-- Recursive computable search for a coordinate `< j` where `x₀` and `y` differ, defaulting to
`Fin.last k`. -/
private def findUniversalDiffAux {k : ℕ} (x₀ : BitString k) (y : BitString (k + 1)) :
    (j : ℕ) → j ≤ k → Fin (k + 1)
  | 0, _ => Fin.last k
  | j + 1, hj =>
    let idx : Fin k := ⟨j, hj⟩
    if x₀ idx ≠ y idx.castSucc then idx.castSucc else findUniversalDiffAux x₀ y j (by omega)

/-- Bob's computable witness function for `UniversalRel (Fin (k + 1))` given Alice's first `k`
bits `x₀`. -/
private def findUniversalDiff {k : ℕ} (x₀ : BitString k) (y : BitString (k + 1)) : Fin (k + 1) :=
  findUniversalDiffAux x₀ y k le_rfl

private theorem findUniversalDiffAux_spec {k : ℕ} (x : BitString (k + 1)) (y : BitString (k + 1))
    (j : ℕ) (hj : j ≤ k) (hagree : ∀ i : Fin k, j ≤ i.val → x i.castSucc = y i.castSucc)
    (hne : x ≠ y) :
    let idx := findUniversalDiffAux (fun i : Fin k => x i.castSucc) y j hj
    x idx ≠ y idx := by
  induction j with
  | zero =>
    dsimp only [findUniversalDiffAux]
    intro hlast
    apply hne
    ext i
    refine Fin.lastCases hlast (fun i' => hagree i' (Nat.zero_le _)) i
  | succ j ih =>
    dsimp only [findUniversalDiffAux]
    split_ifs with hdiff
    · exact hdiff
    · apply ih (by omega)
      intro i hi
      rcases Nat.eq_or_lt_of_le hi with heq | hlt
      · have : (⟨j, hj⟩ : Fin k) = i := Fin.ext heq
        rw [← this]
        exact of_not_not hdiff
      · exact hagree i hlt

private theorem findUniversalDiff_spec {k : ℕ} (x y : BitString (k + 1)) (hne : x ≠ y) :
    let idx := findUniversalDiff (fun i : Fin k => x i.castSucc) y
    x idx ≠ y idx :=
  findUniversalDiffAux_spec x y k le_rfl (fun _ hi => absurd hi (by omega)) hne

/-- Constructive protocol solving `UniversalRel (Fin n)` (`1 ≤ n`) in depth at most
`(n - 1) + Nat.clog 2 n`: Alice sends the first `n - 1` bits, and Bob finds a differing index (or
the last index) and sends its `Nat.clog 2 n`-bit binary encoding. -/
def universalRelUpperProtocol (n : ℕ) (hn : 1 ≤ n) :
    Protocol (Fin n → Bool) (Fin n → Bool) (Fin n) :=
  match n, hn with
  | k + 1, _ =>
    Protocol.aliceSend k (fun x (i : Fin k) => x i.castSucc) fun x₀ =>
      Protocol.bobSend (Nat.clog 2 (k + 1))
        (fun y => BitString.indexBits (findUniversalDiff x₀ y))
        (fun code =>
          Protocol.output ⟨(BitString.equivFin (Nat.clog 2 (k + 1)) code : ℕ) % (k + 1),
            Nat.mod_lt _ (Nat.succ_pos k)⟩)

/-- `universalRelUpperProtocol` solves `UniversalRel (Fin n)` on all inputs. -/
theorem solves_universalRelUpperProtocol {n : ℕ} (hn : 1 ≤ n) :
    (universalRelUpperProtocol n hn).Solves (UniversalRel (Fin n)) Set.univ Set.univ := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  intro x _ y _ hne
  simp only [universalRelUpperProtocol, Protocol.run_aliceSend, Protocol.run_bobSend,
    Protocol.run_output]
  have hcode : (BitString.equivFin (Nat.clog 2 (k + 1))
      (BitString.indexBits (findUniversalDiff (fun i : Fin k => x i.castSucc) y)) : ℕ) =
      (findUniversalDiff (fun i : Fin k => x i.castSucc) y).val := by
    simp [BitString.indexBits]
  have hfin : (⟨(BitString.equivFin (Nat.clog 2 (k + 1))
      (BitString.indexBits (findUniversalDiff (fun i : Fin k => x i.castSucc) y)) : ℕ) % (k + 1),
      Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
      findUniversalDiff (fun i : Fin k => x i.castSucc) y := by
    ext
    simp only [hcode, Nat.mod_eq_of_lt (findUniversalDiff _ y).isLt]
  rw [hfin]
  exact findUniversalDiff_spec x y hne

/-- `universalRelUpperProtocol` has depth at most `(n - 1) + Nat.clog 2 n`. -/
theorem depth_universalRelUpperProtocol_le {n : ℕ} (hn : 1 ≤ n) :
    (universalRelUpperProtocol n hn).depth ≤ (n - 1) + Nat.clog 2 n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simp only [universalRelUpperProtocol]
  have hbob : ∀ x₀ : BitString k,
      (Protocol.bobSend (X := Fin (k + 1) → Bool) (Nat.clog 2 (k + 1))
        (fun y => BitString.indexBits (findUniversalDiff x₀ y))
        (fun code =>
          Protocol.output (⟨(BitString.equivFin (Nat.clog 2 (k + 1)) code : ℕ) % (k + 1),
            Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)))).depth ≤
        Nat.clog 2 (k + 1) + 0 :=
    fun _ => Protocol.depth_bobSend_le fun _ => le_rfl
  simpa only [Nat.add_zero, Nat.add_sub_cancel, Nat.succ_eq_add_one] using
    Protocol.depth_aliceSend_le hbob

/-- **Universal Relation Depth Upper Bound**: for `1 ≤ n`, `UniversalRel (Fin n)` is solved by a
protocol of depth at most `(n - 1) + Nat.clog 2 n`. -/
theorem ecomplexity_universalRel_le {n : ℕ} (hn : 1 ≤ n) :
    Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ ≤
      ((n - 1 + Nat.clog 2 n : ℕ) : ℕ∞) :=
  (Protocol.ecomplexity_le_depth (solves_universalRelUpperProtocol hn)).trans
    (Nat.cast_le.mpr (depth_universalRelUpperProtocol_le hn))

end UpperBoundUniversalRel

section MonotoneAndBooleanBridges

/-- Two distinct strings of equal Hamming weight differ in both directions (`ExceedsAt` holds in
both orders). -/
private theorem exists_exceedsAt_of_weight_eq {α : Type*} [Fintype α] {x y : α → Bool}
    (hw : weight x = weight y) (hne : x ≠ y) : ∃ j, ExceedsAt x y j := by
  by_contra hnot
  push Not at hnot
  apply hne
  refine BitString.eq_of_le_of_weight_eq (fun j => ?_) hw
  cases hx : x j <;> cases hy : y j
  · exact le_rfl
  · exact Bool.false_le true
  · exact absurd ⟨hx, hy⟩ (hnot j)
  · exact le_rfl

/-- Every valid rectangle for `MonotoneUniversalRel (Fin n)` contains at most one element of the
middle slice in `A' ∩ B'`. -/
private theorem card_filter_middleSlice_monotoneUniversalRel_le_one {n : ℕ} (j : Fin n)
    (A' B' : Set (Fin n → Bool)) [DecidablePred (· ∈ A')] [DecidablePred (· ∈ B')]
    (hrect : ∀ x ∈ A', ∀ y ∈ B', MonotoneUniversalRel (Fin n) x y j) :
    ((Finset.univ.filter fun z : Fin n → Bool => weight z = n / 2).filter
      fun z => z ∈ A' ∧ z ∈ B').card ≤ 1 := by
  refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
  by_contra hne
  have h12 : ∃ k, ExceedsAt z₁ z₂ k :=
    exists_exceedsAt_of_weight_eq (hz₁.1.trans hz₂.1.symm) hne
  have h21 : ∃ k, ExceedsAt z₂ z₁ k :=
    exists_exceedsAt_of_weight_eq (hz₂.1.trans hz₁.1.symm) (Ne.symm hne)
  have he12 := hrect z₁ hz₁.2.1 z₂ hz₂.2.2 h12
  have he21 := hrect z₂ hz₂.2.1 z₁ hz₁.2.2 h21
  exact Bool.noConfusion (he12.1.symm.trans he21.2)

/-- Any rectangle partition solving `MonotoneUniversalRel (Fin n)` has size at least
`Nat.choose n (n / 2)`. -/
theorem choose_le_size_of_monotoneUniversalRel (n : ℕ)
    (P : RectanglePartition (Fin n → Bool) (Fin n → Bool) (Fin n))
    (hP : ∀ i, ∀ x ∈ P.alice i, ∀ y ∈ P.bob i, MonotoneUniversalRel (Fin n) x y (P.output i)) :
    Nat.choose n (n / 2) ≤ P.size := by
  classical
  let mid : Finset (Fin n → Bool) := Finset.univ.filter fun z => weight z = n / 2
  calc Nat.choose n (n / 2)
      = mid.card := by
          simpa only [mid, Fintype.card_fin] using
            (BitString.card_filter_weight_eq (ι := Fin n) (n / 2)).symm
    _ ≤ ∑ i : Fin P.size, (mid.filter fun z => z ∈ P.alice i ∧ z ∈ P.bob i).card :=
        card_le_sum_diagCount mid P
    _ ≤ ∑ _ : Fin P.size, 1 := Finset.sum_le_sum fun i _ =>
        card_filter_middleSlice_monotoneUniversalRel_le_one (P.output i) (P.alice i) (P.bob i)
          (hP i)
    _ = P.size := by simp

/-- **Monotone Universal Relation Lower Bound**: at least `Nat.clog 2 (Nat.choose n (n / 2))` bits
are needed to solve `MonotoneUniversalRel (Fin n)`. -/
theorem clog_choose_le_ecomplexity_monotoneUniversalRel (n : ℕ) :
    (Nat.clog 2 (Nat.choose n (n / 2)) : ℕ∞) ≤
      Protocol.ecomplexity (MonotoneUniversalRel (Fin n)) Set.univ Set.univ := by
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => Nat.cast_le.mpr ?_
  have hchoose := choose_le_size_of_monotoneUniversalRel n p.toRectanglePartition
    fun i x hx y hy => by
      simpa only [Protocol.toRectanglePartition] using
        hp.solves_leafOutput i x ⟨Set.mem_univ _, hx⟩ y ⟨Set.mem_univ _, hy⟩
  exact Nat.clog_le_of_le_pow (hchoose.trans p.leafCount_le_two_pow_depth)

/-- For any Boolean function `f : BooleanFunction n`, its De Morgan formula depth is at most the
communication complexity of `UniversalRel (Fin n)`. -/
theorem formulaDepth_le_ecomplexity_universalRel {n : ℕ} (f : BooleanFunction n) :
    (Cslib.Circuits.Boolean.formulaDepth f : ℕ∞) ≤
      Protocol.ecomplexity (UniversalRel (Fin n)) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ecomplexity_universalRel_zero]
  have : NeZero n := ⟨hn.ne'⟩
  rw [Cslib.Circuits.Boolean.formulaDepth_eq_ecomplexity f]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  have hdisj : Disjoint {x : BitString n | f x = true} {y : BitString n | f y = false} :=
    Set.disjoint_left.mpr fun x hx hy => Bool.noConfusion (hx.symm.trans hy)
  have hsub : p.Solves DiffersAt {x | f x = true} {y | f y = false} :=
    (solves_universalRel_iff_differsAt hdisj).mp (hp.mono (Set.subset_univ _) (Set.subset_univ _))
  exact Protocol.ecomplexity_le_depth hsub

/-- For any monotone Boolean function `f : BooleanFunction n`, its monotone formula depth is at most
the communication complexity of `MonotoneUniversalRel (Fin n)`. -/
theorem eformulaDepth_le_ecomplexity_monotoneUniversalRel {n : ℕ} {f : BooleanFunction n}
    (hf : Monotone f) :
    Cslib.Circuits.Monotone.eformulaDepth f ≤
      Protocol.ecomplexity (MonotoneUniversalRel (Fin n)) Set.univ Set.univ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine le_trans le_top ?_
    rw [Protocol.le_ecomplexity_iff]
    intro p _
    exact Fin.elim0 (p.run Fin.elim0 Fin.elim0)
  have : NeZero n := ⟨hn.ne'⟩
  rw [Cslib.Circuits.Monotone.eformulaDepth_eq_ecomplexity f]
  refine Protocol.le_ecomplexity_iff.mpr fun p hp => ?_
  have hsep : ∀ x ∈ {x : BitString n | f x = true},
      ∀ y ∈ {y : BitString n | f y = false}, ∃ j, ExceedsAt x y j := by
    intro x hx y hy
    by_contra hnot
    push Not at hnot
    have hxy : x ≤ y := fun j => by
      cases hxj : x j <;> cases hyj : y j
      · exact le_rfl
      · exact Bool.false_le true
      · exact absurd ⟨hxj, hyj⟩ (hnot j)
      · exact le_rfl
    have hle : f x ≤ f y := hf hxy
    rw [hx, hy] at hle
    exact Bool.noConfusion (le_antisymm hle (Bool.false_le true))
  have hsub : p.Solves ExceedsAt {x | f x = true} {y | f y = false} :=
    (solves_monotoneUniversalRel_iff_exceedsAt hsep).mp
      (hp.mono (Set.subset_univ _) (Set.subset_univ _))
  exact Protocol.ecomplexity_le_depth hsub

end MonotoneAndBooleanBridges

end Cslib.Communication
