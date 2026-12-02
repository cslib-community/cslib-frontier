/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Protocol.AlternatingRounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic communication complexity of pointer chasing via the fixed-set lemma

This file formalizes Emanuele Viola's fixed-set round-elimination lower bound for the deterministic
two-party communication complexity of `k`-pointer chasing [Viola2025, Theorem 1, pp. 1–2]
(September 10, 2025 revision).

## Source-to-Lean correspondence

* **Players, first speaker, and starting pointer**: Bob holds `a : Fin n → Fin n` and Alice holds
  `b : Fin n → Fin n`. Alice always speaks first: a `k`-round protocol
  `P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k` is evaluated as `P.run b a` (at
  `k = 0`, Alice outputs a function of `b` with no communication; at `k + 1`, Alice sends a message
  depending on `b` and the players swap roles). `chaseFrom p₀ k a b` begins at `a p₀` for `k = 0`
  and steps to `chaseFrom (a p₀) k' b a` for `k = k' + 1`, so `chase hn k a b` (`p₀ = ⟨0, hn⟩`)
  visits `a 0`, `b (a 0)`, `a (b (a 0))`, `b (a (b (a 0)))`, … as on p. 1 of [Viola2025].
* **Fixed sets and the two unfixed-density hypotheses**: `IsFixedOn A F_A` encodes condition (1)
  (`∀ i ∈ F_A, ∃ v, ∀ a ∈ A, a i = v`), and `unfixedDensity A F_A = |A| / n ^ (n - |F_A|)` encodes
  the unfixed density of condition (2). In `no_alternatingProtocol_pointerChasing`, both `A` and
  `B` satisfy `2 ^ (2 * s - n / 4 + |F_A|) ≤ unfixedDensity A F_A` and
  `2 ^ (2 * s - n / 4 + |F_B|) ≤ unfixedDensity B F_B` under `P.NonEmptyRounds` (every round sends
  `t ≥ 1` bit) and `P.comm ≤ s`, matching Theorem 1(2) verbatim. This is deduced from the slightly
  more general two-sided budget theorem `no_alternatingProtocol_pointerChasingFrom`, which permits
  zero-bit rounds by charging `P.secondNeed` to Bob's set `A` and `P.firstNeed` to Alice's set `B`
  (specializing to `2 * s` under `NonEmptyRounds`, and to `P.comm + k` / `P.comm + (k - 1)` when
  zero-bit rounds occur).
* **Strict liveness bound**: `IsAlive A p₀` requires `A.Nonempty` and the strict uniform frequency
  bound `|{a ∈ A | a p₀ = v}| / |A| < 2 / n` for every `v : Fin n`, matching Theorem 1(3)
  (`Pr_{a ∈ A}[a[0] = v] < 2 / n`). Iteratively fixing any unfixed coordinate violating this strict
  bound yields `exists_fixedSet_all_alive`, multiplying unfixed density by at least
  `2 ^ (|F'| - |F|)`.
* **Balanced output bit vs. first bit**: where [Viola2025] fixes (say) the first bit of the final
  pointer and uses the base-case union bound `< (2 / n) · (n / 2) = 1`, we parameterize
  `pointerChasing f hn k a b` by any predicate `f : Fin n → Bool` satisfying `IsBalancedBit f`
  (`∀ c : Bool, 2 * |{v : Fin n | f v = c}| ≤ n`), which is the exact property needed for the base
  case (`exists_ne_of_isAlive_of_isBalancedBit`). For even `n`, the least-significant bit
  `firstBit` satisfies `isBalancedBit_firstBit`, giving the concrete corollary
  `div_eight_lt_ecomplexityFun_pointerChasing_firstBit`.
* **Real `n / 8` vs. unrestricted `⌊n / 8⌋` bounds**: setting `A = B = univ` and `F_A = F_B = ∅`
  yields the real-valued lower bound `(n : ℝ) / 8 < (P.comm : ℝ)` for any `k` and any `k`-round
  protocol with nonempty rounds (`comm_gt_div_eight_of_computes`), and the tradeoff
  `(n : ℝ) / 4 < (P.comm : ℝ) + (k : ℝ)` when zero-bit rounds are allowed
  (`comm_add_rounds_gt_div_four_of_computes`). Combining the latter with the bit-preserving bridge
  `AlternatingProtocol.exists_ofProtocol` at natural-division chase length `k = ⌊n / 8⌋` (`n / 8`)
  shows that every unrestricted `Protocol` computing `⌊n / 8⌋`-pointer chasing has depth strictly
  greater than `⌊n / 8⌋` (`depth_gt_div_eight_of_run_eq_pointerChasing`,
  `div_eight_lt_ecomplexityFun_pointerChasing`).

## References

* [E. Viola, *Communication complexity of pointer chasing via the fixed-set lemma*][Viola2025]
  (September 10, 2025 revision, Theorem 1, pp. 1–2).
-/

@[expose] public section

namespace Cslib.Communication

/-! ### Pointer chasing and balanced output predicates -/

/-- Follow `k` pointers starting at `a p₀`, alternating between arrays `a` and `b`:
`chaseFrom p₀ 0 a b = a p₀` and `chaseFrom p₀ (k + 1) a b = chaseFrom (a p₀) k b a`. -/
def chaseFrom {n : ℕ} (p₀ : Fin n) : ℕ → (Fin n → Fin n) → (Fin n → Fin n) → Fin n
  | 0, a, _ => a p₀
  | k + 1, a, b => chaseFrom (a p₀) k b a

@[simp]
theorem chaseFrom_zero {n : ℕ} (p₀ : Fin n) (a b : Fin n → Fin n) :
    chaseFrom p₀ 0 a b = a p₀ := rfl

@[simp]
theorem chaseFrom_succ {n : ℕ} (p₀ : Fin n) (k : ℕ) (a b : Fin n → Fin n) :
    chaseFrom p₀ (k + 1) a b = chaseFrom (a p₀) k b a := rfl

/-- Follow `k` pointers starting at `a 0`, visiting `a 0`, `b (a 0)`, `a (b (a 0))`, … -/
def chase {n : ℕ} (hn : 0 < n) (k : ℕ) (a b : Fin n → Fin n) : Fin n :=
  chaseFrom ⟨0, hn⟩ k a b

@[simp]
theorem chase_zero {n : ℕ} (hn : 0 < n) (a b : Fin n → Fin n) :
    chase hn 0 a b = a ⟨0, hn⟩ := rfl

/-- A Boolean predicate `f : Fin n → Bool` is balanced if each fiber `f⁻¹(c)` has size at most
`n / 2`, written `2 * |{v | f v = c}| ≤ n`. -/
def IsBalancedBit {n : ℕ} (f : Fin n → Bool) : Prop :=
  ∀ c : Bool, 2 * (Finset.univ.filter fun v : Fin n ↦ f v = c).card ≤ n

/-- Least-significant bit `Nat.testBit v.val 0` of a pointer `v : Fin n`. -/
def firstBit {n : ℕ} (v : Fin n) : Bool :=
  Nat.testBit v.val 0

/-- For every even `n`, the least-significant bit `firstBit` is balanced on `Fin n`. -/
theorem isBalancedBit_firstBit {n : ℕ} (heven : Even n) : IsBalancedBit (firstBit (n := n)) := by
  obtain ⟨m, rfl⟩ := heven
  let τ (v : Fin (m + m)) : Fin (m + m) :=
    ⟨if v.val % 2 = 0 then v.val + 1 else v.val - 1, by split_ifs <;> omega⟩
  have hinv : Function.Involutive τ := fun v ↦ by
    apply Fin.ext; dsimp only [τ]; split_ifs <;> omega
  have hflip (v : Fin (m + m)) : firstBit (τ v) = !firstBit v := by
    simp only [firstBit, τ, Nat.testBit_zero]
    split_ifs with h
    · have h1 : (v.val + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : v.val % 2 = 1 := by omega
      have h2 : (v.val - 1) % 2 = 0 := by omega
      simp [h1, h2]
  intro c
  have hcard : (Finset.univ.filter fun v : Fin (m + m) ↦ firstBit v = c).card =
      (Finset.univ.filter fun v : Fin (m + m) ↦ firstBit v = !c).card :=
    Finset.card_bij (fun v _ ↦ τ v)
      (fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hflip, hv])
      (fun _ _ _ _ h ↦ hinv.injective h)
      (fun w hw ↦ ⟨τ w, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        rw [hflip, hw, Bool.not_not], hinv w⟩)
  have hsum : (Finset.univ.filter fun v : Fin (m + m) ↦ firstBit v = c).card +
      (Finset.univ.filter fun v : Fin (m + m) ↦ firstBit v = !c).card = m + m := by
    have hcomp : (Finset.univ.filter fun v : Fin (m + m) ↦ firstBit v = !c) =
        Finset.univ.filter fun v : Fin (m + m) ↦ ¬(firstBit v = c) := by
      ext v; cases firstBit v <;> cases c <;> simp
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  omega

/-- The `k`-pointer-chasing function starting at `a p₀` with output predicate `f`. -/
def pointerChasingFrom {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n) (k : ℕ)
    (a b : Fin n → Fin n) : Bool :=
  f (chaseFrom p₀ k a b)

@[simp]
theorem pointerChasingFrom_zero {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n)
    (a b : Fin n → Fin n) : pointerChasingFrom f p₀ 0 a b = f (a p₀) := rfl

@[simp]
theorem pointerChasingFrom_succ {n : ℕ} (f : Fin n → Bool) (p₀ : Fin n) (k : ℕ)
    (a b : Fin n → Fin n) :
    pointerChasingFrom f p₀ (k + 1) a b = pointerChasingFrom f (a p₀) k b a := rfl

/-- The `k`-pointer-chasing function starting at `a 0` with output predicate `f`. -/
def pointerChasing {n : ℕ} (f : Fin n → Bool) (hn : 0 < n) (k : ℕ)
    (a b : Fin n → Fin n) : Bool :=
  f (chase hn k a b)

/-! ### Fixed sets, unfixed density, liveness, and the fixed-set lemma -/

/-- A set of arrays `A ⊆ (ι → α)` has fixed coordinates `F` if every `i ∈ F` takes a single common
value across all `a ∈ A` [Viola2025, Theorem 1(1)]. -/
def IsFixedOn {ι α : Type*} (A : Finset (ι → α)) (F : Finset ι) : Prop :=
  ∀ i ∈ F, ∃ v : α, ∀ a ∈ A, a i = v

private theorem IsFixedOn.mono {ι α : Type*} {A A' : Finset (ι → α)} {F F' : Finset ι}
    (h : IsFixedOn A F) (hA : A' ⊆ A) (hF : F' ⊆ F) : IsFixedOn A' F' := fun i hi ↦
  let ⟨v, hv⟩ := h i (hF hi)
  ⟨v, fun a ha ↦ hv a (hA ha)⟩

private theorem isFixedOn_empty {ι α : Type*} (A : Finset (ι → α)) : IsFixedOn A ∅ :=
  fun _ hi ↦ absurd hi (Finset.notMem_empty _)

private theorem IsFixedOn.insert_filter {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {A : Finset (ι → α)} {F : Finset ι} (h : IsFixedOn A F) (i : ι) (v : α) :
    IsFixedOn (A.filter fun a ↦ a i = v) (insert i F) := by
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl | hjF
  · exact ⟨v, fun _ ha ↦ (Finset.mem_filter.mp ha).right⟩
  · obtain ⟨w, hw⟩ := h j hjF
    exact ⟨w, fun a ha ↦ hw a (Finset.mem_filter.mp ha).left⟩

/-- Unfixed density `|A| / |α| ^ (|ι| - |F|)` of `A ⊆ (ι → α)` relative to a set `F` of fixed
coordinates [Viola2025, Theorem 1(2)]. -/
noncomputable def unfixedDensity {ι α : Type*} [Fintype ι] [Fintype α]
    (A : Finset (ι → α)) (F : Finset ι) : ℝ :=
  (A.card : ℝ) / (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card)

/-- Coordinate `i` is alive in `A` if `A` is nonempty and every value `v : α` appears at `a i` with
strict uniform probability `|{a ∈ A | a i = v}| / |A| < 2 / |α|` [Viola2025, Theorem 1(3)]. -/
def IsAlive {ι α : Type*} [Fintype α] [DecidableEq α] (A : Finset (ι → α)) (i : ι) : Prop :=
  A.Nonempty ∧
    ∀ v : α, ((A.filter fun a ↦ a i = v).card : ℝ) / (A.card : ℝ) < 2 / (Fintype.card α : ℝ)

private theorem unfixedDensity_le_one {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    {A : Finset (ι → α)} {F : Finset ι} (hfix : IsFixedOn A F) :
    unfixedDensity A F ≤ 1 := by
  classical
  let res (a : ι → α) (i : {i : ι // i ∉ F}) : α := a i.val
  have hinj : Set.InjOn res (A : Set (ι → α)) := fun a₁ ha₁ a₂ ha₂ heq ↦ funext fun i ↦ by
    by_cases hi : i ∈ F
    · obtain ⟨v, hv⟩ := hfix i hi
      rw [hv a₁ ha₁, hv a₂ ha₂]
    · exact congrFun heq ⟨i, hi⟩
  have hcard : A.card ≤ Fintype.card α ^ (Fintype.card ι - F.card) :=
    calc A.card = (A.image res).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card ({i : ι // i ∉ F} → α) := Finset.card_le_univ _
      _ = Fintype.card α ^ (Fintype.card ι - F.card) := by
          rw [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [unfixedDensity, div_le_one (by positivity)]
  exact_mod_cast hcard

private theorem nonempty_of_unfixedDensity_pos {ι α : Type*} [Fintype ι] [Fintype α]
    {A : Finset (ι → α)} {F : Finset ι} (h : 0 < unfixedDensity A F) : A.Nonempty := by
  refine Finset.nonempty_of_ne_empty fun hA ↦ ?_
  simp [hA, unfixedDensity] at h

private theorem unfixedDensity_univ_empty {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    [Nonempty α] : unfixedDensity (Finset.univ : Finset (ι → α)) ∅ = 1 := by
  rw [unfixedDensity, Finset.card_univ, Fintype.card_fun, Finset.card_empty, Nat.sub_zero,
    Nat.cast_pow]
  exact div_self (by positivity)

private theorem isAlive_univ {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) (i : ι) : IsAlive (Finset.univ : Finset (ι → α)) i := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨Finset.univ_nonempty, fun v ↦ ?_⟩
  let e : {a : ι → α // a i = v} ≃ ({j : ι // j ≠ i} → α) :=
    { toFun := fun a j ↦ a.val j.val
      invFun := fun g ↦ ⟨fun j ↦ if hj : j = i then v else g ⟨j, hj⟩, by simp⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ha]
        · simp [hj]
      right_inv := fun g ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  have hcard : (Finset.univ.filter fun a : ι → α ↦ a i = v).card =
      Fintype.card α ^ (Fintype.card ι - 1) := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_unique (α := {x // x = i})]
  have hi_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (Fintype.card α : ℝ) ^ Fintype.card ι =
      (Fintype.card α : ℝ) ^ (Fintype.card ι - 1) * Fintype.card α := by
    rw [← pow_succ, Nat.sub_add_cancel hi_pos]
  rw [hcard, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, hpow, ← div_div,
    div_self (by positivity)]
  exact div_lt_div_of_pos_right one_lt_two (by positivity)

private theorem not_mem_of_isAlive {ι α : Type*} [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {F : Finset ι} {i : ι}
    (hα : 2 ≤ Fintype.card α) (hfix : IsFixedOn A F) (halive : IsAlive A i) : i ∉ F := by
  intro hiF
  obtain ⟨v, hv⟩ := hfix i hiF
  have hlt := halive.right v
  rw [Finset.filter_true_of_mem fun a ha ↦ hv a ha] at hlt
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr halive.left.card_pos
  rw [div_self hApos.ne'] at hlt
  have hle : (2 : ℝ) / Fintype.card α ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hα)
  linarith

private theorem fixedSet_step {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq ι] [DecidableEq α] {B : Finset (ι → α)} {F : Finset ι}
    (hB : B.Nonempty) (hfix : IsFixedOn B F) {i : ι} (hiF : i ∉ F) (hnot : ¬IsAlive B i) :
    ∃ B₁ : Finset (ι → α), B₁ ⊆ B ∧ B₁.Nonempty ∧ IsFixedOn B₁ (insert i F) ∧
      2 * unfixedDensity B F ≤ unfixedDensity B₁ (insert i F) := by
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hαpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hex : ∃ v : α, 2 / (Fintype.card α : ℝ) ≤
      ((B.filter fun b ↦ b i = v).card : ℝ) / B.card := by
    by_contra! hno
    exact hnot ⟨hB, hno⟩
  obtain ⟨v, hv⟩ := hex
  let B₁ := B.filter fun b ↦ b i = v
  have hB₁_pos : (0 : ℝ) < B₁.card :=
    (div_pos_iff_of_pos_right hBpos).mp (lt_of_lt_of_le (by positivity) hv)
  refine ⟨B₁, Finset.filter_subset _ _, Finset.card_pos.mp (Nat.cast_pos.mp hB₁_pos),
    hfix.insert_filter i v, ?_⟩
  have hcard_ins : (insert i F).card = F.card + 1 := Finset.card_insert_of_notMem hiF
  have hcard_lt : F.card < Fintype.card ι := by
    have := Finset.card_le_univ (insert i F); omega
  have hpow : (Fintype.card α : ℝ) ^ (Fintype.card ι - F.card) =
      Fintype.card α * (Fintype.card α : ℝ) ^ (Fintype.card ι - (insert i F).card) := by
    rw [hcard_ins, ← pow_succ']; congr 1; omega
  have hmul := (div_le_div_iff₀ hαpos hBpos).mp hv
  have hden : (0 : ℝ) < (Fintype.card α : ℝ) ^ (Fintype.card ι - (insert i F).card) := by
    positivity
  rw [unfixedDensity, unfixedDensity, hpow, mul_div_assoc',
    div_le_div_iff₀ (mul_pos hαpos hden) hden]
  nlinarith

/-- **Fixed-set density amplification** [Viola2025, p. 2]: starting from a nonempty `B` fixed on
`F`, iteratively fixing any unfixed coordinate that is not alive yields a nonempty subset `B' ⊆ B`
fixed on `F' ⊇ F` such that every `i ∉ F'` is alive in `B'` and the unfixed density grows by at
least `2 ^ (|F'| - |F|)`. -/
theorem exists_fixedSet_all_alive {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α] (B : Finset (ι → α)) (F : Finset ι) (hB : B.Nonempty) (hfix : IsFixedOn B F) :
    ∃ (B' : Finset (ι → α)) (F' : Finset ι),
      B' ⊆ B ∧ B'.Nonempty ∧ F ⊆ F' ∧ IsFixedOn B' F' ∧ (∀ i, i ∉ F' → IsAlive B' i) ∧
      (2 : ℝ) ^ (F'.card - F.card) * unfixedDensity B F ≤ unfixedDensity B' F' := by
  classical
  suffices h : ∀ m : ℕ, ∀ (B : Finset (ι → α)) (F : Finset ι),
      Fintype.card ι - F.card = m → B.Nonempty → IsFixedOn B F →
      ∃ (B' : Finset (ι → α)) (F' : Finset ι),
        B' ⊆ B ∧ B'.Nonempty ∧ F ⊆ F' ∧ IsFixedOn B' F' ∧ (∀ i, i ∉ F' → IsAlive B' i) ∧
        (2 : ℝ) ^ (F'.card - F.card) * unfixedDensity B F ≤ unfixedDensity B' F' from
    h _ B F rfl hB hfix
  intro m
  induction m with
  | zero =>
    refine fun B F hm hB hfix ↦
      ⟨B, F, Finset.Subset.rfl, hB, Finset.Subset.rfl, hfix, fun i hi ↦ ?_, by simp⟩
    have := Finset.card_le_univ (insert i F)
    rw [Finset.card_insert_of_notMem hi] at this
    omega
  | succ m ih =>
    intro B F hm hB hfix
    by_cases hall : ∀ i, i ∉ F → IsAlive B i
    · exact ⟨B, F, Finset.Subset.rfl, hB, Finset.Subset.rfl, hfix, hall, by simp⟩
    · push Not at hall
      obtain ⟨i, hiF, hnot⟩ := hall
      obtain ⟨B₁, hB₁_sub, hB₁_ne, hB₁_fix, hB₁_dens⟩ := fixedSet_step hB hfix hiF hnot
      have hins : (insert i F).card = F.card + 1 := Finset.card_insert_of_notMem hiF
      obtain ⟨B', F', hB'_sub, hB'_ne, hF'_sub, hF'_fix, hF'_alive, hF'_dens⟩ :=
        ih B₁ (insert i F) (by omega) hB₁_ne hB₁_fix
      have hF_le : F.card + 1 ≤ F'.card := hins ▸ Finset.card_le_card hF'_sub
      refine ⟨B', F', hB'_sub.trans hB₁_sub, hB'_ne, (Finset.subset_insert i F).trans hF'_sub,
        hF'_fix, hF'_alive, ?_⟩
      calc (2 : ℝ) ^ (F'.card - F.card) * unfixedDensity B F
          = (2 : ℝ) ^ (F'.card - (insert i F).card) * (2 * unfixedDensity B F) := by
            rw [show F'.card - F.card = F'.card - (insert i F).card + 1 by omega,
              pow_succ, mul_assoc]
        _ ≤ (2 : ℝ) ^ (F'.card - (insert i F).card) * unfixedDensity B₁ (insert i F) :=
            mul_le_mul_of_nonneg_left hB₁_dens (by positivity)
        _ ≤ unfixedDensity B' F' := hF'_dens

private theorem card_filter_mem_eq_sum {n : ℕ} (A : Finset (Fin n → Fin n)) (p₀ : Fin n)
    (S : Finset (Fin n)) :
    (A.filter fun a ↦ a p₀ ∈ S).card = ∑ i ∈ S, (A.filter fun a ↦ a p₀ = i).card := by
  rw [← Finset.card_biUnion fun i _ j _ hij ↦
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hij (h1.symm.trans h2)]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_biUnion]
  exact ⟨fun ⟨ha, hS⟩ ↦ ⟨a p₀, hS, ha, rfl⟩, fun ⟨_, hS, ha, h⟩ ↦ ⟨ha, h ▸ hS⟩⟩

/-- If `A[p₀]` is alive and `|F'| ≤ n / 4`, then `Pr_{a ∈ A}[a[p₀] ∈ F'] ≤ 1 / 2`, so some unfixed
pointer `i ∉ F'` satisfies `Pr_{a ∈ A}[a[p₀] = i] ≥ 1 / (2 n)` [Viola2025, p. 2]. -/
private theorem exists_alive_fiber_card_ge {n : ℕ} (hn : 0 < n)
    {A : Finset (Fin n → Fin n)} {p₀ : Fin n} {F' : Finset (Fin n)}
    (halive : IsAlive A p₀) (hF' : (F'.card : ℝ) ≤ (n : ℝ) / 4) :
    ∃ i : Fin n, i ∉ F' ∧
      (A.card : ℝ) / (2 * n) ≤ ((A.filter fun a ↦ a p₀ = i).card : ℝ) := by
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr halive.left.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hin : ((A.filter fun a ↦ a p₀ ∈ F').card : ℝ) ≤ (A.card : ℝ) / 2 := by
    rw [card_filter_mem_eq_sum, Nat.cast_sum]
    calc ∑ i ∈ F', ((A.filter fun a ↦ a p₀ = i).card : ℝ)
        ≤ ∑ _ ∈ F', (2 * (A.card : ℝ) / n) := Finset.sum_le_sum fun i _ ↦ by
          have hv := halive.right i
          rw [Fintype.card_fin] at hv
          rw [le_div_iff₀ hnpos]
          linarith [(div_lt_div_iff₀ hApos hnpos).mp hv]
      _ = (F'.card : ℝ) * (2 * (A.card : ℝ) / n) := by simp
      _ ≤ (n : ℝ) / 4 * (2 * (A.card : ℝ) / n) :=
          mul_le_mul_of_nonneg_right hF' (by positivity)
      _ = (A.card : ℝ) / 2 := by field_simp; ring
  have hout : (A.card : ℝ) / 2 ≤ ∑ i ∈ F'ᶜ, ((A.filter fun a ↦ a p₀ = i).card : ℝ) := by
    have hsplit : (A.filter fun a ↦ a p₀ ∈ F').card + (A.filter fun a ↦ a p₀ ∈ F'ᶜ).card =
        A.card := by
      simpa only [Finset.mem_compl] using
        Finset.card_filter_add_card_filter_not (s := A) fun a ↦ a p₀ ∈ F'
    rw [← Nat.cast_sum, ← card_filter_mem_eq_sum]
    linarith [show ((A.filter fun a ↦ a p₀ ∈ F').card : ℝ) +
      (A.filter fun a ↦ a p₀ ∈ F'ᶜ).card = A.card by exact_mod_cast hsplit]
  by_contra! hno
  have hne : F'ᶜ.Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by simp [he] at hout; linarith
  have hlt : ∑ i ∈ F'ᶜ, ((A.filter fun a ↦ a p₀ = i).card : ℝ) < (A.card : ℝ) / 2 :=
    calc ∑ i ∈ F'ᶜ, ((A.filter fun a ↦ a p₀ = i).card : ℝ)
        < ∑ _ ∈ F'ᶜ, (A.card : ℝ) / (2 * n) :=
          Finset.sum_lt_sum_of_nonempty hne fun i hi ↦ hno i (Finset.mem_compl.mp hi)
      _ = (F'ᶜ.card : ℝ) * ((A.card : ℝ) / (2 * n)) := by simp
      _ ≤ (n : ℝ) * ((A.card : ℝ) / (2 * n)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ F'ᶜ).trans_eq (Fintype.card_fin n))
          (by positivity)
      _ = (A.card : ℝ) / 2 := by field_simp
  linarith

/-- Base-case union bound [Viola2025, p. 1]: if `A[p₀]` is alive (`Pr[a[p₀] = v] < 2 / n`) and `f`
is balanced (`|{v | f v = c}| ≤ n / 2`), then no constant Boolean guess `c` agrees with `f (a p₀)`
across all `a ∈ A`. -/
private theorem exists_ne_of_isAlive_of_isBalancedBit {n : ℕ} (hn : 0 < n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f)
    {A : Finset (Fin n → Fin n)} {p₀ : Fin n} (halive : IsAlive A p₀) (c : Bool) :
    ∃ a ∈ A, f (a p₀) ≠ c := by
  by_contra! hall
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr halive.left.card_pos
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Sc := Finset.univ.filter fun v : Fin n ↦ f v = c
  have hSc_le : 2 * (Sc.card : ℝ) ≤ n := by exact_mod_cast hbal c
  have hSc_ne : Sc.Nonempty :=
    let ⟨a, ha⟩ := halive.left
    ⟨a p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall a ha⟩⟩
  have hA_card : (A.card : ℝ) = ∑ v ∈ Sc, ((A.filter fun a ↦ a p₀ = v).card : ℝ) := by
    have hfilt : (A.filter fun a ↦ a p₀ ∈ Sc) = A :=
      Finset.filter_true_of_mem fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall a ha⟩
    exact_mod_cast hfilt ▸ card_filter_mem_eq_sum A p₀ Sc
  have hlt : (A.card : ℝ) < A.card :=
    calc (A.card : ℝ) = ∑ v ∈ Sc, ((A.filter fun a ↦ a p₀ = v).card : ℝ) := hA_card
      _ < ∑ _ ∈ Sc, 2 * (A.card : ℝ) / n := Finset.sum_lt_sum_of_nonempty hSc_ne fun v _ ↦ by
          have hv := halive.right v
          rw [Fintype.card_fin] at hv
          rw [lt_div_iff₀ hnpos]
          linarith [(div_lt_div_iff₀ hApos hnpos).mp hv]
      _ = 2 * (Sc.card : ℝ) * A.card / n := by simp; ring
      _ ≤ (n : ℝ) * A.card / n :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSc_le hApos.le) hnpos.le
      _ = A.card := mul_div_cancel_left₀ _ hnpos.ne'
  exact lt_irrefl _ hlt

/-! ### Round elimination and deterministic pointer-chasing lower bounds -/

private theorem two_rpow_le_of_le {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le one_le_two h

private theorem le_unfixedDensity_univ_empty_of_le {n : ℕ} [Nonempty (Fin n)] {x : ℝ}
    (hx : x ≤ (n : ℝ) / 4) :
    (2 : ℝ) ^ (x - (n : ℝ) / 4 + ((∅ : Finset (Fin n)).card : ℝ)) ≤
      unfixedDensity (Finset.univ : Finset (Fin n → Fin n)) ∅ := by
  rw [unfixedDensity_univ_empty, Finset.card_empty, Nat.cast_zero, add_zero]
  exact (two_rpow_le_of_le (by linarith)).trans_eq (Real.rpow_zero 2)

/-- First-speaker message fixing + fixed-set cleanup step in Viola's round elimination: fix a
popular leaf `(d, q)` of `msg` on `B₀ ⊆ B`, then fix all non-alive unfixed coordinates of `B₀` to
obtain `(B', F_B')` with every `i ∉ F_B'` alive, preserved density budget for `q.secondNeed`, and
`|F_B'| ≤ n / 4`. -/
private theorem exists_alice_round_step {n k : ℕ} [Nonempty (Fin n)]
    (msg : BitTree (Fin n → Fin n)
      (AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k))
    {B : Finset (Fin n → Fin n)} {F_B : Finset (Fin n)} (hfixB : IsFixedOn B F_B)
    (hdensB : (2 : ℝ) ^ ((msg.maxDepthAdd AlternatingProtocol.secondNeed : ℝ) -
      (n : ℝ) / 4 + F_B.card) ≤ unfixedDensity B F_B) :
    ∃ (d : ℕ) (q : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
      (B' : Finset (Fin n → Fin n)) (F_B' : Finset (Fin n)),
      msg.HasLeaf d q ∧ B' ⊆ B ∧ (∀ b ∈ B', msg.eval b = q) ∧ IsFixedOn B' F_B' ∧
      (∀ i, i ∉ F_B' → IsAlive B' i) ∧
      (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B'.card) ≤ unfixedDensity B' F_B' ∧
      (F_B'.card : ℝ) ≤ (n : ℝ) / 4 := by
  obtain ⟨d, q, B₀, hleaf, hB₀_sub, heval, hcardB₀⟩ := msg.exists_leaf_subset_card_ge B
  have hd_le : (d : ℝ) + q.secondNeed ≤ msg.maxDepthAdd AlternatingProtocol.secondNeed := by
    exact_mod_cast hleaf.add_le_maxDepthAdd AlternatingProtocol.secondNeed
  have hB₀_dens :
      (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B.card) ≤ unfixedDensity B₀ F_B := by
    have hB_le : unfixedDensity B F_B ≤ (2 : ℝ) ^ d * unfixedDensity B₀ F_B := by
      rw [unfixedDensity, unfixedDensity, Fintype.card_fin, mul_div_assoc']
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcardB₀) (by positivity)
    have hexp : (2 : ℝ) ^ d * (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B.card) ≤
        (2 : ℝ) ^ ((msg.maxDepthAdd AlternatingProtocol.secondNeed : ℝ) -
          (n : ℝ) / 4 + F_B.card) := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add two_pos]
      exact two_rpow_le_of_le (by linarith)
    exact le_of_mul_le_mul_left (hexp.trans (hdensB.trans hB_le)) (by positivity)
  have hB₀_ne : B₀.Nonempty :=
    nonempty_of_unfixedDensity_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hB₀_dens)
  obtain ⟨B', F_B', hB'_sub, _, hFB_sub, hfixB', hB'_alive, hB'_grow⟩ :=
    exists_fixedSet_all_alive B₀ F_B hB₀_ne (hfixB.mono hB₀_sub Finset.Subset.rfl)
  have hB'_dens :
      (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B'.card) ≤ unfixedDensity B' F_B' := by
    have hstep : (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B'.card) =
        (2 : ℝ) ^ (F_B'.card - F_B.card) *
          (2 : ℝ) ^ ((q.secondNeed : ℝ) - (n : ℝ) / 4 + F_B.card) := by
      rw [← Real.rpow_natCast (2 : ℝ) (F_B'.card - F_B.card), ← Real.rpow_add two_pos]
      congr 1
      rw [Nat.cast_sub (Finset.card_le_card hFB_sub)]
      ring
    exact (hstep ▸ mul_le_mul_of_nonneg_left hB₀_dens (by positivity)).trans hB'_grow
  have hFB'_le : (F_B'.card : ℝ) ≤ (n : ℝ) / 4 := by
    have hle1 := (hB'_dens.trans (unfixedDensity_le_one hfixB')).trans_eq (Real.rpow_zero 2).symm
    have hle0 := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle1
    linarith [Nat.cast_nonneg (α := ℝ) q.secondNeed]
  exact ⟨d, q, B', F_B', hleaf, hB'_sub.trans hB₀_sub, fun b hb ↦ heval b (hB'_sub hb),
    hfixB', hB'_alive, hB'_dens, hFB'_le⟩

/-- Second-player pointer-fixing density step [Viola2025, p. 2]: restricting `A` to a fiber
`a p₀ = i` of size at least `|A| / (2 n)` at an alive coordinate `p₀` adds `p₀` to `F_A`, loses at
most a factor of `2` in unfixed density, and transfers the budget `2 + firstNeed ≤ secondNeed`. -/
private theorem bob_fiber_density_ge {n : ℕ} (hn : 2 ≤ n)
    {A : Finset (Fin n → Fin n)} {F_A : Finset (Fin n)} {p₀ i : Fin n}
    (hfixA : IsFixedOn A F_A) (haliveA : IsAlive A p₀)
    (hcard : (A.card : ℝ) / (2 * n) ≤ ((A.filter fun a ↦ a p₀ = i).card : ℝ))
    {need₁ need₂ : ℕ} (hneed : 2 + need₁ ≤ need₂)
    (hdensA : (2 : ℝ) ^ ((need₂ : ℝ) - (n : ℝ) / 4 + F_A.card) ≤ unfixedDensity A F_A) :
    (2 : ℝ) ^ ((need₁ : ℝ) - (n : ℝ) / 4 + (insert p₀ F_A).card) ≤
      unfixedDensity (A.filter fun a ↦ a p₀ = i) (insert p₀ F_A) := by
  have hp₀ : p₀ ∉ F_A := not_mem_of_isAlive (by simpa using hn) hfixA haliveA
  have hins : (insert p₀ F_A).card = F_A.card + 1 := Finset.card_insert_of_notMem hp₀
  have hlt : F_A.card < n := by
    have := (Finset.card_le_univ (insert p₀ F_A)).trans_eq (Fintype.card_fin n); omega
  have hpow : (n : ℝ) ^ (n - F_A.card) = n * (n : ℝ) ^ (n - (insert p₀ F_A).card) := by
    rw [hins, ← pow_succ']; congr 1; omega
  have hhalf : unfixedDensity A F_A / 2 ≤
      unfixedDensity (A.filter fun a ↦ a p₀ = i) (insert p₀ F_A) := by
    have hden : (0 : ℝ) < (n : ℝ) ^ (n - (insert p₀ F_A).card) := by positivity
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp hcard
    rw [unfixedDensity, unfixedDensity, Fintype.card_fin, hpow, div_div,
      div_le_div_iff₀ (by positivity) hden]
    nlinarith
  have hexp : (2 : ℝ) ^ ((need₁ : ℝ) - (n : ℝ) / 4 + (insert p₀ F_A).card) ≤
      (2 : ℝ) ^ ((need₂ : ℝ) - (n : ℝ) / 4 + F_A.card) / 2 := by
    have hdiv : (2 : ℝ) ^ ((need₂ : ℝ) - (n : ℝ) / 4 + F_A.card) / 2 =
        (2 : ℝ) ^ ((need₂ : ℝ) - (n : ℝ) / 4 + F_A.card - 1) := by
      rw [Real.rpow_sub two_pos, Real.rpow_one]
    rw [hdiv]
    refine two_rpow_le_of_le ?_
    have hneedR : (2 : ℝ) + need₁ ≤ need₂ := by exact_mod_cast hneed
    have hinsR : ((insert p₀ F_A).card : ℝ) = F_A.card + 1 := by exact_mod_cast hins
    linarith
  exact hexp.trans ((div_le_div_of_nonneg_right hdensA zero_le_two).trans hhalf)

/-- **Two-sided round-elimination impossibility** (generalizing [Viola2025, Theorem 1] to allow
zero-bit rounds and arbitrary starting pointer `p₀`): when Alice holds `b ∈ B` and speaks first and
Bob holds `a ∈ A`, no `k`-round `AlternatingProtocol` computes `pointerChasingFrom f p₀ k a b`
(for balanced `f`) on `A × B` if `A` and `B` are fixed on `F_A` and `F_B`, have unfixed densities
at least `2 ^ (P.secondNeed - n / 4 + |F_A|)` and `2 ^ (P.firstNeed - n / 4 + |F_B|)`, and `A[p₀]`
is alive. -/
theorem no_alternatingProtocol_pointerChasingFrom {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (p₀ : Fin n) (A B : Finset (Fin n → Fin n)) (F_A F_B : Finset (Fin n))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, P.run b a = pointerChasingFrom f p₀ k a b)
    (hfixA : IsFixedOn A F_A) (hfixB : IsFixedOn B F_B)
    (hdensA : (2 : ℝ) ^ ((P.secondNeed : ℝ) - (n : ℝ) / 4 + F_A.card) ≤ unfixedDensity A F_A)
    (hdensB : (2 : ℝ) ^ ((P.firstNeed : ℝ) - (n : ℝ) / 4 + F_B.card) ≤ unfixedDensity B F_B)
    (haliveA : IsAlive A p₀) : False := by
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  induction k generalizing p₀ A B F_A F_B with
  | zero =>
    obtain ⟨b, hb⟩ := nonempty_of_unfixedDensity_pos
      (lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hdensB)
    obtain ⟨a, ha, hne⟩ := exists_ne_of_isAlive_of_isBalancedBit hn0 hbal haliveA (P b)
    exact hne (by simpa only [AlternatingProtocol.run_zero, pointerChasingFrom_zero] using
      (hcomp a ha b hb).symm)
  | succ k ih =>
    obtain ⟨d, q, B', F_B', hleaf, hB'_sub, heval, hfixB', hB'_alive, hB'_dens, hFB'_le⟩ :=
      exists_alice_round_step P hfixB hdensB
    obtain ⟨i, hi_not, hcardA'⟩ := exists_alive_fiber_card_ge hn0 haliveA hFB'_le
    let A' := A.filter fun a ↦ a p₀ = i
    cases k with
    | zero =>
      have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr haliveA.left.card_pos
      obtain ⟨a, ha⟩ := Finset.card_pos.mp
        (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hcardA') : 0 < A'.card)
      obtain ⟨b, hb, hne⟩ :=
        exists_ne_of_isAlive_of_isBalancedBit hn0 hbal (hB'_alive i hi_not) (q a)
      obtain ⟨haA, hap₀⟩ := Finset.mem_filter.mp ha
      have hEq := hcomp a haA b (hB'_sub hb)
      rw [AlternatingProtocol.run_succ, heval b hb, AlternatingProtocol.run_zero,
        pointerChasingFrom_succ, hap₀, pointerChasingFrom_zero] at hEq
      exact hne hEq.symm
    | succ k' =>
      have hA'_dens := bob_fiber_density_ge hn hfixA haliveA hcardA'
        (hleaf.le_maxWith fun q' ↦ 2 + q'.firstNeed) hdensA
      refine ih q i B' A' F_B' (insert p₀ F_A) (fun b hb a ha ↦ ?_) hfixB'
        (hfixA.insert_filter p₀ i) hB'_dens hA'_dens (hB'_alive i hi_not)
      obtain ⟨haA, hap₀⟩ := Finset.mem_filter.mp ha
      simpa only [AlternatingProtocol.run_succ, heval b hb, pointerChasingFrom_succ, hap₀] using
        hcomp a haA b (hB'_sub hb)

/-- **Viola's fixed-set round-elimination theorem** [Viola2025, Theorem 1, p. 1]: no `k`-round
alternating protocol (Alice holding `b` and speaking first, Bob holding `a`, every round sending at
least one bit) with total communication at most `s` computes `k`-pointer chasing starting from
`a 0` (with balanced output bit `f`) on `A × B` when `A`, `B` are fixed on `F_A`, `F_B`, have
unfixed densities at least `2 ^ (2 * s - n / 4 + |F_A|)` and `2 ^ (2 * s - n / 4 + |F_B|)`, and
`A[0]` is alive (`Pr_{a ∈ A}[a[0] = v] < 2 / n` for all `v`). -/
theorem no_alternatingProtocol_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k s : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hne : P.NonEmptyRounds) (hcomm : P.comm ≤ s)
    (A B : Finset (Fin n → Fin n)) (F_A F_B : Finset (Fin n))
    (hcomp : ∀ a ∈ A, ∀ b ∈ B, P.run b a = pointerChasing f (by omega) k a b)
    (hfixA : IsFixedOn A F_A) (hfixB : IsFixedOn B F_B)
    (hdensA : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + F_A.card) ≤ unfixedDensity A F_A)
    (hdensB : (2 : ℝ) ^ ((2 * s : ℝ) - (n : ℝ) / 4 + F_B.card) ≤ unfixedDensity B F_B)
    (haliveA : IsAlive A ⟨0, by omega⟩) : False := by
  have h1 : (P.firstNeed : ℝ) ≤ 2 * s := by
    exact_mod_cast (P.firstNeed_le_two_mul_comm hne).trans (Nat.mul_le_mul_left 2 hcomm)
  have h2 : (P.secondNeed : ℝ) ≤ 2 * s := by
    exact_mod_cast (P.secondNeed_le_two_mul_comm hne).trans (Nat.mul_le_mul_left 2 hcomm)
  exact no_alternatingProtocol_pointerChasingFrom hn hbal P ⟨0, by omega⟩ A B F_A F_B hcomp
    hfixA hfixB ((two_rpow_le_of_le (by linarith)).trans hdensA)
    ((two_rpow_le_of_le (by linarith)).trans hdensB) haliveA

/-- **Real `n / 8` lower bound for `k`-round pointer chasing with nonempty rounds**
[Viola2025, p. 1]: for any `k` and balanced output bit `f : Fin n → Bool` (`n ≥ 2`), every
`k`-round alternating protocol with nonempty rounds computing `k`-pointer chasing (with Alice
speaking first on `b` and starting pointer `a 0`) communicates strictly more than `(n : ℝ) / 8`
bits. -/
theorem comm_gt_div_eight_of_computes {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hne : P.NonEmptyRounds)
    (hcomp : ∀ a b : Fin n → Fin n, P.run b a = pointerChasing f (by omega) k a b) :
    (n : ℝ) / 8 < P.comm := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra! hle
  have hdens := le_unfixedDensity_univ_empty_of_le (n := n) (x := 2 * (P.comm : ℝ)) (by linarith)
  exact no_alternatingProtocol_pointerChasing hn hbal P hne le_rfl Finset.univ Finset.univ ∅ ∅
    (fun a _ b _ ↦ hcomp a b) (isFixedOn_empty _) (isFixedOn_empty _) hdens hdens
    (isAlive_univ (α := Fin n) (by simpa only [Fintype.card_fin] using hn) (⟨0, by omega⟩ : Fin n))

/-- **Communication-plus-rounds lower bound allowing zero-bit rounds**: every `k`-round alternating
protocol computing `k`-pointer chasing on all inputs satisfies `(n : ℝ) / 4 < P.comm + k`. -/
theorem comm_add_rounds_gt_div_four_of_computes {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) {k : ℕ}
    (P : AlternatingProtocol (Fin n → Fin n) (Fin n → Fin n) Bool k)
    (hcomp : ∀ a b : Fin n → Fin n, P.run b a = pointerChasing f (by omega) k a b) :
    (n : ℝ) / 4 < (P.comm : ℝ) + k := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_contra! hle
  have hf : (P.firstNeed : ℝ) ≤ (P.comm : ℝ) + k := by
    exact_mod_cast P.firstNeed_le_comm_add.trans (Nat.add_le_add_left (Nat.sub_le k 1) P.comm)
  have hs : (P.secondNeed : ℝ) ≤ (P.comm : ℝ) + k := by exact_mod_cast P.secondNeed_le_comm_add
  exact no_alternatingProtocol_pointerChasingFrom hn hbal P ⟨0, by omega⟩ Finset.univ Finset.univ
    ∅ ∅ (fun a _ b _ ↦ hcomp a b) (isFixedOn_empty _) (isFixedOn_empty _)
    (le_unfixedDensity_univ_empty_of_le (by linarith))
    (le_unfixedDensity_univ_empty_of_le (by linarith))
    (isAlive_univ (α := Fin n) (by simpa only [Fintype.card_fin] using hn) (⟨0, by omega⟩ : Fin n))

/-- **Unrestricted-protocol `⌊n / 8⌋` depth lower bound** [Viola2025, p. 1]: every deterministic
bit protocol `p : Protocol` (with arbitrary speaker order and any number of rounds) computing
`⌊n / 8⌋`-pointer chasing (`k = n / 8`) has worst-case bit depth strictly greater than `⌊n / 8⌋`. -/
theorem depth_gt_div_eight_of_run_eq_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f)
    {p : Protocol (Fin n → Fin n) (Fin n → Fin n) Bool}
    (hp : ∀ a b : Fin n → Fin n, p.run b a = pointerChasing f (by omega) (n / 8) a b) :
    n / 8 < p.depth := by
  by_contra! hle
  obtain ⟨P, hcomm, hrun⟩ := AlternatingProtocol.exists_ofProtocol (n / 8) p hle
  have hgt := comm_add_rounds_gt_div_four_of_computes hn hbal P fun a b ↦ by rw [hrun, hp]
  have hc : (P.comm : ℝ) ≤ ((n / 8 : ℕ) : ℝ) := by exact_mod_cast hcomm.trans hle
  have h8 : 8 * ((n / 8 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 8
  linarith

/-- **Unrestricted deterministic communication complexity of `⌊n / 8⌋`-pointer chasing**
[Viola2025, p. 1]: for every `n ≥ 2` and balanced predicate `f : Fin n → Bool`, the unrestricted
deterministic communication complexity of `⌊n / 8⌋`-pointer chasing (`k = n / 8`) is strictly
greater than `⌊n / 8⌋`. -/
theorem div_eight_lt_ecomplexityFun_pointerChasing {n : ℕ} (hn : 2 ≤ n)
    {f : Fin n → Bool} (hbal : IsBalancedBit f) :
    ((n / 8 : ℕ) : ℕ∞) <
      Protocol.ecomplexityFun fun b a : Fin n → Fin n ↦
        pointerChasing f (by omega) (n / 8) a b := by
  have hle : ((n / 8 + 1 : ℕ) : ℕ∞) ≤
      Protocol.ecomplexityFun fun b a : Fin n → Fin n ↦
        pointerChasing f (by omega) (n / 8) a b := by
    rw [Protocol.le_ecomplexityFun_iff]
    exact fun p hp ↦ by
      exact_mod_cast depth_gt_div_eight_of_run_eq_pointerChasing hn hbal
        fun a b ↦ congrFun (congrFun hp b) a
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (n / 8)) hle

/-- Concrete specialization of `div_eight_lt_ecomplexityFun_pointerChasing` to the least-significant
bit `firstBit` for every even `n ≥ 2`: unrestricted deterministic communication complexity of
`⌊n / 8⌋`-pointer chasing is strictly greater than `⌊n / 8⌋`. -/
theorem div_eight_lt_ecomplexityFun_pointerChasing_firstBit {n : ℕ} (hn : 2 ≤ n)
    (heven : Even n) :
    ((n / 8 : ℕ) : ℕ∞) <
      Protocol.ecomplexityFun fun b a : Fin n → Fin n ↦
        pointerChasing firstBit (by omega) (n / 8) a b :=
  div_eight_lt_ecomplexityFun_pointerChasing hn (isBalancedBit_firstBit heven)

end Cslib.Communication
