/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected shrinkage under limited independence

The fixed-free-count Subbotovskaya estimate yields a bound for independent restrictions by
conditioning on the number of free positions and bounding its first two moments. The block
decomposition extends this estimate to limited independence, following the proof strategy
of [HiraharaSanthanam2017, Section 4.1]. The exponent here is `3/2`.

## Main results

* `Cslib.Circuits.Boolean.expect_formulaSize_comp_hashFill_le` bounds expected leaf size
  under a limited-independence restriction with balanced fixed signs.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.BitString Function Finset
open scoped BigOperators Finset

variable {n : ℕ} {Y : Type*} [Fintype Y]

private theorem expect_comp_eq_sum_fiber (draw : Y → PartialAssignment (Fin n))
    (cost : PartialAssignment (Fin n) → ℚ≥0) :
    (𝔼 y, cost (draw y)) = ∑ ρ, (𝔼 y, if draw y = ρ then (1 : ℚ≥0) else 0) * cost ρ := by
  classical
  have h (y : Y) : cost (draw y) = ∑ ρ, (if draw y = ρ then (1 : ℚ≥0) else 0) * cost ρ := by
    simp [ite_mul]
  simp_rw [h]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_mul]

private theorem sum_mul_by_freeCount (cost : PartialAssignment (Fin n) → ℚ≥0) (w : ℕ → ℚ≥0) :
    ∑ ρ : PartialAssignment (Fin n), w #ρ.free * cost ρ =
      ∑ k ∈ range (n + 1), w k * ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, cost ρ := by
  classical
  have hmem (ρ : PartialAssignment (Fin n)) :
      #ρ.free ∈ range (n + 1) := by
    have hcard : #ρ.free ≤ n := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ ρ.free
    exact mem_range.mpr (Nat.lt_succ_of_le hcard)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : PartialAssignment (Fin n) => #ρ.free)
    (t := range (n + 1)) (fun ρ _ => hmem ρ)]
  refine sum_congr rfl fun k _ => ?_
  have hfilter : ({ρ : PartialAssignment (Fin n) | #ρ.free = k} : Finset _) =
      PartialAssignment.withFree (Fin n) k := by
    ext ρ
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      (PartialAssignment.mem_withFree (ρ := ρ) (ℓ := k)).symm
  rw [hfilter, Finset.mul_sum]
  exact sum_congr rfl fun ρ hρ => by rw [PartialAssignment.mem_withFree.mp hρ]

/-- A distribution giving equal mass to restrictions with the same free count preserves
each bound on the corresponding uniform average. -/
private theorem expect_cost_le_of_sum_withFree_le (draw : Y → PartialAssignment (Fin n))
    (cost : PartialAssignment (Fin n) → ℚ≥0) (w bound : ℕ → ℚ≥0)
    (hw : ∀ ρ, (𝔼 y, if draw y = ρ then (1 : ℚ≥0) else 0) = w #ρ.free)
    (hbound : ∀ k ≤ n, ∑ ρ ∈ PartialAssignment.withFree (Fin n) k, cost ρ ≤
      #(PartialAssignment.withFree (Fin n) k) * bound k) :
    (𝔼 y, cost (draw y)) ≤ 𝔼 y, bound #(draw y).free := by
  classical
  rw [expect_comp_eq_sum_fiber draw cost,
    expect_comp_eq_sum_fiber draw (fun ρ => bound #ρ.free)]
  simp_rw [hw]
  rw [sum_mul_by_freeCount, sum_mul_by_freeCount]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    ((hbound k (Nat.le_of_lt_succ (mem_range.mp hk))).trans_eq ?_) (by positivity)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact sum_congr rfl fun ρ hρ => by rw [PartialAssignment.mem_withFree.mp hρ]

private theorem expect_decode_fiber_eq {Y : Type*} [Fintype Y] [Nonempty Y]
    (decode : Y → Option Bool) (p q : ℚ≥0)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (ρ : PartialAssignment (Fin n)) :
    (𝔼 y : Fin n → Y, if (fun j => decode (y j)) = ρ then (1 : ℚ≥0) else 0) =
      p ^ #ρ.free * q ^ (n - #ρ.free) := by
  classical
  have hpoint (y : Fin n → Y) :
      (if (fun j => decode (y j)) = ρ then (1 : ℚ≥0) else 0) =
        ∏ j, if decode (y j) = ρ j then (1 : ℚ≥0) else 0 := by
    by_cases h : (fun j => decode (y j)) = ρ
    · simp [congrFun h]
    · simp only [h, ite_false]
      have h' : ∃ j, decode (y j) ≠ ρ j := not_forall.mp (fun hall => h (funext hall))
      obtain ⟨j, hj⟩ := h'
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  simp_rw [hpoint]
  have hh := Probability.isKWiseIndependentHash_id (X := Fin n) (Y := Y) n
  have hprod := hh.expect_prod (T := Finset.univ) (by simp)
    (fun j y => if decode y = ρ j then (1 : ℚ≥0) else 0)
  rw [show (𝔼 y : Fin n → Y, ∏ j, if decode (y j) = ρ j then (1 : ℚ≥0) else 0) =
      ∏ j, (𝔼 y, if decode y = ρ j then (1 : ℚ≥0) else 0) from hprod]
  have he (j : Fin n) :
      (𝔼 y, if decode y = ρ j then (1 : ℚ≥0) else 0) = if j ∈ ρ.free then p else q := by
    cases hj : ρ j with
    | none => simpa [PartialAssignment.mem_free, hj] using hp
    | some b => simpa [PartialAssignment.mem_free, hj] using hq b
  simp_rw [he]
  rw [Finset.prod_ite]
  have hg : (Finset.univ.filter fun j : Fin n => j ∈ ρ.free) = ρ.free := by ext j; simp
  have hb : (Finset.univ.filter fun j : Fin n => j ∉ ρ.free) = ρ.freeᶜ := by ext j; simp
  simp only [hg, hb, Finset.prod_const, Finset.card_compl, Fintype.card_fin]

private theorem sq_bound_le (x L t P : ℚ) (hL : 0 ≤ L) (ht : 0 ≤ t) (hP : 0 < P)
    (hx : x ^ 2 ≤ L ^ 2 * t ^ 3) : x ≤ L * (P * t ^ 2 + t / P) := by
  have heq : (P * t ^ 2 + t / P) ^ 2 = (P * t ^ 2 - t / P) ^ 2 + 4 * t ^ 3 := by
    field_simp
    ring
  have hb : t ^ 3 ≤ (P * t ^ 2 + t / P) ^ 2 := by
    rw [heq]
    nlinarith only [sq_nonneg (P * t ^ 2 - t / P), pow_nonneg ht 3]
  have hs : x ^ 2 ≤ (L * (P * t ^ 2 + t / P)) ^ 2 := by
    rw [mul_pow]
    exact hx.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg L))
  exact le_of_not_gt fun h =>
    (not_lt_of_ge hs) (pow_lt_pow_left₀ h (by positivity) (by decide))

private theorem sum_size_withFree_le (f : BooleanFunction (n + 1))
    (hf : HasReadOnceFormula f) (hn : 0 < n) {P : ℚ≥0} (hP : 0 < P)
    (k : ℕ) (hk : k ≤ n) :
    (∑ ρ ∈ PartialAssignment.withFree (Fin n) k,
      (readOnceFormulaSize (f ∘ (snocNone ρ).fill) : ℚ≥0)) ≤
      #(PartialAssignment.withFree (Fin n) k) *
        (1 + readOnceFormulaSize f * (P * ((k : ℚ≥0) / n) ^ 2 + ((k : ℚ≥0) / n) / P)) := by
  classical
  by_cases hk0 : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_div, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero, mul_one]
    calc
      _ ≤ ∑ ρ ∈ PartialAssignment.withFree (Fin n) 0, (1 : ℚ≥0) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        exact_mod_cast readOnceFormulaSize_le_one_of_free_eq_zero f hf (ρ := ρ)
          (PartialAssignment.mem_withFree.mp hρ)
      _ = _ := by simp
  · let s := PartialAssignment.withFree (Fin n) k
    let A : ℕ := ∑ ρ ∈ s, readOnceFormulaSize (f ∘ (snocNone ρ).fill)
    let L := readOnceFormulaSize f
    have hl : (snocNone (PartialAssignment.empty : PartialAssignment (Fin n))).fill = id := by
      funext x j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i
        simp [PartialAssignment.fill, PartialAssignment.empty]
    have hnat : (A - #s) ^ 2 * n ^ 3 ≤ L ^ 2 * k ^ 3 * #s ^ 2 := by
      have hh := sum_extensions_readOnceFormulaSize_sub_sq_le f hf
        (PartialAssignment.empty : PartialAssignment (Fin n)) (k := k)
        (by omega) (by simpa using hk)
      simp only [PartialAssignment.free_empty, Finset.card_univ, Fintype.card_fin, hl,
        Function.comp_id] at hh
      refine hh.trans ?_
      gcongr
      exact Nat.sub_le _ _
    let t : ℚ := (k : ℚ) / n
    let V : ℚ := (P : ℚ) * t ^ 2 + t / P
    have hQ : (A : ℚ) ≤ (#s : ℚ) * (1 + (L : ℚ) * V) := by
      by_cases h : #s ≤ A
      · have hcast : ((A : ℚ) - #s) ^ 2 * (n : ℚ) ^ 3 ≤
            (L : ℚ) ^ 2 * (k : ℚ) ^ 3 * (#s : ℚ) ^ 2 := by
          rw [← Nat.cast_sub h]
          exact_mod_cast hnat
        have hnQ : 0 < (n : ℚ) := by exact_mod_cast hn
        have hsq : ((A : ℚ) - #s) ^ 2 ≤ ((L : ℚ) * #s) ^ 2 * t ^ 3 := by
          have hmul :
              ((A : ℚ) - #s) ^ 2 * (n : ℚ) ^ 3 ≤ ((L : ℚ) * #s) ^ 2 * t ^ 3 * (n : ℚ) ^ 3 :=
            hcast.trans_eq (by dsimp only [t]; field_simp)
          exact (mul_le_mul_iff_left₀ (pow_pos hnQ 3)).mp hmul
        have haux := sq_bound_le ((A : ℚ) - #s) ((L : ℚ) * #s) t P (by positivity)
          (by dsimp only [t]; positivity) (by exact_mod_cast hP) hsq
        change (A : ℚ) - #s ≤ ((L : ℚ) * #s) * V at haux
        linarith [show (#s : ℚ) * (1 + (L : ℚ) * V) =
          (#s : ℚ) + ((L : ℚ) * #s) * V by ring]
      · have hge : (A : ℚ) ≤ (#s : ℚ) := by exact_mod_cast (Nat.le_of_not_ge h)
        have hpos : 0 ≤ V := by
          dsimp only [V, t]
          positivity
        exact hge.trans (by
          nth_rw 1 [← mul_one (#s : ℚ)]
          gcongr
          exact le_add_of_nonneg_right (by positivity))
    have hNN : (A : ℚ≥0) ≤ (#s : ℚ≥0) * (1 + (L : ℚ≥0) *
        (P * ((k : ℚ≥0) / n) ^ 2 + ((k : ℚ≥0) / n) / P)) := by
      exact_mod_cast hQ
    simpa [A, s, L] using hNN

private theorem expect_freeCount_and_sq {Y : Type*} [Fintype Y] [Nonempty Y]
    (decode : Y → Option Bool) (p : ℚ≥0)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = p) :
    let K : (Fin n → Y) → ℚ≥0 := fun y =>
      #(PartialAssignment.free (fun j => decode (y j)))
    (𝔼 y, K y) = n * p ∧ (𝔼 y, (K y) ^ 2) ≤ (n * p) ^ 2 + n * p := by
  classical
  intro K
  let X (y : Y) : ℚ≥0 := if decode y = none then 1 else 0
  have hK (y : Fin n → Y) : K y = ∑ j, X (y j) := by
    simp [K, X, Finset.sum_boole, PartialAssignment.free]
  let hh := Probability.isKWiseIndependentHash_id (X := Fin n) (Y := Y) 2
  have hone (i : Fin n) : (𝔼 y : Fin n → Y, X (y i)) = p := by
    simpa [id, X, hp] using hh.expect_prod (T := {i}) (by simp) (fun _ => X)
  constructor
  · simp_rw [hK]
    rw [Finset.expect_sum_comm]
    simp [hone]
  · have htwo (i j : Fin n) :
        (𝔼 y : Fin n → Y, X (y i) * X (y j)) ≤ p ^ 2 + if i = j then p else 0 := by
      by_cases hij : i = j
      · subst j
        have hsq (y : Fin n → Y) : X (y i) * X (y i) = X (y i) := by
          by_cases h : decode (y i) = none <;> simp [X, h]
        simp_rw [hsq, hone]
        simp
      · have h := hh.expect_prod (T := {i, j}) (by simp [hij]) (fun _ => X)
        simpa [id, Finset.prod_pair hij, X, hp, pow_two, hij] using h.le
    simp_rw [hK, pow_two, Finset.sum_mul_sum]
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm]
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (p ^ 2 + if i = j then p else 0) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => htwo i j
      _ = _ := by
        simp [Finset.sum_add_distrib, pow_two]
        ring

private theorem mean_moment_bound (P N : ℚ≥0) (hP : 0 < P) (hN : 0 < N) (hn : P ^ 2 ≤ N) :
    P / N ^ 2 * ((N * (P ^ 2)⁻¹) ^ 2 + N * (P ^ 2)⁻¹) +
      (1 / (N * P)) * (N * (P ^ 2)⁻¹) ≤ 3 / P ^ 3 := by
  have he : P / N ^ 2 * ((N * (P ^ 2)⁻¹) ^ 2 + N * (P ^ 2)⁻¹) +
      (1 / (N * P)) * (N * (P ^ 2)⁻¹) = 2 / P ^ 3 + 1 / (N * P) := by
    field_simp [hP.ne', hN.ne']; ring
  rw [he]
  have hprod : P ^ 3 ≤ N * P := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right hn hP.le
  have hrec : 1 / (N * P) ≤ 1 / P ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hP 3) hprod
  calc
    _ ≤ 2 / P ^ 3 + 1 / P ^ 3 := add_le_add le_rfl hrec
    _ = _ := by ring

private theorem expect_readOnceFormulaSize_comp_independent_le
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 0 < P) (hn : P ^ 2 ≤ n)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction (n + 1)) (hf : HasReadOnceFormula f) :
    (𝔼 y : Fin n → Y,
      (readOnceFormulaSize (f ∘ (snocNone (fun j => decode (y j))).fill) : ℚ≥0)) ≤
      1 + readOnceFormulaSize f * (3 / P ^ 3) := by
  let p := (P ^ 2)⁻¹
  have hnQ : 0 < (n : ℚ≥0) := (pow_pos hP 2).trans_le hn
  have hnN : 0 < n := by exact_mod_cast hnQ
  let draw (y : Fin n → Y) : PartialAssignment (Fin n) := fun j => decode (y j)
  let K (y : Fin n → Y) : ℚ≥0 := #(draw y).free
  let cost (ρ : PartialAssignment (Fin n)) : ℚ≥0 :=
    readOnceFormulaSize (f ∘ (snocNone ρ).fill)
  let V (t : ℚ≥0) := P * (t / n) ^ 2 + (t / n) / P
  have hw (ρ : PartialAssignment (Fin n)) :
      (𝔼 y, if draw y = ρ then (1 : ℚ≥0) else 0) = p ^ #ρ.free * q ^ (n - #ρ.free) :=
    expect_decode_fiber_eq decode p q hp hq ρ
  have hK := expect_freeCount_and_sq (n := n) decode p hp
  change (𝔼 y, K y) = n * p ∧ (𝔼 y, (K y) ^ 2) ≤ (n * p) ^ 2 + n * p at hK
  have hV : (𝔼 y, V (K y)) ≤ 3 / P ^ 3 := by
    have hpoint (y : Fin n → Y) :
        V (K y) = (P / (n : ℚ≥0) ^ 2) * (K y) ^ 2 + (1 / (n * P)) * K y := by
      dsimp only [V]
      field_simp
    simp_rw [hpoint]
    rw [Finset.expect_add_distrib, ← Finset.mul_expect univ (fun y => (K y) ^ 2),
      ← Finset.mul_expect univ K, hK.1]
    calc
      _ ≤ P / (n : ℚ≥0) ^ 2 * ((n * p) ^ 2 + n * p) + (1 / (n * P)) * (n * p) := by
        gcongr
        exact hK.2
      _ ≤ _ := mean_moment_bound P n hP hnQ hn
  change (𝔼 y, cost (draw y)) ≤ _
  refine (expect_cost_le_of_sum_withFree_le draw cost (fun k => p ^ k * q ^ (n - k))
    (fun k => 1 + readOnceFormulaSize f * V k) hw (sum_size_withFree_le f hf hnN hP)).trans ?_
  change (𝔼 y : Fin n → Y, (1 + readOnceFormulaSize f * V (K y))) ≤ _
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr

private theorem readOnceFormulaSize_comp_init (f : BooleanFunction n) :
    readOnceFormulaSize (f ∘ Fin.init) = formulaSize f := by
  obtain ⟨F, hF, hFsize⟩ := exists_computes_leafSize_eq f
  have hcomp : (Formula.liftNoStar F).Computes interpretation (f ∘ Fin.init) := fun x => by
    simp [hF (Fin.init x)]
  have hstar : (Formula.liftNoStar F).leafSizeIn {Fin.last n} ≤ 1 := by simp
  refine le_antisymm ((readOnceFormulaSize_le hcomp hstar).trans_eq (by simp [hFsize])) ?_
  obtain ⟨G, hG, _, hGsize⟩ :=
    exists_readOnce_computes_leafSize_eq (show HasReadOnceFormula _ from ⟨_, hcomp, hstar⟩)
  let inputs : Fin (n + 1) → Formula signature n :=
    Fin.snoc (fun j => Formula.input j) (Formula.const false)
  have heval (x : BitString n) :
      (fun j => (inputs j).eval interpretation x) = Fin.snoc x false := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp [inputs]
    · intro i
      simp [inputs]
  have hcomp' : (G.bind inputs).Computes interpretation f := fun x => by
    rw [Formula.eval_bind, heval, hG]
    simp
  have hleaves : (G.bind inputs).leafSize ≤ G.leafSize :=
    Formula.leafSize_bind_le (fun j => by
      refine Fin.lastCases ?_ ?_ j
      · simp [inputs]
      · intro i
        simp [inputs]) G
  exact ((formulaSize_le hcomp').trans hleaves).trans_eq hGsize

private theorem expect_formulaSize_comp_independent_le
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 0 < P) (hn : P ^ 2 ≤ n)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 y : Fin n → Y,
      (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (y j))) : ℚ≥0)) ≤
      1 + formulaSize f * (3 / P ^ 3) := by
  obtain ⟨F, hF, _⟩ := exists_computes_leafSize_eq f
  have hcomp : (Formula.liftNoStar F).Computes interpretation (f ∘ Fin.init) := fun x => by
    simp [hF (Fin.init x)]
  have h := expect_readOnceFormulaSize_comp_independent_le decode hP hn hp hq
    (f ∘ Fin.init) ⟨_, hcomp, by simp⟩
  have ht (ρ : PartialAssignment (Fin n)) :
      (f ∘ Fin.init) ∘ (snocNone ρ).fill = (f ∘ ρ.fill) ∘ Fin.init := by
    funext x
    simp [Function.comp_def, fill_snocNone]
  simpa only [ht, readOnceFormulaSize_comp_init] using h

private theorem BlockTree.expect_restrictedCost_le
    {Y : Type*} [Fintype Y] [Nonempty Y] (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 0 < P) (hn : P ^ 2 ≤ n)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    {d : ℕ} (T : BlockTree n) (hT : T.IsValid d) :
    (𝔼 y : Fin n → Y, (T.restrictedCost (fun j => decode (y j)) : ℚ≥0)) ≤
      (3 / P ^ 3) * T.origLeaves + (1 + 3 / P ^ 3) * T.numBlocks := by
  let c : ℚ≥0 := 3 / P ^ 3
  change _ ≤ c * T.origLeaves + (1 + c) * T.numBlocks
  induction T with
  | leaf F =>
    have h := expect_formulaSize_comp_independent_le decode hP hn hp hq (F.eval interpretation)
    have hF : (formulaSize (F.eval interpretation) : ℚ≥0) ≤ F.leafSize := by
      exact_mod_cast formulaSize_le (F := F) (fun _ => rfl)
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_one, mul_one]
    exact h.trans (by
      change 1 + formulaSize (F.eval interpretation) * c ≤ c * F.leafSize + (1 + c)
      calc
        _ ≤ 1 + F.leafSize * c := by gcongr
        _ = c * F.leafSize + 1 := by ring
        _ ≤ _ := add_le_add le_rfl (le_add_of_nonneg_right (by positivity)))
  | unary F t ih =>
    obtain ⟨hStar, _, ht⟩ := hT
    have hf : HasReadOnceFormula (F.eval interpretation) := ⟨F, fun _ => rfl, hStar⟩
    have h := expect_readOnceFormulaSize_comp_independent_le decode hP hn hp hq _ hf
    have hF : (readOnceFormulaSize (F.eval interpretation) : ℚ≥0) ≤ F.origLeafSize + 1 := by
      have h' := (readOnceFormulaSize_le (F := F) (fun _ => rfl) hStar).trans
        (show F.leafSize ≤ F.origLeafSize + 1 by rw [← F.origLeafSize_add_star]; gcongr)
      exact_mod_cast h'
    have h' := ih ht
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Nat.cast_one, Finset.expect_add_distrib]
    have hF' : 1 + readOnceFormulaSize (F.eval interpretation) * c ≤
        1 + (F.origLeafSize + 1) * c := by gcongr
    exact (add_le_add (h.trans hF') h').trans_eq (by ring)
  | binary _ t₁ t₂ ih₁ ih₂ =>
    simp only [BlockTree.restrictedCost, BlockTree.origLeaves, BlockTree.numBlocks,
      Nat.cast_add, Finset.expect_add_distrib]
    exact (add_le_add (ih₁ hT.1) (ih₂ hT.2)).trans_eq (by ring)

/-- A limited-independence restriction with free rate `1 / P²` shrinks De Morgan formulas
in expectation by at most `19 / P³`, up to an additive four leaves. -/
theorem expect_formulaSize_comp_hashFill_le {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {h : ι → Fin n → Y} {d : ℕ}
    (hh : Probability.IsKWiseIndependentHash d h) (hd : 2 ≤ d) (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 1 ≤ P) (hn : P ^ 2 ≤ n) (hdP : P ^ 3 ≤ d)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      (19 / P ^ 3) * formulaSize f + 4 := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  obtain ⟨T, ht, he, hl, hblocks⟩ := BlockTree.exists_blockTree_decomp hd F
  have heval : T.eval = f := funext fun x => (he x).trans (hF x)
  nth_rw 1 [← heval]
  refine (Finset.expect_le_expect fun i _ =>
    (show (formulaSize (T.eval ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) ≤
      T.restrictedCost (fun j => decode (h i j)) by
      exact_mod_cast T.formulaSize_restrict_le_sum ht _)).trans ?_
  rw [T.expect_restrictedCost_comp_hash_eq hh decode ht]
  refine (T.expect_restrictedCost_le decode ((by decide : (0 : ℚ≥0) < 1).trans_le hP)
    hn hp hq ht).trans ?_
  let L : ℚ≥0 := formulaSize f
  let D : ℚ≥0 := d
  let B : ℚ≥0 := T.numBlocks
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < d by omega)
  have hc : (1 : ℚ≥0) ≤ P ^ 3 := by
    simpa using pow_le_pow_left₀ (by decide : (0 : ℚ≥0) ≤ 1) hP 3
  have hcount : D * B ≤ 4 * L + D := by
    rw [hsize] at hblocks
    dsimp only [D, B, L]
    exact_mod_cast hblocks
  have hbound : B ≤ 4 * L / P ^ 3 + 1 := by
    refine ((le_div_iff₀ hD).mpr (by simpa [mul_comm] using hcount)).trans ?_
    rw [add_div, div_self hD.ne']
    gcongr
  have hcoef : 1 + 3 / P ^ 3 ≤ (4 : ℚ≥0) := by
    have hdiv : 3 / P ^ 3 ≤ (3 : ℚ≥0) := by
      apply (div_le_iff₀ ((by decide : (0 : ℚ≥0) < 1).trans_le hc)).mpr
      simpa using mul_le_mul_of_nonneg_left hc (by decide : (0 : ℚ≥0) ≤ 3)
    calc
      _ ≤ (1 : ℚ≥0) + 3 := add_le_add le_rfl hdiv
      _ = _ := by norm_num
  rw [hl, hsize]
  change 3 / P ^ 3 * L + (1 + 3 / P ^ 3) * B ≤ _
  calc
    _ ≤ 3 / P ^ 3 * L + 4 * (4 * L / P ^ 3 + 1) := by gcongr
    _ = _ := by ring

end Cslib.Circuits.Boolean
