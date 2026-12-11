/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Tracking a layered computation with bounded erasure

A simulator has to recover the original state at every layer. For each fixed input letter,
its transition must be invertible given the next machine state and one discarded symbol.
The number of possible discarded symbols bounds how many predecessors can merge.

This is an original treatment of state tracking. The transition table has the shape of
`ReadOnceProgram.stepAt`. We charge for retaining the state at every layer, even when two
states have the same accepting continuations. A fixed time horizon may be extended with
identity steps and unit capacities.

## Main definitions

* `Tracks` specifies the simulator. Its physical states may use any encoding.
* `copies` and `width` round up the largest incoming load at each state separately.
* `interval` measures reversible load after restarting at a cut with one copy of each
  reachable state. `peak` maximizes this cost adjusted for the erasures since the cut.
* `batch` reads independent streams in lockstep.

## Main results

* `isLeast_width` gives the simultaneous minimum at all layers.
* `batch_width_bounds` determines the exponential growth in the batch size. Each cut
  supplies a lower bound. Charging each rounding loss to the cut where it occurs gives
  the sum of those bounds as an upper bound. The crucial point is that the reversible
  loads factor across coordinates, even when the optimal tracker uses a joint encoding.
-/

public section

namespace Cslib.BranchingPrograms.Erasure

open Finset

variable {S A : Type*} (δ : ℕ → S → A → S) (start : S) (d : ℕ → ℕ)

/-- A state decoder at each layer and a simulation step for every letter. The discarded
coordinate has `d t` values. The next step receives only the first coordinate. -/
@[expose] def Tracks (w : ℕ → ℕ) : Prop :=
  ∃ read : ∀ t, Fin (w t) → S, (∃ q, read 0 q = start) ∧
    ∀ t a, ∃ step : Fin (w t) ↪ Fin (w (t + 1)) × Fin (d t),
      ∀ q, read (t + 1) (step q).1 = δ t (read t q) a

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- The most copies arriving at `y` under any one letter, when state `x` has `m x` copies. -/
@[expose] def incoming (f : S → A → S) (m : S → ℕ) (y : S) : ℕ :=
  univ.sup fun a => ∑ x, if f x a = y then m x else 0

/-- Optimal multiplicities for positive erasure capacities. Round separately at each state. -/
@[expose] def copies : ℕ → S → ℕ
  | 0 => fun x => if x = start then 1 else 0
  | t + 1 => fun y => incoming (δ t) (copies t) y ⌈/⌉ d t

/-- Total number of simulator states at layer `t` in the optimal construction. -/
@[expose] def width (t : ℕ) : ℕ := ∑ y, copies δ start d t y

private theorem embedding_iff {U V : Type*} [Fintype U] [Fintype V]
    (f : U → S) (g : V → S) :
    (∃ e : U ↪ V, ∀ x, g (e x) = f x) ↔
      ∀ y, Fintype.card {x // f x = y} ≤ Fintype.card {z // g z = y} := by
  constructor
  · rintro ⟨e, he⟩ y
    exact Fintype.card_le_of_injective
      (fun x : {x // f x = y} => (⟨e x.val, (he x.val).trans x.property⟩ : {z // g z = y}))
      (fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · intro h
    let e := fun y => (Function.Embedding.nonempty_of_card_le (h y)).some
    let L := Function.Embedding.sigmaMap
      (β := fun y => {x // f x = y}) (β' := fun y => {z // g z = y})
      (Function.Embedding.refl S) e
    exact ⟨(Equiv.sigmaFiberEquiv f).symm.toEmbedding.trans
      (L.trans (Equiv.sigmaFiberEquiv g).toEmbedding), fun x => (e (f x) ⟨x, rfl⟩).property⟩

private theorem step_iff {u v c : ℕ} (p : Fin u → S) (q : Fin v → S) (f : S → A → S) :
    (∀ a, ∃ e : Fin u ↪ Fin v × Fin c, ∀ x, q (e x).1 = f (p x) a) ↔
      ∀ y, incoming f (fun x => Fintype.card {i // p i = x}) y ≤
        c * Fintype.card {i // q i = y} := by
  have he (a : A) := embedding_iff (fun i => f (p i) a) (fun z : Fin v × Fin c => q z.1)
  simp only [he, incoming, Finset.sup_le_iff, mem_univ, forall_true_left]
  rw [forall_comm]
  refine forall_congr' fun y => forall_congr' fun a => ?_
  have h := Fintype.sum_fiberwise' p (fun x => if f x a = y then 1 else 0 : S → ℕ)
  simp only [sum_const, card_univ, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  have count {T : Type} [Fintype T] (l : T → S) :
      Fintype.card {i // l i = y} = ∑ i, if l i = y then 1 else 0 := by
    simp [Fintype.card_subtype]
  rw [h, count, count, count, Fintype.sum_prod_type_right]
  simp

/-- A single tracker attains all the minima. The competing decoders and transition
embeddings may be arbitrary functions of the entire simulator state. -/
theorem isLeast_width (hd : ∀ t, 0 < d t) :
    IsLeast {w | Tracks δ start d w} (width δ start d) := by
  constructor
  · let code (t : ℕ) : (Σ x, Fin (copies δ start d t x)) ≃ Fin (width δ start d t) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, width])
    let read (t : ℕ) := fun i => ((code t).symm i).1
    have count (t : ℕ) (y : S) :
        Fintype.card {i // read t i = y} = copies δ start d t y := by
      trans ∑ i, if read t i = y then 1 else 0
      · simp [Fintype.card_subtype]
      rw [← Equiv.sum_comp (code t)]
      simp [read, Fintype.sum_sigma]
    refine ⟨read, ⟨code 0 ⟨start, ⟨0, by simp [copies]⟩⟩, by simp [read]⟩, fun t => ?_⟩
    rw [step_iff]
    intro y
    simp only [count, copies]
    exact (ceilDiv_le_iff_le_mul (hd t)).mp le_rfl
  · rintro w ⟨read, ⟨q, hq⟩, step⟩
    have hb (t : ℕ) (y : S) :
        copies δ start d t y ≤ Fintype.card {i // read t i = y} := by
      induction t generalizing y with
      | zero =>
        rw [copies]
        split
        · subst y
          exact Fintype.card_pos_iff.mpr ⟨⟨q, hq⟩⟩
        · exact Nat.zero_le _
      | succ t ih =>
        rw [copies, ceilDiv_le_iff_le_mul (hd t)]
        refine le_trans ?_ ((step_iff (c := d t) (read t) (read (t + 1)) (δ t)).mp (step t) y)
        apply Finset.sup_le
        intro a ha
        refine le_trans ?_ (Finset.le_sup ha)
        exact sum_le_sum fun x _ => by split <;> simp [ih]
    intro t
    have h := Fintype.sum_fiberwise (read t) (fun _ => (1 : ℕ))
    simp only [sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_fin] at h
    exact (sum_le_sum fun y _ => hb t y).trans_eq h

/-- Keep just one copy per reachable state up through layer `j`. From then on, allow
no erasure. At a layer `t ≥ j`, this counts the reversible copies needed on `[j,t]`. -/
@[expose] def interval (j : ℕ) : ℕ → S → ℕ
  | 0 => fun x => if x = start then 1 else 0
  | t + 1 => fun y =>
    let n := incoming (δ t) (interval j t) y
    if t < j then min 1 n else n

/-- Scale all interval costs to the common denominator `∏ i < t, d i`. -/
@[expose] def peak (t : ℕ) : ℕ :=
  (range (t + 1)).sup fun j => (∏ i ∈ range j, d i) * ∑ y, interval δ start j t y

private theorem interval_start (hd : ∀ t, 0 < d t) (t : ℕ) (y : S) :
    interval δ start t t y = min 1 (copies δ start d t y) := by
  have pos (j n : ℕ) (z : S) : 0 < interval δ start j n z ↔ 0 < copies δ start d n z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih =>
      have hc (k : ℕ) : 0 < k ⌈/⌉ d n ↔ 0 < k := by
        rw [← not_le, ceilDiv_le_iff_le_mul (hd n), mul_zero, not_le]
      have hp (m : S → ℕ) : 0 < incoming (δ n) m z ↔
          ∃ a x, δ n x a = z ∧ 0 < m x := by
        have hi (p : Prop) [Decidable p] (r : ℕ) : 0 < (if p then r else 0) ↔ p ∧ 0 < r := by
          by_cases h : p <;> simp [h]
        simp only [incoming, Finset.lt_sup_iff, Finset.sum_pos_iff, mem_univ, true_and, hi]
      simp only [interval, copies, hc]
      split <;> simp [lt_min_iff, hp, ih]
  have h := pos t t y
  have hle : interval δ start t t y ≤ 1 := by
    cases t with
    | zero => simp only [interval] <;> split <;> omega
    | succ t => simp [interval]
  omega

variable [Nonempty A]

private theorem incoming_scaled {f : S → A → S} {m n : S → ℕ} {b c : ℕ}
    (h : ∀ x, b * m x ≤ c * n x) (y : S) :
    b * incoming f m y ≤ c * incoming f n y := by
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun a => ∑ x, if f x a = y then m x else 0)
  unfold incoming
  rw [he]
  refine le_trans ?_ (Nat.mul_le_mul_left c (Finset.le_sup ha))
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun x _ => by split <;> simp [h]

private theorem interval_lower (hd : ∀ t, 0 < d t) {j t : ℕ} (hj : j ≤ t) (y : S) :
    (∏ i ∈ range j, d i) * interval δ start j t y ≤
      (∏ i ∈ range t, d i) * copies δ start d t y := by
  induction t, hj using Nat.le_induction generalizing y with
  | base =>
    rw [interval_start δ start d hd]
    exact Nat.mul_le_mul_left _ (min_le_right _ _)
  | succ t hj ih =>
    simp only [interval, if_neg (not_lt.mpr hj), copies, prod_range_succ, mul_assoc]
    exact (incoming_scaled (f := δ t) ih y).trans
      (Nat.mul_le_mul_left _ ((ceilDiv_le_iff_le_mul (hd t)).mp le_rfl))

private theorem incoming_sum {f : S → A → S} {m : S → ℕ} {b : ℕ}
    {I : Finset ℕ} {c : ℕ → ℕ} {n : ℕ → S → ℕ}
    (h : ∀ x, b * m x ≤ ∑ j ∈ I, c j * n j x) (y : S) :
    b * incoming f m y ≤ ∑ j ∈ I, c j * incoming f (n j) y := by
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun a => ∑ x, if f x a = y then m x else 0)
  unfold incoming
  rw [he]
  refine le_trans ?_ (sum_le_sum fun j _ => Nat.mul_le_mul_left (c j) (Finset.le_sup ha))
  simp only [mul_sum]
  rw [sum_comm (s := I)]
  exact sum_le_sum fun x _ => by split <;> simp [h]

private theorem interval_upper (hd : ∀ t, 0 < d t) (t : ℕ) (y : S) :
    (∏ i ∈ range t, d i) * copies δ start d t y ≤
      ∑ j ∈ range (t + 1), (∏ i ∈ range j, d i) * interval δ start j t y := by
  induction t generalizing y with
  | zero => simp [copies, interval]
  | succ t ih =>
    rw [sum_range_succ, interval_start δ start d hd, prod_range_succ, mul_assoc, mul_assoc]
    have hp := incoming_sum (f := δ t) (I := range (t + 1)) (c := fun j => ∏ i ∈ range j, d i)
      (n := fun j => interval δ start j t) ih y
    refine le_trans ?_ (Nat.add_le_add (hp.trans ?_) le_rfl)
    · rw [← Nat.left_distrib]
      apply Nat.mul_le_mul_left
      rw [copies]
      generalize incoming (δ t) (copies δ start d t) y = m
      by_cases h : m ⌈/⌉ d t = 0
      · simp [h]
      rw [min_eq_left (Nat.one_le_iff_ne_zero.mpr h), mul_one, Nat.ceilDiv_eq_add_pred_div,
        mul_comm]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    · refine sum_le_sum fun j hj => le_of_eq ?_
      simp only [interval, if_neg (not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp hj)))]

/-- Independent inputs read in lockstep. Simulators of this table may encode the whole
tuple jointly and may pool the discarded symbols across coordinates. -/
@[expose] def batch (k : ℕ) (t : ℕ) (x : Fin k → S) (a : Fin k → A) : Fin k → S :=
  fun i => δ t (x i) (a i)

private theorem incoming_batch (f : S → A → S) (m : S → ℕ) (k : ℕ) (y : Fin k → S) :
    incoming (fun (x : Fin k → S) (a : Fin k → A) i => f (x i) (a i))
      (fun x => ∏ i, m (x i)) y = ∏ i, incoming f m (y i) := by
  let g := fun i (a : A) => ∑ x, if f x a = y i then m x else 0
  have expand (a : Fin k → A) :
      (∑ x : Fin k → S, if (fun i => f (x i) (a i)) = y then ∏ i, m (x i) else 0) =
        ∏ i, g i (a i) := by
    unfold g
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => by rw [Fintype.prod_ite_zero, funext_iff]
  change incoming _ _ _ = ∏ i, (univ.sup (g i))
  unfold incoming
  refine le_antisymm (Finset.sup_le fun a _ => ?_) ?_
  · rw [expand]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => Finset.le_sup (mem_univ _)
  · choose a _ ha using fun i => exists_mem_eq_sup univ univ_nonempty (g i)
    simp only [ha]
    rw [← expand]
    exact Finset.le_sup (mem_univ _)

private theorem interval_batch (k j t : ℕ) (y : Fin k → S) :
    interval (batch δ k) (fun _ => start) j t y = ∏ i, interval δ start j t (y i) := by
  induction t generalizing y with
  | zero => simp only [interval, Fintype.prod_boole, funext_iff]
  | succ t ih =>
    have step := incoming_batch (δ t) (interval δ start j t) k y
    rw [interval, funext ih]
    simp only [show incoming (batch δ k t) (fun x => ∏ i, interval δ start j t (x i)) y =
        ∏ i, incoming (δ t) (interval δ start j t) (y i) from step]
    by_cases h : t < j
    · simp only [interval, if_pos h]
      generalize incoming (δ t) (interval δ start j t) = m
      have hmin (n : ℕ) : min 1 n = if n ≠ 0 then 1 else 0 := by split <;> omega
      simp only [hmin]
      rw [Fintype.prod_boole]
      simp [Finset.prod_eq_zero_iff]
    · simp only [interval, if_neg h]

/-- For `k` synchronous copies with per-step capacity `(d i)^k`, the scaled optimal
width is within a factor `t + 1` of the `k`th power of the largest single-copy interval
cost. The factor is independent of `k`. -/
theorem batch_width_bounds (hd : ∀ t, 0 < d t) (k t : ℕ) :
    let w := width (batch δ k) (fun _ => start) (fun i => d i ^ k) t
    let scaled := (∏ i ∈ range t, d i) ^ k * w
    peak δ start d t ^ k ≤ scaled ∧ scaled ≤ (t + 1) * peak δ start d t ^ k := by
  let v := fun j => (∏ i ∈ range j, d i) * ∑ y, interval δ start j t y
  let D := fun i => d i ^ k
  have hD : ∀ i, 0 < D i := fun i => pow_pos (hd i) _
  have expand (j : ℕ) :
      (∑ y, (∏ i ∈ range j, D i) * interval (batch δ k) (fun _ => start) j t y) =
        v j ^ k := by
    rw [← mul_sum]
    simp only [D, v, mul_pow, Finset.prod_pow, Fintype.sum_pow, interval_batch]
  dsimp only [width]
  rw [← Finset.prod_pow, mul_sum]
  constructor
  · obtain ⟨j, hj, he⟩ := exists_mem_eq_sup (range (t + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _)) v
    unfold peak
    rw [he, ← expand]
    exact sum_le_sum fun y _ => interval_lower (batch δ k) (fun _ => start) D hD
      (Nat.le_of_lt_succ (mem_range.mp hj)) y
  · refine (sum_le_sum fun y _ => interval_upper (batch δ k) (fun _ => start) D hD t y).trans ?_
    rw [sum_comm]
    simp only [expand]
    simpa only [sum_const, card_range, smul_eq_mul] using
      (sum_le_sum (s := range (t + 1)) fun j hj =>
        Nat.pow_le_pow_left (show v j ≤ peak δ start d t from Finset.le_sup hj) k)

-- Two consecutive ternary overwrites with one discarded bit. The interior cut
-- contributes 18, beating both endpoints (9 and 12) in the scaled units.
private example :
    let f := fun (_ : ℕ) (_ a : Fin 3) => a
    width f 0 (fun _ => 2) 2 = 6 ∧ peak f 0 (fun _ => 2) 2 = 18 := by
  decide

end Cslib.BranchingPrograms.Erasure
