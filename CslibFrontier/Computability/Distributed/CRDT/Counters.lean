/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.CRDT.CvRDT
public import CslibFrontier.Computability.Distributed.CRDT.CmRDT
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Replicated Counters (`GCounter` and `PNCounter`)

This module formalizes state-based (`CvRDT`) and operation-based (`CmRDT`) replicated counters as
steps toward #7502 (after Shapiro, Preguiça, Baquero, and Zawirski
[ShapiroPreguicaBaqueroZawirski2011], §4.1, p. 11, and [ShapiroPreguicaBaqueroZawirski2011R], §3.1,
Specifications 6–7, pp. 14–16):

* **`GCounter P` (Grow-Only Counter, Specification 6):** per-replica vector `counts : P → ℕ` with
  pointwise `max` semilattice merge and query `∑ p : P, counts p`, proving `SemilatticeSup` /
  `OrderBot`, `CvRDT` and `CmRDT` instances, monotonicity of `GCounter.value`, and exact
  multi-replica global sum convergence (`GCounter.value_sup_of_local_counts`).
* **`PNCounter P` (Positive-Negative Counter, Specification 7):** paired `(pos, neg)` `GCounter`s
  evaluating to `(pos.value : ℤ) - (neg.value : ℤ)`, proving unconditional commutativity of
  increments and decrements and exact net-count evaluation.

## Main definitions

* `Cslib.Distributed.CRDT.GCounter`: state-based / op-based grow-only counter (`P → ℕ`).
* `Cslib.Distributed.CRDT.PNCounter`, `Cslib.Distributed.CRDT.PNCounterOp`: paired
  increment/decrement counter evaluating in `ℤ`.

## Main results

* `Cslib.Distributed.CRDT.GCounter.cmrdt_effectsCommute`,
  `Cslib.Distributed.CRDT.GCounter.mono_value`,
  `Cslib.Distributed.CRDT.GCounter.value_sup_of_local_counts`: `GCounter` commutativity,
  monotonicity, and exact global sum convergence.
* `Cslib.Distributed.CRDT.PNCounter.cmrdt_effectsCommute`,
  `Cslib.Distributed.CRDT.PNCounter.value_sup_of_local_counts`: `PNCounter` commutativity and exact
  global difference convergence.

## References

* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *Conflict-free Replicated Data
  Types*][ShapiroPreguicaBaqueroZawirski2011]
* [M. Shapiro, N. Preguiça, C. Baquero, M. Zawirski, *A comprehensive study of Convergent and
  Commutative Replicated Data Types*][ShapiroPreguicaBaqueroZawirski2011R]
-/

public section

namespace Cslib.Distributed.CRDT

/-! ### `GCounter`: Grow-Only Counter -/

/-- Replicated grow-only counter (`G-Counter`, [ShapiroPreguicaBaqueroZawirski2011], §4.1, p. 11;
[ShapiroPreguicaBaqueroZawirski2011R], §3.1.2, Specification 6, pp. 14–16) allocating one
natural-number slot per replica `p : P` (avoiding the lost-update anomaly of merging a single scalar
counter via `max`). -/
@[ext]
structure GCounter (P : Type*) where
  /-- Per-replica increment counts. -/
  counts : P → ℕ

instance {P : Type*} [Fintype P] : DecidableEq (GCounter P) :=
  fun a b => decidable_of_iff (a.counts = b.counts)
    ⟨GCounter.ext, congrArg GCounter.counts⟩

instance {P : Type*} : SemilatticeSup (GCounter P) where
  le a b := a.counts ≤ b.counts
  sup a b := ⟨a.counts ⊔ b.counts⟩
  le_refl a := le_refl a.counts
  le_trans _ _ _ := le_trans
  le_antisymm _ _ hab hba := GCounter.ext (le_antisymm hab hba)
  le_sup_left a b := le_sup_left (a := a.counts) (b := b.counts)
  le_sup_right a b := le_sup_right (a := a.counts) (b := b.counts)
  sup_le _ _ _ := sup_le

instance {P : Type*} : OrderBot (GCounter P) where
  bot := ⟨0⟩
  bot_le _ := fun _ => Nat.zero_le _

namespace GCounter

/-- Initial zero `GCounter`. -/
@[expose]
def zero (P : Type*) : GCounter P := ⊥

@[simp]
theorem counts_zero {P : Type*} (p : P) : (zero P).counts p = 0 := rfl

@[simp]
theorem counts_sup {P : Type*} (a b : GCounter P) (p : P) :
    (a ⊔ b).counts p = max (a.counts p) (b.counts p) := rfl

/-- Increment replica `p`'s entry by `1`. -/
@[expose]
def inc {P : Type*} [DecidableEq P] (p : P) (c : GCounter P) : GCounter P :=
  ⟨Function.update c.counts p (c.counts p + 1)⟩

/-- Total counter value `∑ p : P, c.counts p`. -/
@[expose]
def value {P : Type*} [Fintype P] (c : GCounter P) : ℕ :=
  ∑ p : P, c.counts p

theorem le_inc {P : Type*} [DecidableEq P] (p : P) (c : GCounter P) : c ≤ c.inc p := fun r => by
  simp only [inc, Function.update_apply]
  split_ifs with hr <;> simp [hr]

theorem inc_comm {P : Type*} [DecidableEq P] (p q : P) (c : GCounter P) :
    (c.inc p).inc q = (c.inc q).inc p := by
  rcases eq_or_ne p q with rfl | hpq
  · rfl
  · exact GCounter.ext (by
      simp [inc, Function.update_of_ne hpq, Function.update_of_ne hpq.symm,
        Function.update_comm hpq.symm])

@[simp]
theorem value_zero {P : Type*} [Fintype P] : (zero P).value = 0 :=
  Finset.sum_const_zero

@[simp]
theorem value_inc {P : Type*} [Fintype P] [DecidableEq P] (p : P) (c : GCounter P) :
    (c.inc p).value = c.value + 1 := by
  simp only [value, inc, Finset.sum_update_of_mem (Finset.mem_univ p),
    Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  omega

/-- Monotonicity of `GCounter.value` with respect to the semilattice order. -/
theorem mono_value {P : Type*} [Fintype P] : Monotone (value (P := P)) :=
  fun _ _ hab => Finset.sum_le_sum fun p _ => hab p

/-- State-based `CvRDT` instance for `GCounter P`. -/
@[expose]
def cvrdt (P : Type*) [Fintype P] [DecidableEq P] : CvRDT (GCounter P) P ℕ where
  init := zero P
  query := value
  update := inc
  update_infl := le_inc

/-- Op-based `CmRDT` instance for `GCounter P` where replica `p` broadcasts `p` to increment slot
`p` downstream. -/
@[expose]
def cmrdt (P : Type*) [Fintype P] [DecidableEq P] : CmRDT (GCounter P) P P ℕ where
  init := zero P
  query := value
  prepare p _ := p
  effect := inc

theorem cmrdt_effectsCommute {P : Type*} [Fintype P] [DecidableEq P] :
    EffectsCommute (cmrdt P).effect :=
  fun p q c => inc_comm q p c

/-- Exact multi-replica sum specification step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011R], §3.1.2, Specification 6, pp. 15–16): when each replica `p`
holds its own originated count `(rep p).counts p = k p` and no replica over-counts any peer
(`(rep q).counts p ≤ k p`), the global semilattice merge evaluates to `∑ p : P, k p`. -/
theorem value_sup_of_local_counts {P : Type*} [Fintype P] [Nonempty P]
    (rep : P → GCounter P) (k : P → ℕ)
    (hown : ∀ p, (rep p).counts p = k p)
    (hle : ∀ q p, (rep q).counts p ≤ k p) :
    (Finset.univ.sup' Finset.univ_nonempty rep).value = ∑ p : P, k p :=
  congrArg GCounter.value (le_antisymm (Finset.sup'_le _ _ fun q _ p => hle q p) fun p => by
    simpa only [← hown p] using Finset.le_sup' rep (Finset.mem_univ p) p)

end GCounter

/-! ### `PNCounter`: Positive-Negative Counter -/

/-- Update operations on a `PNCounter P`: increment or decrement at source replica `p`. -/
inductive PNCounterOp (P : Type*) where
  /-- Increment originated at replica `p`. -/
  | inc (p : P)
  /-- Decrement originated at replica `p`. -/
  | dec (p : P)
  deriving @[expose] DecidableEq

/-- Replicated increment/decrement counter (`PN-Counter`, [ShapiroPreguicaBaqueroZawirski2011],
§4.1, p. 11; [ShapiroPreguicaBaqueroZawirski2011R], §3.1.3, Specification 7, pp. 15–16) pairing
grow-only `pos` and `neg` `GCounter`s. -/
@[ext]
structure PNCounter (P : Type*) where
  /-- Per-replica increment totals. -/
  pos : GCounter P
  /-- Per-replica decrement totals. -/
  neg : GCounter P

instance {P : Type*} [Fintype P] : DecidableEq (PNCounter P) :=
  fun a b => decidable_of_iff (a.pos = b.pos ∧ a.neg = b.neg)
    ⟨fun ⟨h1, h2⟩ => PNCounter.ext h1 h2,
     fun h => ⟨congrArg PNCounter.pos h, congrArg PNCounter.neg h⟩⟩

instance {P : Type*} : SemilatticeSup (PNCounter P) where
  le a b := a.pos ≤ b.pos ∧ a.neg ≤ b.neg
  sup a b := ⟨a.pos ⊔ b.pos, a.neg ⊔ b.neg⟩
  le_refl a := ⟨le_refl a.pos, le_refl a.neg⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := PNCounter.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩

instance {P : Type*} : OrderBot (PNCounter P) where
  bot := ⟨⊥, ⊥⟩
  bot_le _ := ⟨bot_le, bot_le⟩

namespace PNCounter

/-- Initial zero `PNCounter`. -/
@[expose]
def zero (P : Type*) : PNCounter P := ⊥

/-- Increment `pos` at replica `p`. -/
@[expose]
def inc {P : Type*} [DecidableEq P] (p : P) (c : PNCounter P) : PNCounter P :=
  ⟨c.pos.inc p, c.neg⟩

/-- Increment `neg` (decrementing net value) at replica `p`. -/
@[expose]
def dec {P : Type*} [DecidableEq P] (p : P) (c : PNCounter P) : PNCounter P :=
  ⟨c.pos, c.neg.inc p⟩

/-- Apply a `PNCounterOp` to `c`. -/
@[expose]
def applyOp {P : Type*} [DecidableEq P] : PNCounterOp P → PNCounter P → PNCounter P
  | .inc p, c => c.inc p
  | .dec p, c => c.dec p

/-- Signed integer value `(c.pos.value : ℤ) - (c.neg.value : ℤ)`. -/
@[expose]
def value {P : Type*} [Fintype P] (c : PNCounter P) : ℤ :=
  (c.pos.value : ℤ) - (c.neg.value : ℤ)

theorem le_applyOp {P : Type*} [DecidableEq P] (op : PNCounterOp P) (c : PNCounter P) :
    c ≤ c.applyOp op := by
  cases op with
  | inc p => exact ⟨GCounter.le_inc p c.pos, le_refl c.neg⟩
  | dec p => exact ⟨le_refl c.pos, GCounter.le_inc p c.neg⟩

theorem applyOp_comm {P : Type*} [DecidableEq P] (op₁ op₂ : PNCounterOp P) (c : PNCounter P) :
    (c.applyOp op₁).applyOp op₂ = (c.applyOp op₂).applyOp op₁ := by
  cases op₁ <;> cases op₂ <;> simp [applyOp, inc, dec, GCounter.inc_comm]

@[simp]
theorem value_zero {P : Type*} [Fintype P] : (zero P).value = 0 := sub_self _

@[simp]
theorem value_inc {P : Type*} [Fintype P] [DecidableEq P] (p : P) (c : PNCounter P) :
    (c.inc p).value = c.value + 1 := by
  simp only [value, inc, GCounter.value_inc]; omega

@[simp]
theorem value_dec {P : Type*} [Fintype P] [DecidableEq P] (p : P) (c : PNCounter P) :
    (c.dec p).value = c.value - 1 := by
  simp only [value, dec, GCounter.value_inc]; omega

/-- State-based `CvRDT` instance for `PNCounter P`. -/
@[expose]
def cvrdt (P : Type*) [Fintype P] [DecidableEq P] : CvRDT (PNCounter P) (PNCounterOp P) ℤ where
  init := zero P
  query := value
  update := applyOp
  update_infl := le_applyOp

/-- Op-based `CmRDT` instance for `PNCounter P`. -/
@[expose]
def cmrdt (P : Type*) [Fintype P] [DecidableEq P] :
    CmRDT (PNCounter P) (PNCounterOp P) (PNCounterOp P) ℤ where
  init := zero P
  query := value
  prepare op _ := op
  effect := applyOp

theorem cmrdt_effectsCommute {P : Type*} [Fintype P] [DecidableEq P] :
    EffectsCommute (cmrdt P).effect :=
  fun op₁ op₂ c => applyOp_comm op₂ op₁ c

/-- Exact multi-replica net difference specification step (toward #7502, after
[ShapiroPreguicaBaqueroZawirski2011R], §3.1.3, Specification 7, pp. 15–16). -/
theorem value_sup_of_local_counts {P : Type*} [Fintype P] [Nonempty P]
    (rep : P → PNCounter P) (incK decK : P → ℕ)
    (hpos_own : ∀ p, (rep p).pos.counts p = incK p)
    (hpos_le : ∀ q p, (rep q).pos.counts p ≤ incK p)
    (hneg_own : ∀ p, (rep p).neg.counts p = decK p)
    (hneg_le : ∀ q p, (rep q).neg.counts p ≤ decK p) :
    (Finset.univ.sup' Finset.univ_nonempty rep).value =
      ((∑ p : P, incK p : ℕ) : ℤ) - ((∑ p : P, decK p : ℕ) : ℤ) := by
  rw [value, Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty PNCounter.pos (fun _ _ => rfl),
    Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty PNCounter.neg (fun _ _ => rfl),
    GCounter.value_sup_of_local_counts (PNCounter.pos ∘ rep) incK hpos_own hpos_le,
    GCounter.value_sup_of_local_counts (PNCounter.neg ∘ rep) decK hneg_own hneg_le]

end PNCounter

end Cslib.Distributed.CRDT
