/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Joint tape packets

An original finite reduction for a round of simultaneous multidimensional reads.
A deterministic controller can keep its earlier replies and writes in its state. A query
returns one *initial* symbol per tape, so later writes can be handled by replay in the
controller. No independence between tapes is assumed.

For a fixed starting position, a descriptor has one trit per chunk, tape and coordinate.
It describes changes of cube index, including the final change. In each chunk the packet
has one slot per tape and point in a box of side `3 * b`. Repeated slots are harmless.

## Main results

* `mem_packet` proves coverage of every simultaneous query of a unit walk.
* `replay_iff` proves that any local oracle agreeing on a candidate's packet accepts that
  candidate if and only if it describes the global trace (ruling out false positives).
* `replay_eq` and `sum_replay` factor the acceptance test and express any final observable
  as a sum with one passing equality test.
-/

public section

namespace Cslib.TapePacket

variable {ι : Type*} {d n b : ℕ}

private theorem drift (p : ℕ → ℤ) (t r : ℕ)
    (h : ∀ s < r, (p (t + s + 1) - p (t + s)).natAbs ≤ 1) : (p (t + r) - p t).natAbs ≤ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := h r (Nat.lt_succ_self r)
    have := ih fun s hs => h s (Nat.lt_succ_of_lt hs)
    rw [← Nat.add_assoc]
    omega

private theorem index_le (x y : ℤ) (hb : 0 < b) (h : x ≤ y + b) :
    x / b ≤ y / b + 1 := by
  have hb' : (0 : ℤ) < b := by omega
  rw [← Int.add_mul_ediv_right y 1 (by omega : (b : ℤ) ≠ 0), Int.one_mul]
  exact Int.ediv_le_ediv hb' h

/-- Successive chunk-start cube differences, shifted by one. Out-of-range differences
are clipped so the test has a value even for a malformed speculative trace. -/
@[expose] def describe (n b : ℕ) (p : ℕ → ι → Fin d → ℤ) :
    Fin n → ι → Fin d → Fin 3 :=
  fun k i j =>
    let z := p ((k.val + 1) * b) i j / b - p (k.val * b) i j / b
    ⟨min (z + 1).toNat 2, by omega⟩

/-- Decode a coordinate by summing the preceding trits, with the initial position fixed. -/
@[expose] def origin (b : ℕ) (start : ι → Fin d → ℤ) (y : Fin n → ι → Fin d → Fin 3) :
    ℕ → ι → Fin d → ℤ
  | 0, i, j => start i j / b
  | k + 1, i, j =>
    origin b start y k i j + if hk : k < n then ((y ⟨k, hk⟩ i j).val : ℤ) - 1 else 0

private theorem origin_describe (p : ℕ → ι → Fin d → ℤ) (hb : 0 < b)
    {k : ℕ} (hk : k ≤ n) (i : ι) (j : Fin d)
    (h : ∀ s < k * b, (p (s + 1) i j - p s i j).natAbs ≤ 1) :
    origin b (p 0) (describe n b p) k i j = p (k * b) i j / b := by
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [origin, dite_eq_left (show k < n from hk), ih (by omega) fun s hs =>
      h s (hs.trans (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hb))]
    have hd := drift (fun t => p t i j) (k * b) b fun s hs =>
      h (k * b + s) (by rw [Nat.succ_mul]; omega)
    rw [← Nat.succ_mul, Nat.succ_eq_add_one] at hd
    have := index_le (p ((k + 1) * b) i j) (p (k * b) i j) hb (by omega)
    have := index_le (p (k * b) i j) (p ((k + 1) * b) i j) hb (by omega)
    simp only [describe]
    omega

/-- Address of a slot on tape `i`, indexed by a chunk and a vector of offsets. -/
@[expose] def address (b : ℕ) (start : ι → Fin d → ℤ) (y : Fin n → ι → Fin d → Fin 3)
    (i : ι) (k : Fin n) (u : Fin d → Fin (3 * b)) (j : Fin d) : ℤ :=
  origin b start y k.val i j * b - b + (u j).val

/-- A packet contains a site if at least one slot addresses it. -/
@[expose] def InPacket (b : ℕ) (start : ι → Fin d → ℤ) (y : Fin n → ι → Fin d → Fin 3)
    (i : ι) (x : Fin d → ℤ) : Prop :=
  ∃ k u, x = address b start y i k u

/-- Every simultaneous query of a unit walk occurs among the candidate's slots. -/
theorem mem_packet (p : ℕ → ι → Fin d → ℤ) {t : ℕ} (ht : t < n * b) (i : ι)
    (h : ∀ s < t, ∀ j, (p (s + 1) i j - p s i j).natAbs ≤ 1) :
    InPacket b (p 0) (describe n b p) i (p t i) := by
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    simp [hz] at ht
  let k := t / b
  have hk : k < n := (Nat.div_lt_iff_lt_mul hb).mpr ht
  have hq : k * b + t % b = t := Nat.div_add_mod' t b
  let off := fun j => p t i j - (p (k * b) i j / b * b - b)
  have bound (j : Fin d) : 0 ≤ off j ∧ off j < (↑(3 * b : ℕ) : ℤ) := by
    have hd := drift (fun s => p s i j) (k * b) (t % b) fun s hs => h (k * b + s) (by omega) j
    rw [hq] at hd
    have := Nat.mod_lt t hb
    have := Int.ediv_mul_add_emod (p (k * b) i j) b
    have := Int.emod_nonneg (p (k * b) i j) (by omega : (b : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos (p (k * b) i j) (by omega : (0 : ℤ) < b)
    unfold off
    omega
  refine ⟨⟨k, hk⟩, fun j => ⟨(off j).toNat, by
    have := bound j
    omega⟩, funext fun j => ?_⟩
  rw [address, origin_describe p hb (Nat.le_of_lt hk) i j fun s hs => h s (by omega) j]
  have := bound j
  dsimp only [off] at *
  omega

variable {σ Γ : Type*} (pos : σ → ι → Fin d → ℤ) (next : σ → (ι → Γ) → σ)
  (init : σ) (tape : ι → (Fin d → ℤ) → Γ)

/-- Deterministic replay against fixed initial symbols. The next state can depend on the
entire vector of replies, including when the controller logs writes for later reads. -/
@[expose] def run : ℕ → σ
  | 0 => init
  | t + 1 =>
    let s := run t
    next s (fun i => tape i (pos s i))

variable (localTape : ι → (Fin d → ℤ) → Γ)

private theorem run_agree (y : Fin n → ι → Fin d → Fin 3)
    (hlocal : ∀ i x, InPacket b (pos init) y i x → localTape i x = tape i x)
    (hstep : ∀ s a i j, (pos (next s a) i j - pos s i j).natAbs ≤ 1)
    (oracle : ι → (Fin d → ℤ) → Γ)
    (hy : describe n b (fun t => pos (run pos next init oracle t)) = y)
    (ho : oracle = tape ∨ oracle = localTape) :
    ∀ t ≤ n * b, run pos next init localTape t = run pos next init tape t := by
  have hp (t : ℕ) (ht : t < n * b) (i : ι) :
      InPacket b (pos init) y i (pos (run pos next init oracle t) i) := by
    rw [← hy]
    exact mem_packet (fun t => pos (run pos next init oracle t)) ht i
      fun _ _ j => hstep _ _ i j
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    have he := ih (by omega)
    rw [run, run, he]
    apply congrArg (next _)
    funext i
    have hi := hp t ht i
    rcases ho with rfl | rfl
    · exact hlocal i _ hi
    · rw [he] at hi
      exact hlocal i _ hi

/-- A descriptor passes the local replay test against any oracle agreeing with `tape` on its
packet exactly when it describes the global trace. In particular, off-packet entries may be
arbitrary and may depend on the candidate. -/
theorem replay_iff (y : Fin n → ι → Fin d → Fin 3)
    (hlocal : ∀ i x, InPacket b (pos init) y i x → localTape i x = tape i x)
    (hstep : ∀ s a i j, (pos (next s a) i j - pos s i j).natAbs ≤ 1) :
    describe n b (fun t => pos (run pos next init localTape t)) = y ↔
      describe n b (fun t => pos (run pos next init tape t)) = y := by
  suffices ∀ oracle, describe n b (fun t => pos (run pos next init oracle t)) = y →
      (oracle = tape ∨ oracle = localTape) →
      describe n b (fun t => pos (run pos next init localTape t)) =
        describe n b (fun t => pos (run pos next init tape t)) from
    ⟨fun h => (this _ h (.inr rfl)).symm.trans h, fun h => (this _ h (.inl rfl)).trans h⟩
  intro oracle hy ho
  have he := run_agree pos next init tape localTape y hlocal hstep oracle hy ho
  funext k i j
  simp only [describe, he _ (Nat.mul_le_mul_right b k.isLt),
    he _ (Nat.mul_le_mul_right b (Nat.le_of_lt k.isLt))]

private noncomputable def fill (b : ℕ) (start : ι → Fin d → ℤ) (y : Fin n → ι → Fin d → Fin 3)
    (blank : Γ) (packet : ι → Fin n → (Fin d → Fin (3 * b)) → Γ) (i : ι) (x : Fin d → ℤ) :
    Γ := open Classical in
  if h : InPacket b start y i x then packet i h.choose h.choose_spec.choose else blank

private theorem fill_address (y : Fin n → ι → Fin d → Fin 3) (start : ι → Fin d → ℤ)
    (blank : Γ) (i : ι) (x : Fin d → ℤ) (h : InPacket b start y i x) :
    fill b start y blank (fun j k u => tape j (address b start y j k u)) i x = tape i x := by
  rw [fill, dite_eq_left h]
  exact congrArg (tape i) h.choose_spec.choose_spec.symm

/-- Complete unaddressed sites with a blank, simulate, and accept only the descriptor
of that simulation. Only the supplied packet is consulted. -/
noncomputable def replay {A : Type*} (n b : ℕ) [DecidableEq (Fin n → ι → Fin d → Fin 3)]
    (blank : Γ) (out : σ → A) (reject : A) (y : Fin n → ι → Fin d → Fin 3)
    (packet : ι → Fin n → (Fin d → Fin (3 * b)) → Γ) : A :=
  let s := run pos next init (fill b (pos init) y blank packet)
  if describe n b (fun t => pos (s t)) = y then out (s (n * b)) else reject

/-- The genuine descriptor returns the observable and every other one returns the
specified rejection value. Taking values in an option type separates failure from success. -/
theorem replay_eq {A : Type*} (n b : ℕ) [DecidableEq (Fin n → ι → Fin d → Fin 3)]
    (blank : Γ) (hstep : ∀ s a i j, (pos (next s a) i j - pos s i j).natAbs ≤ 1)
    (out : σ → A) (reject : A) (x : ι → (Fin d → ℤ) → Γ) (y : Fin n → ι → Fin d → Fin 3) :
    replay pos next init n b blank out reject y (fun i k u => x i (address b (pos init) y i k u)) =
      if describe n b (fun t => pos (run pos next init x t)) = y then
        out (run pos next init x (n * b)) else reject := by
  let aux := fill b (pos init) y blank (fun i k u => x i (address b (pos init) y i k u))
  have haux : ∀ i a, InPacket b (pos init) y i a → aux i a = x i a :=
    fill_address x y (pos init) blank
  have hy := replay_iff pos next init x aux y haux hstep
  change (if describe n b (fun t => pos (run pos next init aux t)) = y then
    out (run pos next init aux (n * b)) else reject) = _
  by_cases h : describe n b (fun t => pos (run pos next init x t)) = y
  · rw [ite_eq_left (hy.mpr h), ite_eq_left h]
    exact congrArg out (run_agree pos next init x aux y haux hstep x h
      (.inl rfl) _ (Nat.le_refl _))
  · rw [ite_eq_right (fun he => h (hy.mp he)), ite_eq_right h]

-- The site at -1 is the last point of cube -1. It also occurs in the next packet box.
private example :
    let start : Unit → Fin 1 → ℤ := fun _ _ => -1
    let y : Fin 2 → Unit → Fin 1 → Fin 3 := fun _ _ _ => 2
    address 2 start y () 0 (fun _ => 3) 0 = -1 ∧
      address 2 start y () 1 (fun _ => 1) 0 = -1 := by decide

/-- Sum the observable on the unique passing descriptor. The same table works for
every initial tape, with addresses independent of the symbols returned. -/
theorem sum_replay [Fintype ι] [DecidableEq ι] {A : Type*} [AddCommMonoid A]
    (n b : ℕ) (blank : Γ)
    (hstep : ∀ s a i j, (pos (next s a) i j - pos s i j).natAbs ≤ 1)
    (out : σ → A) (x : ι → (Fin d → ℤ) → Γ) :
    (∑ y, replay pos next init n b blank out 0 y
      (fun i k u => x i (address b (pos init) y i k u))) =
      out (run pos next init x (n * b)) := by
  simp only [replay_eq pos next init n b blank hstep, Fintype.sum_ite_eq]

end Cslib.TapePacket
