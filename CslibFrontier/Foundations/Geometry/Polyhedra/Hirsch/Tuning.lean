/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Foil

/-!
# Hirsch construction: `Tuning`

Formalizes the `Tuning` stage of [OpenAI2026Hirsch] on top of `Cslib.Polyhedra`.

## Main definitions

* `depths`, `Dials`, `D`, `rate`, `margin`, `cost`, and 15 further entries.

## Main results

* `tpos`, `crude_pos`, `rate_pos`, `rate_le`, `loss_pos`, `err_pos`, and 7 further entries.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Tuning` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- Definition `depths` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def depths (K cycles : ℕ) (hc : 0 < cycles) : ℕ → Board.Depths K
  | 0 => ⟨1, le_rfl⟩
  | k + 1 => ⟨cycles * (2 + (depths K cycles hc k).max), Nat.mul_pos hc (by omega)⟩

open Classical in
/-- `Dials` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
structure Dials where
  /-- Field `K` of `Dials`. -/
  K : ℕ
  /-- Field `a` of `Dials`. -/
  a : ℕ
  /-- Field `h` of `Dials`. -/
  h : ℕ
  /-- Field `J` of `Dials`. -/
  J : ℕ
  /-- Field `cycles` of `Dials`. -/
  cycles : ℕ
  /-- Field `run` of `Dials`. -/
  run : 0 < cycles
  /-- Field `tests` of `Dials`. -/
  tests : Thresholds K
  /-- Field `p` of `Dials`. -/
  p : ℝ
  /-- Field `z` of `Dials`. -/
  z : ℝ
  /-- Field `t` of `Dials`. -/
  t : ℝ
  /-- Field `L` of `Dials`. -/
  L : ℝ
  /-- Field `M` of `Dials`. -/
  M : ℝ
  /-- Field `A` of `Dials`. -/
  A : ℝ
  /-- Field `theta` of `Dials`. -/
  theta : ℝ
  /-- Field `gamma` of `Dials`. -/
  gamma : ℝ

namespace Dials

variable (u : Dials)

open Classical in
/-- Definition `D` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def D := depths u.K u.cycles u.run
open Classical in
/-- Definition `rate` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def rate (k : ℕ) := u.p * u.z ^ k
open Classical in
/-- Definition `margin` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def margin (k : ℕ) := Real.exp (-8 * u.L) ^ k
open Classical in
/-- Definition `cost` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def cost (k : ℕ) := (k : ℝ) * ((1 + 4 ^ u.K) * u.tests.value u.K)
open Classical in
/-- Definition `err` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def err := Board.Ledger.factor u.a u.h ^ u.K * u.theta
open Classical in
/-- Definition `U` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def U := u.a * u.t
open Classical in
/-- Definition `loss` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def loss := (u.K + 1) * u.A * u.M
open Classical in
/-- Definition `key` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def key := (1 + u.A) * u.p
open Classical in
/-- Definition `beta` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def beta := 2 * u.M * (u.K * (u.key + u.loss))
open Classical in
/-- Definition `capacity` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def capacity (k : ℕ) := Trial.Tests.capacity u.K (u.D k).max (u.D k).step
open Classical in
/-- Definition `error` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def error (k : ℕ) := u.capacity k * u.U * u.z ^ u.K + (u.K + 1) * u.loss

open Classical in
/-- `Valid` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
structure Valid : Prop where
  /-- Field `keys` of `Valid`. -/
  keys : 2 ≤ u.K
  /-- Field `base` of `Valid`. -/
  base : 2 ≤ u.a
  /-- Field `initial` of `Valid`. -/
  initial : 0 < u.p
  /-- Field `initial_le` of `Valid`. -/
  initial_le : u.p ≤ u.t
  /-- Field `target` of `Valid`. -/
  target : u.t ≤ 1
  /-- Field `thin` of `Valid`. -/
  thin : 0 < u.z
  /-- Field `thin_le` of `Valid`. -/
  thin_le : u.z ≤ 1
  /-- Field `lambda` of `Valid`. -/
  lambda : 0 ≤ u.L
  /-- Field `mass` of `Valid`. -/
  mass : 0 ≤ u.M
  /-- Field `link` of `Valid`. -/
  link : 0 ≤ u.A
  /-- Field `scale` of `Valid`. -/
  scale : 0 < u.theta
  /-- Field `passage` of `Valid`. -/
  passage : 0 < u.gamma
  /-- Field `crude` of `Valid`. -/
  crude : u.U ≤ u.tests.value 0
  /-- Field `reliable` of `Valid`. -/
  reliable : ∀ k ≤ u.h, u.gamma ≤ u.margin k ^ u.K - 2 * u.K * u.cost (k + 1)
  /-- Field `bounds` of `Valid`. -/
  bounds : ∀ k < u.h, u.capacity k * u.U ≤ u.gamma * u.M ∧
    u.capacity k * (u.tests.value u.K + (u.K * (u.D k).max + (u.D k).step + 1) * u.p) ≤ u.gamma *
      u.A
  /-- Field `compare` of `Valid`. -/
  compare : 3 * u.beta < u.theta ^ 2
  /-- Field `discard` of `Valid`. -/
  discard : u.key + u.loss ≤ u.theta
  /-- Field `rare` of `Valid`. -/
  rare : u.err ≤ u.t / 32
  /-- Field `bins` of `Valid`. -/
  bins : u.M < price u.t u.J
  /-- Field `small` of `Valid`. -/
  small : ∀ k < u.h, 2 * u.p + u.error k + u.err + u.K * u.p * u.M ≤ u.t / 4
  /-- Field `contraction` of `Valid`. -/
  contraction : u.K * Real.exp (-u.L) ≤ 1 / 2
  /-- Field `stop` of `Valid`. -/
  stop : (u.K * Real.exp (-u.L)) ^ u.cycles ≤ u.t / 2

namespace Valid

variable {u} (v : u.Valid)
include v

open Classical in
/-- Theorem `tpos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem tpos : 0 < u.t := v.initial.trans_le v.initial_le
open Classical in
/-- Theorem `crude_pos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem crude_pos : 0 < u.U :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) v.base) v.tpos
open Classical in
/-- Theorem `rate_pos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem rate_pos (k : ℕ) : 0 < u.rate k := mul_pos v.initial (pow_pos v.thin _)
open Classical in
/-- Theorem `rate_le` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem rate_le (k : ℕ) : u.rate k ≤ u.p :=
    mul_le_of_le_one_right v.initial.le (pow_le_one₀ v.thin.le v.thin_le)
open Classical in
/-- Theorem `loss_pos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem loss_pos : 0 ≤ u.loss := mul_nonneg (mul_nonneg (by positivity) v.link) v.mass
open Classical in
/-- Theorem `err_pos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem err_pos : u.theta ≤ u.err :=
  le_mul_of_one_le_left v.scale.le (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
open Classical in
/-- Theorem `error_pos` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem error_pos (k : ℕ) : 0 ≤ u.error k := by
  have := v.crude_pos
  have := v.thin
  have := v.loss_pos
  unfold error
  positivity

end Valid

open Classical in
/-- Theorem `cost_succ` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem cost_succ (k : ℕ) : u.cost (k + 1) = u.cost k + (1 + 4 ^ u.K) * u.tests.value u.K := by
  unfold cost
  push_cast
  ring

open Classical in
/-- Definition `Scale` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
abbrev Scale := Fin u.h → Bool
open Classical in
/-- Definition `Bin` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
abbrev Bin := Option (Fin u.J)

open Classical in
/-- Definition `dir` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def dir (east : Bool) (bin : u.Bin) := if bin.isSome then east else !east

end Dials

namespace Board

open Coins

variable {I Bit : Type*} [Fintype Bit] [DecidableEq Bit] [Fintype I] {coin : Coins Bit}
  {raw : coin.Raw I} {n : ℕ} {w : Board I n} {tag : Stamp Bit I} {k : ℕ} {u : Dials}

open Classical in
/-- `Stage` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
structure Stage (tag : Stamp Bit I) (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round)
    (d : Bool) : Prop where
  /-- Field `rate` of `Stage`. -/
  rate : raw.rate = u.rate k
  /-- Field `visible` of `Stage`. -/
  visible : tag.Visible w rule k (u.a ^ k)
  /-- Field `capped` of `Stage`. -/
  capped : tag.Capped rule old (!d) (u.a ^ k) (u.D k).step u.t
  /-- Field `reliable` of `Stage`. -/
  reliable : rule.Reliable w.place u.K (u.margin k) (u.cost k)

namespace Stage

variable {rule : Rules raw} {old : w.Round} {d : Bool}
  (G : Stage tag u k rule old d) (v : u.Valid)

open Classical in
/-- Definition `bad` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def bad (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  Stamp.bad rule old (!d) (u.a ^ (k + 1)) (u.D k).step

open Classical in
/-- Definition `screened` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def screened (u : Dials) (k : ℕ) (rule : Rules raw) (old : w.Round) (d : Bool) :=
  rule.screen u.tests (bad u k rule old d)

open Classical in
include G v in
/-- Theorem `merge` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem merge : tag.Capped rule old (!d) (u.a ^ (k + 1)) (u.D k).step u.U := by
  rw [pow_succ]
  exact G.capped.merge (by have := v.base; omega)

open Classical in
include G in
/-- Theorem `view` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem view : tag.Visible w (screened u k rule old d) k (u.a ^ (k + 1)) := by
  apply Stamp.Visible.screen
  rw [pow_succ]
  exact G.visible.enlarge _

open Classical in
include G v in
/-- Theorem `checked` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem checked : (screened u k rule old d).Reliable w.place u.K (u.margin k) (u.cost (k + 1)) := by
  rw [u.cost_succ]
  exact rule.reliable_screen _ _ G.reliable (fun g s _ hs =>
    ((G.merge v).given g s hs).trans v.crude)

open Classical in
/-- Definition `gate` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
def gate (hk : k ≤ u.h) := (G.checked v).gates (v.reliable k hk) u.tests (bad u k rule old d)
  (fun _ _ h => h.2)

open Classical in
include G v in
/-- Theorem `crude` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem crude (hide s : Finset I) (hs : s ⊆ hide) (j : ℕ) (i : I)
    (hi : w.place i ∈ piece (u.a ^ (k + 1)) j) :
    coin.law.prob (old.Cover (piece (u.a ^ (k + 1)) j) (!d) (u.D k).step
      ((screened u k rule old d).watch hide s) i) ≤ u.U := by
  apply le_trans _ (((G.merge v) hide s hs j).bound i hi)
  apply coin.law.mono
  intro x hc
  exact hc.mono (Finset.sdiff_subset_sdiff (rule.screen_pass ..) Finset.Subset.rfl)

open Classical in
/-- Theorem `ledger` in the `Tuning` stage of [OpenAI2026Hirsch]. -/
theorem ledger (hk : k < u.h) (j : ℕ) :
    Ledger (G.gate v hk.le) old (piece (u.a ^ (k + 1)) j) d (u.D k) u.M u.A := by
  have h := v.bounds k hk
  have hr : raw.pins.rate ≤ u.p := G.rate.le.trans (v.rate_le k)
  apply Ledger.make v.passage (u.tests.positive _).le v.mass v.link
    ((G.checked v).resample _ _ _ _) h.1 ?_ ?_ ?_
  · apply le_trans _ h.2
    unfold Dials.capacity
    gcongr
  · intro x g hg hn
    rw [← w.home_eq hg]
    exact Stamp.available rule u.tests hn
  · intro i hi
    have hh := G.crude v ∅ ∅ Finset.Subset.rfl j i hi
    apply le_trans _ hh
    apply coin.law.mono
    intro x hc
    simp only [Round.Cover, Rules.watch, Raw.force_empty, Finset.sdiff_empty]
    exact hc

end Stage
end Board
end Cslib.Polyhedra.Hirsch.Layer
