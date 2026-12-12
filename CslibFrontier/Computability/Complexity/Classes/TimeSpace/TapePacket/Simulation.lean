/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Descriptors
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Evaluator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.TapePacket.Capacity
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Simulating a clocked tape machine by guarded register operations

For a fixed machine and clock the same register program works for every initial control
and every initial tape. It returns the control and head coordinates, and answers single
queries to the final tapes. Coordinates are clipped only inside the computation.

The measured quantity is the explicit binary bank size plus the normalized stack allowance
passed to the guarded evaluator. Local table lookup and field arithmetic have denotational
semantics here. This original finite result leaves their uniform implementation and the
visited-work-tape bound of a native `DSPACE` decider open.

## Main definitions

* `Program` packages the schedule parameters, field modulus and register kernel independently
  of all initial inputs, with `Program.bankEncoding` flattening all three field registers into
  `3 * digits * width` bits.

## Main result

* `Heads.exists_simulation` chooses integral parameters and a prime field, and proves
  exact simulation with an integer power bound on the register and call budget.
-/

public section

namespace Cslib.TapePacket

/-- Controller for the clock box, using a translated nonnegative coordinate per axis. -/
abbrev BoxControl (ι Q : Type*) (d T : ℕ) := Controller ι d Q (Fin (2 * T + 1))

/-- The data of a guarded simulation. The program contains no tape input, computed
histories or cell values. The machine is part of the register kernel. -/
structure Program (ι Q : Type*) (d T w : ℕ) where
  /-- Cube side, also the number of steps per chunk. -/
  side : ℕ
  /-- Target number of steps per round, rounded up to whole chunks. -/
  quota : ℕ
  /-- Number of replies in a full epoch. -/
  length : ℕ
  /-- Digits per register. -/
  digits : ℕ
  /-- Width of each field element in the register bank. -/
  width : ℕ
  /-- Common field modulus. -/
  modulus : ℕ
  /-- The modulus defines a field. -/
  prime : Fact modulus.Prime
  /-- Every residue has a fixed-width binary representation. -/
  fits : modulus ≤ 2 ^ width
  /-- Only positive chunk sizes are used. -/
  positive : 0 < side
  /-- There is at least one full chunk per untruncated round. -/
  chunk : side ≤ quota
  /-- There is at least one full quota per untruncated epoch. -/
  round : quota ≤ length
  /-- The common kernel for the entire run. -/
  kernel : letI := prime
           Kernel ι (BoxControl ι Q d T) (ZMod modulus) d length
             (quota ⌈/⌉ side) side w digits (digits * (2 ^ w - 1) + 1)

variable {ι Q : Type*} {d T w : ℕ}

namespace Program

variable (P : Program ι Q d T w)

/-- A boundary query can suspend one extra caller per epoch beyond the history rounds.
At most one of the suspended callers per epoch retains a walk descriptor. -/
@[expose] def credit : ℕ :=
  let E := T ⌈/⌉ P.length
  let R := P.length ⌈/⌉ P.quota
  E * (R + 1) * w + E * (P.quota ⌈/⌉ P.side)

/-- Total bits for the three field registers, plus normalized units for recursive calls. -/
@[expose] def cost : ℕ := 3 * P.digits * P.width + P.credit

/-- Binary storage of all three registers with no loss of information. -/
def bankEncoding :
    Bank (ZMod P.modulus) P.digits ↪ (Fin (3 * P.digits * P.width) → Bool) :=
  letI := P.prime
  Bank.bits P.fits

/-- The finite controller whose transition table the program replays. -/
@[expose] def source : Machine ι d (BoxControl ι Q d T) :=
  letI := P.prime
  P.kernel.machine

variable [Fintype ι] [Fintype Q]

/-- Evaluate the initial control and the read-only source of initial symbols. Tape outputs
are functions of an address, so an observation need only evaluate one of them. -/
noncomputable def execute (q : Q) (x : ι → (Fin d → ℤ) → Bool) :
    Snapshot ι d (Controller ι d Q ℤ) :=
  open Classical in
  letI := P.prime
  let a := P.kernel.simulate (P.length ⌈/⌉ P.quota) T (T ⌈/⌉ P.length)
    P.credit ⟨Controller.initial T q, x⟩
  ⟨a.state.decode, a.tape⟩

/-- For every layout with the requested machine, the concrete guard is high enough for
both final queries, including when a quota or the last epoch overshoots the clock. -/
theorem execute_eq (M : Heads ι d Q) (h : P.source = M.bounded T)
    (q : Q) (x : ι → (Fin d → ℤ) → Bool) :
    P.execute q x = M.unbounded.step^[T] ⟨⟨q, fun _ _ => 0⟩, x⟩ := by
  classical
  let := P.prime
  change P.kernel.machine = M.bounded T at h
  have hq := P.positive.trans_le P.chunk
  have hL := hq.trans_le P.round
  have hr : P.length ≤ P.length ⌈/⌉ P.quota * (P.quota ⌈/⌉ P.side * P.side) :=
    (Nat.le_ceilDiv_mul hq).trans (Nat.mul_le_mul_left _ (Nat.le_ceilDiv_mul P.positive))
  unfold execute
  dsimp only
  rw [P.kernel.simulate_eq _ T _ P.credit _ ((min_le_right T P.length).trans hr)
    (Nat.le_ceilDiv_mul hL) le_rfl, h]
  exact M.run_bounded T q x

end Program

private theorem credit_le (d T w b q L z M : ℕ) :
    T ⌈/⌉ L * (L ⌈/⌉ q + 1) * w + T ⌈/⌉ L * (q ⌈/⌉ b) ≤ mixedCost d T 0 w b q L z M := by
  have hE : T ⌈/⌉ L ≤ 1 + T ⌈/⌉ L + 0 ⌈/⌉ M := by omega
  have hR : L ⌈/⌉ q + 1 ≤ 1 + L ⌈/⌉ q + M ⌈/⌉ z := by omega
  have h := Nat.mul_le_mul_right w (Nat.mul_le_mul hE hR)
  have g := Nat.mul_le_mul hE (show q ⌈/⌉ b ≤ w + q ⌈/⌉ b + z by omega)
  simp only [mixedCost]
  omega

private theorem cost_pow_le {B A W : ℕ} (hd : 0 < d) (hb : B ≤ A * W)
    (hs : W ^ (3 * d - 1) ≤ (4 * (6 ^ d + 25)) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d ∨
      W ^ 3 ≤ (4 * (6 ^ d + 25)) ^ 3 * T * 0 * w) :
    B ^ (3 * d - 1) ≤ (A * (4 * (6 ^ d + 25))) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d := by
  have h : W ^ (3 * d - 1) ≤ (4 * (6 ^ d + 25)) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d := by
    rcases hs with hs | hs
    · exact hs
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_zero, Nat.pow_eq_zero] at hs
    rw [hs.1, Nat.zero_pow (by omega)]
    exact Nat.zero_le _
  refine (Nat.pow_le_pow_left hb _).trans ?_
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc _ _ (T ^ _), Nat.mul_assoc _ _ (w ^ _)]
  exact Nat.mul_le_mul_left _ h

/-- Factor in the integer bound, depending only on the fixed number of tapes and
dimension. The first summand pays for all three packed registers. -/
@[expose] def simulationFactor (a d : ℕ) : ℕ :=
  (3 * (11 + 4 * d) * (4 + 2 * (d * a) + a) + 1) * (4 * (6 ^ d + 25))

/-- A single program for the clock and transition table works for all initial states
and tapes. The bound is on the binary register bank and normalized stack credit of
the guarded register evaluator. At dimension two its fifth power is at most a fixed
constant times `T ^ 3 * w ^ 2`. The last equality compares the control, signed head
coordinates and every output tape coordinate with the original unbounded machine. -/
theorem Heads.exists_simulation [Fintype ι] [DecidableEq ι] [Fintype Q]
    (M : Heads ι d Q) (hd : 0 < d) (hw : 0 < w) (hwT : w ≤ T) (hT : T < 2 ^ w)
    (ha : Fintype.card ι ≤ 2 ^ w) (hs : Fintype.card Q ≤ 2 ^ w) :
    ∃ P : Program ι Q d T w, P.source = M.bounded T ∧ P.length ≤ 2 * T ∧
      P.width ≤ (11 + 4 * d) * w ∧
      Fintype.card (Slots ι d (P.quota ⌈/⌉ P.side) P.side) ≤ 2 ^ P.width ∧
      Fintype.card (Candidates ι (BoxControl ι Q d T) d (P.quota ⌈/⌉ P.side)) ≤
        2 ^ ((1 + 2 * (d * Fintype.card ι)) * (w + P.quota ⌈/⌉ P.side)) ∧
      P.cost ^ (3 * d - 1) ≤
        simulationFactor (Fintype.card ι) d ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d ∧
      ∀ q x, P.execute q x = M.unbounded.step^[T] ⟨⟨q, fun _ _ => 0⟩, x⟩ := by
  obtain ⟨b, q, L, z, N, hb, hbq, hql, hlt, _, _, hpow⟩ :=
    exists_mixed_budget hd hw hwT (Nat.zero_le T)
  obtain ⟨m, v, hm, hhist, hslot, hmod, hv, hbank⟩ :=
    exists_capacity (z := z) (M := N) hT ha hs hb (hbq.trans hql) hql hlt
  obtain ⟨p, hp, hgrid, hsize, ⟨α⟩⟩ := exists_prime_nodes m w
  let : Fact p.Prime := hp
  have hc : Fintype.card (History ι (BoxControl ι Q d T) L) ≤
      Fintype.card (Fin m → Fin w → Bool) := by
    refine (History.card_le _ _ _).trans ?_
    unfold BoxControl
    rw [Controller.card, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm w m]
    exact hhist
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hc
  have hi : Fintype.card (Slots ι d (q ⌈/⌉ b) b) ≤ Fintype.card (Fin m × Fin w) := by
    rw [Slots.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hslot
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le hi
  let P : Program ι Q d T w :=
    ⟨b, q, L, m, v, p, hp, hsize.trans hmod, hb, hbq, hql,
      ⟨M.bounded T, Layout.prime hgrid, α, Nat.lt_succ_self _, enc, slot, ⟨0, hm⟩, ⟨0, hw⟩⟩⟩
  refine ⟨P, rfl, hlt, hv, Slots.card_le hslot hmod, Candidates.card_le hT hs,
    ?_, P.execute_eq M rfl⟩
  unfold simulationFactor
  refine cost_pow_le hd ?_ hpow
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hbank (credit_le d T w b q L z N)

end Cslib.TapePacket
