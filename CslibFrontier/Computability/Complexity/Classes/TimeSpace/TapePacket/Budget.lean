/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Data.Nat.Find

/-!
# Integer budgets for multidimensional tape packets

Original arithmetic for a schedule with at most `T` steps and `K` auxiliary bit reads.
The controller width `w` is a free parameter, typically logarithmic in `T`. All counts
include rounding, even when an epoch or a read quota exceeds the remaining work.

## Main definitions

* `Cslib.TapePacket.Descent` records the calls on one active dependency path.
* `Cslib.TapePacket.mixedCost` sums four charges for a schedule.

## Main results

* `Cslib.TapePacket.Descent.bounds` and `Cslib.TapePacket.Descent.attain` bound the numbers of
  live calls and descriptors and construct a path attaining both maxima.
* `Cslib.TapePacket.Descent.charge_le` bounds the combined charges on a path.
  `Cslib.TapePacket.Descent.charge_le_mixedCost` includes the history and packet.
* `Cslib.TapePacket.exists_mixed_budget` chooses all five quotas to bound that sum
  by a dimension-dependent constant times the larger of
  `(T ^ (2d - 1) w ^ d) ^ (1 / (3d - 1))` and `(T K w) ^ (1 / 3)`.
  The conclusion concerns the arithmetic expression itself. Relating a machine's
  space consumption to these charges is a separate problem.
-/

public section

namespace Cslib.TapePacket

/-- Active paths in the dependency graph with `R` rounds per epoch. The indices are the
epoch, the round (`none` for epoch-start data), the number of suspended calls and the
number of these calls holding a descriptor. Paths may stop at any node. The last two
rules distinguish the two inputs of a checkpoint update. -/
inductive Descent (R : ℕ) : ℕ → Option ℕ → ℕ → ℕ → Prop
  | stop (e v) : Descent R e v 0 0
  | previous {e r h g} : Descent R e (some r) h g → Descent R e (some (r + 1)) (h + 1) g
  | fetch {e r h g} : Descent R e none h g → Descent R e (some (r + 1)) (h + 1) (g + 1)
  | start {e h g} : Descent R e (some R) h g → Descent R (e + 1) (some 0) (h + 1) g
  | replay {e h g} : Descent R e (some R) h g → Descent R (e + 1) none (h + 1) g
  | carry {e h g} : Descent R e none h g → Descent R (e + 1) none (h + 1) g

/-- A packet query carries the descriptor to an epoch-start node. Leaving that node
strictly decreases the epoch, so at most one descriptor per epoch can be live. -/
theorem Descent.bounds {R e h g : ℕ} {v : Option ℕ} (p : Descent R e v h g) :
    h ≤ e * (R + 1) + v.getD 0 ∧ g ≤ e + min 1 (v.getD 0) := by
  induction p <;> simp only [Option.getD, Nat.add_mul, Nat.one_mul] at * <;> omega

/-- When each epoch has at least one round, a single path attains both maxima together.
It uses the previous history until the first round, fetches a cell and replays its writes. -/
theorem Descent.attain (e R : ℕ) (hR : 0 < R) (r : ℕ) :
    Descent R e (some (r + 1)) (e * (R + 1) + (r + 1)) (e + 1) := by
  induction e generalizing r with
  | zero =>
    rw [Nat.zero_mul]
    induction r with
    | zero => exact .fetch (.stop _ _)
    | succ r ih => exact .previous ih
  | succ e ih =>
    have h := ih (R - 1)
    rw [Nat.sub_add_cancel hR] at h
    rw [Nat.succ_mul]
    induction r with
    | zero => exact .fetch (.replay h)
    | succ r hr => exact .previous hr

/-- With a width-`w` record on each call and `c` extra units per stored descriptor, the
charge splits into a term per round and a term per epoch. -/
theorem Descent.charge_le {R e h g : ℕ} (p : Descent R e (some R) h g) (w c : ℕ) :
    h * w + g * c ≤ (e + 1) * R * w + (e + 1) * (w + c) := by
  obtain ⟨hh, hg⟩ := p.bounds
  have hh' : h ≤ (e + 1) * R + (e + 1) := by
    simp only [Option.getD, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hh ⊢
    omega
  have hg' : g ≤ e + 1 := by omega
  rw [Nat.mul_add (e + 1) w c, ← Nat.add_assoc, ← Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hh') (Nat.mul_le_mul_right _ hg')

/-- The charges for one history, one packet, the suspended histories and the suspended
descriptions. A chunk lasts at most `b` steps. The step caps per round and epoch are
`q` and `L`, with read caps `z` and `M`. The counts `E` and `R` allow a final partial epoch
and a final partial round. Each chunk reserves a box of side `3 * b` on one tape.
This suppresses fixed factors for the alphabet and the number of tapes. -/
@[expose] def mixedCost (d T K w b q L z M : ℕ) : ℕ :=
  let E := 1 + T ⌈/⌉ L + K ⌈/⌉ M
  let R := 1 + L ⌈/⌉ q + M ⌈/⌉ z
  let chunks := q ⌈/⌉ b
  L + chunks * (3 * b) ^ d + E * R * w + E * (w + chunks + z)

/-- In any allocated epoch with at most the allocated number of rounds, the two local
objects and the live calls fit the four charges together. Each descriptor contributes
one unit per chunk and one per reserved auxiliary answer. -/
theorem Descent.charge_le_mixedCost {R e h g : ℕ} (p : Descent R e (some R) h g)
    (d T K w b q L z M : ℕ) (he : e < 1 + T ⌈/⌉ L + K ⌈/⌉ M)
    (hr : R ≤ 1 + L ⌈/⌉ q + M ⌈/⌉ z) :
    L + q ⌈/⌉ b * (3 * b) ^ d + (h * w + g * (q ⌈/⌉ b + z)) ≤
      mixedCost d T K w b q L z M := by
  simp only [mixedCost]
  rw [Nat.add_assoc w, Nat.add_assoc (L + _)]
  refine Nat.add_le_add le_rfl ((p.charge_le _ _).trans ?_)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul he hr))
    (Nat.mul_le_mul_right _ he)

-- Every quotient is nonintegral, including both read quotas and the last chunk.
private example : mixedCost 2 7 4 2 2 3 5 2 3 = 157 := by decide

private theorem mixedCost_le {d T K w b e r : ℕ} (hw : 0 < w) (he : 0 < e) (hr : 0 < r)
    (hb : 0 < b) (hcover : e ≤ b * r) (hvol : b ^ d ≤ 2 ^ d * e)
    (hT : T ≤ 2 * e * (r * (e * w))) (hK : K ≤ e * (r * (r * w))) :
    mixedCost d T K w b (e * w) (r * (e * w)) (r * w) (r * (r * w)) ≤
      (6 ^ d + 25) * (r * (e * w)) := by
  have hq := Nat.mul_pos he hw
  have hz := Nat.mul_pos hr hw
  have hE : 1 + T ⌈/⌉ (r * (e * w)) + K ⌈/⌉ (r * (r * w)) ≤ 4 * e := by
    have := (Nat.ceilDiv_le_iff (Nat.mul_pos hr hq)).2 hT
    have := (Nat.ceilDiv_le_iff (Nat.mul_pos hr hz)).2 hK
    omega
  have hR : 1 + (r * (e * w)) ⌈/⌉ (e * w) + (r * (r * w)) ⌈/⌉ (r * w) ≤ 3 * r := by
    have h₁ : (r * (e * w)) ⌈/⌉ (e * w) ≤ r := (Nat.ceilDiv_le_iff hq).2 le_rfl
    have h₂ : (r * (r * w)) ⌈/⌉ (r * w) ≤ r := (Nat.ceilDiv_le_iff hz).2 le_rfl
    omega
  have hc : (e * w) ⌈/⌉ b ≤ r * w := by
    rw [ceilDiv_le_iff_le_mul hb, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hcover
  have hg : w + (e * w) ⌈/⌉ b + r * w ≤ 3 * (r * w) := by
    have := Nat.le_mul_of_pos_left w hr
    omega
  have hbox : (3 * b) ^ d ≤ 6 ^ d * e := by
    rw [Nat.mul_pow, show 6 = 3 * 2 by decide, Nat.mul_pow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hvol
  unfold mixedCost
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul hc hbox))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hE hR))) (Nat.mul_le_mul hE hg)).trans ?_
  exact Nat.le_of_eq (by grind only)

-- Rounding the side up costs at most a factor two per dimension.
private theorem rounded_volume {d e r : ℕ} (hd : 0 < d) (he : 0 < e) (hr : 0 < r)
    (h : e ^ (d - 1) ≤ r ^ d) : (e ⌈/⌉ r) ^ d ≤ 2 ^ d * e := by
  by_cases her : e ≤ r
  · have h₁ : e ⌈/⌉ r ≤ 1 := (ceilDiv_le_iff_le_mul hr).2 (by simpa using her)
    refine (Nat.pow_le_pow_left h₁ d).trans ?_
    rw [Nat.one_pow]
    exact Nat.mul_pos (Nat.two_pow_pos d) he
  have h₂ : e ⌈/⌉ r * r ≤ 2 * e := by
    have := Nat.ceilDiv_mul_lt (a := e) hr
    omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d) hr)
  calc
    _ = (e ⌈/⌉ r * r) ^ d := (Nat.mul_pow _ _ _).symm
    _ ≤ (2 * e) ^ d := Nat.pow_le_pow_left h₂ d
    _ = 2 ^ d * e * e ^ (d - 1) := by
      rw [Nat.mul_pow, Nat.mul_assoc, ← Nat.pow_succ', show (d - 1).succ = d by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ h

-- With an integer target S, use e = ⌊T/S⌋ and r = ⌈S/(e w)⌉ as the epoch
-- and round scales. Their product times w covers S with at most twofold slack.
private theorem schedule_of_scale {d T K w S : ℕ} (hd : 0 < d) (hw : 0 < w)
    (hS : 0 < S) (hst : S ≤ T) (htape : T ^ (2 * d - 1) * w ^ d ≤ S ^ (3 * d - 1))
    (hread : T * K * w ≤ S ^ 3) :
    ∃ b q L z M : ℕ, 0 < b ∧ b ≤ q ∧ q ≤ L ∧ L ≤ 2 * T ∧ 0 < z ∧ z ≤ M ∧
      mixedCost d T K w b q L z M ≤ 2 * (6 ^ d + 25) * S := by
  let e := T / S
  let r := S ⌈/⌉ (e * w)
  let b := e ⌈/⌉ r
  have he : 0 < e := Nat.div_pos_iff.mpr ⟨hS, hst⟩
  have hq := Nat.mul_pos he hw
  have hfloor : e * S ≤ T := Nat.div_mul_le_self _ _
  have hL : S ≤ r * (e * w) := Nat.le_ceilDiv_mul hq
  have hr := Nat.pos_of_mul_pos_right (hS.trans_le hL)
  have hcover : e ≤ b * r := Nat.le_ceilDiv_mul hr
  have hb := Nat.pos_of_mul_pos_right (he.trans_le hcover)
  have hpow : e ^ (d - 1) * (e * w) ^ d ≤ S ^ d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2 * d - 1) hS)
    calc
      _ = (e * S) ^ (2 * d - 1) * w ^ d := by
        rw [Nat.mul_pow, Nat.mul_pow, show 2 * d - 1 = d - 1 + d by omega, Nat.pow_add e]
        grind only
      _ ≤ T ^ (2 * d - 1) * w ^ d := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfloor _)
      _ ≤ S ^ (3 * d - 1) := htape
      _ = _ := by rw [← Nat.pow_add, show 3 * d - 1 = d + (2 * d - 1) by omega]
  have hqS : e * w ≤ S := (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.le_mul_of_pos_left _ (Nat.pow_pos he)).trans hpow)
  have hvol : e ^ (d - 1) ≤ r ^ d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d) hq)
    rw [← Nat.mul_pow]
    exact hpow.trans (Nat.pow_le_pow_left hL _)
  have hT : T ≤ 2 * e * (r * (e * w)) := by
    have h₂ : T < e * S + S := Nat.lt_div_mul_add hS
    have := Nat.le_mul_of_pos_left S he
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left (2 * e) hL)
    rw [Nat.mul_assoc]
    omega
  have hK : K ≤ e * (r * (r * w)) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hq hS)
    calc
      _ = e * S * K * w := by ac_rfl
      _ ≤ T * K * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hfloor)
      _ ≤ S ^ 3 := hread
      _ = S ^ 2 * S := Nat.pow_succ S 2
      _ ≤ (r * (e * w)) ^ 2 * S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hL _)
      _ = _ := by grind only
  have h₂ : r * (e * w) < S + e * w := Nat.ceilDiv_mul_lt hq
  refine ⟨b, e * w, r * (e * w), r * w, r * (r * w), hb,
    ((Nat.ceilDiv_le_iff hr).2 (Nat.le_mul_of_pos_right e hr)).trans
      (Nat.le_mul_of_pos_right e hw), Nat.le_mul_of_pos_left _ hr, by omega, Nat.mul_pos hr hw,
    Nat.le_mul_of_pos_left _ hr, ?_⟩
  refine (mixedCost_le hw he hr hb hcover (rounded_volume hd he hr hvol) hT hK).trans ?_
  rw [Nat.mul_comm 2, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Positive integral quotas attaining the multidimensional packet and adaptive-read
bound. The disjunction expresses a bound by the maximum of two roots using only
natural powers. For `K = 0` the second alternative would force a zero charge. -/
theorem exists_mixed_budget {d T K w : ℕ} (hd : 0 < d) (hw : 0 < w) (hT : w ≤ T)
    (hK : K ≤ T) :
    ∃ b q L z M : ℕ, 0 < b ∧ b ≤ q ∧ q ≤ L ∧ L ≤ 2 * T ∧ 0 < z ∧ z ≤ M ∧
      let C := mixedCost d T K w b q L z M
      C ^ (3 * d - 1) ≤ (4 * (6 ^ d + 25)) ^ (3 * d - 1) * T ^ (2 * d - 1) * w ^ d ∨
        C ^ 3 ≤ (4 * (6 ^ d + 25)) ^ 3 * T * K * w := by
  have ht : T ^ (2 * d - 1) * w ^ d ≤ T ^ (3 * d - 1) := by
    rw [show 3 * d - 1 = 2 * d - 1 + d by omega, Nat.pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hT _)
  have hk : T * K * w ≤ T ^ 3 := by
    rw [Nat.pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hK) hT
  have hex : ∃ S : ℕ, T ^ (2 * d - 1) * w ^ d ≤ S ^ (3 * d - 1) ∧ T * K * w ≤ S ^ 3 :=
    ⟨T, ht, hk⟩
  let S := Nat.find hex
  have hst : S ≤ T := Nat.find_min' hex ⟨ht, hk⟩
  have htpos : 0 < T ^ (2 * d - 1) * w ^ d :=
    Nat.mul_pos (Nat.pow_pos (hw.trans_le hT)) (Nat.pow_pos hw)
  obtain ⟨htape, hread⟩ := Nat.find_spec hex
  have hS : 0 < S := by
    have hp : 0 < S ^ (3 * d - 1) := htpos.trans_le htape
    exact (Nat.pow_pos_iff.mp hp).resolve_right (by omega)
  obtain ⟨b, q, L, z, M, hb, hbq, hqL, hLT, hz, hzM, hcost⟩ :=
    schedule_of_scale hd hw hS hst htape hread
  refine ⟨b, q, L, z, M, hb, hbq, hqL, hLT, hz, hzM, ?_⟩
  let m := max 1 (S - 1)
  have hnear : m ^ (3 * d - 1) ≤ T ^ (2 * d - 1) * w ^ d ∨ m ^ 3 ≤ T * K * w := by
    by_cases hm : m = 1
    · left
      rw [hm, Nat.one_pow]
      exact htpos
    have hlt : m < S := by omega
    exact (not_and_or.mp (Nat.find_min hex hlt)).imp (fun h => (Nat.lt_of_not_ge h).le)
      (fun h => (Nat.lt_of_not_ge h).le)
  have h : mixedCost d T K w b q L z M ≤ 4 * (6 ^ d + 25) * m :=
    hcost.trans <| calc
      _ ≤ 2 * (6 ^ d + 25) * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by grind only
  rcases hnear with h₁ | h₂
  · left
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [Nat.mul_pow, Nat.mul_assoc _ (T ^ _)]
    exact Nat.mul_le_mul_left _ h₁
  · right
    refine (Nat.pow_le_pow_left h _).trans ?_
    rw [Nat.mul_pow, Nat.mul_assoc _ T, Nat.mul_assoc _ (T * K)]
    exact Nat.mul_le_mul_left _ h₂

end Cslib.TapePacket
