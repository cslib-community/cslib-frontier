/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Burmester–Desmedt constant-round group key agreement

Formalizes the algebraic correctness and single-participant uniformity of the two-round `n`-party
Burmester–Desmedt group key agreement protocol (Burmester and Desmedt, EUROCRYPT 1994) over an
additive `ZMod q`-module `G` with generator `g : G` and cyclic party indices `i : ZMod n`.

In round 1, party `i` samples `r i : ZMod q` and publishes `round1Pub g r i = r i • g`.
In round 2, party `i` uses its neighbors' round-1 shares to broadcast
`round2Broadcast g r i = (r i * (r (i + 1) - r (i - 1))) • g`. Each party `i` then combines
`r i • z (i + 1)` with the remaining `n - 1` round-2 broadcasts `X (i + 1), …, X (i + n - 1)` via
`deriveKey`, telescoping to the shared `groupKey g r = (∑ k : ZMod n, r k * r (k + 1)) • g`.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.round1Pub`: round-1 public share `r i • g`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.round2OfPub`: round-2 broadcast computed from received
  round-1 shares `z`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.round2Broadcast`: expanded honest round-2 broadcast
  `(r i * (r (i + 1) - r (i - 1))) • g`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey`: local key-derivation map from secret `r i`,
  round-1 shares `z`, and round-2 broadcasts `X`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey`: target cyclic key
  `(∑ k : ZMod n, r k * r (k + 1)) • g`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKeyUpdateDist`: distribution of `groupKey` when one
  party `h` samples its secret uniformly in `ZMod q` and all other shares remain fixed.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.round2OfPub_round1Pub`: honest round-2 consistency
  between `round2OfPub` and `round2Broadcast`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_honest_eq_groupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_honest_eq`: cyclic telescoping identity
  proving every party derives `groupKey g r` for all `n ≥ 1`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_two`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_three`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_two`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_three`: two-party and three-party
  specializations.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_update_eq`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_update_cancel`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.map_groupKey_update_uniform`: isolation of a single
  party's contribution, cancellation when `r (h - 1) + r (h + 1) = 0`, and exact `PMF` uniformity
  over `G` when `r (h - 1) + r (h + 1) ≠ 0`, `g ≠ 0`, and `Fintype.card G = q` (`[Fact q.Prime]`).
* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_update_succ_self`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_update_succ_at_succ`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_update_succ_ne`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_zero_generator`: broadcast-corruption shift
  and zero-generator degeneracy boundaries.

## Scope

Algebraic correctness and single-participant `PMF` uniformity of the unauthenticated two-round
Burmester–Desmedt protocol over additive `ZMod q`-modules with `n ≥ 1` (`[NeZero n]`) parties.
Computational DDH / Burmester–Desmedt decisional assumptions, active authentication compilers (such
as Katz–Yung), malicious adaptive round-2 tampering beyond explicit additive shifts, and PPT
encodings are out of scope.

## References

* M. Burmester and Y. Desmedt, *A Secure and Efficient Conference Key Distribution System*,
  EUROCRYPT 1994.
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Probability

section Operations

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Round-1 public value broadcast by party `i : ZMod n`. -/
@[expose] def round1Pub (g : G) (r : ZMod n → ZMod q) (i : ZMod n) : G :=
  r i • g

/-- Round-2 broadcast computed by party `i` from received round-1 shares `z`. -/
@[expose] def round2OfPub (r : ZMod n → ZMod q) (z : ZMod n → G) (i : ZMod n) : G :=
  r i • (z (i + 1) - z (i - 1))

/-- Expanded honest round-2 broadcast of party `i`. -/
@[expose] def round2Broadcast (g : G) (r : ZMod n → ZMod q) (i : ZMod n) : G :=
  (r i * (r (i + 1) - r (i - 1))) • g

/-- Local key derivation at party `i` from round-1 share `z (i + 1)` and the remaining `n - 1`
round-2 broadcasts `X (i + 1), …, X (i + n - 1)`. -/
@[expose] def deriveKey (r : ZMod n → ZMod q) (z X : ZMod n → G) (i : ZMod n) : G :=
  ((n : ℕ) : ZMod q) • (r i • z (i + 1)) +
    ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ZMod q) • X (i + ((j + 1 : ℕ) : ZMod n))

/-- Target shared Burmester–Desmedt group key `(∑ k : ZMod n, r k * r (k + 1)) • g`. -/
@[expose] def groupKey [NeZero n] (g : G) (r : ZMod n → ZMod q) : G :=
  (∑ k : ZMod n, r k * r (k + 1)) • g

end Operations

section Algebra

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Applying `round2OfPub` to honest round-1 shares `round1Pub g r` matches `round2Broadcast`. -/
theorem round2OfPub_round1Pub (g : G) (r : ZMod n → ZMod q) (i : ZMod n) :
    round2OfPub r (round1Pub g r) i = round2Broadcast g r i := by
  simp only [round2OfPub, round1Pub, round2Broadcast, ← sub_smul, smul_smul]

private theorem telescoping_nsmul_sum (f : ℕ → G) :
    ∀ m : ℕ, (m + 1) • f 0 + ∑ j ∈ Finset.range m, (m - j) • (f (j + 1) - f j) =
      ∑ j ∈ Finset.range (m + 1), f j
  | 0 => by simp only [zero_add, one_smul, Finset.range_zero, Finset.sum_empty, add_zero,
      Finset.range_one, Finset.sum_singleton]
  | m + 1 => by
      have ih := telescoping_nsmul_sum (fun j => f (j + 1)) m
      rw [Finset.sum_range_succ' (fun j => (m + 1 - j) • (f (j + 1) - f j)) m]
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      have hhead : (m + 2) • f 0 + (∑ j ∈ Finset.range m, (m - j) • (f (j + 2) - f (j + 1)) +
          (m + 1) • (f 1 - f 0)) =
          f 0 + ((m + 1) • f 1 + ∑ j ∈ Finset.range m, (m - j) • (f (j + 2) - f (j + 1))) := by
        rw [succ_nsmul' (f 0) (m + 1), smul_sub, add_assoc]
        congr 1
        rw [add_comm _ ((m + 1) • f 1 - (m + 1) • f 0), ← add_assoc,
          add_comm ((m + 1) • f 0) ((m + 1) • f 1 - (m + 1) • f 0), sub_add_cancel]
      rw [hhead, ih, Finset.sum_range_succ' f (m + 1), add_comm]

/-- Cyclic telescoping completeness: in any honest execution, every party `i : ZMod n` (`n ≥ 1`)
derives the exact shared key `groupKey g r`. -/
theorem deriveKey_honest_eq_groupKey [NeZero n] (g : G) (r : ZMod n → ZMod q) (i : ZMod n) :
    deriveKey r (round1Pub g r) (round2Broadcast g r) i = groupKey g r := by
  have hterm : ∀ k : ZMod n,
      round2Broadcast g r k = (r k * r (k + 1)) • g - (r (k - 1) * r k) • g := by
    intro k
    rw [round2Broadcast, mul_sub, mul_comm (r k) (r (k - 1)), sub_smul]
  have hadd : ∀ j : ℕ, i + (j : ZMod n) + 1 = i + ((j + 1 : ℕ) : ZMod n) := by
    intro j
    push_cast
    ring
  have hcast : deriveKey r (round1Pub g r) (round2Broadcast g r) i =
      (n - 1 + 1) • ((r i * r (i + 1)) • g) +
        ∑ j ∈ Finset.range (n - 1), (n - 1 - j) •
          ((r (i + ((j + 1 : ℕ) : ZMod n)) * r (i + ((j + 1 : ℕ) : ZMod n) + 1)) • g -
            (r (i + (j : ZMod n)) * r (i + (j : ZMod n) + 1)) • g) := by
    rw [deriveKey, round1Pub]
    conv_lhs =>
      arg 1
      rw [smul_smul (r i), Nat.cast_smul_eq_nsmul (ZMod q)]
      arg 1
      rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n))]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_smul_eq_nsmul (ZMod q), hterm, ← hadd j, add_sub_cancel_right]
  rw [hcast]
  have htele := telescoping_nsmul_sum
    (fun j => (r (i + (j : ZMod n)) * r (i + (j : ZMod n) + 1)) • g) (n - 1)
  simp only [Nat.cast_zero, add_zero] at htele
  rw [htele, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne n)), Finset.sum_range, groupKey,
    Finset.sum_smul]
  refine Fintype.sum_equiv ((ZMod.finEquiv n).toEquiv.trans (Equiv.addLeft i)) _ _ fun j => ?_
  have hval : ((j : ℕ) : ZMod n) = ZMod.finEquiv n j := by
    cases n with
    | zero => cases NeZero.ne 0 rfl
    | succ m => exact ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) j)
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.coe_addLeft, hval, add_comm i]
  rfl

/-- All parties derive the exact same group key in an honest execution. -/
theorem deriveKey_honest_eq [NeZero n] (g : G) (r : ZMod n → ZMod q) (i j : ZMod n) :
    deriveKey r (round1Pub g r) (round2Broadcast g r) i =
      deriveKey r (round1Pub g r) (round2Broadcast g r) j := by
  rw [deriveKey_honest_eq_groupKey, deriveKey_honest_eq_groupKey]

/-- Two-party specialization: `groupKey` equals `(2 * (r 0 * r 1)) • g`. -/
theorem groupKey_two (g : G) (r : ZMod 2 → ZMod q) :
    groupKey g r = (2 * (r 0 * r 1)) • g := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [groupKey, hu, Finset.sum_pair h01, zero_add, h11, mul_comm (r 1) (r 0), ← two_mul]

/-- Two-party honest `deriveKey` specialization. -/
theorem deriveKey_two (g : G) (r : ZMod 2 → ZMod q) (i : ZMod 2) :
    deriveKey r (round1Pub g r) (round2Broadcast g r) i = (2 * (r 0 * r 1)) • g := by
  rw [deriveKey_honest_eq_groupKey, groupKey_two]

/-- Three-party specialization: `groupKey` equals `(r 0 * r 1 + r 1 * r 2 + r 2 * r 0) • g`. -/
theorem groupKey_three (g : G) (r : ZMod 3 → ZMod q) :
    groupKey g r = (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) • g := by
  have h012 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hu : (Finset.univ : Finset (ZMod 3)) = insert 0 {1, 2} := by decide
  have h0s : (0 : ZMod 3) + 1 = 1 := rfl
  have h1s : (1 : ZMod 3) + 1 = 2 := rfl
  have h2s : (2 : ZMod 3) + 1 = 0 := by decide
  rw [groupKey, hu, Finset.sum_insert h012, Finset.sum_pair h12, h0s, h1s, h2s, ← add_assoc]

/-- Three-party honest `deriveKey` specialization. -/
theorem deriveKey_three (g : G) (r : ZMod 3 → ZMod q) (i : ZMod 3) :
    deriveKey r (round1Pub g r) (round2Broadcast g r) i =
      (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) • g := by
  rw [deriveKey_honest_eq_groupKey, groupKey_three]

/-- Isolating party `h`'s scalar secret `s` when `1 < n`: `groupKey` is affine in `s` with slope
`r (h - 1) + r (h + 1)`. -/
theorem groupKey_update_eq [NeZero n] (hn : 1 < n) (g : G) (r : ZMod n → ZMod q) (h : ZMod n)
    (s : ZMod q) :
    groupKey g (Function.update r h s) =
      ((r (h - 1) + r (h + 1)) * s +
        ∑ k ∈ Finset.univ \ {h, h - 1}, r k * r (k + 1)) • g := by
  have hone : (1 : ZMod n) ≠ 0 := by
    intro h0
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0)
    exact hn.not_ge (Nat.le_of_dvd Nat.one_pos hdvd)
  have hne_sub : h ≠ h - 1 := fun heq => hone (sub_eq_self.mp heq.symm)
  have hne_add : h + 1 ≠ h := fun heq => hone (add_eq_left.mp heq)
  rw [groupKey, ← Finset.sum_sdiff (Finset.subset_univ ({h, h - 1} : Finset (ZMod n)))]
  have hpair : ∑ k ∈ ({h, h - 1} : Finset (ZMod n)),
      Function.update r h s k * Function.update r h s (k + 1) =
      (r (h - 1) + r (h + 1)) * s := by
    rw [Finset.sum_pair hne_sub, Function.update_self, Function.update_of_ne hne_add,
      Function.update_of_ne hne_sub.symm, sub_add_cancel, Function.update_self]
    ring
  have hrest : ∑ k ∈ Finset.univ \ ({h, h - 1} : Finset (ZMod n)),
      Function.update r h s k * Function.update r h s (k + 1) =
      ∑ k ∈ Finset.univ \ ({h, h - 1} : Finset (ZMod n)), r k * r (k + 1) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨-, hkh, hkhs⟩
    have hk1 : k + 1 ≠ h := fun heq => hkhs (eq_sub_of_add_eq heq)
    rw [Function.update_of_ne hkh, Function.update_of_ne hk1]
  rw [hpair, hrest, add_comm]

/-- Neighbor-sum cancellation boundary: whenever `r (h - 1) + r (h + 1) = 0`, `groupKey` is
completely independent of party `h`'s scalar `s` (covering even-ring cancellation such as `n = 4`
with `r 1 + r 3 = 0`). -/
theorem groupKey_update_cancel [NeZero n] (hn : 1 < n) (g : G) (r : ZMod n → ZMod q) (h : ZMod n)
    (hc : r (h - 1) + r (h + 1) = 0) (s : ZMod q) :
    groupKey g (Function.update r h s) = groupKey g (Function.update r h 0) := by
  rw [groupKey_update_eq hn, groupKey_update_eq hn, hc, zero_mul, zero_mul]

/-- Corrupting round-2 broadcast `X (i + 1)` by additive offset `δ` shifts party `i`'s derived
key by `((n - 1 : ℕ) : ZMod q) • δ`. -/
theorem deriveKey_update_succ_self [NeZero n] (r : ZMod n → ZMod q) (z X : ZMod n → G)
    (i : ZMod n) (δ : G) :
    deriveKey r z (Function.update X (i + 1) (X (i + 1) + δ)) i =
      deriveKey r z X i + ((n - 1 : ℕ) : ZMod q) • δ := by
  cases n with
  | zero => cases NeZero.ne 0 rfl
  | succ m =>
      cases m with
      | zero => simp [deriveKey]
      | succ k =>
          simp only [deriveKey, Nat.add_sub_cancel]
          rw [Finset.sum_range_succ' _ k, Finset.sum_range_succ' _ k]
          have h0 : i + ((0 + 1 : ℕ) : ZMod (k + 2)) = i + 1 := by simp
          have hrest : ∑ j ∈ Finset.range k, ((k + 1 - (j + 1) : ℕ) : ZMod q) •
              Function.update X (i + 1) (X (i + 1) + δ)
                (i + ((j + 1 + 1 : ℕ) : ZMod (k + 2))) =
              ∑ j ∈ Finset.range k, ((k + 1 - (j + 1) : ℕ) : ZMod q) •
                X (i + ((j + 1 + 1 : ℕ) : ZMod (k + 2))) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjlt : j + 1 < k + 2 :=
              Nat.lt_succ_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))
            have hne : i + ((j + 1 + 1 : ℕ) : ZMod (k + 2)) ≠ i + 1 := by
              intro heq
              have h1 : (j : ZMod (k + 2)) + 1 + 1 = 1 := by
                push_cast at heq
                exact add_left_cancel heq
              have hcast : ((j + 1 : ℕ) : ZMod (k + 2)) = 0 := by
                rw [Nat.cast_succ]
                exact add_eq_right.mp h1
              have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) (k + 2)).mp hcast
              exact Nat.succ_ne_zero j (Nat.eq_zero_of_dvd_of_lt hdvd hjlt)
            rw [Function.update_of_ne hne]
          rw [hrest, h0, Function.update_self, Nat.sub_zero, smul_add]
          simp only [add_assoc]

/-- Party `i + 1`'s key derivation is invariant under modifying its own round-2 broadcast
`X (i + 1)`. -/
theorem deriveKey_update_succ_at_succ (r : ZMod n → ZMod q) (z X : ZMod n → G)
    (i : ZMod n) (δ : G) :
    deriveKey r z (Function.update X (i + 1) (X (i + 1) + δ)) (i + 1) =
      deriveKey r z X (i + 1) := by
  simp only [deriveKey]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjpos : 0 < j + 1 := Nat.succ_pos j
  have hjr : j + 1 < n := by
    have := Finset.mem_range.mp hj
    omega
  have hne : (i + 1) + ((j + 1 : ℕ) : ZMod n) ≠ i + 1 := by
    intro heq
    have hcast : ((j + 1 : ℕ) : ZMod n) = 0 := add_eq_left.mp heq
    have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) n).mp hcast
    exact hjpos.ne' (Nat.eq_zero_of_dvd_of_lt hdvd hjr)
  rw [Function.update_of_ne hne]

/-- Corrupting `X (i + 1)` by `δ` with `((n - 1 : ℕ) : ZMod q) • δ ≠ 0` breaks key agreement
between party `i` and party `i + 1`. -/
theorem deriveKey_update_succ_ne [NeZero n] (g : G) (r : ZMod n → ZMod q) (i : ZMod n) {δ : G}
    (hδ : ((n - 1 : ℕ) : ZMod q) • δ ≠ 0) :
    deriveKey r (round1Pub g r)
        (Function.update (round2Broadcast g r) (i + 1) (round2Broadcast g r (i + 1) + δ)) i ≠
      deriveKey r (round1Pub g r)
        (Function.update (round2Broadcast g r) (i + 1)
          (round2Broadcast g r (i + 1) + δ)) (i + 1) := by
  rw [deriveKey_update_succ_self, deriveKey_update_succ_at_succ,
    deriveKey_honest_eq_groupKey, deriveKey_honest_eq_groupKey]
  intro heq
  exact hδ (add_eq_left.mp heq)

/-- Degenerate `g = 0` boundary: `groupKey` collapses to `0` for every secret vector `r`. -/
theorem groupKey_zero_generator [NeZero n] (r : ZMod n → ZMod q) :
    groupKey (0 : G) r = 0 := by
  simp only [groupKey, smul_zero]

end Algebra

section Probabilistic

/-- Distribution of `groupKey` when party `h : ZMod n` samples its scalar `s` uniformly over
`ZMod q` and all other shares remain fixed. -/
@[expose] noncomputable def groupKeyUpdateDist {q n : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero n]
    (g : G) (r : ZMod n → ZMod q) (h : ZMod n) : PMF G :=
  (PMF.uniformOfFintype (ZMod q)).map fun s => groupKey g (Function.update r h s)

/-- Exact key uniformity: for any `n ≥ 2` (`1 < n`) over prime order `q` with `Fintype.card G = q`
and `g ≠ 0`, whenever `r (h - 1) + r (h + 1) ≠ 0`, uniform sampling of `r h` makes `groupKey`
uniform over `G`. (For `n = 2`, `r (h - 1) + r (h + 1) = 2 * r (h + 1)`.) -/
theorem map_groupKey_update_uniform {q n : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) [NeZero n] (hn : 1 < n) (r : ZMod n → ZMod q) (h : ZMod n)
    (hr : r (h - 1) + r (h + 1) ≠ 0) :
    groupKeyUpdateDist g r h = PMF.uniformOfFintype G := by
  have heq : (fun s => groupKey g (Function.update r h s)) =
      (fun t : ZMod q => t • g) ∘
        ((Equiv.mulLeft₀ (r (h - 1) + r (h + 1)) hr).trans
          (Equiv.addRight (∑ k ∈ Finset.univ \ {h, h - 1}, r k * r (k + 1)))) := by
    funext s
    simp only [Function.comp_apply, Equiv.coe_trans, Equiv.mulLeft₀_apply, Equiv.coe_addRight,
      groupKey_update_eq hn g r h s]
  rw [groupKeyUpdateDist, heq, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have hphi : Function.Injective (fun t : ZMod q => t • g) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hdiff : (a - b) • g = 0 := by rw [sub_smul, hab, sub_self]
    exact hg (by
      calc g = (a - b)⁻¹ • ((a - b) • g) := by
            rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
        _ = 0 := by rw [hdiff, smul_zero])
  have hsurj : Function.Surjective (fun t : ZMod q => t • g) :=
    Function.Bijective.surjective
      ((Fintype.bijective_iff_injective_and_card (fun t : ZMod q => t • g)).mpr
        ⟨hphi, by rw [ZMod.card, hcard]⟩)
  exact Cslib.Probability.PMF.uniformOfFintype_map_addHom
    { toFun := fun t : ZMod q => t • g
      map_zero' := zero_smul _ g
      map_add' := fun a b => add_smul a b g } hsurj

end Probabilistic

end Cslib.Crypto.Protocols.BurmesterDesmedt
