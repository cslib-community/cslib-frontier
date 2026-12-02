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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Equiv

/-!
# Burmester–Desmedt group key agreement: algebraic core

Formalizes the algebraic correctness and single-participant marginal key-uniformity core of the
two-round `n`-party Burmester–Desmedt group key agreement protocol (Burmester and Desmedt,
EUROCRYPT 1994) over an additive `ZMod q`-module `G` with generator `g : G` and cyclic party
indices `i : ZMod n`. It is not a proof of passive (DDH-based) key-exchange security.

In round 1, party `i` samples `r i : ZMod q` and publishes `round1Pub g r i = r i • g`. In round 2,
party `i` broadcasts `round2OfPub r z i = r i • (z (i + 1) - z (i - 1))` from the received round-1
shares `z`; on honest shares this is `(r i * (r (i + 1) - r (i - 1))) • g`
(`round2OfPub_round1Pub`). Each party `i` then combines `r i • z (i + 1)` with the round-2
broadcasts via `deriveKey`, telescoping to the shared key
`groupKey g r = (∑ k : ZMod n, r k * r (k + 1)) • g`.

**Variant of the key derivation.** `deriveKey` starts from `z (i + 1)` and sums
`X (i + 1), …, X (i + n - 1)`, omitting party `i`'s own broadcast `X i`. Let `K_BD r z X i` denote
the formula printed by Burmester and Desmedt (and by Katz and Yung, CRYPTO 2003), which starts
from `z (i - 1)` and omits `X (i - 1)`:
`((n : ℕ) : ZMod q) • (r i • z (i - 1)) +`
`∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ZMod q) • X (i + (j : ZMod n))`.
For `n ≥ 1`, their exact difference is
`deriveKey r z X i - K_BD r z X i = ((n : ℕ) : ZMod q) • (round2OfPub r z i - X i) + ∑ k, X k`.
This reduces to `∑ k : ZMod n, X k` whenever party `i`'s own broadcast is uncorrupted
(`X i = round2OfPub r z i`), and to `0` on honest executions (`z = round1Pub g r` and
`X = round2OfPub r z`, where `∑ k, X k = 0`), while differing under corrupted broadcasts. The
tampering results below are stated for `deriveKey`.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.round1Pub`: round-1 public share `r i • g`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.round2OfPub`: round-2 broadcast computed from received
  round-1 shares `z`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey`: local key-derivation map from secret `r i`,
  round-1 shares `z`, and round-2 broadcasts `X`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey`: target cyclic key
  `(∑ k : ZMod n, r k * r (k + 1)) • g`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKeyUpdateDist`: distribution of `groupKey` when one
  party `h` samples its secret uniformly in `ZMod q` and all other shares remain fixed.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_honest_eq_groupKey`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_honest_eq`: cyclic telescoping identity
  proving every party derives `groupKey g r` for all `n ≥ 1`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.groupKey_update_eq`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.map_groupKey_update_uniform`: isolation of a single
  party's contribution, and exact marginal `PMF` uniformity over `G` when
  `r (h - 1) + r (h + 1) ≠ 0`, `g ≠ 0`, and `Fintype.card G = q` (`[Fact q.Prime]`).
* `Cslib.Crypto.Protocols.BurmesterDesmedt.deriveKey_update_succ_ne`: corrupting one round-2
  broadcast by `δ` with `((n - 1 : ℕ) : ZMod q) • δ ≠ 0` breaks agreement between two neighbors.

## Scope

Algebraic correctness and single-participant marginal `PMF` uniformity of the unauthenticated
two-round Burmester–Desmedt protocol over additive `ZMod q`-modules with `n ≥ 1` (`[NeZero n]`)
parties. The uniformity statement is marginal: it does not condition on the public broadcasts
`(z, X)`. Computational DDH / Burmester–Desmedt decisional assumptions and passive key-exchange
security, active authentication compilers (such as Katz–Yung), malicious adaptive round-2
tampering beyond explicit additive shifts, and PPT encodings are out of scope. No section or
equation numbers of Burmester and Desmedt (EUROCRYPT 1994) are cited.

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

/-- Local key derivation at party `i` from round-1 share `z (i + 1)` and the `n - 1` round-2
broadcasts `X (i + 1), …, X (i + n - 1)`, omitting `X i`. For `n ≥ 1`, subtracting the printed
variant `K_BD r z X i` (starting from `z (i - 1)` and omitting `X (i - 1)`) gives
`((n : ℕ) : ZMod q) • (round2OfPub r z i - X i) + ∑ k : ZMod n, X k`, which reduces to
`∑ k : ZMod n, X k` when `X i = round2OfPub r z i` and to `0` on honest executions
(`z = round1Pub g r` and `X = round2OfPub r z`). -/
@[expose] def deriveKey (r : ZMod n → ZMod q) (z X : ZMod n → G) (i : ZMod n) : G :=
  ((n : ℕ) : ZMod q) • (r i • z (i + 1)) +
    ∑ j ∈ Finset.range (n - 1), ((n - 1 - j : ℕ) : ZMod q) • X (i + ((j + 1 : ℕ) : ZMod n))

/-- Target shared Burmester–Desmedt group key `(∑ k : ZMod n, r k * r (k + 1)) • g`. -/
@[expose] def groupKey [NeZero n] (g : G) (r : ZMod n → ZMod q) : G :=
  (∑ k : ZMod n, r k * r (k + 1)) • g

end Operations

section Algebra

variable {q n : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- On honest round-1 shares, the round-2 broadcast is `(r i * (r (i + 1) - r (i - 1))) • g`. -/
theorem round2OfPub_round1Pub (g : G) (r : ZMod n → ZMod q) (i : ZMod n) :
    round2OfPub r (round1Pub g r) i = (r i * (r (i + 1) - r (i - 1))) • g := by
  simp only [round2OfPub, round1Pub, ← sub_smul, smul_smul]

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
        rw [succ_nsmul' (f 0) (m + 1), smul_sub]
        abel
      rw [hhead, ih, Finset.sum_range_succ' f (m + 1), add_comm]

/-- Cyclic telescoping completeness: in any honest execution, every party `i : ZMod n` (`n ≥ 1`)
derives the exact shared key `groupKey g r`. -/
theorem deriveKey_honest_eq_groupKey [NeZero n] (g : G) (r : ZMod n → ZMod q) (i : ZMod n) :
    deriveKey r (round1Pub g r) (round2OfPub r (round1Pub g r)) i = groupKey g r := by
  have hterm : ∀ k : ZMod n, round2OfPub r (round1Pub g r) k =
      (r k * r (k + 1)) • g - (r (k - 1) * r k) • g := by
    intro k
    rw [round2OfPub_round1Pub, mul_sub, mul_comm (r k) (r (k - 1)), sub_smul]
  have hadd : ∀ j : ℕ, i + (j : ZMod n) + 1 = i + ((j + 1 : ℕ) : ZMod n) := by
    intro j
    push_cast
    ring
  have hcast : deriveKey r (round1Pub g r) (round2OfPub r (round1Pub g r)) i =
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
    deriveKey r (round1Pub g r) (round2OfPub r (round1Pub g r)) i =
      deriveKey r (round1Pub g r) (round2OfPub r (round1Pub g r)) j := by
  rw [deriveKey_honest_eq_groupKey, deriveKey_honest_eq_groupKey]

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

private theorem natCast_zmod_ne_zero {t n : ℕ} (ht : 0 < t) (htn : t < n) :
    ((t : ℕ) : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨Nat.ne_zero_of_lt htn⟩
  intro hzero
  have hval : ((t : ℕ) : ZMod n).val = 0 := by rw [hzero, ZMod.val_zero]
  exact ht.ne' (ZMod.val_natCast_of_lt htn ▸ hval)

/-- Corrupting round-2 broadcast `X (i + 1)` by additive offset `δ` shifts party `i`'s derived
key by `((n - 1 : ℕ) : ZMod q) • δ`. -/
private theorem deriveKey_update_succ_self [NeZero n] (r : ZMod n → ZMod q) (z X : ZMod n → G)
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
            have hne : i + ((j + 1 + 1 : ℕ) : ZMod (k + 2)) ≠ i + 1 := by
              intro heq
              have hcast : ((j + 1 : ℕ) : ZMod (k + 2)) = 0 := by
                rw [Nat.cast_succ] at heq
                exact add_eq_right.mp (add_left_cancel heq)
              exact natCast_zmod_ne_zero (Nat.succ_pos j)
                (Nat.lt_succ_of_lt (Nat.succ_lt_succ (Finset.mem_range.mp hj))) hcast
            rw [Function.update_of_ne hne]
          rw [hrest, h0, Function.update_self, Nat.sub_zero, smul_add]
          simp only [add_assoc]

/-- Party `i + 1`'s key derivation is invariant under modifying its own round-2 broadcast
`X (i + 1)`. -/
private theorem deriveKey_update_succ_at_succ (r : ZMod n → ZMod q) (z X : ZMod n → G)
    (i : ZMod n) (δ : G) :
    deriveKey r z (Function.update X (i + 1) (X (i + 1) + δ)) (i + 1) =
      deriveKey r z X (i + 1) := by
  simp only [deriveKey]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjr : j + 1 < n := by
    have := Finset.mem_range.mp hj
    omega
  have hne : (i + 1) + ((j + 1 : ℕ) : ZMod n) ≠ i + 1 :=
    fun heq => natCast_zmod_ne_zero (Nat.succ_pos j) hjr (add_eq_left.mp heq)
  rw [Function.update_of_ne hne]

/-- Corrupting `X (i + 1)` by `δ` with `((n - 1 : ℕ) : ZMod q) • δ ≠ 0` breaks key agreement
between party `i` and party `i + 1`. -/
theorem deriveKey_update_succ_ne [NeZero n] (g : G) (r : ZMod n → ZMod q) (i : ZMod n) {δ : G}
    (hδ : ((n - 1 : ℕ) : ZMod q) • δ ≠ 0) :
    deriveKey r (round1Pub g r)
        (Function.update (round2OfPub r (round1Pub g r)) (i + 1)
          (round2OfPub r (round1Pub g r) (i + 1) + δ)) i ≠
      deriveKey r (round1Pub g r)
        (Function.update (round2OfPub r (round1Pub g r)) (i + 1)
          (round2OfPub r (round1Pub g r) (i + 1) + δ)) (i + 1) := by
  rw [deriveKey_update_succ_self, deriveKey_update_succ_at_succ,
    deriveKey_honest_eq_groupKey, deriveKey_honest_eq_groupKey]
  intro heq
  exact hδ (add_eq_left.mp heq)

end Algebra

section Probabilistic

/-- Distribution of `groupKey` when party `h : ZMod n` samples its scalar `s` uniformly over
`ZMod q` and all other shares remain fixed. -/
@[expose] noncomputable def groupKeyUpdateDist {q n : ℕ} [NeZero q] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [NeZero n]
    (g : G) (r : ZMod n → ZMod q) (h : ZMod n) : PMF G :=
  (PMF.uniformOfFintype (ZMod q)).map fun s => groupKey g (Function.update r h s)

/-- Exact marginal key uniformity: for any `n ≥ 2` (`1 < n`) over prime order `q` with
`Fintype.card G = q` and `g ≠ 0`, whenever `r (h - 1) + r (h + 1) ≠ 0`, uniform sampling of `r h`
makes `groupKey` uniform over `G`. This is the marginal law of the key alone; it does not condition
on the public broadcasts `(z, X)`. (For `n = 2`, `r (h - 1) + r (h + 1) = 2 * r (h + 1)`.) -/
theorem map_groupKey_update_uniform {q n : ℕ} [Fact q.Prime] {G : Type*}
    [AddCommGroup G] [Module (ZMod q) G] [Fintype G] (hcard : Fintype.card G = q)
    {g : G} (hg : g ≠ 0) [NeZero n] (hn : 1 < n) (r : ZMod n → ZMod q) (h : ZMod n)
    (hr : r (h - 1) + r (h + 1) ≠ 0) :
    groupKeyUpdateDist g r h = PMF.uniformOfFintype G := by
  have hbij : Function.Bijective fun t : ZMod q => t • g :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨smul_left_injective (ZMod q) hg, by rw [ZMod.card, hcard]⟩
  have heq : (fun s => groupKey g (Function.update r h s)) =
      ((Equiv.mulLeft₀ (r (h - 1) + r (h + 1)) hr).trans
        ((Equiv.addRight (∑ k ∈ Finset.univ \ {h, h - 1}, r k * r (k + 1))).trans
          (Equiv.ofBijective _ hbij))) := by
    funext s
    simp only [Equiv.coe_trans, Function.comp_apply, Equiv.mulLeft₀_apply, Equiv.coe_addRight,
      Equiv.ofBijective_apply, groupKey_update_eq hn g r h s]
  rw [groupKeyUpdateDist, heq, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

end Probabilistic

end Cslib.Crypto.Protocols.BurmesterDesmedt
