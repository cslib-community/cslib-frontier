/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Foundations.NumberTheory.Primality.StrongLiars
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Foundations.Data.ZMod.NatCast
import Mathlib.Data.Int.CardIntervalMod

/-!
# The Miller–Rabin test: PRIMES is in coRP

The Miller–Rabin test [Rabin][Rabin1980] is a polynomial-time verifier that puts the non-primes
(the composite numbers, `0` and `1`), given in binary, in `RP`, and so the primes in `coRP`. On an
odd `n > 2` it reads a random word `r` of `2 |n|` bits, where `|n|` is the length of the binary
encoding of `n`. It takes the base `a = 1 + (value of r mod (n - 1))`, in `[1, n - 1]`, and
accepts, declaring `n` composite, when `a` is not a strong liar for `n` (`ZMod.IsStrongLiar`).
Numbers below `2` and even numbers other than `2` are accepted outright, and `2` is rejected.

* A prime is never accepted: modulo a prime every nonzero residue is a strong liar
  (`ZMod.isStrongLiar_of_prime`).
* An odd composite `n` is accepted on at least half of the random words. At most `φ(n) / 2 ≤
  (n - 2) / 2` residues are strong liars (`ZMod.two_mul_card_isStrongLiar_le`), and each residue
  modulo `n - 1` is hit by at most `2 ^ (2 |n|) / (n - 1) + 1` words. The bias from reducing a
  random word modulo `n - 1` is absorbed because `2 ^ (2 |n|) ≥ n ^ 2`.

The test `MillerRabin.passes m a` checks the strong-liar condition for the base `a` modulo `m + 1`
without computing the decomposition `m = 2 ^ s * t`, `t` odd: it scans every `j < |m|` with
`2 ^ j ∣ m` and accepts when `m / 2 ^ j` is odd and `a ^ (m / 2 ^ j) ≡ 1`, or when `j > 0` and
`a ^ (m / 2 ^ j) ≡ -1`. The powers use polynomial-time square-and-multiply
(`Turing.MultiTapeTM.ComputableInPolyTime.binary_powMod`).

Membership of the primes in `coRP` already follows from the AKS theorem: `primes_mem_P` (PRIMES is
in `P`) with `P_subset_coRP`. The point of this file is the explicit randomized verifier and its
error analysis, which are independent of AKS.

## Main definitions

* `Cslib.Complexity.MillerRabin.passes`: one Miller–Rabin round for the candidate `m + 1`.
* `Cslib.Complexity.MillerRabin.verifier`: the one-sided-error verifier for the non-primes.

## Main results

* `Cslib.Complexity.MillerRabin.passes_eq_true_iff`: a round passes exactly on strong liars.
* `Cslib.Complexity.MillerRabin.verifier_polyTime`: the verifier runs in polynomial time.
* `Cslib.Complexity.MillerRabin.mul_card_reject_le`,
  `Cslib.Complexity.MillerRabin.mul_card_verifier_false_le`: generic `c`-parameterized rejection
  count bounds from strong-liar counts.
* `Cslib.Complexity.MillerRabin.card_millerRabin_verifier_ge`: lower bound on coin words for
  which `verifier` outputs `false` via strong liars `1` and `n - 1`.
* `Cslib.Complexity.MillerRabin.decidesWithOneSidedError`: the verifier decides the non-primes
  with one-sided error, using `2 |n|` random bits.
* `Cslib.Complexity.MillerRabin.primes_mem_coRP`: the primes are in `coRP`.

## References

* [M. O. Rabin, *Probabilistic algorithm for testing primality*][Rabin1980]
* [R. Motwani, P. Raghavan, *Randomized Algorithms*][MotwaniRaghavan95]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Complexity.MillerRabin

/-- One **Miller–Rabin round** for the candidate `m + 1` with base `a`: some `j < |m|` with
`2 ^ j ∣ m` has `m / 2 ^ j` odd and `a ^ (m / 2 ^ j) ≡ 1`, or `j > 0` and `a ^ (m / 2 ^ j) ≡ -1`,
modulo `m + 1`. For `m > 0` this holds exactly when `a` is a strong liar for `m + 1`
(`passes_eq_true_iff`). -/
@[expose] def passes (m a : ℕ) : Bool :=
  (List.range m.size).any fun j =>
    m % 2 ^ j == 0 &&
      ((m / 2 ^ j % 2 == 1 && a ^ (m / 2 ^ j) % (m + 1) == 1) ||
        (0 < j && a ^ (m / 2 ^ j) % (m + 1) == m))

/-- The **Miller–Rabin verifier** for the non-primes. It accepts `n < 2` and even `n ≠ 2`,
rejects `2`, and on an odd `n > 2` accepts exactly when the base `1 + (ofBits r mod (n - 1))` fails
the round. -/
@[expose] def verifier (x : ℕ × List Bool) : Bool :=
  if x.1 < 2 then true
  else if x.1 % 2 = 0 then x.1 != 2
  else !passes (x.1 - 1) (1 + ofBits x.2 % (x.1 - 1))

/-- A Miller–Rabin round is computable in polynomial time. -/
theorem passes_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => passes p.1 p.2) (encProd encNat encNat) encBool := by
  unfold passes
  apply ComputableInPolyTime.anyWithInput (encA := encUnary)
  · fun_prop
  · have hexp : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1 / 2 ^ q.2)
        (encProd (encProd encNat encNat) encUnary) encNat := by
      fun_prop
    have hpow : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × ℕ => q.1.2 ^ (q.1.1 / 2 ^ q.2) % (q.1.1 + 1))
        (encProd (encProd encNat encNat) encUnary) encNat :=
      ComputableInPolyTime.binary_powMod (by fun_prop) hexp (by fun_prop) fun _ => Nat.succ_pos _
    have hmod2 := ComputableInPolyTime.binary_mod' hexp (ComputableInPolyTime.const 2)
    have hdivisible := ComputableInPolyTime.binary_mod'
      ((ComputableInPolyTime.fst (encProd encNat encNat) encUnary).fst')
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.snd (encProd encNat encNat) encUnary))
    fun_prop

/-- The Miller–Rabin verifier is computable in polynomial time. -/
theorem verifier_polyTime :
    ComputableInPolyTime verifier (encProd encNat encBits) encBool := by
  have hinner : ComputableInPolyTime
      (fun x : ℕ × List Bool => (x.1 - 1, 1 + ofBits x.2 % (x.1 - 1)))
      (encProd encNat encBits) (encProd encNat encNat) := by
    have hn := ComputableInPolyTime.fst encNat encBits
    have hpred := ComputableInPolyTime.binary_sub.comp
      (hn.prod (ComputableInPolyTime.const 1))
    have hword := ComputableInPolyTime.snd encNat encBits
    have hnumber := ComputableInPolyTime.bitsToNat.comp hword
    have hrem := ComputableInPolyTime.binary_mod' hnumber hpred
    exact hpred.prod (ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.const 1).prod hrem))
  have hpasses : ComputableInPolyTime
      (fun x : ℕ × List Bool => passes (x.1 - 1) (1 + ofBits x.2 % (x.1 - 1)))
      (encProd encNat encBits) encBool :=
    passes_polyTime.comp hinner
  have hmod2 := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.fst encNat encBits) (ComputableInPolyTime.const 2)
  unfold verifier
  fun_prop

private theorem pow_mod_eq_one_iff {m a e : ℕ} (hm : 0 < m) :
    a ^ e % (m + 1) = 1 ↔ (a : ZMod (m + 1)) ^ e = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod (m + 1)), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (show 1 < m + 1 by omega)]

private theorem pow_mod_eq_neg_one_iff {m a e : ℕ} :
    a ^ e % (m + 1) = m ↔ (a : ZMod (m + 1)) ^ e = -1 := by
  have hm : ((m : ℕ) : ZMod (m + 1)) = -1 := ZMod.natCast_self_sub_one (m + 1)
  rw [← hm, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.lt_succ_self m)]

/-- For `m > 0`, a Miller–Rabin round for `m + 1` passes exactly on the strong liars. -/
theorem passes_eq_true_iff {m a : ℕ} (hm : 0 < m) :
    passes m a = true ↔ ZMod.IsStrongLiar (m + 1) (a : ZMod (m + 1)) := by
  rw [ZMod.isStrongLiar_iff, Nat.add_sub_cancel]
  set s := m.factorization 2 with hs
  set t := ordCompl[2] m with ht
  have hst : 2 ^ s * t = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have htodd : t % 2 = 1 := Nat.two_dvd_ne_zero.1 (Nat.not_dvd_ordCompl Nat.prime_two hm.ne')
  have hdvd : ∀ j, m % 2 ^ j = 0 ↔ j ≤ s := fun j => by
    rw [← Nat.dvd_iff_mod_eq_zero]
    exact Nat.prime_two.pow_dvd_iff_le_factorization hm.ne'
  have hdiv : ∀ j ≤ s, m / 2 ^ j = 2 ^ (s - j) * t := fun j hj => by
    rw [← hst, show s = (s - j) + j by omega, pow_add, Nat.add_sub_cancel,
      Nat.mul_assoc, Nat.mul_comm (2 ^ j), ← Nat.mul_assoc, Nat.mul_div_cancel _ (by positivity)]
  have hodd : ∀ j ≤ s, m / 2 ^ j % 2 = 1 ↔ j = s := fun j hj => by
    rw [hdiv j hj]
    rcases Nat.eq_zero_or_pos (s - j) with h | h
    · rw [h, pow_zero, one_mul]
      exact ⟨fun _ => by omega, fun _ => htodd⟩
    · obtain ⟨u, hu⟩ : ∃ u, s - j = u + 1 := ⟨s - j - 1, by omega⟩
      rw [hu, pow_succ, Nat.mul_comm (2 ^ u) 2, Nat.mul_assoc, Nat.mul_mod_right]
      omega
  have hsize : s < m.size :=
    Nat.lt_size.2 ((Nat.le_mul_of_pos_right _ (Nat.ordCompl_pos 2 hm.ne')).trans_eq hst)
  have hdivs : m / 2 ^ s = t := by rw [hdiv s le_rfl, Nat.sub_self, pow_zero, one_mul]
  simp only [passes, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨j, -, hj, (⟨hjodd, h⟩ | ⟨hj0, h⟩)⟩ <;> have hjs := (hdvd j).1 hj
    · obtain rfl := (hodd j hjs).1 hjodd
      exact .inl (by rwa [hdivs, pow_mod_eq_one_iff hm] at h)
    · exact .inr ⟨s - j, by omega, by rwa [hdiv j hjs, pow_mod_eq_neg_one_iff] at h⟩
  · rintro (h | ⟨i, hi, h⟩)
    · refine ⟨s, hsize, (hdvd s).2 le_rfl, Or.inl ⟨(hodd s le_rfl).2 rfl, ?_⟩⟩
      rwa [hdivs, pow_mod_eq_one_iff hm]
    · refine ⟨s - i, by omega, (hdvd _).2 (by omega), Or.inr ⟨by omega, ?_⟩⟩
      rwa [hdiv _ (by omega), show s - (s - i) = i by omega, pow_mod_eq_neg_one_iff]

private theorem card_filter_ofBits_mod_eq (k : ℕ) {N v : ℕ} (hv : v < N) :
    (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v).card =
      (2 ^ k).count (· ≡ v [MOD N]) := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun r _ => ofBits (List.ofFn r))
    (fun r hr => Finset.mem_filter.2
      ⟨Finset.mem_range.2 (by rw [ofBits_ofFn]; exact (BitString.equivFin k r).isLt),
       by rw [Nat.ModEq, Nat.mod_eq_of_lt hv]; exact (Finset.mem_filter.1 hr).2⟩)
    (fun r₁ _ r₂ _ h => (BitString.equivFin k).injective
      (Fin.ext (by simpa only [ofBits_ofFn] using h)))
    (fun x hx => ⟨(BitString.equivFin k).symm
        ⟨x, Finset.mem_range.1 (Finset.mem_filter.1 hx).1⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        simpa only [ofBits_ofFn, Equiv.apply_symm_apply, Nat.ModEq,
          Nat.mod_eq_of_lt hv] using (Finset.mem_filter.1 hx).2⟩,
      by simp only [ofBits_ofFn, Equiv.apply_symm_apply]⟩)

/-- Among the words of `k` bits, at most `#S * (2 ^ k / N + 1)` have binary value modulo `N` in
`S`. -/
private theorem card_filter_ofBits_mod_mem_le {k N : ℕ} (hN : 0 < N) (S : Finset ℕ) :
    (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N ∈ S).card ≤
      (2 ^ k / N + 1) * S.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun r => ofBits (List.ofFn r) % N)
    (fun r hr => (Finset.mem_filter.1 hr).2) _ fun v hvS => ?_
  rw [Finset.filter_filter]
  by_cases hv : v < N
  · have hfilt : (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N ∈ S ∧ ofBits (List.ofFn r) % N = v) =
        Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hvS, h⟩⟩
    rw [hfilt, card_filter_ofBits_mod_eq k hv, Nat.count_modEq_card (2 ^ k) hN v]
    split_ifs <;> omega
  · have hempty : (Finset.univ.filter fun r : Fin k → Bool =>
        ofBits (List.ofFn r) % N ∈ S ∧ ofBits (List.ofFn r) % N = v) = ∅ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨_, heq⟩
      exact hv (heq ▸ Nat.mod_lt _ hN)
    simp [hempty]

/-- Among the words of `k` bits, at least `2 ^ k / N` have binary value modulo `N` equal to `v`
for `v < N`. -/
private theorem card_filter_ofBits_mod_eq_ge {k N v : ℕ} (hv : v < N) :
    2 ^ k / N ≤ (Finset.univ.filter fun r : Fin k → Bool => ofBits (List.ofFn r) % N = v).card := by
  rw [card_filter_ofBits_mod_eq k hv, Nat.count_modEq_card (2 ^ k) (Nat.zero_lt_of_lt hv) v]
  split_ifs <;> omega

private theorem succ_mul_pred_le {Q N : ℕ} (h : N - 1 ≤ Q) : (Q + 1) * (N - 1) ≤ Q * N := by
  rcases N with _ | N
  · simp
  · rw [Nat.add_sub_cancel] at h ⊢
    nlinarith

/-- Given a strong-liar bound `c * |StrongLiars(n)| ≤ φ(n)` for `n > 1`, `c` times the number of
random words passing `passes (n - 1)` is at most `2 ^ (2 * n.size)` (holding vacuously at `c = 0`,
and forcing `c ≤ 1` when `n` is prime). -/
theorem mul_card_reject_le {c n : ℕ} [NeZero n] (h1 : 1 < n)
    (hliar : c * (Finset.univ.filter (ZMod.IsStrongLiar n)).card ≤ n.totient) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      passes (n - 1) (1 + ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size) := by
  classical
  by_cases hp : n.Prime
  · have : Fact n.Prime := ⟨hp⟩
    have hsub_u : Finset.univ.erase (0 : ZMod n) ⊆ Finset.univ.filter (ZMod.IsStrongLiar n) :=
      fun a ha => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ZMod.isStrongLiar_of_prime (Finset.ne_of_mem_erase ha)⟩
    have hcard_ge : n - 1 ≤ (Finset.univ.filter (ZMod.IsStrongLiar n)).card := by
      calc n - 1 = Fintype.card (ZMod n) - 1 := by rw [ZMod.card]
        _ = (Finset.univ.erase (0 : ZMod n)).card :=
            (Finset.card_erase_of_mem (Finset.mem_univ _)).symm
        _ ≤ (Finset.univ.filter (ZMod.IsStrongLiar n)).card := Finset.card_le_card hsub_u
    have hc1 : c ≤ 1 := by
      have htot := Nat.totient_prime hp
      have hpos : 0 < n - 1 := by omega
      nlinarith
    calc c * _ ≤ 1 * (Finset.univ : Finset (Fin (2 * n.size) → Bool)).card :=
          Nat.mul_le_mul hc1 (Finset.card_filter_le _ _)
      _ = 2 ^ (2 * n.size) := by simp
  · set N := n - 1
    have hN : 0 < N := by omega
    have hnN : N + 1 = n := by omega
    set S := (Finset.range N).filter fun v => passes N (1 + v) = true
    have hsub : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        passes N (1 + ofBits (List.ofFn r) % N) = true) ⊆
        Finset.univ.filter fun r : Fin (2 * n.size) → Bool => ofBits (List.ofFn r) % N ∈ S := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_range] at hr ⊢
      exact ⟨Nat.mod_lt _ hN, hr⟩
    have hcount := (Finset.card_le_card hsub).trans (card_filter_ofBits_mod_mem_le hN S)
    have hS_le : c * S.card ≤ N - 1 := by
      have hinj : S.card ≤ (Finset.univ.filter (ZMod.IsStrongLiar n)).card := by
        refine Finset.card_le_card_of_injOn (fun v => ((1 + v : ℕ) : ZMod n)) ?_ ?_
        · intro v hv
          simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
          have := (passes_eq_true_iff hN).1 hv.2
          rwa [hnN] at this
        · intro v hv w hw h
          simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv hw
          have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
          omega
      have hlt := Nat.totient_lt n h1
      have hne : n.totient ≠ n - 1 := fun h => hp ((Nat.totient_eq_iff_prime (by omega)).1 h)
      calc c * S.card ≤ c * (Finset.univ.filter (ZMod.IsStrongLiar n)).card :=
            Nat.mul_le_mul_left c hinj
        _ ≤ n.totient := hliar
        _ ≤ N - 1 := by omega
    have hsq : N * N ≤ 2 ^ (2 * n.size) := by
      have hlt : n < 2 ^ n.size := Nat.lt_size_self n
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hQ : N - 1 ≤ 2 ^ (2 * n.size) / N := by
      rw [Nat.le_div_iff_mul_le hN]
      exact (Nat.mul_le_mul_right _ (Nat.sub_le N 1)).trans hsq
    calc c * _ ≤ c * ((2 ^ (2 * n.size) / N + 1) * S.card) := Nat.mul_le_mul_left c hcount
      _ = (2 ^ (2 * n.size) / N + 1) * (c * S.card) := by ring
      _ ≤ (2 ^ (2 * n.size) / N + 1) * (N - 1) := Nat.mul_le_mul_left _ hS_le
      _ ≤ 2 ^ (2 * n.size) / N * N := succ_mul_pred_le hQ
      _ ≤ 2 ^ (2 * n.size) := Nat.div_mul_le_self _ _

/-- For any `n ≠ 2`, a `c`-multiplier rejection bound on odd `n > 1` extends directly to
`verifier` (which accepts, so never outputs `false`, on `n < 2` or even `n > 2`). -/
theorem mul_card_verifier_false_le {c n : ℕ} (h2 : n ≠ 2)
    (hodd_bound : Odd n → 1 < n → c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      passes (n - 1) (1 + ofBits (List.ofFn r) % (n - 1)) = true).card ≤ 2 ^ (2 * n.size)) :
    c * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false).card ≤ 2 ^ (2 * n.size) := by
  by_cases hodd : n < 2 ∨ n % 2 = 0
  · have hempty : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        verifier (n, List.ofFn r) = false) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun r _ => ?_
      rcases hodd with h | h <;> simp [verifier, h, h2]
    simp [hempty]
  · rw [not_or, not_lt] at hodd
    have heq : (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        verifier (n, List.ofFn r) = false) =
        Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
          passes (n - 1) (1 + ofBits (List.ofFn r) % (n - 1)) = true := by
      refine Finset.filter_congr fun r _ => ?_
      simp only [verifier, show ¬ n < 2 by omega, hodd.2, ite_false, Bool.not_eq_false']
    rw [heq]
    exact hodd_bound (Nat.odd_iff.2 (by omega)) (by omega)

/-- For every odd `n ≥ 3`, strong liars `1` and `n - 1` give at least `2 * (2 ^ (2 * n.size) /
(n - 1))` coin words on which `verifier` outputs `false`. -/
theorem card_millerRabin_verifier_ge {n : ℕ} (hodd : Odd n) (h3 : 3 ≤ n) :
    2 * (2 ^ (2 * n.size) / (n - 1)) ≤
      (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        verifier (n, List.ofFn r) = false).card := by
  have hN : 0 < n - 1 := by omega
  have h2lt : n - 2 < n - 1 := by omega
  have h0ne : (0 : ℕ) ≠ n - 2 := by omega
  let S0 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = 0
  let S2 := Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
    ofBits (List.ofFn r) % (n - 1) = n - 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro r hr0 hr2
    simp only [S0, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr0 hr2
    exact h0ne (hr0.symm.trans hr2)
  have hsub : S0 ∪ S2 ⊆ Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [verifier, ite_eq_right (by omega), ite_eq_right (Nat.odd_iff.1 hodd ▸ by decide)]
    simp only [Bool.not_eq_false']
    rw [passes_eq_true_iff hN, Nat.sub_add_cancel (by omega)]
    rcases Finset.mem_union.1 hr with hr0 | hr2
    · simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hr0
      rw [hr0, add_zero, Nat.cast_one]
      exact ZMod.one_isStrongLiar
    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      have : NeZero n := ⟨by omega⟩
      rw [hr2, show 1 + (n - 2) = n - 1 by omega, ZMod.natCast_self_sub_one n]
      exact ZMod.neg_one_isStrongLiar hodd
  have hc : S0.card + S2.card ≤ (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
      verifier (n, List.ofFn r) = false).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  rw [two_mul]
  exact (Nat.add_le_add
    (card_filter_ofBits_mod_eq_ge (k := 2 * n.size) hN)
    (card_filter_ofBits_mod_eq_ge (k := 2 * n.size) h2lt)).trans hc

/-- **The Miller–Rabin test** decides the non-primes with one-sided error, reading `2 |n|` random
bits on the input `n`: `0`, `1` and even composites are always accepted, an odd composite is
accepted on at least half of the random words, and a prime on none. -/
theorem decidesWithOneSidedError :
    DecidesWithOneSidedError encNat (2 * Polynomial.X) verifier {n | ¬ n.Prime} := by
  intro n
  have hlen : (2 * Polynomial.X : Polynomial ℕ).eval (encNat n).length = 2 * n.size := by
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat, encNat_apply,
      Nat.size_eq_bits_len]
  rw [hlen]
  refine ⟨fun hn => ?_, fun hn r => ?_⟩
  · simp only [PromiseProblem.yes_ofSet, Set.mem_ofPred_eq] at hn
    have hsplit := acceptCount_add_card_filter_eq_false (V := verifier) (a := n)
      (n := 2 * n.size)
    suffices hrej : 2 * (Finset.univ.filter fun r : Fin (2 * n.size) → Bool =>
        verifier (n, List.ofFn r) = false).card ≤ 2 ^ (2 * n.size) by omega
    exact mul_card_verifier_false_le (fun h2 => hn (h2 ▸ Nat.prime_two)) fun hodd' h1 =>
      have : NeZero n := ⟨by omega⟩
      mul_card_reject_le h1 (ZMod.two_mul_card_isStrongLiar_le hodd' h1 hn)
  · simp only [PromiseProblem.no_ofSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hn
    have h1 := hn.one_lt
    rcases hn.eq_two_or_odd with h2 | hodd
    · simp [verifier, h2]
    · have : Fact n.Prime := ⟨hn⟩
      have hN : 0 < n - 1 := by omega
      simp only [verifier, show ¬ n < 2 by omega, hodd, ite_false, one_ne_zero,
        Bool.not_eq_false']
      rw [passes_eq_true_iff hN, Nat.sub_add_cancel (by omega)]
      apply ZMod.isStrongLiar_of_prime
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hlt := Nat.mod_lt (ofBits (List.ofFn r)) hN
      exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)

/-- **PRIMES is in coRP**, by the Miller–Rabin test. This membership also follows from AKS
(`primes_mem_P` with `P_subset_coRP`); this proof uses only the randomized verifier. -/
theorem primes_mem_coRP : {n : ℕ | n.Prime} ∈ coRP encNat := by
  rw [mem_coRP, Set.compl_ofPred]
  exact ⟨_, _, verifier_polyTime, decidesWithOneSidedError⟩

end Cslib.Complexity.MillerRabin
