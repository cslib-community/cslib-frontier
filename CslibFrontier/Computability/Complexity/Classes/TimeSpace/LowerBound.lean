/-
Copyright (c) 2026 Samuel Schlesinger, Vhalan Anandarajah. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vhalan Anandarajah
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Encoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Rat.Approximation
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# A time–space lower bound for nondeterministic linear time

Under a simulation in time exponent `p / q` and space exponent `r / q`, virtual padding to
length `O(n ^ a)` gives a deterministic run with time exponent `a * p / q` and space exponent
`a * r / q`. Its input consists of a framed instance and a suffix of ones. A symbol query scans
the framed prefix or computes the symbol from the query position and the binary padded length.

The two-quantifier speedup takes a square root of the time bound and charges the full
space bound for each simulated step. The slowdown charges the time exponent `p / q` a second
time. With `p ^ 2 + 2 * p * r < 2 * q ^ 2`, choosing a large integer padding degree absorbs the
lookup overhead and gives a strict decrease in nondeterministic time. This follows the
virtual-padding argument of [Arora and Barak, §5.4][AroraBarak09].

## Main results

* `Cslib.Complexity.mem_SigmaTwoTIME_of_paddedRun`: the speedup for a machine on a long input whose
  symbols are cheap to compute from the instance.
* `Cslib.Complexity.not_NTIME_linear_subset_DTIME_of_speedup`: such a speedup for padded
  nondeterministic time rules out a fast deterministic simulation of nondeterministic linear time.
* `Cslib.Complexity.not_NTIME_linear_subset_TISP`: the rational-exponent time–space separation,
  including the time exponent `6 / 5` and space exponent `1 / 5`.
* `Cslib.Complexity.exists_not_NTIME_linear_subset_TISP_rpow`: the sub-`√2` real-exponent
  time–space separation (`c < √2` yields `d > 0` with `NTIME(n) ⊄ TISP(⌊n ^ c⌋, ⌊n ^ d⌋)`).

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [L. Fortnow, *Time–space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas,
  *Time-space lower bounds for satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

private def paddedInput (c a : ℕ) (x : List Bool) : List Bool :=
  delimit x ++ List.replicate ((2 * c + 1) * (x.length + 1) ^ a) true

private theorem paddedInput_length (c a : ℕ) (x : List Bool) :
    (paddedInput c a x).length = 2 * x.length + 1 + (2 * c + 1) * (x.length + 1) ^ a := by
  simp [paddedInput, length_delimit]

private def paddedSymbol (c a : ℕ) (y : List Bool × ℕ) : Option ℕ :=
  if y.2 < 2 * y.1.length + 2 then inputSymbol ((delimit y.1).map eBit) y.2
  else if y.2 < 2 * y.1.length + 2 + (2 * c + 1) * (y.1.length + 1) ^ a then some 1
  else none

private theorem paddedSymbol_eq (c a : ℕ) (x : List Bool) (j : ℕ) :
    paddedSymbol c a (x, j) = inputSymbol ((paddedInput c a x).map eBit) j := by
  unfold paddedSymbol paddedInput
  simp only [inputSymbol, List.map_append, List.map_replicate, List.drop_append, List.length_map,
    length_delimit, List.drop_replicate]
  have hbit : eBit true = 1 := rfl
  by_cases hzero : j = 0
  · subst j
    simp
  · by_cases hframe : j < 2 * x.length + 2
    · have hne : (List.drop (j - 1) ((delimit x).map eBit)).head?.isSome := by
        rw [List.isSome_head?, ← List.length_pos_iff, List.length_drop, List.length_map,
          length_delimit]
        omega
      simp only [hframe, hzero, ↓reduceIte, List.head?_append]
      cases h : (List.drop (j - 1) ((delimit x).map eBit)).head? <;> simp_all
    · have hnil : List.drop (j - 1) ((delimit x).map eBit) = [] :=
        List.drop_eq_nil_of_le (by simp only [List.length_map, length_delimit]; omega)
      simp only [hframe, hzero, ↓reduceIte, hnil, List.nil_append, List.head?_replicate, hbit]
      split_ifs <;> first | rfl | omega

private theorem cutoff_inO {f : ℕ → ℕ} (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInO (fun y : List Bool × ℕ => decide (y.2 < f y.1.length))
      (encProd encBits encNat) encBool (fun y => (encProd encBits encNat y).length)
      (fun y => (encProd encBits encNat y).length) := by
  have hlength := ComputableInO.lengthNat.comp_linear (ComputableInO.fst encBits encNat)
  have h := (ComputableInO.of_linear ComputableInDegree.natLt).comp_linear
    ((ComputableInO.snd encBits encNat).prod (hf.nat_inO.comp hlength))
  refine h.mono 4 (fun y => ?_) (fun y => ?_)
  all_goals simp only [Function.comp_apply, length_encProd, encBits_apply]; omega

private def symbolBudget (y : List Bool × ℕ) : ℕ :=
  ((encProd encBits encNat y).length + 1) * ((encNat y.2).length + 1) ^ 2

private theorem paddedSymbol_inO (c a : ℕ) :
    ComputableInO (paddedSymbol c a) (encProd encBits encNat) eSym symbolBudget symbolBudget := by
  have hframe := cutoff_inO (f := fun n => 2 * n + 2) (by fun_prop)
  have hpow : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ a) encNat encNat :=
    ComputableInPolyTime.binary_pow' (by fun_prop) (.const a)
  have htotal := cutoff_inO (f := fun n => 2 * n + 2 + (2 * c + 1) * (n + 1) ^ a) (by fun_prop)
  have hprefix := computableInO_map_eBit.comp_linear
    (ComputableInO.delimit' (ComputableInO.fst encBits encNat))
  have hread := inputSymbol_stream_inO.comp
    (hprefix.prod (ComputableInO.snd encBits encNat))
  have h := hframe.ite hread
    (htotal.ite (ComputableInO.const (some 1)) (ComputableInO.const none))
  refine (h.mono 12 (fun y => ?_) (fun y => ?_)).of_enc_eq ?_
  · have hprefixLen := length_encList_map_eBit_le (delimit y.1)
    rw [length_delimit] at hprefixLen
    simp only [Function.comp_apply]
    unfold symbolBudget
    have hB := Nat.le_mul_of_pos_right ((encProd encBits encNat y).length + 1)
      (show 0 < ((encNat y.2).length + 1) ^ 2 by positivity)
    have hreadBound := Nat.mul_le_mul_right (((encNat y.2).length + 1) ^ 2)
      (show (encList encUnary ((delimit y.1).map eBit)).length + 1 ≤
        4 * ((encProd encBits encNat y).length + 1) by
        simp only [length_encProd, encBits_apply]; omega)
    rw [Nat.mul_assoc] at hreadBound
    split_ifs <;> nlinarith
  · have hprefixLen := length_encList_map_eBit_le (delimit y.1)
    rw [length_delimit] at hprefixLen
    have hB := Nat.le_mul_of_pos_right ((encProd encBits encNat y).length + 1)
      (show 0 < ((encNat y.2).length + 1) ^ 2 by positivity)
    simp only [Function.comp_apply, length_encProd, encBits_apply] at hB ⊢
    unfold symbolBudget
    simp only [length_encProd, encBits_apply]
    split_ifs <;> omega
  · intro y
    simp only [paddedSymbol, decide_eq_true_eq, Function.comp_apply]

private theorem exists_size_sq_bound (K a : ℕ) :
    ∃ D, ∀ n v, v ≤ K * (n + 1) ^ a → (v.size + 1) ^ 2 ≤ D * (n + 1) := by
  obtain ⟨D, hD⟩ := exists_pow_length_encNat_le 2
  refine ⟨(K.size + 2 * a + 2) ^ 2 * D, fun n v hv => ?_⟩
  have hv' := length_encNat_le_of_le_mul_pow hv
  rw [length_encNat_eq_size] at hv'
  have hlen : v.size + 1 ≤ (K.size + 2 * a + 2) * (n.size + 1) := by
    nlinarith [Nat.log2_le_size n, Nat.mul_le_mul_left (K.size + 2 * a + 1) (Nat.log2_le_size n)]
  calc
    _ ≤ ((K.size + 2 * a + 2) * (n.size + 1)) ^ 2 := Nat.pow_le_pow_left hlen 2
    _ ≤ _ := by
      rw [mul_pow, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      simpa only [length_encNat_eq_size] using hD n

private theorem charge_clock {q p u K a n N C v : ℕ} (hq : 0 < q) (he : a * p = u * q)
    (hN : N + 1 ≤ K * (n + 1) ^ a) (hv : v ^ q ≤ C * (N + 1) ^ p) (c : ℕ) :
    c * (v + 1) ≤ c * (C * K ^ p + 2) * (n + 1) ^ u := by
  let M := C * K ^ p + 1
  have hb : v ≤ M * (n + 1) ^ u := by
    apply (Nat.pow_le_pow_iff_left hq.ne').mp
    calc
      v ^ q ≤ C * (N + 1) ^ p := hv
      _ ≤ C * (K * (n + 1) ^ a) ^ p := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
      _ = C * K ^ p * (n + 1) ^ (u * q) := by rw [mul_pow, ← pow_mul, he, Nat.mul_assoc]
      _ ≤ M ^ q * (n + 1) ^ (u * q) :=
        Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_self_pow hq.ne' M))
      _ = (M * (n + 1) ^ u) ^ q := by rw [mul_pow, ← pow_mul]
  have hpos : 1 ≤ (n + 1) ^ u := Nat.one_le_pow _ _ (Nat.succ_pos n)
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  dsimp [M] at hb
  linarith [Nat.add_mul (C * K ^ p + 1) 1 ((n + 1) ^ u)]

private theorem paddedInput_length_le {c a : ℕ} (ha : 0 < a) (x : List Bool) :
    (paddedInput c a x).length + 1 ≤ (2 * c + 3) * (x.length + 1) ^ a := by
  rw [paddedInput_length]
  nlinarith [Nat.le_self_pow ha.ne' (x.length + 1)]

private theorem symbolBudget_le {a : ℕ} (c : ℕ) (ha : 0 < a) :
    ∃ G, ∀ (x : List Bool) j, j ≤ (paddedInput c a x).length + 1 →
      symbolBudget (x, j) ≤ G * (x.length + 1) ^ 2 := by
  obtain ⟨G, hG⟩ := exists_size_sq_bound (2 * c + 3) a
  refine ⟨(G + 2) * G, fun x j hj => ?_⟩
  have hs := hG x.length j (hj.trans (paddedInput_length_le ha x))
  have hlen : (encProd encBits encNat (x, j)).length + 1 ≤ (G + 2) * (x.length + 1) := by
    simp only [length_encProd, encBits_apply, length_encNat_eq_size]
    nlinarith [Nat.le_self_pow two_ne_zero (j.size + 1)]
  simp only [symbolBudget, length_encNat_eq_size]
  exact (Nat.mul_le_mul hlen hs).trans_eq (by ring)

/-- **The speedup on a long virtual input.** Let `M` compute the bit `g x` from an input `ι x` of
length `O(n ^ a)`, where `n` is the length of `x`, within time `O(n ^ (2 u))` and work space
`O(n ^ v)`, and let a symbol of `ι x` be computable from `x` and its position within time and space
`O(n ^ D)`. Then `{x | g x}` is in `Σ₂TIME(n ^ (u + v + D))`: the square root of the time, times the
space and the cost of a symbol. -/
theorem mem_SigmaTwoTIME_of_paddedRun {k : ℕ} {State : Type} [Finite State]
    {M : Turing.MultiTapeTM k Bool State} {ι : List Bool → List Bool} {g : List Bool → Bool}
    {T S : List Bool → ℕ} (hM : ∀ x, M.ComputesInTimeAndSpace (ι x) [g x] (T x) (S x))
    {look : List Bool × ℕ → Option ℕ} {TL SL : List Bool × ℕ → ℕ}
    (hlook : ComputableInO look (encProd encBits encNat) eSym TL SL)
    (hlookEq : ∀ x j, j ≤ (ι x).length + 1 → look (x, j) = inputSymbol ((ι x).map eBit) j)
    {G N Kt Ks a u v D : ℕ} (hD : 0 < D)
    (hL : ∀ x j, j ≤ (ι x).length + 1 → TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ D)
    (hN : ∀ x, (ι x).length ≤ N * (x.length + 1) ^ a)
    (hT : ∀ x, T x ≤ Kt * (x.length + 1) ^ (2 * u))
    (hS : ∀ x, S x ≤ Ks * (x.length + 1) ^ v) :
    {x | g x = true} ∈ SigmaTwoTIME encBits (fun n => (n + 1) ^ (u + v + D)) := by
  obtain ⟨DN, hDN⟩ := exists_size_sq_bound N a
  obtain ⟨DT, hDT⟩ := exists_size_sq_bound Kt (2 * u)
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (T := T) (S := S)
    hM (ComputableInO.of_eq (f := id) (encMid := encBits) fun _ => rfl)
    hlook hlookEq (L := fun x => G * (x.length + 1) ^ D) hL ?_
  let K := Ks + 1 + G + DN + DT
  refine ⟨(Kt + 1) * K, fun x => ?_⟩
  let n := x.length + 1
  let U := n ^ u
  let W := n ^ (v + D)
  have hflat : 1 ≤ U := Nat.one_le_pow _ _ (Nat.succ_pos x.length)
  have hroot : (T x).sqrt + 1 ≤ (Kt + 1) * U := by
    have ht' : T x ≤ (Kt * U) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm u 2]
      exact (hT x).trans (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero Kt))
    have hsqrt := Nat.sqrt_le_sqrt ht'
    rw [Nat.sqrt_eq'] at hsqrt
    nlinarith
  have hW (d : ℕ) (hd : d ≤ v + D) : n ^ d ≤ W := Nat.pow_le_pow_right (Nat.succ_pos x.length) hd
  have hw1 : n ≤ W := (pow_one n).symm ▸ hW 1 (by omega)
  have hspace := (hS x).trans (Nat.mul_le_mul_left Ks (hW v (by omega)))
  have hlen := (hDN x.length (ι x).length (hN x)).trans (Nat.mul_le_mul_left DN hw1)
  have htlen := (hDT x.length (T x) (hT x)).trans (Nat.mul_le_mul_left DT hw1)
  have hlook' := Nat.mul_le_mul_left G (hW D (by omega))
  have hsum : S x + x.length + G * n ^ D + ((ι x).length.size + 1) ^ 2 +
      ((T x).size + 1) ^ 2 ≤ K * W := by
    dsimp [K]
    nlinarith [show x.length ≤ W from (Nat.le_succ x.length).trans hw1]
  simp only [encBits_apply]
  calc
    _ ≤ ((Kt + 1) * U) * (K * W) := Nat.mul_le_mul hroot hsum
    _ = ((Kt + 1) * K) * n ^ (u + v + D) := by
      dsimp [U, W]
      rw [Nat.add_assoc, pow_add]
      ring
    _ ≤ _ := Nat.le_add_right _ _

private theorem pad_and_speedup {t s : ℕ → ℕ} {p q r Ct Cs : ℕ} (hq : 0 < q)
    (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r)
    (simulates : NTIME encBits id ⊆ TISP encBits t s) {m : ℕ} (hm : 0 < m) :
    NTIME encBits (fun n => (n + 1) ^ (2 * q * m)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (m * p + 2 * m * r + 2)) := by
  intro A hA
  let a := 2 * q * m
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let B : Set (List Bool) := {z | ∃ w : List Bool, w.length = z.length ∧ V (undelimit z, w) = true}
  have hB : B ∈ NTIME encBits id := by
    have hVp := hV.comp_linear
      ((ComputableInO.undelimit' (ComputableInO.fst encBits encBits)).prod
        (ComputableInO.snd encBits encBits))
    exact setOf_exists_mem_NTIME (C := 10) ComputableInO.lengthUnary hVp fun z w hw => by
      simp only [encBits_apply, length_encProd, id_eq]
      omega
  let input := paddedInput c a
  have hmem (x : List Bool) : x ∈ A ↔ input x ∈ B := by
    change x ∈ A ↔
      ∃ w : List Bool, w.length = (input x).length ∧ V (undelimit (input x), w) = true
    rw [show undelimit (input x) = x from undelimit_delimit_append ..]
    apply hc
    simp only [encBits_apply, input, paddedInput_length, a]
    have hpow : 1 ≤ (x.length + 1) ^ (2 * q * m) :=
      Nat.one_le_pow _ _ (Nat.succ_pos x.length)
    nlinarith [Nat.mul_le_mul_left c hpow]
  have hAeq : A = {x | indicator B (input x) = true} := by
    ext x
    exact (hmem x).trans (indicator_eq_iff.mp rfl (input x))
  obtain ⟨c', ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp (simulates hB)
  let T (x : List Bool) := c' * (t (input x).length + 1)
  let S (x : List Bool) := c' * (s (input x).length + 1)
  have hrun (x : List Bool) : M.ComputesInTimeAndSpace (input x)
      [indicator B (input x)] (T x) (S x) := by
    simpa only [encBits_apply, encBool_apply, T, S] using hM (input x)
  have hN (x : List Bool) := paddedInput_length_le (c := c) ha x
  let Kt := c' * (Ct * (2 * c + 3) ^ p + 2)
  let Ks := c' * (Cs * (2 * c + 3) ^ r + 2)
  have hT (x : List Bool) : T x ≤ Kt * (x.length + 1) ^ (2 * (m * p)) :=
    charge_clock hq (by dsimp [a]; ring) (hN x) (ht _) c'
  have hS (x : List Bool) : S x ≤ Ks * (x.length + 1) ^ (2 * m * r) :=
    charge_clock hq (by dsimp [a]; ring) (hN x) (hs _) c'
  obtain ⟨G, hG⟩ := symbolBudget_le c ha
  rw [hAeq]
  exact mem_SigmaTwoTIME_of_paddedRun hrun (paddedSymbol_inO c a)
    (fun x j _ => paddedSymbol_eq c a x j) (G := 2 * G) two_pos
    (fun x j hj => (Nat.add_le_add (hG x j hj) (hG x j hj)).trans_eq (by ring))
    (fun x => (Nat.le_succ _).trans (hN x)) hT hS

/-- **A speedup rules out a fast deterministic simulation.** Let `0 < q ≤ p` with
`p ^ 2 + 2 * p * r < 2 * q ^ 2` and `t(n) ^ q ≤ C (n + 1) ^ p`, and let nondeterministic time
`O(n ^ (2 q m))` be in `Σ₂TIME(n ^ (m p + 2 m r + D))` for every `m > 0`. Then nondeterministic
linear time is not in `DTIME t`: under such a simulation the slowdown brings the `Σ₂` machine back
to nondeterministic time with a smaller exponent, against the nondeterministic time hierarchy. -/
theorem not_NTIME_linear_subset_DTIME_of_speedup {t : ℕ → ℕ} {p q r C D : ℕ}
    (hq : 0 < q) (hqp : q ≤ p) (hgap : p ^ 2 + 2 * p * r < 2 * q ^ 2)
    (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ p)
    (speedup : ∀ m, 0 < m → NTIME encBits (fun n => (n + 1) ^ (2 * q * m)) ⊆
      SigmaTwoTIME encBits (fun n => (n + 1) ^ (m * p + 2 * m * r + D))) :
    ¬ NTIME encBits id ⊆ DTIME encBits t := by
  intro simulates
  let k := p * D + 1
  let e := (p + 2 * r) * k + D
  have hp : 0 < p := hq.trans_le hqp
  have he : 0 < e :=
    (Nat.mul_pos (show 0 < p + 2 * r by omega) (Nat.succ_pos _)).trans_le (Nat.le_add_right _ _)
  have hqe : 1 ≤ q * e := Nat.mul_pos hq he
  have hpe : 1 ≤ p * e := Nat.mul_pos hp he
  have hmul := Nat.mul_le_mul_right k (show p * (p + 2 * r) + 1 ≤ 2 * q ^ 2 by nlinarith)
  have hlt : p * e < 2 * q * (q * k) := by
    dsimp [e, k] at hmul ⊢
    nlinarith
  have hspeed := speedup (q * k) (Nat.mul_pos hq (Nat.succ_pos _))
  have hround : q * k * p + 2 * (q * k) * r + D ≤ q * e := by
    have : D ≤ q * D := Nat.le_mul_of_pos_left _ hq
    dsimp [e]
    nlinarith
  have hslow := SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow simulates ht hq hqe
    (Nat.mul_le_mul_right e hqp) (show q * e * p ≤ p * e * q from le_of_eq (by ring))
  have hmono := SigmaTwoTIME_mono (enc := encBits) fun n =>
    Nat.pow_le_pow_right (Nat.succ_pos n) hround
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow hpe hlt).not_superset
    (hspeed.trans (Set.Subset.trans hmono hslow))

/-- **Time–space lower bound for nondeterministic linear time.** For positive `q ≤ p`, if
`p ^ 2 + 2 * p * r < 2 * q ^ 2`, then deterministic multitape machines with time
`O(n ^ (p / q))` and work space `O(n ^ (r / q))` cannot simulate all nondeterministic linear-time
languages. The rational exponents are expressed as inequalities between natural powers. -/
theorem not_NTIME_linear_subset_TISP {t s : ℕ → ℕ} {p q r Ct Cs : ℕ}
    (hq : 0 < q) (hqp : q ≤ p) (hgap : p ^ 2 + 2 * p * r < 2 * q ^ 2)
    (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) :
    ¬ NTIME encBits id ⊆ TISP encBits t s := fun simulates =>
  not_NTIME_linear_subset_DTIME_of_speedup hq hqp hgap ht
    (fun _ hm => pad_and_speedup hq ht hs simulates hm) (simulates.trans TISP_subset_DTIME)

private theorem natFloor_rpow_pow_le {c : ℝ} {p q : ℕ} (hq : 0 < q) (hc : c ≤ (p : ℝ) / q)
    (n : ℕ) : ⌊(n : ℝ) ^ c⌋₊ ^ q ≤ (n + 1) ^ p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (0 : ℝ) ^ c ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hne
      · simp
      · simp [Real.zero_rpow hne]
    have hf : ⌊((0 : ℕ) : ℝ) ^ c⌋₊ ≤ 1 :=
      Nat.floor_le_of_le (by simpa only [Nat.cast_zero, Nat.cast_one] using h0)
    simpa only [Nat.zero_add, one_pow] using Nat.pow_le_pow_left hf q
  · apply (Nat.le_nthRoot_iff hq.ne').mp
    rw [← Nat.floor_rpow_div_natCast_eq_nthRoot_pow p q (n + 1) hq.ne']
    apply Nat.floor_mono
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hc).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) (by positivity))

/-- Rational exponents for a real exponent below `√2`: there are `0 < q ≤ p` with
`p ^ 2 + 2 * p < 2 * q ^ 2` such that `⌊n ^ c⌋ ^ q ≤ (n + 1) ^ p` and `⌊n ^ (1 / q)⌋ ^ q ≤ n + 1`
for all `n`. -/
theorem exists_nat_exponents_of_lt_sqrt_two {c : ℝ} (hc : c < Real.sqrt 2) :
    ∃ p q : ℕ, 0 < q ∧ q ≤ p ∧ p ^ 2 + 2 * p * 1 < 2 * q ^ 2 ∧
      (∀ n : ℕ, ⌊(n : ℝ) ^ c⌋₊ ^ q ≤ 1 * (n + 1) ^ p) ∧
        ∀ n : ℕ, ⌊(n : ℝ) ^ ((1 : ℝ) / q)⌋₊ ^ q ≤ 1 * (n + 1) ^ 1 := by
  have h1sqrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨p, q, hq, hlo, hhi⟩ :=
    exists_nat_div_nat_btwn ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left 1 c))
      (max_lt h1sqrt hc)
  have hqp : q ≤ p := by
    exact_mod_cast (one_le_div (Nat.cast_pos.mpr hq)).mp ((le_max_left 1 c).trans hlo.le)
  have hsq : p ^ 2 < 2 * q ^ 2 := by
    have h1 : ((p : ℝ) / q) ^ 2 < 2 := by
      calc
        ((p : ℝ) / q) ^ 2 < (Real.sqrt 2) ^ 2 :=
          pow_lt_pow_left₀ hhi (by positivity) (by decide)
        _ = 2 := Real.sq_sqrt (by norm_num)
    have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    rw [div_pow, div_lt_iff₀ hq2] at h1
    exact_mod_cast h1
  let N := 2 * p + 1
  let P := p * N
  let Q := q * N
  have hQ : 0 < Q := Nat.mul_pos hq (by omega)
  have hQP : Q ≤ P := Nat.mul_le_mul_right N hqp
  have hgap : P ^ 2 + 2 * P * 1 < 2 * Q ^ 2 := by
    have hmul := Nat.mul_le_mul_right (N ^ 2) (show p ^ 2 + 1 ≤ 2 * q ^ 2 by omega)
    dsimp [P, Q, N] at hmul ⊢
    nlinarith
  have hc_le : c ≤ (P : ℝ) / Q := by
    have hdiv : (P : ℝ) / Q = (p : ℝ) / q := by
      dsimp [P, Q]
      push_cast
      exact mul_div_mul_right (p : ℝ) (q : ℝ) (by positivity)
    rw [hdiv]
    exact (le_max_right 1 c).trans hlo.le
  refine ⟨P, Q, hQ, hQP, hgap, fun n => ?_, fun n => ?_⟩
  · simpa only [one_mul] using natFloor_rpow_pow_le hQ hc_le n
  · simpa only [one_mul, pow_one] using
      natFloor_rpow_pow_le (p := 1) hQ (show (1 : ℝ) / Q ≤ (1 : ℕ) / (Q : ℝ) by simp) n

/-- **Sub-`√2` time–space lower bound for nondeterministic linear time.** For every real exponent
`c < √2`, there is a positive real exponent `d > 0` such that deterministic multitape machines
with time `O(n ^ c)` and work space `O(n ^ d)` cannot simulate all nondeterministic linear-time
languages. This is the nondeterministic-linear-time form corresponding to the `n ^ (√2 - ε)`
bound of [LiptonViglas1999] (see also [AroraBarak09], §5.4). The bound for `SAT` is
`Cslib.Complexity.exists_not_SAT_mem_TISP_rpow`. -/
theorem exists_not_NTIME_linear_subset_TISP_rpow {c : ℝ} (hc : c < Real.sqrt 2) :
    ∃ d : ℝ, 0 < d ∧
      ¬ NTIME encBits id ⊆
        TISP encBits (fun n => ⌊(n : ℝ) ^ c⌋₊) (fun n => ⌊(n : ℝ) ^ d⌋₊) := by
  obtain ⟨p, q, hq, hqp, hgap, ht, hs⟩ := exists_nat_exponents_of_lt_sqrt_two hc
  exact ⟨1 / q, by positivity, not_NTIME_linear_subset_TISP hq hqp hgap ht hs⟩

end Cslib.Complexity
