/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Slowdown
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `MultiTapeTM` time–space lower bounds for nondeterministic linear time

Combines the virtual-run alternating speedup (`Cslib.Complexity.mem_SigmaTwoTIME_of_virtualRun`),
the `Σ₂TIME` slowdown (`Cslib.Complexity.SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow`), and the
polynomial `NTIME` hierarchy (`Cslib.Complexity.NTIME_succ_pow_ssubset_NTIME_succ_pow`) to prove
the sequential binary multi-tape Turing machine (`Cslib.Complexity.TISP`) specializations of the
Fortnow / Lipton–Viglas / Arora–Barak §5.4 time–space lower bounds for `NTIME encBits id`:

**Model scope & literature comparison (`MultiTapeTM` vs. random-access `TISP`):** The cited
time–space lower bounds ([AroraBarak09] §5.4, [Fortnow2000], [LiptonViglas1999],
[FortnowLiptonVanMelkebeekViglas2005]) are proved on **random-access** Turing machines (indexed
input access). Here `Cslib.Complexity.TISP` models sequential binary **multi-tape Turing
machines** (`MultiTapeTM`) with a single-head sequential read-only input tape, for which sequential
time–space is a strictly weaker lower-bound model, so a `MultiTapeTM` lower bound does not imply
the random-access lower bound (which remains open here).
Moreover, for sequential single-head read-only input tapes (`MultiTapeTM`), elementary
crossing-sequence arguments (Cobham; e.g., on `PALINDROME ∈ DTIME(n) ⊆ NTIME(n)`) already yield
`T · S = Ω(n²)` (subsuming all exponents `< 2`), so `(6/5, 1/5)` and `√2 - ε` are formalized here
as the `MultiTapeTM` specialization of the alternation-trading proof rather than a frontier lower
bound for sequential-input TMs.

1. **Virtual-padding speedup (`NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`):**
   if `NTIME(n) ⊆ TISP(t, s)` with `t(m) = O(m ^ (p / q))` and `s(m) = O(m ^ (r / q))`, any
   `A ∈ NTIME((n + 1) ^ k)` reduces via its padded-certificate language `B_A ∈ NTIME(n)` to a
   virtual run on `frame y ++ replicate (c * (|y| + 1) ^ k + c) false` without materializing the
   padding, giving `NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)` whenever
   `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`.
2. **Polynomial & real-exponent tradeoffs (`NTIME_id_not_subset_TISP_of_mul_add_lt`,
   `NTIME_id_not_subset_TISP_rpow`):** whenever `α + 2 * β < 2` and `α * (α + 2 * β) < 2` (`β ≥ 0`),
   composing virtual-padding speedup with `Σ₂TIME` slowdown collapses `NTIME((n + 1) ^ k)` into a
   strictly smaller degree `b < k`, yielding `NTIME(n) ⊄ TISP(⌊n ^ α⌋₊, ⌊n ^ β⌋₊)`.
3. **Arora–Barak / Fortnow and Lipton–Viglas corollaries:** `NTIME(n) ⊄ TISP(n^{6/5}, n^{1/5})`
   ([AroraBarak09], §5.4; [Fortnow2000]) and `NTIME(n) ⊄ TISP(n^{√2 - ε}, s(n))` for small
   polynomial or arbitrary polylogarithmic space ([LiptonViglas1999]).

**Exponent region note:** Because `Speedup` proves
`TISP(t, s) ⊆ Σ₂TIME(√t · (s + n log² n + log² t))` rather than `√(t · s)`, the general tradeoff
here is `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2` rather than the golden-ratio bound `φ ≈ 1.618` of
[FortnowLiptonVanMelkebeekViglas2005]; both `(6/5, 1/5)` and `√2 - ε` lie strictly inside this
region.

## Main results

* `Cslib.Complexity.NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP`: virtual-padding
  time–space speedup from `NTIME(n) ⊆ TISP(t, s)`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_of_mul_add_lt`: general rational-exponent time–space
  lower bound for `NTIME encBits id`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_rpow`: real-exponent form for `α * (α + 2 * β) < 2`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_six_fifths`: `NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})`.
* `Cslib.Complexity.NTIME_id_not_subset_TISP_sqrt_two_sub`,
  `Cslib.Complexity.NTIME_id_not_subset_TISP_sqrt_two_sub_polylog`: Lipton–Viglas `n^(√2 - ε)`
  lower bounds for small polynomial and polylogarithmic space.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 5.4][AroraBarak09]
* [L. Fortnow, *Time-space tradeoffs for satisfiability*][Fortnow2000]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-space lower bounds for
  satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Filter

/-! ### Virtual padding oracle and arithmetic helpers -/

/-- Parameter `(mapped frame y, (|frame y|, |frame y| + padLen))` for a virtually padded word. -/
private abbrev VPadParam := List ℕ × (ℕ × ℕ)

private abbrev encVPadParam : VPadParam ↪ List Bool :=
  encProd (encList encUnary) (encProd encNat encNat)

/-- Virtual input oracle for `frame y ++ List.replicate padLen false`. -/
private def vPadLook (x : VPadParam × ℕ) : Option ℕ :=
  if decide (x.2 ≤ x.1.2.1) then
    inputSymbol x.1.1 x.2
  else if decide (x.2 ≤ x.1.2.2) then
    some (eBit false)
  else
    none

private lemma vPadLook_eq_inputSymbol (y : List Bool) (padLen q : ℕ) :
    vPadLook (((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen)), q) =
      inputSymbol ((delimit y ++ List.replicate padLen false).map eBit) q := by
  unfold vPadLook inputSymbol
  rcases q with _ | q
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.map_append,
      List.map_replicate, List.drop_append]
    by_cases h1 : q + 1 ≤ (delimit y).length
    · have hne : ((delimit y).map eBit).drop q ≠ [] := by
        rw [ne_eq, List.drop_eq_nil_iff, List.length_map]; omega
      simp only [h1, decide_true, ↓reduceIte, List.head?_append_of_ne_nil _ hne]
    · rw [List.drop_eq_nil_of_le (by rw [List.length_map]; omega), List.nil_append,
        List.drop_replicate]
      by_cases h2 : q + 1 ≤ (delimit y).length + padLen
      · obtain ⟨m, hm⟩ : ∃ m, padLen - (q - ((delimit y).map eBit).length) = m + 1 :=
          ⟨padLen - (q - ((delimit y).map eBit).length) - 1, by rw [List.length_map]; omega⟩
        simp only [h1, h2, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte, hm]; rfl
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte,
          show padLen - (q - ((delimit y).map eBit).length) = 0 by rw [List.length_map]; omega]; rfl

/-- `ComputableInO` certificate for the virtual-padding oracle `vPadLook`. -/
private theorem vPadLook_inO :
    ComputableInO vPadLook (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadParam encNat x).length)
      (fun x => (encProd encVPadParam encNat x).length) := by
  have hle_of {f : VPadParam × ℕ → ℕ}
      (hf : ComputableInO f (encProd encVPadParam encNat) encNat
        (fun x => (encProd encVPadParam encNat x).length)
        (fun x => (encProd encVPadParam encNat x).length)) :
      ComputableInO (fun x : VPadParam × ℕ => decide (x.2 ≤ f x))
        (encProd encVPadParam encNat) encBool
        (fun x => (encProd encVPadParam encNat x).length)
        (fun x => (encProd encVPadParam encNat x).length) :=
    ((ComputableInO.of_linear ComputableInDegree.natLe).comp_linear
      ((ComputableInO.snd encVPadParam encNat).prod hf)).mono 8 (fun _ => by enc_len)
      (fun _ => by enc_len)
  have hsym : ComputableInO (fun x : VPadParam × ℕ => inputSymbol x.1.1 x.2)
      (encProd encVPadParam encNat) eSym
      (fun x => ((encList encUnary x.1.1).length + 1) * ((encNat x.2).length + 1) ^ 2 +
        (encProd encVPadParam encNat x).length)
      (fun x => (encProd encVPadParam encNat x).length) :=
    (inputSymbol_stream_inO.comp (((ComputableInO.fst encVPadParam encNat).fst').prod
      (ComputableInO.snd encVPadParam encNat))).mono 8 (fun _ => by dsimp only; omega)
      (fun _ => by enc_len)
  have hfst := ComputableInO.fst encVPadParam encNat
  refine (((hle_of hfst.snd'.fst').ite hsym
    ((hle_of hfst.snd'.snd').ite (ComputableInO.const (some (eBit false)))
      (ComputableInO.const none))).mono 8 (fun _ => by split_ifs <;> omega)
    (fun _ => by split_ifs <;> omega)).of_enc_eq fun _ => rfl

/-- `n ↦ (2 * n + 1) + c * (n + 1) ^ k + c` is binary polynomial-time computable. -/
private theorem computableInPolyTime_padTotalLen (c k : ℕ) :
    ComputableInPolyTime (fun n : ℕ => (2 * n + 1) + c * (n + 1) ^ k + c) encNat encNat := by
  have hpow (j : ℕ) : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ j) encNat encNat := by
    induction j with
    | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
    | succ j ih =>
      simpa only [pow_succ] using ComputableInPolyTime.binary_mul' ih
        (ComputableInPolyTime.binary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) ComputableInPolyTime.id')
        (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const c) (hpow k)))
    (ComputableInPolyTime.const c)

/-- Computing `P y` in linear time and space `O(|y|)`. -/
private theorem vPadParam_inO (c k : ℕ) :
    ComputableInO
      (fun y : List Bool =>
        ((delimit y).map eBit,
          ((delimit y).length, (delimit y).length + (c * (y.length + 1) ^ k + c))))
      encBits encVPadParam (fun y => y.length) (fun y => y.length) := by
  have hfr : ComputableInO delimit encBits encBits (fun y => y.length) (fun y => y.length) :=
    (ComputableInO.delimit' (ComputableInO.of_eq fun _ => rfl)).mono 4
      (fun _ => by simp only [encBits_apply]; omega)
      (fun _ => by simp only [encBits_apply]; omega)
  have hfy : ComputableInO (fun y : List Bool => (delimit y).map eBit) encBits (encList encUnary)
      (fun y => y.length) (fun y => y.length) :=
    (computableInO_map_eBit.comp_linear hfr).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hlen1 : ComputableInO (fun y : List Bool => (delimit y).length) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (((computableInPolyTime_padTotalLen 0 0).nat_inO.comp ComputableInO.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit, zero_mul, add_zero]
  have hlen2 : ComputableInO
      (fun y : List Bool => (delimit y).length + (c * (y.length + 1) ^ k + c)) encBits encNat
      (fun y => y.length) (fun y => y.length) :=
    (((computableInPolyTime_padTotalLen c k).nat_inO.comp ComputableInO.lengthNat).mono 4
      (fun _ => by omega) (fun _ => by omega)).of_enc_eq fun y => by
      simp only [Function.comp_apply, length_delimit, Nat.add_assoc]
  exact (hfy.prod (hlen1.prod hlen2)).mono 4 (fun _ => by omega) (fun _ => by omega)

/-- `(size n + 1)² ≤ 8 * (n + 1)`. -/
theorem size_succ_sq_le_linear (n : ℕ) : (n.size + 1) ^ 2 ≤ 8 * (n + 1) := by
  have h1 : (n.size + 1) ^ 2 ≤ 4 * 2 ^ n.size := by
    induction n.size with
    | zero => decide
    | succ k ih =>
      rcases k with _ | k
      · decide
      · have := Nat.lt_two_pow_self (n := k + 1)
        have : (k + 1 + 1 + 1) ^ 2 = (k + 1 + 1) ^ 2 + 2 * k + 5 := by ring
        rw [pow_succ 2 (k + 1)]; omega
  have h2 : 2 ^ n.size ≤ 2 * (n + 1) := by
    simpa only [length_encNat_eq_size] using two_pow_length_encNat_le n
  omega

/-- Squaring `a ≤ D * (size n + 1)` yields `a² ≤ 8 * D² * (n + 1)`. -/
theorem sq_le_eight_mul_of_le_mul_size_succ {a D n : ℕ}
    (h : a ≤ D * (n.size + 1)) : a ^ 2 ≤ 8 * D ^ 2 * (n + 1) := by
  calc a ^ 2 ≤ (D * (n.size + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = D ^ 2 * (n.size + 1) ^ 2 := mul_pow _ _ _
    _ ≤ D ^ 2 * (8 * (n + 1)) := Nat.mul_le_mul_left _ (size_succ_sq_le_linear n)
    _ = 8 * D ^ 2 * (n + 1) := by ring

/-- Binary length of `A * (n + 1) ^ d + A` is linear in `n.size + 1`. -/
theorem size_mul_pow_add_le (A d n : ℕ) :
    (A * (n + 1) ^ d + A).size + 1 ≤ (2 * A + d + 2) * (n.size + 1) := by
  have h1 : (n + 1).size ≤ n.size + 1 :=
    Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self n; omega)
  have h2 : ((n + 1) ^ d).size ≤ d * (n + 1).size + 1 := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (Nat.size_le.mpr (by
        rw [pow_mul']; exact Nat.pow_lt_pow_left (Nat.lt_size_self _) hd.ne')).trans
        (Nat.le_succ _)
  have h3 : (A * (n + 1) ^ d + A).size ≤ ((n + 1) ^ d).size + A + A := by
    have ha : A * (n + 1) ^ d + 1 ≤ 2 ^ ((n + 1) ^ d).size * 2 ^ A := by
      rw [mul_comm (2 ^ _)]
      exact Nat.mul_lt_mul'' Nat.lt_two_pow_self (Nat.lt_size_self _)
    have hb := Nat.mul_le_mul ha (show A + 1 ≤ 2 ^ A from Nat.lt_two_pow_self)
    have hc : (A * (n + 1) ^ d + 1) * (A + 1) =
        A * (n + 1) ^ d * A + A * (n + 1) ^ d + A + 1 := by ring
    rw [Nat.size_le, pow_add, pow_add]; omega
  have hd1 := Nat.mul_le_mul_left d h1
  have hA1 := Nat.le_mul_of_pos_right (2 * A + 2) (by omega : 0 < n.size + 1)
  have hr : (2 * A + d + 2) * (n.size + 1) = d * (n.size + 1) + (2 * A + 2) * (n.size + 1) := by
    ring
  omega

/-- `(x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m)`. -/
theorem add_pow_le_two_pow_mul (x y m : ℕ) : (x + y) ^ m ≤ 2 ^ m * (x ^ m + y ^ m) := by
  rcases le_total x y with hxy | hyx
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * y) m).trans_eq (mul_pow 2 y m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact ((Nat.pow_le_pow_left (by omega : x + y ≤ 2 * x) m).trans_eq (mul_pow 2 x m)).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

/-- If `x ^ m ≤ C * B ^ m` for `m > 0`, then `x ≤ (C + 1) * B`. -/
theorem le_of_pow_le_mul_pow {x B C m : ℕ} (hm : 0 < m) (h : x ^ m ≤ C * B ^ m) :
    x ≤ (C + 1) * B :=
  (Nat.pow_le_pow_iff_left hm.ne').mp <|
    (h.trans (Nat.mul_le_mul_right _ ((Nat.le_succ C).trans (Nat.le_self_pow hm.ne' _)))).trans_eq
      (mul_pow _ _ _).symm

/-! ### Virtual-padding speedup from `NTIME(n) ⊆ TISP(t, s)` -/

/-- **Virtual-padding time–space speedup:** if `NTIME(n) ⊆ TISP(t, s)` with
`t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` (`q > 0`), then for any `k ≥ 1` and
`a` with `k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a`,
`NTIME((n + 1) ^ k) ⊆ Σ₂TIME((n + 1) ^ a)`. -/
theorem NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP
    {t s : ℕ → ℕ} {p r q k a C : ℕ}
    (hN : NTIME encBits id ⊆ TISP encBits t s)
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hq : 0 < q) (hk : 1 ≤ k)
    (ha : k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a) :
    NTIME encBits (fun n => (n + 1) ^ k) ⊆ SigmaTwoTIME encBits (fun n => (n + 1) ^ a) := by
  intro A hA
  obtain ⟨V, c, hV, hc⟩ := exists_verifier_of_mem_NTIME hA
  let BA : Set (List Bool) := {x | ∃ w : List Bool, w.length = x.length ∧ V (undelimit x, w) = true}
  have hBA_NTIME : BA ∈ NTIME encBits id := by
    have hV' := hV.comp_linear ((ComputableInO.undelimit' (ComputableInO.fst encBits encBits)).prod
      (ComputableInO.snd encBits encBits))
    exact setOf_exists_mem_NTIME (t := id) (C := 10) ComputableInO.lengthUnary hV' fun x w hw => by
      have := length_undelimit_le x
      simp only [id_eq, length_encProd, encBits_apply] at hw ⊢
      omega
  obtain ⟨cM, ⟨numTapes, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp (hN hBA_NTIME)
  let padLen (y : List Bool) : ℕ := c * (y.length + 1) ^ k + c
  let ι (y : List Bool) : List Bool := delimit y ++ List.replicate (padLen y) false
  have hιLen (y : List Bool) : (ι y).length = (delimit y).length + padLen y := by
    simp only [ι, List.length_append, List.length_replicate]
  have hmem_iff (y : List Bool) : ι y ∈ BA ↔ y ∈ A := by
    simp only [BA, Set.mem_ofPred_eq, ι, undelimit_delimit_append]
    exact (hc y _ (by
      simp only [encBits_apply, List.length_append, List.length_replicate, padLen]; omega)).symm
  have hind (y : List Bool) : indicator BA (ι y) = indicator A y := by
    by_cases hy : y ∈ A <;> simp [indicator, hy, hmem_iff y]
  rw [show A = {y | indicator A y = true} from Set.ext (indicator_eq_iff.mp rfl)]
  let Kι : ℕ := 2 * c + 3
  have hι_le (y : List Bool) : (ι y).length + 1 ≤ Kι * (y.length + 1) ^ k := by
    rw [hιLen, length_delimit]
    have h1 : y.length + 1 ≤ (y.length + 1) ^ k := Nat.le_self_pow (by omega) _
    have h2 := Nat.mul_le_mul_left c (Nat.one_le_pow k (y.length + 1) (Nat.succ_pos _))
    dsimp only [padLen, Kι]
    rw [Nat.add_mul, Nat.two_mul c, Nat.add_mul]
    linarith
  let P (y : List Bool) : VPadParam :=
    ((delimit y).map eBit, ((delimit y).length, (delimit y).length + padLen y))
  let D_sz : ℕ := 2 * Kι + k + 2
  have hι_sz (y : List Bool) : ((ι y).length + 1).size + 1 ≤ D_sz * (y.length.size + 1) :=
    (Nat.add_le_add_right
      (Nat.size_le_size ((hι_le y).trans (Nat.le_add_right _ _))) 1).trans
      (size_mul_pow_add_le Kι k y.length)
  have hP_len (y : List Bool) :
      (encVPadParam (P y)).length ≤ (16 + 32 * D_sz) * (y.length + 1) := by
    have h1 := length_encList_map_eBit_le (delimit y)
    have h2 : (encNat (delimit y).length).length ≤ (delimit y).length := by
      rw [length_encNat_eq_size]; exact Nat.size_le_self _
    have h3 : (encNat ((delimit y).length + padLen y)).length ≤ D_sz * (8 * (y.length + 1)) := by
      rw [length_encNat_eq_size]
      exact ((Nat.size_le_size (by rw [← hιLen]; omega)).trans
        ((Nat.le_succ _).trans (hι_sz y))).trans
        (Nat.mul_le_mul_left D_sz ((Nat.le_self_pow two_ne_zero _).trans
          (size_succ_sq_le_linear _)))
    have hfr := length_delimit y
    simp only [encVPadParam, P, length_encProd]
    rw [Nat.add_mul, show 32 * D_sz * (y.length + 1) = 4 * (D_sz * (8 * (y.length + 1))) by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm 4 D_sz 8]]
    linarith
  let KL : ℕ := 48 * D_sz ^ 2 + 160 * D_sz + 80
  let L (y : List Bool) : ℕ := KL * (y.length + 1) ^ 2
  have hL_bound (y : List Bool) (pos : ℕ) (hpos : pos ≤ (ι y).length + 1) :
      (((encList encUnary (P y).1).length + 1) * ((encNat pos).length + 1) ^ 2 +
        (encProd encVPadParam encNat (P y, pos)).length) +
        (encProd encVPadParam encNat (P y, pos)).length ≤ L y := by
    have h1 := length_encList_map_eBit_le (delimit y)
    rw [length_delimit] at h1
    have h2 : (encNat pos).length + 1 ≤ D_sz * (y.length.size + 1) := by
      rw [length_encNat_eq_size]
      exact (Nat.add_le_add_right (Nat.size_le_size hpos) 1).trans (hι_sz y)
    have hprod : ((encList encUnary (P y).1).length + 1) * ((encNat pos).length + 1) ^ 2 ≤
        48 * D_sz ^ 2 * (y.length + 1) ^ 2 :=
      (Nat.mul_le_mul (show (encList encUnary (P y).1).length + 1 ≤ 6 * (y.length + 1) by
          dsimp only [P]; linarith)
        (sq_le_eight_mul_of_le_mul_size_succ h2)).trans_eq (by ring)
    have hpos_lin : (encNat pos).length ≤ 8 * D_sz * (y.length + 1) :=
      ((Nat.le_succ _).trans (h2.trans (Nat.mul_le_mul_left D_sz
        ((Nat.le_self_pow two_ne_zero _).trans (size_succ_sq_le_linear _))))).trans_eq
        (by rw [← Nat.mul_assoc, Nat.mul_comm D_sz 8])
    have hPl := hP_len y
    have hlin_sq : 4 * (encVPadParam (P y)).length + 2 + 2 * (encNat pos).length ≤
        (160 * D_sz + 80) * (y.length + 1) ^ 2 := by
      have hlin : 4 * (encVPadParam (P y)).length + 2 + 2 * (encNat pos).length ≤
          (160 * D_sz + 80) * (y.length + 1) := by
        linarith [Nat.zero_le (D_sz * (y.length + 1)),
          show (160 * D_sz + 80) * (y.length + 1) =
            4 * ((16 + 32 * D_sz) * (y.length + 1)) + 2 * (8 * D_sz * (y.length + 1)) +
              16 * (D_sz * (y.length + 1)) + 16 * (y.length + 1) by ring]
      exact hlin.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
    rw [length_encProd]
    have hKL : L y = 48 * D_sz ^ 2 * (y.length + 1) ^ 2 + (160 * D_sz + 80) * (y.length + 1) ^ 2 :=
      by dsimp only [L, KL]; ring
    linarith
  refine mem_SigmaTwoTIME_of_virtualRun (ι := ι) (g := indicator A) (M := M)
    (T := fun y => cM * (t (ι y).length + 1)) (S := fun y => cM * (s (ι y).length + 1))
    (fun y => by rw [← hind y]; exact hM (ι y)) (vPadParam_inO c k) vPadLook_inO
    (fun y pos _ => vPadLook_eq_inputSymbol y (padLen y) pos)
    (L := L) hL_bound ?_
  suffices ∀ (mF pF : List Bool → ℕ) (K₁ D₁ K₂ : ℕ),
      (∀ y, mF y + 1 ≤ K₁ * (y.length + 1) ^ k) →
      (∀ y, (mF y + 1).size + 1 ≤ D₁ * (y.length.size + 1)) →
      (∀ y, pF y ≤ (16 + 32 * D₁) * (y.length + 1)) →
      ∃ K, ∀ y : List Bool,
        (Nat.sqrt (cM * (t (mF y) + 1)) + 1) *
          (cM * (s (mF y) + 1) + pF y + K₂ * (y.length + 1) ^ 2 +
            ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2) ≤
          K * ((encBits y).length + 1) ^ a + K from
    this (fun y => (ι y).length) (fun y => (encVPadParam (P y)).length)
      Kι D_sz KL hι_le hι_sz hP_len
  intro mF pF K₁ D₁ K₂ hm_le hm_sz hp_len
  clear V c hV hc BA hBA_NTIME numTapes State hfin M hM padLen ι hιLen hmem_iff hind
    Kι hι_le P D_sz hι_sz hP_len KL L hL_bound
  have ht_le (m : ℕ) : t m ≤ (C + 1) * (m + 1) ^ p :=
    le_of_pow_le_mul_pow hq ((ht m).trans (Nat.mul_le_mul_left C (Nat.le_self_pow hq.ne' _)))
  obtain ⟨M_T, hT_crude⟩ : ∃ M_T, ∀ y : List Bool,
      cM * (t (mF y) + 1) ≤ M_T * (y.length + 1) ^ (k * p) := by
    refine ⟨cM * ((C + 1) * K₁ ^ p + 1), fun y => ?_⟩
    have h1 : t (mF y) ≤ (C + 1) * K₁ ^ p * (y.length + 1) ^ (k * p) := by
      calc t (mF y) ≤ (C + 1) * (mF y + 1) ^ p := ht_le _
        _ ≤ (C + 1) * (K₁ * (y.length + 1) ^ k) ^ p :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm_le y) p)
        _ = (C + 1) * K₁ ^ p * (y.length + 1) ^ (k * p) := by rw [mul_pow, ← pow_mul]; ring
    have hm1 := Nat.mul_le_mul_left cM h1
    have hm2 := Nat.mul_le_mul_left cM (Nat.one_le_pow (k * p) (y.length + 1) (Nat.succ_pos _))
    have hr : cM * ((C + 1) * K₁ ^ p + 1) * (y.length + 1) ^ (k * p) =
        cM * ((C + 1) * K₁ ^ p * (y.length + 1) ^ (k * p)) + cM * (y.length + 1) ^ (k * p) := by
      ring
    rw [mul_add, mul_one]; omega
  obtain ⟨K_other, hother⟩ : ∃ K_other, ∀ y : List Bool,
      pF y + K₂ * (y.length + 1) ^ 2 + ((mF y).size + 1) ^ 2 +
        ((cM * (t (mF y) + 1)).size + 1) ^ 2 ≤ K_other * (y.length + 1) ^ 2 := by
    let D_T : ℕ := 2 * M_T + k * p + 2
    refine ⟨(16 + 32 * D₁) + K₂ + 8 * D₁ ^ 2 + 8 * D_T ^ 2, fun y => ?_⟩
    have hT_sz_sq : ((cM * (t (mF y) + 1)).size + 1) ^ 2 ≤ 8 * D_T ^ 2 * (y.length + 1) :=
      sq_le_eight_mul_of_le_mul_size_succ <|
        (Nat.add_le_add_right (Nat.size_le_size ((hT_crude y).trans (Nat.le_add_right _ _)))
          1).trans (size_mul_pow_add_le M_T (k * p) y.length)
    have hm_sq : ((mF y).size + 1) ^ 2 ≤ 8 * D₁ ^ 2 * (y.length + 1) :=
      sq_le_eight_mul_of_le_mul_size_succ <|
        (Nat.add_le_add_right (Nat.size_le_size (Nat.le_succ _)) 1).trans (hm_sz y)
    have hPl := hp_len y
    have hl : pF y + ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2 ≤
        ((16 + 32 * D₁) + 8 * D₁ ^ 2 + 8 * D_T ^ 2) * (y.length + 1) := by
      have hr : ((16 + 32 * D₁) + 8 * D₁ ^ 2 + 8 * D_T ^ 2) * (y.length + 1) =
          (16 + 32 * D₁) * (y.length + 1) + 8 * D₁ ^ 2 * (y.length + 1) +
            8 * D_T ^ 2 * (y.length + 1) := by ring
      omega
    have hsum1 := hl.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero _))
    have hr : ((16 + 32 * D₁) + K₂ + 8 * D₁ ^ 2 + 8 * D_T ^ 2) * (y.length + 1) ^ 2 =
        ((16 + 32 * D₁) + 8 * D₁ ^ 2 + 8 * D_T ^ 2) * (y.length + 1) ^ 2 +
          K₂ * (y.length + 1) ^ 2 := by ring
    omega
  have hpow_of {f : ℕ → ℕ} {e : ℕ} (hf : ∀ m, f m ^ q ≤ C * (m + 1) ^ e) (y : List Bool) :
      f (mF y) ^ q ≤ C * K₁ ^ e * (y.length + 1) ^ (k * e) := by
    calc f (mF y) ^ q ≤ C * (mF y + 1) ^ e := hf _
      _ ≤ C * (K₁ * (y.length + 1) ^ k) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hm_le y) e)
      _ = C * K₁ ^ e * (y.length + 1) ^ (k * e) := by rw [mul_pow, ← pow_mul]; ring
  obtain ⟨CT, hsqrt_pow⟩ : ∃ CT, ∀ y : List Bool,
      (Nat.sqrt (cM * (t (mF y) + 1)) + 1) ^ (2 * q) ≤ CT * (y.length + 1) ^ (k * p) := by
    refine ⟨(8 * cM + 4) ^ q * (C * K₁ ^ p + 1), fun y => ?_⟩
    set X := cM * (t (mF y) + 1)
    have hlin : (X.sqrt + 1) ^ 2 ≤ (4 * cM + 2) * (t (mF y) + 1) := by
      have hle := Nat.sqrt_le X
      have hself := Nat.sqrt_le_self X
      have hsq : (X.sqrt + 1) ^ 2 = X.sqrt * X.sqrt + 2 * X.sqrt + 1 := by ring
      have hr : (4 * cM + 2) * (t (mF y) + 1) = 4 * X + 2 * (t (mF y) + 1) := by
        dsimp only [X]; ring
      omega
    have hpow_t := hpow_of ht y
    have h1le : 1 ≤ (y.length + 1) ^ (k * p) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc (X.sqrt + 1) ^ (2 * q)
        = ((X.sqrt + 1) ^ 2) ^ q := pow_mul _ 2 q
      _ ≤ ((4 * cM + 2) * (t (mF y) + 1)) ^ q := Nat.pow_le_pow_left hlin q
      _ ≤ (4 * cM + 2) ^ q * (2 ^ q * (t (mF y) ^ q + 1 ^ q)) := by
          rw [mul_pow]; exact Nat.mul_le_mul_left _ (add_pow_le_two_pow_mul _ 1 q)
      _ = (8 * cM + 4) ^ q * (t (mF y) ^ q + 1) := by
          rw [one_pow, ← mul_assoc, ← mul_pow]; ring
      _ ≤ (8 * cM + 4) ^ q * ((C * K₁ ^ p + 1) * (y.length + 1) ^ (k * p)) :=
          Nat.mul_le_mul_left _ (by rw [add_one_mul]; omega)
      _ = ((8 * cM + 4) ^ q * (C * K₁ ^ p + 1)) * (y.length + 1) ^ (k * p) := by ring
  obtain ⟨CS, hS_pow⟩ : ∃ CS, ∀ y : List Bool,
      (cM * (s (mF y) + 1)) ^ (2 * q) ≤ CS * (y.length + 1) ^ (2 * (k * r)) := by
    refine ⟨(2 * cM) ^ (2 * q) * (C * K₁ ^ r + 1) ^ 2, fun y => ?_⟩
    have hpow_s := hpow_of hs y
    have h1le : 1 ≤ (y.length + 1) ^ (k * r) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hsq1 : (s (mF y) + 1) ^ q ≤ 2 ^ q * ((C * K₁ ^ r + 1) * (y.length + 1) ^ (k * r)) :=
      (add_pow_le_two_pow_mul _ 1 q).trans
        (Nat.mul_le_mul_left _ (by rw [one_pow, add_one_mul]; omega))
    calc (cM * (s (mF y) + 1)) ^ (2 * q)
        = cM ^ (2 * q) * ((s (mF y) + 1) ^ q) ^ 2 := by
          rw [mul_pow, Nat.mul_comm 2 q, pow_mul, pow_mul, ← pow_mul]
      _ ≤ cM ^ (2 * q) * (2 ^ q * ((C * K₁ ^ r + 1) * (y.length + 1) ^ (k * r))) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq1 2)
      _ = ((2 * cM) ^ (2 * q) * (C * K₁ ^ r + 1) ^ 2) * (y.length + 1) ^ (2 * (k * r)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_pow]; ring
  obtain ⟨KW, hW_pow⟩ : ∃ KW, ∀ y : List Bool,
      (cM * (s (mF y) + 1) + (pF y + K₂ * (y.length + 1) ^ 2 +
          ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2)) ^ (2 * q) ≤
        KW * (y.length + 1) ^ (2 * max (k * r) (2 * q)) := by
    refine ⟨2 ^ (2 * q) * (CS + K_other ^ (2 * q)), fun y => ?_⟩
    have hO_pow : (pF y + K₂ * (y.length + 1) ^ 2 + ((mF y).size + 1) ^ 2 +
        ((cM * (t (mF y) + 1)).size + 1) ^ 2) ^ (2 * q) ≤
        K_other ^ (2 * q) * (y.length + 1) ^ (2 * (2 * q)) := by
      calc _ ≤ (K_other * (y.length + 1) ^ 2) ^ (2 * q) := Nat.pow_le_pow_left (hother y) _
        _ = K_other ^ (2 * q) * (y.length + 1) ^ (2 * (2 * q)) := by rw [mul_pow, ← pow_mul]
    have hpow1 := Nat.pow_le_pow_right (Nat.succ_pos y.length)
      (Nat.mul_le_mul_left 2 (le_max_left (k * r) (2 * q)))
    have hpow2 := Nat.pow_le_pow_right (Nat.succ_pos y.length)
      (Nat.mul_le_mul_left 2 (le_max_right (k * r) (2 * q)))
    calc _ ≤ 2 ^ (2 * q) * ((cM * (s (mF y) + 1)) ^ (2 * q) +
            (pF y + K₂ * (y.length + 1) ^ 2 + ((mF y).size + 1) ^ 2 +
              ((cM * (t (mF y) + 1)).size + 1) ^ 2) ^ (2 * q)) :=
          add_pow_le_two_pow_mul _ _ (2 * q)
      _ ≤ 2 ^ (2 * q) * (CS * (y.length + 1) ^ (2 * max (k * r) (2 * q)) +
            K_other ^ (2 * q) * (y.length + 1) ^ (2 * max (k * r) (2 * q))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add
            ((hS_pow y).trans (Nat.mul_le_mul_left _ hpow1))
            (hO_pow.trans (Nat.mul_le_mul_left _ hpow2)))
      _ = (2 ^ (2 * q) * (CS + K_other ^ (2 * q))) *
            (y.length + 1) ^ (2 * max (k * r) (2 * q)) := by rw [← Nat.add_mul, ← Nat.mul_assoc]
  refine ⟨CT * KW + 1, fun y => ?_⟩
  have hprod_pow :
      ((Nat.sqrt (cM * (t (mF y) + 1)) + 1) *
          (cM * (s (mF y) + 1) + pF y + K₂ * (y.length + 1) ^ 2 +
            ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2)) ^ (2 * q) ≤
        (CT * KW) * ((y.length + 1) ^ a) ^ (2 * q) := by
    rw [show cM * (s (mF y) + 1) + pF y + K₂ * (y.length + 1) ^ 2 +
        ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2 =
      cM * (s (mF y) + 1) + (pF y + K₂ * (y.length + 1) ^ 2 +
        ((mF y).size + 1) ^ 2 + ((cM * (t (mF y) + 1)).size + 1) ^ 2) by omega,
      mul_pow]
    calc _ ≤ (CT * (y.length + 1) ^ (k * p)) *
            (KW * (y.length + 1) ^ (2 * max (k * r) (2 * q))) :=
          Nat.mul_le_mul (hsqrt_pow y) (hW_pow y)
      _ = (CT * KW) * (y.length + 1) ^ (k * p + 2 * max (k * r) (2 * q)) := by
          rw [Nat.mul_mul_mul_comm, ← pow_add]
      _ ≤ (CT * KW) * (y.length + 1) ^ (2 * q * a) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) ha)
      _ = (CT * KW) * ((y.length + 1) ^ a) ^ (2 * q) := by rw [← pow_mul, Nat.mul_comm (2 * q) a]
  simp only [encBits_apply]
  exact (le_of_pow_le_mul_pow (by omega : 0 < 2 * q) hprod_pow).trans (Nat.le_add_right _ _)

/-! ### Master polynomial time–space lower bound for `NTIME(n)` -/

/-- **Master polynomial `MultiTapeTM` time–space lower bound for `NTIME(n)`**
(sequential single-head read-only `MultiTapeTM` specialization after [Fortnow2000],
[LiptonViglas1999], and [AroraBarak09], §5.4, which work on random-access machines; see module
doc for the sequential `MultiTapeTM` vs. random-access scope caveat):
if `t(m) ^ q ≤ C * (m + 1) ^ p` and `s(m) ^ q ≤ C * (m + 1) ^ r` (`q > 0`) satisfy
`p + 2 * r < 2 * q` and `p * (p + 2 * r) < 2 * q ^ 2`, then
`NTIME encBits id ⊄ TISP encBits t s`. -/
theorem NTIME_id_not_subset_TISP_of_mul_add_lt {t s : ℕ → ℕ} {p r q C : ℕ}
    (ht : ∀ m, t m ^ q ≤ C * (m + 1) ^ p)
    (hs : ∀ m, s m ^ q ≤ C * (m + 1) ^ r)
    (hq : 0 < q) (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    ¬ NTIME encBits id ⊆ TISP encBits t s := by
  intro hN
  let M : ℕ := 2 * (p + q) + 4
  let k : ℕ := 2 * q * M
  let a : ℕ := M * p + max (2 * M * r) 2
  let b : ℕ := max a ((a * p + q - 1) / q)
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by dsimp only [M]; omega)
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have hap : a * p ≤ b * q := by
    have hmod := Nat.div_add_mod (a * p + q - 1) q
    have hlt := Nat.mod_lt (a * p + q - 1) hq
    rw [Nat.mul_comm] at hmod
    exact (by omega : a * p ≤ ((a * p + q - 1) / q) * q).trans
      (Nat.mul_le_mul_right q (le_max_right _ _))
  have ha_and_bk : k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a ∧ b < k := by
    have hpp : p * p ≤ p * (p + 2 * r) := Nat.mul_le_mul_left p (by omega)
    suffices h : k * p + 2 * max (k * r) (2 * q) ≤ 2 * q * a ∧ a < k ∧ a * p + q ≤ k * q by
      exact ⟨h.1, max_lt h.2.1 ((Nat.div_lt_iff_lt_mul hq).mpr (by omega))⟩
    obtain ⟨m, hm_eq, hm_val⟩ : ∃ m, M = m ∧ m = 2 * (p + q) + 4 := ⟨M, rfl, rfl⟩
    dsimp only [k, a]
    rw [hm_eq]
    have hq2 (x : ℕ) : x * (2 * q ^ 2) = 2 * q * x * q := by ring
    rcases le_total (2 * m * r) 2 with hle | hle
    · have hkr : 2 * q * m * r ≤ 2 * q := by
        linarith [Nat.mul_le_mul_left q hle, show q * (2 * m * r) = 2 * q * m * r by ring]
      rw [max_eq_right hle, max_eq_right hkr]
      have h1 := Nat.mul_le_mul_left m (show p + 1 ≤ 2 * q by omega)
      have h2 := Nat.mul_le_mul_left m (show p * p + 1 ≤ 2 * q ^ 2 by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1 h2
      exact ⟨le_of_eq (by ring), by linarith [Nat.mul_comm m (2 * q)],
        by linarith [hq2 m, show (m * p + 2) * p + q = m * (p * p) + 2 * p + q by ring]⟩
    · have hkr : 2 * q ≤ 2 * q * m * r := by
        linarith [Nat.mul_le_mul_left q hle, show q * (2 * m * r) = 2 * q * m * r by ring]
      rw [max_eq_left hle, max_eq_left hkr]
      have h1 := Nat.mul_le_mul_left m (show (p + 2 * r) + 1 ≤ 2 * q by omega)
      have h2 := Nat.mul_le_mul_left m (show p * (p + 2 * r) + 1 ≤ 2 * q ^ 2 by omega)
      rw [Nat.mul_add, Nat.mul_one] at h1 h2
      exact ⟨le_of_eq (by ring),
        by linarith [Nat.mul_comm m (2 * q), show m * (p + 2 * r) = m * p + 2 * m * r by ring],
        by linarith [hq2 m,
          show (m * p + 2 * m * r) * p + q = m * (p * (p + 2 * r)) + q by ring]⟩
  exact (NTIME_succ_pow_ssubset_NTIME_succ_pow (by omega) ha_and_bk.2).2 <|
    (NTIME_succ_pow_subset_SigmaTwoTIME_of_NTIME_id_subset_TISP hN ht hs hq hk1 ha_and_bk.1).trans
      (SigmaTwoTIME_succ_pow_subset_NTIME_succ_pow (hN.trans TISP_subset_DTIME) ht hq ha1
        (le_max_left _ _) hap)

/-! ### Real-exponent, Arora–Barak §5.4 (`n^{1.2}, n^{0.2}`), and Lipton–Viglas bounds -/

/-- For `α ≤ 0`, `⌊n ^ α⌋₊ ≤ 1` for every natural `n`. -/
theorem floor_rpow_le_one_of_nonpos {α : ℝ} (hα : α ≤ 0) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases eq_or_lt_of_le hα with rfl | hlt
    · simp
    · simp [Real.zero_rpow hlt.ne]
  · refine Nat.floor_le_of_le ?_
    simpa only [Nat.cast_one] using
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hα).trans_eq (Real.rpow_zero _)

/-- For `α ≥ 0` and `α * q ≤ p`, `⌊n ^ α⌋₊ ^ q ≤ (n + 1) ^ p`. -/
theorem floor_rpow_pow_le_succ_pow {α : ℝ} {p q : ℕ}
    (hα0 : 0 ≤ α) (hα : α * q ≤ p) (n : ℕ) :
    ⌊(n : ℝ) ^ α⌋₊ ^ q ≤ (n + 1) ^ p := by
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hfloor : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ α :=
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) α)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hα0)
  have hreal : ((⌊(n : ℝ) ^ α⌋₊ ^ q : ℕ) : ℝ) ≤ (((n + 1) ^ p : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_pow]
    calc (⌊(n : ℝ) ^ α⌋₊ : ℝ) ^ q
        ≤ (((n + 1 : ℕ) : ℝ) ^ α) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hfloor q
      _ = ((n + 1 : ℕ) : ℝ) ^ (α * (q : ℝ)) := by
          rw [← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ α) q, ← Real.rpow_mul (by positivity)]
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ p := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hn1 hα
  exact_mod_cast hreal

/-- Rational upper-approximation for `α + 2 * β < 2 ∧ α * (α + 2 * β) < 2`. -/
theorem exists_rat_of_mul_add_lt_two {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ∃ p r q : ℕ, 0 < q ∧ α * q ≤ p ∧ β * q ≤ r ∧ p + 2 * r < 2 * q ∧
      p * (p + 2 * r) < 2 * q ^ 2 := by
  let g1 : ℝ := 2 - (α + 2 * β)
  let g2 : ℝ := 2 - α * (α + 2 * β)
  let δ : ℝ := min (min (g1 / 4) 1) (g2 / (4 * α + 2 * β + 4))
  have hden : 0 < 4 * α + 2 * β + 4 := by linarith
  have hδ_pos : 0 < δ := lt_min (lt_min (div_pos (sub_pos.mpr hlin) (by norm_num)) one_pos)
    (div_pos (sub_pos.mpr hquad) hden)
  obtain ⟨q, hqR⟩ := exists_nat_gt (1 / δ)
  have hqR_pos : (0 : ℝ) < q := lt_trans (one_div_pos.mpr hδ_pos) hqR
  have hq_pos : 0 < q := by exact_mod_cast hqR_pos
  have h1_lt : 1 < δ * q := by
    have := (div_lt_iff₀ hδ_pos).mp hqR; linarith [mul_comm (q : ℝ) δ]
  let p : ℕ := ⌊α * q⌋₊ + 1
  let r : ℕ := ⌊β * q⌋₊ + 1
  have hp_ge : α * q ≤ p := mod_cast (Nat.lt_floor_add_one (α * q)).le
  have hr_ge : β * q ≤ r := mod_cast (Nat.lt_floor_add_one (β * q)).le
  have hp_div : (p : ℝ) / q ≤ α + δ := by
    rw [div_le_iff₀ hqR_pos]
    have hfl : (⌊α * q⌋₊ : ℝ) ≤ α * q := Nat.floor_le (by positivity)
    dsimp only [p]; push_cast; linarith
  have hr_div : (r : ℝ) / q ≤ β + δ := by
    rw [div_le_iff₀ hqR_pos]
    have hfl : (⌊β * q⌋₊ : ℝ) ≤ β * q := Nat.floor_le (by positivity)
    dsimp only [r]; push_cast; linarith
  have hδ1 : δ ≤ g1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ * (4 * α + 2 * β + 4) ≤ g2 := (le_div_iff₀ hden).mp (min_le_right _ _)
  have hlin_nat : p + 2 * r < 2 * q := by
    suffices ((p + 2 * r : ℕ) : ℝ) < ((2 * q : ℕ) : ℝ) from mod_cast this
    push_cast
    refine (div_lt_iff₀ hqR_pos).mp ?_
    rw [show ((p : ℝ) + 2 * (r : ℝ)) / q = (p : ℝ) / q + 2 * ((r : ℝ) / q) by ring]
    dsimp only [g1] at hδ1; linarith
  have hquad_nat : p * (p + 2 * r) < 2 * q ^ 2 := by
    suffices ((p * (p + 2 * r) : ℕ) : ℝ) < ((2 * q ^ 2 : ℕ) : ℝ) from mod_cast this
    push_cast
    have hmul : ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) < 2 := by
      have hbound : ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) ≤
          (α + δ) * (α + 2 * β + 3 * δ) :=
        mul_le_mul hp_div (by linarith) (by positivity) (by linarith)
      have hδ_sq : δ * δ ≤ δ := mul_le_of_le_one_left hδ_pos.le hδ_one
      have hexp : (α + δ) * (α + 2 * β + 3 * δ) =
          α * (α + 2 * β) + δ * (4 * α + 2 * β + 4) + 3 * (δ * δ) - 4 * δ := by ring
      dsimp only [g2] at hδ2; linarith
    have hrew : ((p : ℝ) * ((p : ℝ) + 2 * (r : ℝ))) / (q : ℝ) ^ 2 =
        ((p : ℝ) / q) * ((p : ℝ) / q + 2 * ((r : ℝ) / q)) := by field_simp
    exact (div_lt_iff₀ (by positivity : 0 < (q : ℝ) ^ 2)).mp (hrew.symm ▸ hmul)
  exact ⟨p, r, q, hq_pos, hp_ge, hr_ge, hlin_nat, hquad_nat⟩

/-- Small polynomial space exponent `δ > 0` placing `(√2 - ε, δ)` inside `α * (α + 2 * δ) < 2`. -/
theorem exists_delta_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) (hpos : 0 < Real.sqrt 2 - ε) :
    ∃ δ : ℝ, 0 < δ ∧ (Real.sqrt 2 - ε) + 2 * δ < 2 ∧
      (Real.sqrt 2 - ε) * ((Real.sqrt 2 - ε) + 2 * δ) < 2 := by
  set α : ℝ := Real.sqrt 2 - ε
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_lt_sqrt : α < Real.sqrt 2 := by dsimp only [α]; linarith
  have hα_lt2 : α < 2 := hα_lt_sqrt.trans hsqrt_lt2
  have hα_sq_lt2 : α ^ 2 < 2 := by rw [← hsq2]; exact sq_lt_sq' (by linarith) hα_lt_sqrt
  let δ : ℝ := min ((2 - α) / 4) ((2 - α ^ 2) / (4 * α))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have hδ1 : δ ≤ (2 - α) / 4 := min_le_left _ _
  have h2αδ : 2 * α * δ ≤ (2 - α ^ 2) / 2 := by
    have h := (le_div_iff₀ (by linarith : 0 < 4 * α)).mp (min_le_right _ _ : δ ≤ _)
    linarith
  have hexp : α * (α + 2 * δ) = α ^ 2 + 2 * α * δ := by ring
  exact ⟨δ, hδ, by linarith, by linarith⟩

/-- Polylogarithmic space `(⌊log₂ n⌋ + 1) ^ d` lies inside `⌊n ^ δ⌋₊` space for every `δ > 0`. -/
theorem TISP_polylog_subset_rpow {α : Type} {enc : α ↪ List Bool} {t : ℕ → ℕ}
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    TISP enc t (fun n => (Nat.log2 n + 1) ^ d) ⊆ TISP enc t (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    Nat.eventually_mul_log_add_pow_le_rpow (b := 2) one_lt_two 0 1 d one_pos hδ
  let C : ℕ := (Nat.log2 N₀ + 1) ^ d + 1
  have hC1 : 1 ≤ C := by dsimp only [C]; omega
  refine TISP_mono_of_le_mul_add (C := C)
    (fun n => (Nat.le_mul_of_pos_left _ hC1).trans (Nat.le_add_right _ _)) (fun n => ?_)
  by_cases hn : N₀ ≤ n
  · have hreal : (((Nat.log2 n + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
      have h := hN₀ n hn
      simp only [add_zero, one_mul] at h
      rw [Nat.log2_eq_log_two]; exact_mod_cast h
    exact (Nat.le_floor hreal).trans ((Nat.le_mul_of_pos_left _ hC1).trans (Nat.le_add_right _ _))
  · have hlog : Nat.log2 n ≤ Nat.log2 N₀ := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    have hpow := Nat.pow_le_pow_left (by omega : Nat.log2 n + 1 ≤ Nat.log2 N₀ + 1) d
    dsimp only [C]; omega

/-- For `α ≤ 0`, `NTIME encBits id ⊄ TISP encBits (fun n => ⌊(n : ℝ) ^ α⌋₊) s`. -/
private lemma NTIME_id_not_subset_TISP_rpow_of_nonpos {α : ℝ} (hα : α ≤ 0) (s : ℕ → ℕ) :
    ¬ NTIME encBits id ⊆ TISP encBits (fun n => ⌊(n : ℝ) ^ α⌋₊) s := fun hN =>
  NTIME_id_not_subset_TISP_of_mul_add_lt (p := 0) (r := 0) (q := 1) (C := 1)
    (fun _ => by simp) (fun _ => by simp) (by decide) (by decide) (by decide)
    ((hN.trans (TISP_subset_DTIME.trans (DTIME_mono (floor_rpow_le_one_of_nonpos hα)))).trans
      DTIME_subset_TISP)

/-- **Real-exponent `MultiTapeTM` time–space lower bound for `NTIME(n)`:** for `0 ≤ β`,
`α + 2 * β < 2`, and `α * (α + 2 * β) < 2`,
`NTIME encBits id ⊄ TISP encBits (⌊n ^ α⌋₊) (⌊n ^ β⌋₊)` on sequential single-head read-only binary
multi-tape Turing machines (see module doc for the `MultiTapeTM` vs. random-access
caveat). -/
theorem NTIME_id_not_subset_TISP_rpow {α β : ℝ} (hβ : 0 ≤ β)
    (hlin : α + 2 * β < 2) (hquad : α * (α + 2 * β) < 2) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) := by
  by_cases hα : α ≤ 0
  · exact NTIME_id_not_subset_TISP_rpow_of_nonpos hα _
  · push Not at hα
    obtain ⟨p, r, q, hq_pos, hp_ge, hr_ge, hlin_nat, hquad_nat⟩ :=
      exists_rat_of_mul_add_lt_two hα hβ hlin hquad
    exact NTIME_id_not_subset_TISP_of_mul_add_lt (p := p) (r := r) (q := q) (C := 1)
      (fun m => by simpa only [one_mul] using floor_rpow_pow_le_succ_pow hα.le hp_ge m)
      (fun m => by simpa only [one_mul] using floor_rpow_pow_le_succ_pow hβ hr_ge m)
      hq_pos hlin_nat hquad_nat

/-- **`MultiTapeTM` specialization of the Arora–Barak §5.4 / Fortnow (2000) lower bound:**
`NTIME(n) ⊄ TISP(n^{1.2}, n^{0.2})` on sequential single-head read-only binary multi-tape Turing
machines (after [AroraBarak09], §5.4; [Fortnow2000], which work on random-access machines; see
module doc for the sequential `MultiTapeTM` vs. random-access caveat). -/
theorem NTIME_id_not_subset_TISP_six_fifths :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (6 / 5 : ℝ)⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 5 : ℝ)⌋₊) :=
  NTIME_id_not_subset_TISP_rpow (by norm_num) (by norm_num) (by norm_num)

/-- **`MultiTapeTM` specialization of the Lipton–Viglas (1999) lower bound (polynomial space):**
for every `ε > 0`, some `δ > 0` satisfies `NTIME(n) ⊄ TISP(n^{√2 - ε}, n^δ)` on sequential
single-head read-only binary multi-tape Turing machines (after [LiptonViglas1999], which works on
random-access machines; see module doc for the sequential `MultiTapeTM` vs. random-access
caveat). -/
theorem NTIME_id_not_subset_TISP_sqrt_two_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ¬ NTIME encBits id ⊆
        TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊) (fun n => ⌊(n : ℝ) ^ δ⌋₊) := by
  by_cases hα : Real.sqrt 2 - ε ≤ 0
  · exact ⟨1 / 4, by norm_num, NTIME_id_not_subset_TISP_rpow_of_nonpos hα _⟩
  · push Not at hα
    obtain ⟨δ, hδ, hlin, hquad⟩ := exists_delta_sqrt_two_sub hε hα
    exact ⟨δ, hδ, NTIME_id_not_subset_TISP_rpow hδ.le hlin hquad⟩

/-- **`MultiTapeTM` specialization of the Lipton–Viglas (1999) lower bound (polylogarithmic
space):** for every `ε > 0` and `d : ℕ`, `NTIME(n) ⊄ TISP(n^{√2 - ε}, (⌊log₂ n⌋ + 1) ^ d)` on
sequential single-head read-only binary multi-tape Turing machines (after [LiptonViglas1999],
which works on random-access machines; see module doc for the sequential `MultiTapeTM`
vs. random-access caveat). -/
theorem NTIME_id_not_subset_TISP_sqrt_two_sub_polylog {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ¬ NTIME encBits id ⊆
      TISP encBits (fun n => ⌊(n : ℝ) ^ (Real.sqrt 2 - ε)⌋₊)
        (fun n => (Nat.log2 n + 1) ^ d) := by
  obtain ⟨δ, hδ, hnot⟩ := NTIME_id_not_subset_TISP_sqrt_two_sub hε
  exact fun hN => hnot (hN.trans (TISP_polylog_subset_rpow hδ d))

end Cslib.Complexity
