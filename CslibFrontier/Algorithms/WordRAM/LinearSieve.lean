/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import Mathlib.NumberTheory.PrimeCounting
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Tactic.Realize

/-!
# Linear sieve

`linearSieve n` computes the least prime factor of every number up to `n` and the list of the
primes up to `n`, in `O(n)` memory operations. For `i = 2, …, n` it reads `lpf[i]`; a zero means
that `i` is prime, and the program writes `lpf[i] = i` and appends `i` to the list. It then sets
`lpf[i * p] = p` for every listed prime `p ≤ min (lpf[i]) (n / i)`, in increasing order, stopping
at the first larger prime.

Each composite `c ≤ n` is written exactly once, by `i = c / minFac c` and `p = minFac c`: the pairs
`(i, p)` visited are in bijection with the composites up to `n` (`card_cofactor_eq`). Comparing
`p` with `n / i`, rather than `i * p` with `n`, forms the product `i * p` only when it is at most
`n`, so the specification asks only that the two output arrays be addressable at the word size.

Gries and Misra [GriesMisra1978] give a linear sieve that also yields the factorization of every
number up to `n`; Pritchard [Pritchard1987] surveys the family of linear sieves. This module uses
the least-prime-factor-array form; the statement and proof are original.

The cost in `linearSieve_spec` counts memory operations. The certificate `realizes_linearSieve`
charges no local work beyond them, so the compiled word-RAM program runs within a fixed constant
times `8 * n + 6` instructions.

## Main definitions

* `SieveResult`: the output record of the sieve, the least-prime-factor array, the prime array and
  the number of primes, with its five-word encoding.
* `linearSieve`: the `Memory.Prog` program.

## Main results

* `linearSieve_spec`: `Memory.FramedTriple` with cost `8 * n + 5`, no pre-existing cell modified,
  `lpf[c] = minFac c` for `2 ≤ c ≤ n` (and `0` below `2`), and the primes up to `n` listed in
  increasing order.
* `realizes_linearSieve`: `Realizes .exact` certificate with no local work beyond the memory
  charge.

## References

* [D. Gries and J. Misra, *A linear sieve algorithm for finding prime numbers*][GriesMisra1978]
* [P. Pritchard, *Linear prime-number sieves: a family tree*][Pritchard1987]
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearSieve

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Finset

/-! ## Least prime factors and cofactors -/

/-- Multiplying `i ≥ 2` by a prime `p ≤ minFac i` gives a number whose least prime factor is
`p`. -/
private theorem minFac_mul_of_le {i p : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (hle : p ≤ i.minFac) :
    (i * p).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p i)) ?_
  have hq := Nat.minFac_prime (show i * p ≠ 1 by nlinarith [hp.two_le])
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (i * p)) with h | h
  · exact hle.trans (Nat.minFac_le_of_dvd hq.two_le h)
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).ge

/-- The composites `c` with cofactor `c / minFac c = i` are exactly the products `i * p` with a
prime `p ≤ minFac i`. -/
private theorem cofactor_eq_iff {i c : ℕ} (hi : 2 ≤ i) :
    (2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i) ↔ ∃ p, p.Prime ∧ p ≤ i.minFac ∧ c = i * p := by
  constructor
  · rintro ⟨hc, -, hdiv⟩
    have hp := Nat.minFac_prime (show c ≠ 1 by omega)
    have hceq : c = i * c.minFac := by
      rw [← hdiv, Nat.div_mul_cancel (Nat.minFac_dvd c)]
    refine ⟨c.minFac, hp, ?_, hceq⟩
    exact Nat.minFac_le_of_dvd (Nat.minFac_prime (show i ≠ 1 by omega)).two_le
      (hceq ▸ (Nat.minFac_dvd i).mul_right _)
  · rintro ⟨p, hp, hle, rfl⟩
    refine ⟨by nlinarith [hp.two_le], Nat.not_prime_mul (by omega) hp.one_lt.ne', ?_⟩
    rw [minFac_mul_of_le hi hp hle, Nat.mul_div_cancel _ hp.pos]

/-- The composites up to `n` with cofactor `i` are as many as the primes up to
`min (minFac i) (n / i)`. -/
private theorem card_cofactor_eq {n i : ℕ} (hi : 2 ≤ i) :
    #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i} =
      Nat.count Nat.Prime (min i.minFac (n / i) + 1) := by
  rw [Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_nbij' (fun p => i * p) (fun c => c / i) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨hpm, hpp⟩ := hp
    have hle : p ≤ n / i := by omega
    refine ⟨?_, (cofactor_eq_iff hi).mpr ⟨p, hpp, by omega, rfl⟩⟩
    have := (Nat.le_div_iff_mul_le (by omega)).mp hle
    nlinarith
  · intro c hc
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨hcn, hcc⟩ := hc
    obtain ⟨p, hp, hle, rfl⟩ := (cofactor_eq_iff hi).mp hcc
    rw [Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨?_, hp⟩
    have : p ≤ n / i := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  · intro p _
    simp only
    rw [Nat.mul_div_cancel_left _ (by omega)]
  · intro c hc
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hc
    obtain ⟨p, hp, hle, rfl⟩ := (cofactor_eq_iff hi).mp hc.2
    simp only
    rw [Nat.mul_div_cancel_left _ (by omega)]

/-- The listed primes up to `m` are the first `count Prime (m + 1)`. -/
private theorem nth_le_iff {j m : ℕ} :
    Nat.nth Nat.Prime j ≤ m ↔ j < Nat.count Nat.Prime (m + 1) :=
  ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans Nat.lt_succ_iff).symm

private theorem exists_nth_iff {i m c : ℕ} :
    (∃ j < Nat.count Nat.Prime (m + 1), c = i * Nat.nth Nat.Prime j) ↔
      ∃ p, p.Prime ∧ p ≤ m ∧ c = i * p := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, Nat.prime_nth_prime j, nth_le_iff.mpr hj, rfl⟩
  · rintro ⟨p, hp, hpm, rfl⟩
    refine ⟨Nat.count Nat.Prime p, Nat.count_strict_mono hp (by omega), ?_⟩
    rw [Nat.nth_count hp]

/-- Composites up to `n` whose cofactor is at least `k`: they pay for the marking loops still to
come. -/
private def ahead (n k : ℕ) : ℕ := #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ k ≤ c / c.minFac}

private theorem ahead_eq (n k : ℕ) :
    ahead n k = ahead n (k + 1) +
      #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = k} := by
  unfold ahead
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext c
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases Nat.lt_or_eq_of_le h4 with h | h
      · exact Or.inl ⟨h1, h2, h3, h⟩
      · exact Or.inr ⟨h1, h2, h3, h.symm⟩
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · exact ⟨h1, h2, h3, by omega⟩
      · exact ⟨h1, h2, h3, by omega⟩
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    omega

private theorem ahead_le (n k : ℕ) : ahead n k ≤ n + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- `c` carries its least prime factor once the outer loop has reached `i`: it is a prime below
`i`, or a composite whose cofactor `c / minFac c` is below `i`. -/
private def Marked (i c : ℕ) : Prop := 2 ≤ c ∧ (c.Prime → c < i) ∧ c / c.minFac < i

private instance (i : ℕ) : DecidablePred (Marked i) :=
  fun c => inferInstanceAs (Decidable (2 ≤ c ∧ (c.Prime → c < i) ∧ c / c.minFac < i))

private theorem not_marked_two (c : ℕ) : ¬Marked 2 c := by
  rintro ⟨h2, hp, hdiv⟩
  by_cases hc : c.Prime
  · have := hp hc
    omega
  · have := Nat.minFac_le_div (by omega) hc
    have := (Nat.minFac_prime (show c ≠ 1 by omega)).two_le
    omega

private theorem marked_iff_of_lt {i c : ℕ} (h : c < i) : Marked i c ↔ 2 ≤ c :=
  ⟨fun hm => hm.1, fun h2 => ⟨h2, fun _ => h, (Nat.div_le_self _ _).trans_lt h⟩⟩

/-- Step `i` marks the prime `i` itself and the composites with cofactor `i`. -/
private theorem marked_succ {n i c : ℕ} (hi : 2 ≤ i) (hc : c ≤ n) :
    Marked (i + 1) c ↔ (Marked i c ∨ (c = i ∧ i.Prime)) ∨
      ∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p := by
  have hcof : (∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p) ↔
      2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i := by
    rw [cofactor_eq_iff hi]
    constructor
    · rintro ⟨p, hp, hle, rfl⟩
      exact ⟨p, hp, hle.trans (min_le_left _ _), rfl⟩
    · rintro ⟨p, hp, hle, rfl⟩
      refine ⟨p, hp, le_min hle ((Nat.le_div_iff_mul_le (by omega)).mpr ?_), rfl⟩
      rw [Nat.mul_comm]
      exact hc
  rw [hcof]
  unfold Marked
  by_cases hp : c.Prime
  · have h1 : c / c.minFac = 1 := by rw [hp.minFac_eq, Nat.div_self hp.pos]
    constructor
    · rintro ⟨h2, h3, -⟩
      have := h3 hp
      rcases Nat.lt_or_ge c i with h | h
      · exact Or.inl (Or.inl ⟨h2, fun _ => h, by omega⟩)
      · exact Or.inl (Or.inr ⟨by omega, (show c = i by omega) ▸ hp⟩)
    · rintro ((⟨h2, h3, -⟩ | ⟨rfl, -⟩) | ⟨-, hnp, -⟩)
      · exact ⟨h2, fun h => by have := h3 h; omega, by omega⟩
      · exact ⟨hi, fun _ => by omega, by omega⟩
      · exact absurd hp hnp
  · constructor
    · rintro ⟨h2, -, h4⟩
      rcases Nat.lt_or_ge (c / c.minFac) i with h | h
      · exact Or.inl (Or.inl ⟨h2, fun h' => absurd h' hp, h⟩)
      · exact Or.inr ⟨h2, hp, by omega⟩
    · rintro ((⟨h2, -, h4⟩ | ⟨rfl, hi'⟩) | ⟨h2, -, h4⟩)
      · exact ⟨h2, fun h' => absurd h' hp, by omega⟩
      · exact absurd hi' hp
      · exact ⟨h2, fun h' => absurd h' hp, by omega⟩

/-- Away from a newly listed prime `i`, the table before step `i` already has the form that
`ite_marked_succ` takes. -/
private theorem ite_marked_or {i c : ℕ} (h : ¬(c = i ∧ i.Prime)) :
    (if Marked i c then c.minFac else 0) =
      if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0 := by
  by_cases hM : Marked i c
  · rw [ite_eq_left hM, ite_eq_left (Or.inl hM)]
  · rw [ite_eq_right hM, ite_eq_right fun h' => h'.elim hM h]

/-- The `lpf` cell of `c` after step `i`, from its value before the marking loop: the loop writes
`minFac c` exactly at the composites with cofactor `i` (condition `E`). -/
private theorem ite_marked_succ {n i c : ℕ} (hi : 2 ≤ i) (hc : c ≤ n) {E : Prop} {_ : Decidable E}
    (hE : E ↔ ∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p) {v : ℕ}
    (hv : v = if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0) :
    (if E then c.minFac else v) = if Marked (i + 1) c then c.minFac else 0 := by
  have h := marked_succ (n := n) hi hc
  by_cases hE' : E
  · rw [ite_eq_left hE', ite_eq_left (h.mpr (Or.inr (hE.mp hE')))]
  · rw [ite_eq_right hE', hv]
    by_cases hM : Marked i c ∨ (c = i ∧ i.Prime)
    · rw [ite_eq_left hM, ite_eq_left (h.mpr (Or.inl hM))]
    · rw [ite_eq_right hM, ite_eq_right fun h' => (h.mp h').elim hM fun h'' => hE' (hE.mpr h'')]

/-! ## The program -/

/-- Mark `i * p` for the next listed prime `p`, if `p ≤ m`; otherwise stop by jumping to the
end of the list. The environment holds the two array bases, `i`, `m` and the list length. -/
private def markStep : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((lpf, primes, i, m, cnt), j) => do
    let p ← Memory.read (primes + j)
    if p ≤ m then do
      Memory.write (lpf + i * p) p
      pure (j + 1)
    else pure cnt

/-- Mark `i * p` for every listed prime `p ≤ m`, in increasing order. -/
private def markLoop : ℕ × ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (lpf, primes, i, m, cnt) =>
    boundedWhile (fun (_, _, _, _, c) j => j < c) markStep (lpf, primes, i, m, cnt) cnt 0

/-- One outer step at `i`: if `lpf[i] = 0`, record `i` as prime; then mark `i * p` for the listed
primes `p ≤ min (lpf[i]) (n / i)`. -/
private def sieveStep : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((n, lpf, primes), (i, cnt)) => do
    let l ← Memory.read (lpf + i)
    if l = 0 then do
      Memory.write (lpf + i) i
      Memory.write (primes + cnt) i
      let _ ← markLoop (lpf, primes, i, min i (n / i), cnt + 1)
      pure (i + 1, cnt + 1)
    else do
      let _ ← markLoop (lpf, primes, i, min l (n / i), cnt)
      pure (i + 1, cnt)

/-- The output of the linear sieve up to `n`. -/
structure SieveResult where
  /-- The least-prime-factor array of `n + 1` cells. -/
  lpf : Block
  /-- The prime array of `n + 1` cells, whose first `primeCount` cells list the primes up to `n`. -/
  primes : Block
  /-- The number `π n` of primes up to `n`. -/
  primeCount : ℕ

/-- Faithful five-word encoding of `SieveResult` as
`[lpf.base, lpf.length, primes.base, primes.length, primeCount]`. -/
word_enc_structure encSieveResult : SieveResult where
  lpf : blockWords,
  primes : blockWords,
  primeCount : wordWords

instance : WordEncoding SieveResult := ⟨5, encSieveResult⟩

/-- The linear sieve up to `n`. It allocates the least-prime-factor array `lpf` of `n + 1` zeroed
cells and the prime array of `n + 1` uninitialized cells, and returns both with the number `π n` of
primes up to `n`; only the first `π n` cells of the prime array are written. -/
def linearSieve (n : ℕ) : Memory.Prog SieveResult := do
  let lpf ← Memory.allocBlock (n + 1)
  let primes ← Memory.allocBlockDirty (n + 1)
  let r ← boundedWhile (fun d a => a.1 < d.1 + 1) sieveStep (n, lpf.base, primes.base) n (2, 0)
  pure ⟨lpf, primes, r.2⟩

/-! ## Realization -/

private def markStepSafe (w : ℕ) (p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let lpf := p.1.1
  let primes := p.1.2.1
  let i := p.1.2.2.1
  let m := p.1.2.2.2.1
  let j := p.2
  primes + j < s.frontier ∧ Fits w (j + 1) ∧
    (s.mem (primes + j) ≤ m → lpf + i * s.mem (primes + j) < s.frontier)

private theorem realizes_markStep :
    Realizes .exact markStep WordEncoding.encode WordEncoding.encode markStepSafe
      (fun _ _ => 0) := by
  realize
  all_goals
    dsimp only [markStepSafe] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hfront := hmem.frontier_fits
    first
    | exact h2
    | exact hfront.of_le h1.le
    | exact hfront.of_le (h3 (Nat.le_of_not_lt hc)).le

private def markLoopSafe (w : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  whileSafe (fun (_, _, _, _, c) j => j < c) markStep markStepSafe w e e.2.2.2.2 0 s

private theorem realizes_markLoop :
    Realizes .exact markLoop WordEncoding.encode WordEncoding.encode markLoopSafe
      (fun _ _ => 0) := by
  realize [realizes_markStep]
  intro _
  unfold markLoopSafe at h
  refine whileSafe_imp _ _ ?_ ?_ ?_ h
  · exact fun _ => Iff.rfl
  · exact fun _ => rfl
  · exact fun _ _ _ hs => hs

private def sieveStepSafe (w : ℕ) (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let n := p.1.1
  let lpf := p.1.2.1
  let primes := p.1.2.2
  let i := p.2.1
  let cnt := p.2.2
  lpf + i < s.frontier ∧ primes + cnt < s.frontier ∧ 0 < i ∧ Fits w (i + 1) ∧
    Fits w (cnt + 1) ∧
    (s.mem (lpf + i) = 0 → markLoopSafe w (lpf, primes, i, min i (n / i), cnt + 1)
      ⟨Function.update (Function.update s.mem (lpf + i) i) (primes + cnt) i, s.frontier⟩) ∧
    (s.mem (lpf + i) ≠ 0 →
      markLoopSafe w (lpf, primes, i, min (s.mem (lpf + i)) (n / i), cnt) s)

private theorem realizes_sieveStep :
    Realizes .exact sieveStep WordEncoding.encode WordEncoding.encode sieveStepSafe
      (fun _ _ => 0) := by
  realize [realizes_markLoop]
  all_goals
    dsimp only [sieveStepSafe] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    have hfront := hmem.frontier_fits
    first
    | exact h4
    | exact h5
    | exact Nat.ne_of_gt h3
    | exact hfront.of_le h1.le
    | exact hfront.of_le h2.le
    | exact h6 ‹_›
    | exact h7 ‹_›

/-! ## Specification -/

/-- One marking step costs at most two memory operations: it reads the `j`-th listed prime `p`
and, if `p ≤ m`, writes `p` at `i * p` and advances; otherwise it jumps to the end. -/
private theorem markStep_triple {w n lpf primes i m cnt j : ℕ} {S : Set ℕ} {u : Memory.State}
    (hwf : Memory.WellFormed w u) (hlay : lpf + (n + 1) ≤ primes)
    (hfr : primes + (n + 1) ≤ u.frontier) (hm : m ≤ n / i) (hcnt : cnt ≤ n + 1) (hj : j < cnt)
    (hpj : u.mem (primes + j) = Nat.nth Nat.Prime j)
    (hS : Set.Ico lpf (lpf + (n + 1)) ⊆ S) :
    markStepSafe w ((lpf, primes, i, m, cnt), j) u ∧
    Memory.FramedTriple w u (markStep ((lpf, primes, i, m, cnt), j)) 2 S fun j' u' =>
      if Nat.nth Nat.Prime j ≤ m then
        j' = j + 1 ∧ u' = ⟨Function.update u.mem (lpf + i * Nat.nth Nat.Prime j)
          (Nat.nth Nat.Prime j), u.frontier⟩
      else j' = cnt ∧ u' = u := by
  have hfit := hwf.frontier_fits
  have hip {p : ℕ} (hle : p ≤ m) : i * p ≤ n :=
    (Nat.mul_comm _ _).trans_le (Nat.mul_le_of_le_div i p n (hle.trans hm))
  refine ⟨?_, ?_⟩
  · dsimp only [markStepSafe]
    refine ⟨by omega, hfit.of_le (by omega), fun hle => ?_⟩
    have := hip hle
    omega
  · dsimp only [markStep]
    framed_triple
    all_goals rw [hpj] at *
    · have := hip ‹_›
      omega
    · have := hip ‹_›
      exact hS ⟨by omega, by omega⟩
    · rw [ite_eq_left ‹_›]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right ‹_›]
      exact ⟨rfl, rfl⟩

open Classical in
/-- Marking with the listed primes up to `m = min (minFac i) (n / i)` writes `minFac c` at every
`c = i * p` with `p ≤ m` prime, changes no other cell and costs at most `2 * (π m + 1)`. -/
private theorem markLoop_spec {w n lpf primes i cnt : ℕ} {S : Set ℕ} {t : Memory.State}
    (hwf : Memory.WellFormed w t) (hi : 2 ≤ i) (hin : i ≤ n)
    (hlay : lpf + (n + 1) ≤ primes) (hfr : primes + (n + 1) ≤ t.frontier)
    (hcnt : cnt = Nat.count Nat.Prime (i + 1))
    (hpr : ∀ j < cnt, t.mem (primes + j) = Nat.nth Nat.Prime j)
    (hS : Set.Ico lpf (lpf + (n + 1)) ⊆ S) :
    markLoopSafe w (lpf, primes, i, min i.minFac (n / i), cnt) t ∧
    Memory.FramedTriple w t (markLoop (lpf, primes, i, min i.minFac (n / i), cnt))
      (2 * (Nat.count Nat.Prime (min i.minFac (n / i) + 1) + 1)) S fun _ t' =>
        t'.frontier = t.frontier ∧ Memory.WellFormed w t' ∧
        (∀ a, (a < lpf ∨ lpf + (n + 1) ≤ a) → t'.mem a = t.mem a) ∧
        ∀ c ≤ n, t'.mem (lpf + c) =
          if ∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p then c.minFac
          else t.mem (lpf + c) := by
  set m := min i.minFac (n / i) with hm_def
  set P := Nat.count Nat.Prime (m + 1) with hP_def
  have hm_le : m ≤ n / i := min_le_right _ _
  have hm_mf : m ≤ i.minFac := min_le_left _ _
  have hmi : m ≤ i := hm_mf.trans (Nat.minFac_le (by omega))
  have hPc : P ≤ cnt := hcnt ▸ Nat.count_monotone _ (by omega)
  have hcn : cnt ≤ n + 1 := hcnt ▸ (Nat.count_le (p := Nat.Prime)).trans (by omega)
  let I : ℕ → Memory.State → Prop := fun j u =>
    (j ≤ P ∨ j = cnt) ∧ u.frontier = t.frontier ∧ Memory.WellFormed w u ∧
      (∀ a, (a < lpf ∨ lpf + (n + 1) ≤ a) → u.mem a = t.mem a) ∧
      ∀ c ≤ n, u.mem (lpf + c) =
        if ∃ j' < min j P, c = i * Nat.nth Nat.Prime j' then c.minFac else t.mem (lpf + c)
  have key := boundedWhile_potential_spec (fun ((_, _, _, _, c) : ℕ × ℕ × ℕ × ℕ × ℕ) j => j < c)
    markStep markStepSafe w (lpf, primes, i, m, cnt) 0 I (fun j _ => cnt - j)
    (fun j _ => 2 * (P + 1 - j)) S (fun j _ _ hr hg => by dsimp only at hg; omega)
    (fun j u hI hg => by
      dsimp only at hg
      obtain ⟨hjP, hufr, huwf, hout, hmarks⟩ := hI
      have hpj : u.mem (primes + j) = Nat.nth Nat.Prime j :=
        (hout _ (Or.inr (by omega))).trans (hpr j hg)
      obtain ⟨hsafe, hft⟩ := markStep_triple (S := S) (i := i) huwf hlay (by omega)
        hm_le hcn hg hpj hS
      obtain ⟨hv, hc, hmod, hq, hwf'⟩ := framedTriple_iff_realization.mp (hft.wellFormed huwf)
      refine ⟨hsafe, hv, ?_⟩
      dsimp only
      split_ifs at hq with hle <;> obtain ⟨hr, hs⟩ := hq <;> rw [hs] at hmod hwf' ⊢ <;> rw [hr]
      · have hjlt : j < P := nth_le_iff.mp hle
        refine ⟨by omega, hmod, ⟨by omega, hufr, hwf', fun a ha => ?_, fun c hc => ?_⟩, by omega⟩
        · have := (Nat.mul_comm i _).trans_le (Nat.mul_le_of_le_div i _ n (hle.trans hm_le))
          dsimp only
          rw [Function.update_of_ne (by omega)]
          exact hout a ha
        · dsimp only
          by_cases hcj : c = i * Nat.nth Nat.Prime j
          · subst hcj
            rw [Function.update_self, ite_eq_left ⟨j, by omega, rfl⟩,
              minFac_mul_of_le hi (Nat.prime_nth_prime j) (hle.trans hm_mf)]
          · rw [Function.update_of_ne (by omega), hmarks c hc]
            refine if_congr ⟨fun ⟨j', hj', h⟩ => ⟨j', by omega, h⟩, fun ⟨j', hj', h⟩ => ⟨j', ?_, h⟩⟩
              rfl rfl
            have : j' ≠ j := by rintro rfl; exact hcj h
            omega
      · have hjP' : j = P := by have := nth_le_iff.not.mp hle; omega
        refine ⟨by omega, hmod, ⟨Or.inr rfl, hufr, huwf, hout, fun c hc => ?_⟩, by omega⟩
        rw [hmarks c hc, show min cnt P = P by omega, show min j P = P by omega])
    cnt 0 t ⟨Or.inl (Nat.zero_le _), rfl, hwf, fun _ _ => rfl, fun c _ => by simp⟩ (by omega)
  obtain ⟨hsafe, hv, hstop, ⟨hjP, hfr', hwf', hout, hmarks⟩, hmod, hcost⟩ := key
  dsimp only at hstop hcost
  refine ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, ?_, hmod, hfr', hwf', hout, fun c hc => ?_⟩⟩
  · dsimp only [markLoop]
    omega
  · have hmin : ∀ r, ¬r < cnt → (r ≤ P ∨ r = cnt) → min r P = P := by omega
    rw [hmin _ hstop hjP] at hmarks
    refine (hmarks c hc).trans ?_
    exact if_congr exists_nth_iff rfl rfl

/-- The state before step `i`, with `cnt` primes listed: the primes below `i` are listed in order,
and `lpf` holds `minFac c` at the marked `c ≤ n` and `0` at the others. -/
private def SieveInv (w n lpf primes F i cnt : ℕ) (u : Memory.State) : Prop :=
  cnt = Nat.count Nat.Prime i ∧ u.frontier = F ∧ Memory.WellFormed w u ∧
    (∀ c ≤ n, u.mem (lpf + c) = if Marked i c then c.minFac else 0) ∧
    ∀ j < cnt, u.mem (primes + j) = Nat.nth Nat.Prime j

open Classical in
/-- The marking loop of step `i` completes the invariant at `i + 1`: it starts from a state `v`
whose `lpf` cells are marked as before step `i`, plus `i` itself if `i` is prime, and whose list
holds the primes up to `i`, and it marks the composites with cofactor `i`. -/
private theorem sieveInv_succ {w n lpf primes F i : ℕ} {v t : Memory.State}
    (hi : 2 ≤ i)
    (hv : ∀ c ≤ n, v.mem (lpf + c) = if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0)
    (hpv : ∀ j < Nat.count Nat.Prime (i + 1), v.mem (primes + j) = Nat.nth Nat.Prime j)
    (hpl : lpf + (n + 1) ≤ primes) (hfr : t.frontier = F) (hwf : Memory.WellFormed w t)
    (hout : ∀ a, (a < lpf ∨ lpf + (n + 1) ≤ a) → t.mem a = v.mem a)
    (hmarks : ∀ c ≤ n, t.mem (lpf + c) =
      if ∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p then c.minFac
      else v.mem (lpf + c)) :
    SieveInv w n lpf primes F (i + 1) (Nat.count Nat.Prime (i + 1)) t :=
  ⟨rfl, hfr, hwf, fun c hc => (hmarks c hc).trans (ite_marked_succ hi hc Iff.rfl (hv c hc)),
    fun j hj => (hout _ (Or.inr (by omega))).trans (hpv j hj)⟩

/-- Step `i ≤ n` lists `i` if it is prime, marks the composites with cofactor `i`, and costs at
most five memory operations plus two for each composite it marks. -/
private theorem sieveStep_spec {w n lpf primes F i cnt : ℕ} {u : Memory.State}
    (hlay : lpf + (n + 1) ≤ primes) (hF : primes + (n + 1) ≤ F)
    (hi : 2 ≤ i) (hin : i ≤ n) (hI : SieveInv w n lpf primes F i cnt u) :
    sieveStepSafe w ((n, lpf, primes), (i, cnt)) u ∧
    Memory.FramedTriple w u (sieveStep ((n, lpf, primes), (i, cnt)))
      (5 + 2 * #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i})
      (Set.Ico lpf (primes + (n + 1)))
      fun r u' => r.1 = i + 1 ∧ SieveInv w n lpf primes F (i + 1) r.2 u' := by
  obtain ⟨hcnt, hufr, huwf, hlp, hpr⟩ := hI
  rw [card_cofactor_eq hi]
  have hfit := huwf.frontier_fits
  have hfi : Fits w i := hfit.of_le (by omega)
  have hcn : cnt ≤ n := hcnt ▸ (Nat.count_le (p := Nat.Prime)).trans hin
  have hS : Set.Ico lpf (lpf + (n + 1)) ⊆ Set.Ico lpf (primes + (n + 1)) :=
    Set.Ico_subset_Ico_right (by omega)
  by_cases hp : i.Prime
  · have hl0 : u.mem (lpf + i) = 0 := by rw [hlp i hin, ite_eq_right fun h => (h.2.1 hp).false]
    have hwf1 : Memory.WellFormed w
        ⟨Function.update (Function.update u.mem (lpf + i) i) (primes + cnt) i, u.frontier⟩ :=
      (huwf.step (o := .write (lpf + i) i) ⟨by omega, hfi⟩).step (o := .write (primes + cnt) i)
        ⟨show primes + cnt < u.frontier by omega, hfi⟩
    have hcnt1 : cnt + 1 = Nat.count Nat.Prime (i + 1) := by simp [Nat.count_succ, hp, hcnt]
    have hpr1 : ∀ j < cnt + 1, Function.update (Function.update u.mem (lpf + i) i)
        (primes + cnt) i (primes + j) = Nat.nth Nat.Prime j := by
      intro j hj
      rcases Nat.lt_or_ge j cnt with h | h
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hpr j h
      · rw [show j = cnt by omega, Function.update_self, hcnt, Nat.nth_count hp]
    have hlp1 : ∀ c ≤ n, Function.update (Function.update u.mem (lpf + i) i) (primes + cnt) i
        (lpf + c) = if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0 := by
      intro c hc
      by_cases hci : c = i
      · rw [hci, Function.update_of_ne (by omega), Function.update_self,
          ite_eq_left (Or.inr ⟨rfl, hp⟩), hp.minFac_eq]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hlp c hc]
        exact ite_marked_or fun h => hci h.1
    obtain ⟨hsafeM, hftM⟩ := markLoop_spec (S := Set.Ico lpf (primes + (n + 1))) hwf1 hi hin hlay
      (by dsimp only; omega) hcnt1 hpr1 hS
    obtain ⟨r, t, -, -, hftM', -, htfr, htwf, htout, htmarks⟩ := hftM.exists_eq
    have hmin : min i (n / i) = min i.minFac (n / i) := by rw [hp.minFac_eq]
    refine ⟨?_, ?_⟩
    · dsimp only [sieveStepSafe]
      exact ⟨by omega, by omega, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
        fun _ => hmin ▸ hsafeM, fun h => absurd hl0 h⟩
    · dsimp only [sieveStep]
      framed_triple [hl0, hmin]
      exact ⟨rfl, hcnt1 ▸ sieveInv_succ hi hlp1 (hcnt1 ▸ hpr1) hlay (htfr.trans hufr) htwf htout
        htmarks⟩
  · have hM : Marked i i := ⟨hi, fun h => absurd h hp,
      Nat.div_lt_self (by omega) (Nat.minFac_prime (show i ≠ 1 by omega)).one_lt⟩
    have hl : u.mem (lpf + i) = i.minFac := by rw [hlp i hin, ite_eq_left hM]
    have hl0 : ¬i.minFac = 0 := (Nat.minFac_pos i).ne'
    have hcnt1 : cnt = Nat.count Nat.Prime (i + 1) := by simp [Nat.count_succ, hp, hcnt]
    have hlp1 : ∀ c ≤ n, u.mem (lpf + c) =
        if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0 :=
      fun c hc => (hlp c hc).trans (ite_marked_or fun h => hp h.2)
    obtain ⟨hsafeM, hftM⟩ := markLoop_spec (S := Set.Ico lpf (primes + (n + 1))) huwf hi hin hlay
      (by omega) hcnt1 hpr hS
    obtain ⟨r, t, -, -, hftM', -, htfr, htwf, htout, htmarks⟩ := hftM.exists_eq
    refine ⟨?_, ?_⟩
    · dsimp only [sieveStepSafe]
      exact ⟨by omega, by omega, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
        fun h => absurd (hl ▸ h) hl0, fun _ => hl ▸ hsafeM⟩
    · dsimp only [sieveStep]
      framed_triple [hl, hl0]
      exact ⟨rfl, hcnt1 ▸ sieveInv_succ hi hlp1 (hcnt1 ▸ hpr) hlay (htfr.trans hufr) htwf htout
        htmarks⟩

/-- The outer loop over `i = 2, …, n`, from a zeroed `lpf` array: it lists the primes up to `n`
and stores `minFac c` at every `2 ≤ c ≤ n`. -/
private theorem sieveLoop_spec {w n lpf primes : ℕ} {t₀ : Memory.State}
    (hwf : Memory.WellFormed w t₀) (hlay : lpf + (n + 1) ≤ primes)
    (hF : primes + (n + 1) ≤ t₀.frontier) (hzero : ∀ c ≤ n, t₀.mem (lpf + c) = 0) :
    whileSafe (fun d a => a.1 < d.1 + 1) sieveStep sieveStepSafe w (n, lpf, primes) n (2, 0) t₀ ∧
    Memory.FramedTriple w t₀
      (boundedWhile (fun d a => a.1 < d.1 + 1) sieveStep (n, lpf, primes) n (2, 0))
      (2 * ahead n 2 + 5 * (n - 1)) (Set.Ico lpf (primes + (n + 1))) fun r t =>
        r.2 = Nat.primeCounting n ∧ t.frontier = t₀.frontier ∧ Memory.WellFormed w t ∧
        (∀ c ≤ n, t.mem (lpf + c) = if 2 ≤ c then c.minFac else 0) ∧
        ∀ j < r.2, t.mem (primes + j) = Nat.nth Nat.Prime j := by
  have key := boundedWhile_potential_spec (fun d a => a.1 < d.1 + 1) sieveStep sieveStepSafe w
    (n, lpf, primes) 5
    (fun a u => 2 ≤ a.1 ∧ a.1 ≤ max (n + 1) 2 ∧ SieveInv w n lpf primes t₀.frontier a.1 a.2 u)
    (fun a _ => n + 1 - a.1) (fun a _ => 2 * ahead n a.1) (Set.Ico lpf (primes + (n + 1)))
    (fun a _ _ hr hg => by dsimp only at hr hg; omega)
    (fun a u hI hg => by
      obtain ⟨i, cnt⟩ := a
      dsimp only at hI hg ⊢
      obtain ⟨hi2, himax, hI⟩ := hI
      obtain ⟨hsafe, hft⟩ := sieveStep_spec hlay hF hi2 (by omega) hI
      obtain ⟨hv, hc, hmod, hr1, hI'⟩ := framedTriple_iff_realization.mp hft
      refine ⟨hsafe, hv, ?_, hmod, ⟨by omega, by omega, hr1 ▸ hI'⟩, by omega⟩
      rw [hr1]
      have := ahead_eq n i
      omega)
    n (2, 0) t₀ ⟨le_rfl, le_max_right _ _, by decide, rfl, hwf,
      fun c hc => by rw [ite_eq_right (not_marked_two c), hzero c hc],
      fun _ h => absurd h (by omega)⟩
    (by dsimp only; omega)
  obtain ⟨hsafe, hv, hstop, ⟨hi2, himax, hcnt, hfr, hwf', hlp, hpr⟩, hmod, hcost⟩ := key
  dsimp only at hstop hi2 himax hcost
  refine ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, by omega, hmod, ?_, hfr, hwf',
    fun c hc => ?_, hpr⟩⟩
  · have hlast : ∀ k, 2 ≤ k → ¬k < n + 1 → k ≤ max (n + 1) 2 →
        Nat.count Nat.Prime k = Nat.primeCounting n := by
      intro k h0 h1 h2
      rcases Nat.lt_or_ge n 1 with hn | hn
      · rw [show k = 2 by omega, show n = 0 by omega]
        decide
      · rw [show k = n + 1 by omega]
        rfl
    rw [hcnt]
    exact hlast _ hi2 hstop himax
  · rw [hlp c hc]
    exact if_congr (marked_iff_of_lt (by omega)) rfl rfl

private theorem linearSieve_pipeline {w n : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 2 * (n + 1))) :
    whileSafe (fun d a => a.1 < d.1 + 1) sieveStep sieveStepSafe w
      (n, s.frontier, s.frontier + (n + 1)) n (2, 0)
      ⟨clear s.mem s.frontier (n + 1), s.frontier + (n + 1) + (n + 1)⟩ ∧
    Memory.FramedTriple w s (linearSieve n) (8 * n + 5) ∅ fun r s' =>
      r = { lpf := ⟨s.frontier, n + 1⟩, primes := ⟨s.frontier + (n + 1), n + 1⟩,
            primeCount := Nat.primeCounting n } ∧
      s'.frontier = s.frontier + 2 * (n + 1) ∧ Memory.WellFormed w s' ∧
      (∀ c ≤ n, s'.mem (s.frontier + c) = if 2 ≤ c then c.minFac else 0) ∧
      ∀ j < Nat.primeCounting n, s'.mem (s.frontier + (n + 1) + j) = Nat.nth Nat.Prime j := by
  have hfit₁ : Fits w (s.frontier + (n + 1)) := hfit.of_le (by omega)
  have hfit₂ : Fits w (s.frontier + (n + 1) + (n + 1)) := hfit.of_le (by omega)
  have hwf₀ : Memory.WellFormed w
      ⟨clear s.mem s.frontier (n + 1), s.frontier + (n + 1) + (n + 1)⟩ :=
    (hwf.step (o := .alloc (n + 1)) hfit₁).step (o := .allocDirty (n + 1)) hfit₂
  obtain ⟨hsafe, hft⟩ := sieveLoop_spec (n := n) (lpf := s.frontier)
    (primes := s.frontier + (n + 1)) hwf₀ le_rfl (by dsimp only; omega)
    fun c hc => clear_of_owns (Block.owns_add (b := ⟨s.frontier, n + 1⟩) (Nat.lt_succ_of_le hc))
  obtain ⟨r, t, -, -, hft', -, hr, htfr, htwf, hlp, hpr⟩ := hft.exists_eq
  refine ⟨hsafe, Memory.FramedTriple.frame_empty_of_ge_frontier
    (S := Set.Ico s.frontier (s.frontier + 2 * (n + 1))) ?_ fun _ ha => ha.1⟩
  have := ahead_le n 2
  dsimp only [linearSieve]
  framed_triple
  dsimp only at htfr
  rw [hr] at hpr
  exact ⟨by rw [hr], by omega, htwf, hlp, hpr⟩

/-- **Linear sieve.** From a well-formed state with room for `2 * (n + 1)` more cells,
`linearSieve n` allocates the arrays `lpf` and `primes` of `n + 1` cells each at the frontier,
modifies no cell allocated before, costs at most `8 * n + 5`, and returns both blocks and the
number `π n` of primes up to `n`. Afterwards `lpf[c] = minFac c` for `2 ≤ c ≤ n` and `lpf[c] = 0`
for `c < 2`, and `primes[j] = Nat.nth Nat.Prime j` for `j < π n`, counting from `primes[0] = 2`. -/
theorem linearSieve_spec {w n : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 2 * (n + 1))) :
    Memory.FramedTriple w s (linearSieve n) (8 * n + 5) ∅ fun r s' =>
      r = { lpf := ⟨s.frontier, n + 1⟩, primes := ⟨s.frontier + (n + 1), n + 1⟩,
            primeCount := Nat.primeCounting n } ∧
      s'.frontier = s.frontier + 2 * (n + 1) ∧ Memory.WellFormed w s' ∧
      (∀ c ≤ n, s'.mem (s.frontier + c) = if 2 ≤ c then c.minFac else 0) ∧
      ∀ j < Nat.primeCounting n, s'.mem (s.frontier + (n + 1) + j) = Nat.nth Nat.Prime j :=
  (linearSieve_pipeline hwf hfit).2

/-- `Realizes .exact` certificate for `linearSieve` with zero local work, for every word size at
which the two output arrays are addressable. -/
theorem realizes_linearSieve :
    Realizes .exact linearSieve WordEncoding.encode WordEncoding.encode
      (fun w n s => Fits w (s.frontier + 2 * (n + 1))) (fun _ _ => 0) := by
  realize [realizes_sieveStep]
  · exact h.of_le (by omega)
  · exact h.of_le (by omega)
  · intro _
    have hres₁ : ((Memory.spec 0).clientResult s (Memory.allocBlock (d + 1))).base =
        s.frontier := rfl
    have hst₁ : (Memory.spec 0).clientState s (Memory.allocBlock (d + 1)) =
        ⟨clear s.mem s.frontier (d + 1), s.frontier + (d + 1)⟩ := rfl
    have hres₂ : ((Memory.spec 0).clientResult
        ⟨clear s.mem s.frontier (d + 1), s.frontier + (d + 1)⟩
        (Memory.allocBlockDirty (d + 1))).base = s.frontier + (d + 1) := rfl
    have hst₂ : (Memory.spec 0).clientState
        ⟨clear s.mem s.frontier (d + 1), s.frontier + (d + 1)⟩ (Memory.allocBlockDirty (d + 1)) =
        ⟨clear s.mem s.frontier (d + 1), s.frontier + (d + 1) + (d + 1)⟩ := rfl
    rw [hres₁, hst₁, hres₂, hst₂]
    refine whileSafe_imp _ _ ?_ ?_ ?_ (linearSieve_pipeline hmem h).1
    · exact fun _ => Iff.rfl
    · exact fun _ => rfl
    · exact fun _ _ _ hs => hs

end Cslib.Algorithms.WordRAM.LinearSieve
