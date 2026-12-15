/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: prototype

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Prototype: the bucket-rank digit as a counter program with calls

**Prototype** for the RL = L plan: it tests whether the rank digit of a score bucket scan can run
as a counter program with calls (`Turing.CounterProgram.WithCalls`) when the bucket word `q`
must not wait in a frame during the digit requests that decide its count.

## The problem

The pilot's digit `scoreBucketRankDigit` scans the words `q = 2 ^ t, …, 1` and asks, for each, the
number of sources whose score word at precision `t` is `q`. The word `q` has `t + 1` bits. Each
count asks digits of the sources' scores through place `t + 4`, and these digits are rank digits
of a lower level. In `WithCalls` a call charges the whole local list of the caller
(`Turing.CounterProgram.WithCalls.Runs.call`: `width r + 1 + n₁ ≤ n`). So `q` kept in a local of
the scan or of the count costs `Θ(t)` per level of nesting, and `Θ(t L)` over `L` levels. A
global `q` would be overwritten by the scans of lower levels.

## The mechanism

1. *Threshold scan* (`thresholdScan`): look for the largest `q` such that at least `k` sources
   have a word of at least `q`. The counts are saturated at `k`. The result equals the pilot's
   scan (`thresholdScan_eq_scoreBucketScan`). While a count runs, the scan keeps only its last
   count, which is below `k`.
2. *Hand-off*: `q` passes in the global register `0` (the hand). The scan and the count clear
   their copies before calling the matcher. The count keeps `q` only across the enumeration steps
   `F` and `N` of the sources. These are structural calls whose budget `Be` does not depend on
   the place.
3. *Matcher* (`matchBody`): the word is at least `q` iff the code prefix `E` of the digits through
   place `t + 4` reaches `A = 16 q + 6 · 2 ^ (t + 5) - 6` (`le_scoreWord_iff_codePrefix`). The
   matcher asks the digits from place `0` on. At a request at place `j` it keeps only
   `U = A - P_j · 2 ^ (t + 5 - j)` and `pw = 2 ^ (t + 5 - j)`, where `P_j` is the prefix of the
   first `j` digit codes. It decides as soon as the remaining digits cannot change the outcome.
   Thus `U ≤ 12 pw`, which is `O(t + 5 - j)` bits. Then it asks the digits `j - 1, …, 0` again and
   adds them back. This restores `U = A`, so `q = (A + 6 - 6 pw) / 16` and `t = log₂ pw - 5`. The
   place is the global register `1`. The matcher moves it and keeps no copy of `t`.

## The budget inequality

With a digit procedure of budget `D j + b` (`D ≥ 4`), enumeration steps of budget `Be ≤ b` and
`k < 2 ^ κ`:

* matcher, request at place `j ≤ t + 4`: `4 (t + 4 - j) + 26 + D j + b ≤ D (t + 4) + b + 29`
  (`width_matcher`, `matchBody_ret`);
* count: `max (2 κ + 2 t + 11 + Be) (2 κ + 9 + B_match)` (`countBody_ret`);
* scan: `B_count + 2 κ + 6` (`scanBody_ret`); rank: `B_scan + 15` (`rankBody_ret`).

Together (`level_ret`): the rank digit is a digit procedure of the same form,
`D t + (b + 4 D + 4 κ + 59)`. A level raises the constant by `4 D + 4 κ + 59`, which does not
depend on `t`. Over `L` levels the budget is `D t + b + L (4 D + 4 κ + 59)` (`tower_ret`). The
term `D t` is the place term of the potential. The term `4 D` per level pays for the drift of the
place by `4` per level, since a word reads through place `t + 4`. In the estimator a drop of level
pays for this drift.

## Limitations

The sources are abstract. `srcs σ` lists them as tails of the global registers, and `F`, `N` are
procedures given by specifications. The specification of `N` presumes that a source state
determines its target, as the trail of a tour does. The budget of the enumeration steps is
assumed. The run time is not bounded here: a scan visits `2 ^ t` words and asks every digit twice.
The value of the rank digit is proved equal to the pilot's `scoreBucketRankDigit`, restated here
for `ℤ`-valued streams.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 11.3, Lemma 11.7 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Turing.CounterProgram.WithCalls.BucketRank

open Cslib.SignedDigitStream Finset MultiTapeTM

/-! ### The mathematics of the scan -/

/-- Clip the floor of a score's scaled signed prefix through place `t + 4` to `[0, 2 ^ t]`. -/
@[expose] def scoreWord (x : ℕ → ℤ) (t : ℕ) : ℕ :=
  min (2 ^ t) (intPrefix x (t + 4) / 16).toNat

/-- The pilot's scan: visit the positive words downwards and subtract the number of sources at
each word from the residual rank until it is reached. -/
@[expose] def scoreBucketScan (count : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, need =>
    if need ≤ count (q + 1) then q + 1 else scoreBucketScan count q (need - count (q + 1))

/-- The pilot's rank digit: decode a signed digit from the residues modulo 16 of the scans at
precisions `t` and `t - 1`; `count t q` is the number of sources with word `q` at precision `t`.
The digit is clipped to `[-6, 6]`. -/
@[expose] def scoreBucketRankDigit (count : ℕ → ℕ → ℕ) (k t : ℕ) : ℤ :=
  let residue q := (scoreBucketScan (count q) (2 ^ q) k : ℤ) % 16
  max (-6) (min 6 (decodeDiffResidue 4 (residue t) (residue (t - 1)) t))

/-- The restructured scan: the largest word `q ≤ bound` such that at least `k` sources have a
word of at least `q`, or `0`. Its residual state is empty. -/
@[expose] def thresholdScan (atLeast : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => if k ≤ atLeast (q + 1) then q + 1 else thresholdScan atLeast k q

theorem thresholdScan_le (atLeast : ℕ → ℕ) (k bound : ℕ) :
    thresholdScan atLeast k bound ≤ bound := by
  induction bound with
  | zero => rfl
  | succ b ih => rw [thresholdScan]; split <;> omega

private theorem le_scoreBucketScan_iff (count : ℕ → ℕ) (bound need : ℕ) {q : ℕ} (hq : 0 < q) :
    q ≤ scoreBucketScan count bound need ↔ q ≤ bound ∧ need ≤ ∑ j ∈ Icc q bound, count j := by
  induction bound generalizing need with
  | zero => simp [scoreBucketScan]; omega
  | succ b ih =>
    by_cases hqb : q ≤ b + 1
    · rw [scoreBucketScan, sum_Icc_succ_top hqb]
      by_cases hneed : need ≤ count (b + 1)
      · rw [ite_eq_left_iff.2 (fun h => absurd hneed h)]
        exact ⟨fun h => ⟨h, hneed.trans (Nat.le_add_left _ _)⟩, And.left⟩
      · rw [ite_eq_right_iff.2 (fun h => absurd h hneed), ih]
        by_cases hb : q ≤ b
        · omega
        · rw [Icc_eq_empty (by omega), sum_empty]
          omega
    · have hle : ∀ n, scoreBucketScan count (b + 1) n ≤ b + 1 := by
        intro n
        clear ih
        induction b generalizing n with
        | zero => simp only [scoreBucketScan]; split <;> omega
        | succ c ihc => rw [scoreBucketScan]; split; · omega
                        · exact (ihc (by omega) _).trans (Nat.le_succ _)
      exact iff_of_false (fun h => hqb (h.trans (hle _))) (fun h => hqb h.1)

private theorem le_thresholdScan_iff {atLeast : ℕ → ℕ} (hanti : ∀ a b, 0 < a → a ≤ b →
    atLeast b ≤ atLeast a) (k bound : ℕ) {q : ℕ} (hq : 0 < q) :
    q ≤ thresholdScan atLeast k bound ↔ q ≤ bound ∧ k ≤ atLeast q := by
  induction bound with
  | zero => simp [thresholdScan]; omega
  | succ b ih =>
    rw [thresholdScan]
    split
    · exact ⟨fun h => ⟨h, by rename_i hk; exact hk.trans (hanti _ _ hq h)⟩, And.left⟩
    · rw [ih]
      constructor
      · exact fun h => ⟨by omega, h.2⟩
      · rintro ⟨h₁, h₂⟩
        refine ⟨?_, h₂⟩
        by_contra hc
        rename_i hk
        exact hk (by rwa [show q = b + 1 by omega] at h₂)

private theorem sum_countP_eq {α : Type*} (srcs : List α) (word : α → ℕ) {q b : ℕ}
    (hb : ∀ y ∈ srcs, word y ≤ b) :
    ∑ j ∈ Icc q b, srcs.countP (fun y => word y = j) = srcs.countP (fun y => q ≤ word y) := by
  induction srcs with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, sum_add_distrib]
    rw [ih fun y hy => hb y (List.mem_cons_of_mem a hy)]
    congr 1
    have ha := hb a List.mem_cons_self
    simp only [decide_eq_true_eq, sum_ite_eq, mem_Icc]
    split_ifs <;> omega

/-- The restructured scan over saturated threshold counts equals the pilot's scan over counts of
equal words. -/
theorem thresholdScan_eq_scoreBucketScan {α : Type*} (srcs : List α) (word : α → ℕ) (k b : ℕ)
    (hb : ∀ y ∈ srcs, word y ≤ b) :
    thresholdScan (fun q => min k (srcs.countP fun y => q ≤ word y)) k b =
      scoreBucketScan (fun q => srcs.countP fun y => word y = q) b k := by
  have hanti : ∀ a c, 0 < a → a ≤ c → min k (srcs.countP fun y => c ≤ word y) ≤
      min k (srcs.countP fun y => a ≤ word y) := fun a c _ hac =>
    min_le_min_left _ (List.countP_mono_left fun y _ h => by simp at h ⊢; omega)
  refine Nat.le_antisymm ?_ ?_ <;> [skip; skip]
  all_goals
    first
    | (rcases Nat.eq_zero_or_pos (thresholdScan (fun q => min k (srcs.countP fun y => q ≤ word y))
          k b) with h | h
       · omega
       · have := (le_thresholdScan_iff hanti k b h).1 le_rfl
         rw [le_scoreBucketScan_iff _ _ _ h, sum_countP_eq srcs word hb]
         exact ⟨this.1, le_min_iff.1 this.2 |>.2⟩)
    | (rcases Nat.eq_zero_or_pos (scoreBucketScan (fun q => srcs.countP fun y => word y = q) b k)
          with h | h
       · omega
       · have := (le_scoreBucketScan_iff _ b k h).1 le_rfl
         rw [sum_countP_eq srcs word hb] at this
         rw [le_thresholdScan_iff hanti k b h]
         exact ⟨this.1, le_min le_rfl this.2⟩)

/-- The integer prefix `∑_{j < n} e_j 2 ^ (n - 1 - j)` of digit codes, most significant first. -/
@[expose] def codePrefix (e : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * codePrefix e n + e n

/-- The code of a signed digit in `[0, 12]`. -/
@[expose] def code (d : ℤ) : ℕ := (d + 6).toNat

private theorem codePrefix_add (e : ℕ → ℕ) (he : ∀ j, e j ≤ 12) (n m : ℕ) :
    codePrefix e n * 2 ^ m ≤ codePrefix e (n + m) ∧
      codePrefix e (n + m) + 12 ≤ codePrefix e n * 2 ^ m + 12 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, codePrefix, pow_succ]
    have := he (n + m)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem codePrefix_intPrefix (x : ℕ → ℤ) (hx : ∀ j, |x j| ≤ 6) (K : ℕ) :
    (codePrefix (fun j => code (x j)) (K + 1) : ℤ) = intPrefix x K + 6 * (2 ^ (K + 1) - 1) := by
  induction K with
  | zero =>
    have := abs_le.1 (hx 0)
    simp [codePrefix, code, intPrefix]
    omega
  | succ K ih =>
    have := abs_le.1 (hx (K + 1))
    rw [codePrefix, Nat.cast_add, Nat.cast_mul, ih]
    have : ∑ j ∈ range (K + 1), x j * 2 ^ (K + 1 - j) =
        2 * ∑ j ∈ range (K + 1), x j * 2 ^ (K - j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [show K + 1 - j = K - j + 1 by have := mem_range.1 hj; omega, pow_succ]
      ring
    simp only [intPrefix]
    rw [sum_range_succ (fun j => x j * 2 ^ (K + 1 - j)) (K + 1), this, code,
      Int.toNat_of_nonneg (by omega)]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_succ]
    push_cast
    ring

/-- For `0 < q ≤ 2 ^ t`, the word of a score is at least `q` iff the code prefix through place
`t + 4` reaches `16 q + 6 · 2 ^ (t + 5) - 6`. -/
theorem le_scoreWord_iff_codePrefix (x : ℕ → ℤ) (hx : ∀ j, |x j| ≤ 6) {t q : ℕ} (hq : 0 < q)
    (hqt : q ≤ 2 ^ t) :
    q ≤ scoreWord x t ↔
      16 * q + 6 * 2 ^ (t + 5) - 6 ≤ codePrefix (fun j => code (x j)) (t + 5) := by
  have h := codePrefix_intPrefix x hx (t + 4)
  rw [scoreWord, le_min_iff]
  have e5 : (2 : ℕ) ^ (t + 5) = 2 * 2 ^ (t + 4) := by rw [pow_succ]; ring
  have e5' : (2 : ℤ) ^ (t + 4 + 1) = 2 * 2 ^ (t + 4) := by rw [pow_succ]; ring
  rw [e5' ] at h
  rw [e5]
  have hp : 1 ≤ 2 ^ (t + 4) := Nat.one_le_two_pow
  have hN : (2 : ℤ) ^ (t + 4) = ((2 ^ (t + 4) : ℕ) : ℤ) := by push_cast; rfl
  rw [hN] at h
  have hqt' : q ≤ 2 ^ t ↔ True := iff_true_intro hqt
  rw [hqt', true_and]
  generalize 2 ^ (t + 4) = N at h hp ⊢
  generalize codePrefix (fun j => code (x j)) (t + 5) = E at h ⊢
  omega


/-! ### Helpers -/

/-- `Ret P w W G p g n g' v`: procedure `p`, started with the global registers `g` and no
arguments, runs within the budget `n` and ends with the global registers `g'` and the value `v`. -/
@[expose] def Ret (P : WithCalls) (w : List Bool) (W G p : ℕ) (g : List ℕ) (n : ℕ) (g' : List ℕ)
    (v : ℕ) : Prop :=
  P.Triple w W G n (· = (g, [])) (P.body p) fun y => y.1 = g' ∧ y.2.getD 0 0 = v

variable {P : WithCalls} {w : List Bool} {W G : ℕ}

theorem Ret.runs_call {p i n n₁ v : ℕ} {g g' r : List ℕ} (h : Ret P w W G p g n₁ g' v)
    (hx : Fits W G (g, r)) (hx' : Fits W G (g', write r i v)) (hn : width r + 1 + n₁ ≤ n) :
    P.Runs w W G (.call i p []) (g, r) n (g', write r i v) := by
  obtain ⟨⟨g'', r'⟩, hr, rfl, rfl⟩ := h _ rfl
  exact .call hx hr hx' hn

theorem Ret.mono {p n n' v : ℕ} {g g' : List ℕ} (h : Ret P w W G p g n g' v) (hn : n ≤ n') :
    Ret P w W G p g n' g' v :=
  Triple.mono h hn

theorem Ret.of_runs {p n v : ℕ} {g g' r : List ℕ} (h : P.Runs w W G (P.body p) (g, []) n (g', r))
    (hv : r.getD 0 0 = v) : Ret P w W G p g n g' v := by
  rintro _ rfl
  exact ⟨_, h, rfl, hv⟩

theorem Runs.of_eq {s : Stmt} {x y y' : List ℕ × List ℕ} {n : ℕ} (h : P.Runs w W G s x n y)
    (he : y = y') : P.Runs w W G s x n y' :=
  he ▸ h

theorem Runs.congr {s : Stmt} {x x' y y' : List ℕ × List ℕ} {n : ℕ} (h : P.Runs w W G s x n y)
    (hx : x = x') (hy : y = y') : P.Runs w W G s x' n y' :=
  hx ▸ hy ▸ h

/-- Double register `x` and count in register `y`. -/
@[expose] def double (x y : ℕ) : Stmt :=
  .seq (.assign x (.mul (.reg x) (.const 2))) (.assign y (.add (.reg y) (.const 1)))

theorem runs_double {x y n m : ℕ} {a b : Expr} {g : List ℕ} {st : ℕ → List ℕ}
    (hst : ∀ i < m, write (write (st i) x ((st i).getD x 0 * 2)) y
      ((write (st i) x ((st i).getD x 0 * 2)).getD y 0 + 1) = st (i + 1))
    (htest : ∀ i ≤ m, (a.eval (st i) < b.eval (st i) ↔ i < m))
    (hfit : ∀ i ≤ m, Fits W G (g, st i))
    (hfit' : ∀ i < m, Fits W G (g, write (st i) x ((st i).getD x 0 * 2))) :
    P.Runs w W G (.loop a b (double x y)) (g, st 0) n (g, st m) := by
  suffices ∀ j i, i + j = m → P.Runs w W G (.loop a b (double x y)) (g, st i) n (g, st m) from
    this m 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro i hi
    subst hi
    exact .loop_ge (hfit _ (by omega)) (Nat.not_lt.mp fun h => by
      have := (htest (i + 0) le_rfl).1 h; omega)
  | succ j ih =>
    intro i hi
    have hlt : i < m := by omega
    have hr := ih (i + 1) (by omega)
    rw [← hst i hlt] at hr
    refine .loop_lt ((htest i (by omega)).2 hlt) (.seq (.assign (hfit i (by omega)) ?_) ?_) hr
    · exact hfit' i hlt
    · refine .assign (hfit' i hlt) ?_
      have := hfit (i + 1) (by omega)
      rw [← hst i hlt] at this
      exact this

theorem width_zero_cons (r : List ℕ) : width (0 :: r) = 1 + width r := by
  simp [width_cons]

theorem width_cons_le {a p : ℕ} (r : List ℕ) (h : a < 2 ^ p) :
    width (a :: r) ≤ 2 * p + 1 + width r := by
  have := length_encNat_le_of_lt_two_pow h
  rw [width_cons]
  omega

theorem width_le_of_lt {r : List ℕ} {M W : ℕ} (hW : 7 * (2 * M + 1) ≤ W) (hl : r.length ≤ 7)
    (h : ∀ v ∈ r, v < 2 ^ M) : width r ≤ W :=
  ((length_encList_le encNat r fun v hv => length_encNat_le_of_lt_two_pow (h v hv)).trans
    (Nat.mul_le_mul_right _ hl)).trans hW

theorem width_glob_le {J G h j : ℕ} {σ : List ℕ} (hG : 4 * J + 6 + width σ ≤ G)
    (hh : h ≤ 2 ^ J) (hj : j ≤ J) : width (h :: j :: σ) ≤ G := by
  have l₁ := length_encNat_le_of_lt_two_pow (p := J + 1) (a := h)
    (by have := Nat.one_le_two_pow (n := J); rw [pow_succ]; omega)
  have l₂ := length_encNat_le_of_lt_two_pow (p := J + 1) (a := j)
    (by have := Nat.lt_two_pow_self (n := J); rw [pow_succ]; omega)
  simp only [width_cons]
  omega

/-- Prove the conjuncts `v < B` for the registers of an explicit list. -/
macro "entries" : tactic =>
  `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true,
      IsEmpty.forall_iff] <;>
    (repeat' apply And.intro) <;> omega))

/-! ### The matcher

Global register `0` is the hand-off register, global register `1` the digit place. Local
registers of the matcher: `0` result, `1` residual `U`, `2` scale `pw`, `3` digit code, `4` done
flag, `5` and `6` scratch. -/

/-- Half the scale. -/
abbrev half : Expr := .div (.reg 2) (.const 2)

/-- Take the word `q` from the hand, the precision `t` from the place; set `pw := 2 ^ (t + 5)`,
`U := 16 q + 6 pw - 6` and the place to `0`. -/
@[expose] def matchInit : Stmt :=
  .seq (.load 1 0) <| .seq (.store 0 (.const 0)) <| .seq (.load 6 1) <|
  .seq (.assign 2 (.const 32)) <| .seq (.loop (.reg 5) (.reg 6) (double 2 5)) <|
  .seq (.assign 1
    (.sub (.add (.mul (.const 16) (.reg 1)) (.mul (.const 6) (.reg 2))) (.const 6))) <|
  .seq (.assign 5 (.const 0)) <| .seq (.assign 6 (.const 0)) (.store 1 (.const 0))

/-- One forward step at place `j`: request the digit, decide or subtract it and go to `j + 1`. -/
@[expose] def matchStep (d : ℕ) : Stmt :=
  .seq (.call 3 d []) <| .seq
    (.ite (.mul (.reg 3) half) (.reg 1)
      (.ite (.mul (.add (.reg 3) (.const 12)) half) (.add (.reg 1) (.const 12))
        (.assign 4 (.const 1))
        (.seq (.assign 1 (.sub (.reg 1) (.mul (.reg 3) half))) <| .seq (.assign 2 half) <|
          .seq (.load 5 1) <| .seq (.store 1 (.add (.reg 5) (.const 1))) (.assign 5 (.const 0))))
      (.seq (.assign 0 (.const 1)) (.assign 4 (.const 1))))
    (.assign 3 (.const 0))

/-- One backward step: go to place `i - 1`, request the digit again and add it back. -/
@[expose] def matchUndo (d : ℕ) : Stmt :=
  .seq (.assign 5 (.sub (.reg 5) (.const 1))) <| .seq (.store 1 (.reg 5)) <|
  .seq (.assign 5 (.const 0)) <| .seq (.assign 2 (.mul (.reg 2) (.const 2))) <|
  .seq (.call 3 d []) <| .seq (.assign 1 (.add (.reg 1) (.mul (.reg 3) half))) <|
  .seq (.assign 3 (.const 0)) (.load 5 1)

/-- Recover `t` from `pw = 2 ^ (t + 5)` and `q` from `U`; put them back in place and hand. -/
@[expose] def matchRestore : Stmt :=
  .seq (.assign 6 (.const 32)) <| .seq (.loop (.reg 6) (.reg 2) (double 6 5)) <|
  .seq (.store 1 (.reg 5))
    (.store 0 (.div (.sub (.add (.reg 1) (.const 6)) (.mul (.const 6) (.reg 2))) (.const 16)))

/-- The matcher: with `q` in the hand and `t` in the place, decide whether the word at
precision `t` of the score at the current state is at least `q`, by digit requests of procedure
`d`. It ends with `q` and `t` restored. -/
@[expose] def matchBody (d : ℕ) : Stmt :=
  .seq matchInit <| .seq (.loop (.reg 4) (.const 1) (matchStep d)) <|
  .seq (.load 5 1) <| .seq (.loop (.const 0) (.reg 5) (matchUndo d)) matchRestore

theorem fits_of {J h j : ℕ} {s : List ℕ} {r : List ℕ} (hG : 4 * J + 6 + width s ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hh : h ≤ 2 ^ J) (hj : j ≤ J) (hl : r.length ≤ 7)
    (hr : ∀ v ∈ r, v < 2 ^ (J + 10)) : Fits W G (h :: j :: s, r) :=
  ⟨width_glob_le hG hh hj, width_le_of_lt hW hl hr⟩

theorem code_le (d : ℤ) (hd : |d| ≤ 6) : code d ≤ 12 := by
  have := abs_le.1 hd
  simp only [code]
  omega

theorem pow_facts {t J : ℕ} (ht : t + 4 ≤ J) : 16 * 2 ^ t ≤ 2 ^ J ∧
    2 ^ (J + 10) = 1024 * 2 ^ J ∧ J < 2 ^ J ∧ 2 ^ (t + 5) = 32 * 2 ^ t := by
  refine ⟨?_, by rw [pow_add]; ring, Nat.lt_two_pow_self, by rw [pow_add]; ring⟩
  calc 16 * 2 ^ t = 2 ^ (t + 4) := by rw [pow_add]; ring
    _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) ht

theorem matchInit_runs {J n t q : ℕ} {σ : List ℕ} (hG : 4 * J + 6 + width σ ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (ht : t + 4 ≤ J) (hqt : q ≤ 2 ^ t) :
    P.Runs w W G matchInit (q :: t :: σ, []) n
      (0 :: 0 :: σ, [0, 16 * q + 6 * 2 ^ (t + 5) - 6, 2 ^ (t + 5), 0, 0, 0, 0]) := by
  obtain ⟨h1, h2, h3, h4⟩ := pow_facts ht
  have hloop := runs_double (P := P) (w := w) (n := n) (x := 2) (y := 5) (a := .reg 5) (b := .reg 6)
    (g := 0 :: t :: σ) (m := t) (st := fun i => [0, q, 32 * 2 ^ i, 0, 0, i, t])
    (fun i _ => by simp [write]; ring)
    (fun i _ => by simp [Expr.eval])
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi
      exact fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi.le
      exact fits_of hG hW (by omega) (by omega) (by simp [write]) (by
        simp only [write, List.headD, List.tail, List.getD_cons_succ, List.getD_cons_zero]
        entries))
  simp only [pow_zero, mul_one] at hloop
  refine Runs.of_eq (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.seq (.load ?_ ?_)
    (.seq (.assign ?_ ?_)
    (.seq hloop (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.store ?_ ?_))))))))) ?_
  all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.headD, List.tail, h4]
  all_goals first
    | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)

/-- The invariant of the forward loop at place `j`: `U + P_j · 2 ^ (t + 5 - j) = A` for the code
prefix `P_j`, `U` within the window, and the result once decided. -/
@[expose] def FwdInv (σ : List ℕ) (t A : ℕ) (e : ℕ → ℕ) (y : List ℕ × List ℕ) : Prop :=
  ∃ j U res dec, y = (0 :: j :: σ, [res, U, 2 ^ (t + 5 - j), 0, dec, 0, 0]) ∧ j ≤ t + 4 ∧
    U + codePrefix e j * 2 ^ (t + 5 - j) = A ∧ U + 12 ≤ 12 * 2 ^ (t + 5 - j) ∧ res ≤ 1 ∧
    (dec = 0 ∧ res = 0 ∧ 1 ≤ U ∨ dec = 1 ∧ res = if A ≤ codePrefix e (t + 5) then 1 else 0)

theorem width_matcher {δ U H res dec : ℕ} (hH : H = 2 ^ δ) (hU : U < 32 * H) (hres : res ≤ 1)
    (hdec : dec ≤ 1) : width [res, U, 2 * H, 0, dec, 0, 0] ≤ 4 * δ + 25 := by
  have h1 := width_cons_le (p := 1) [U, 2 * H, 0, dec, 0, 0] (a := res) (by omega)
  have h2 := width_cons_le (p := δ + 5) [2 * H, 0, dec, 0, 0] (a := U)
    (by rw [pow_add, ← hH]; omega)
  have h3 := width_cons_le (p := δ + 2) [0, dec, 0, 0] (a := 2 * H)
    (by rw [pow_add, ← hH]; have : 1 ≤ H := hH ▸ Nat.one_le_two_pow; omega)
  have h4 := width_cons_le (p := 1) [0, 0] (a := dec) (by omega)
  simp only [width_zero_cons, width_nil] at h1 h2 h3 h4 ⊢
  omega

theorem matchFwd_triple {J d D b t A n : ℕ} {σ : List ℕ} {x : ℕ → ℤ}
    (hG : 4 * J + 6 + width σ ≤ G) (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hx : ∀ j, |x j| ≤ 6)
    (hD : 4 ≤ D)
    (hd : ∀ j ≤ t + 4, Ret P w W G d (0 :: j :: σ) (D * j + b) (0 :: j :: σ) (code (x j)))
    (ht : t + 4 ≤ J) (hA : A ≤ 12 * 2 ^ (t + 5)) (hn : D * (t + 4) + b + 29 ≤ n) :
    P.Triple w W G n (FwdInv σ t A fun j => code (x j)) (.loop (.reg 4) (.const 1) (matchStep d))
      fun y => FwdInv σ t A (fun j => code (x j)) y ∧
        (Expr.const 1).eval y.2 ≤ (Expr.reg 4).eval y.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := pow_facts ht
  have he : ∀ j, code (x j) ≤ 12 := fun j => code_le _ (hx j)
  refine Triple.loop (fun y => if y.2.getD 4 0 = 0 then t + 5 - y.1.getD 1 0 else 0) ?_ ?_
  · rintro _ ⟨j, U, res, dec, rfl, hj, -, hU, hres, hdec⟩ -
    have : dec ≤ 1 := by omega
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show t + 5 - j ≤ t + 5 by omega)
    exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
  intro k
  rintro _ ⟨⟨j, U, res, dec, rfl, hj, hAj, hU, -, hdec⟩, htest, rfl⟩
  simp only [Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at htest
  rcases hdec with ⟨rfl, rfl, hU1⟩ | ⟨rfl, -⟩
  swap
  · omega
  generalize he_def : (fun j => code (x j)) = e at hAj hU ⊢
  have he' : ∀ j, e j ≤ 12 := fun j => he_def ▸ he j
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = t + 4 - j := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = 2 ^ δ := ⟨_, rfl⟩
  have hpw : 2 ^ (t + 5 - j) = 2 * H := by
    rw [show t + 5 - j = δ + 1 by omega, pow_succ, hHdef]; ring
  rw [hpw] at hAj hU
  simp only [hpw]
  have hH1 : 1 ≤ H := hHdef ▸ Nat.one_le_two_pow
  have hHle : H ≤ 16 * 2 ^ t := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show δ ≤ t + 4 by omega)
    rw [pow_add] at this; omega
  obtain ⟨cpa, cpb⟩ := codePrefix_add e he' (j + 1) δ
  rw [show j + 1 + δ = t + 5 by omega, ← hHdef] at cpa cpb
  have hmul : codePrefix e (j + 1) * H = codePrefix e j * (2 * H) + e j * H := by
    simp only [codePrefix]; ring
  have hw := width_matcher (δ := δ) (U := U) (res := 0) (dec := 0) hHdef (by omega) (by omega)
    (by omega)
  have hDj : D * j + 4 * δ ≤ D * (t + 4) := by
    have : D * (t + 4) = D * j + D * δ := by rw [← mul_add]; congr 1; omega
    have := Nat.mul_le_mul_right δ hD; omega
  have ec : e j ≤ 12 := he' j
  have hej : code (x j) = e j := by rw [← he_def]
  have hcall := (hd j (by omega)).runs_call (i := 3) (r := [0, U, 2 * H, 0, 0, 0, 0]) (n := n)
    (fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (by simp only [write, List.headD, List.tail]
        exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)) (by omega)
  simp only [write, List.headD, List.tail, hej] at hcall
  have hH2 : 2 * H / 2 = H := by omega
  have hd12 : (e j + 12) * H = e j * H + 12 * H := by ring
  by_cases c1 : e j * H < U
  · by_cases c2 : (e j + 12) * H < U + 12
    · refine ⟨_, .seq hcall (.seq (.ite_lt ?_ (.ite_lt ?_ (.assign ?_ ?_))) (.assign ?_ ?_)),
        ⟨j, U, 0, 1, ?_, hj, ?_, ?_, le_refl _ |>.trans (by omega), Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
      all_goals try simp only [write, List.headD, List.tail, Expr.eval, List.getD_cons_succ,
        List.getD_cons_zero, hH2, hpw]
      all_goals first
        | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
        | omega
        | (split_ifs <;> omega)
        | (simp; omega)
    · have hj4 : j + 1 ≤ t + 4 := by
        by_contra hc
        have : δ = 0 := by omega
        rw [this, pow_zero] at hHdef
        omega
      have hpw' : 2 ^ (t + 5 - (j + 1)) = H := by rw [show t + 5 - (j + 1) = δ by omega, hHdef]
      refine ⟨_, .seq hcall (.seq (.ite_lt ?_ (.ite_ge ?_ (.seq (.assign ?_ ?_)
          (.seq (.assign ?_ ?_)
          (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.assign ?_ ?_))))))) (.assign ?_ ?_)),
        ⟨j + 1, U - e j * H, 0, 0, ?_, hj4, ?_, ?_, le_refl _ |>.trans (by omega),
          Or.inl ⟨rfl, rfl, ?_⟩⟩, ?_⟩
      all_goals try simp only [write, List.headD, List.tail, Expr.eval, List.getD_cons_succ,
        List.getD_cons_zero, hH2, hpw']
      all_goals first
        | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
        | omega
        | (split_ifs <;> omega)
  · refine ⟨_, .seq hcall (.seq (.ite_ge ?_ (.seq (.assign ?_ ?_) (.assign ?_ ?_)))
        (.assign ?_ ?_)),
      ⟨j, U, 1, 1, ?_, hj, ?_, ?_, le_rfl, Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
    all_goals try simp only [write, List.headD, List.tail, Expr.eval, List.getD_cons_succ,
      List.getD_cons_zero, hH2, hpw]
    all_goals first
      | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
      | omega
      | (split_ifs <;> omega)
      | (simp; omega)

/-- The invariant of the backward loop at place `i`. -/
@[expose] def UndoInv (σ : List ℕ) (t A : ℕ) (e : ℕ → ℕ) (res : ℕ) (y : List ℕ × List ℕ) :
    Prop :=
  ∃ i U, y = (0 :: i :: σ, [res, U, 2 ^ (t + 5 - i), 0, 1, i, 0]) ∧ i ≤ t + 4 ∧
    U + codePrefix e i * 2 ^ (t + 5 - i) = A ∧ U ≤ 12 * 2 ^ (t + 5 - i)

theorem matchUndo_triple {J d D b t A n res : ℕ} {σ : List ℕ} {x : ℕ → ℤ}
    (hG : 4 * J + 6 + width σ ≤ G) (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hx : ∀ j, |x j| ≤ 6)
    (hD : 4 ≤ D)
    (hd : ∀ j ≤ t + 4, Ret P w W G d (0 :: j :: σ) (D * j + b) (0 :: j :: σ) (code (x j)))
    (ht : t + 4 ≤ J) (hres : res ≤ 1) (hn : D * (t + 4) + b + 29 ≤ n) :
    P.Triple w W G n (UndoInv σ t A (fun j => code (x j)) res)
      (.loop (.const 0) (.reg 5) (matchUndo d))
      fun y => UndoInv σ t A (fun j => code (x j)) res y ∧
        (Expr.reg 5).eval y.2 ≤ (Expr.const 0).eval y.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := pow_facts ht
  have he : ∀ j, code (x j) ≤ 12 := fun j => code_le _ (hx j)
  refine Triple.loop (fun y => y.2.getD 5 0) ?_ ?_
  · rintro _ ⟨i, U, rfl, hi, -, hU⟩ -
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show t + 5 - i ≤ t + 5 by omega)
    exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
  intro k
  rintro _ ⟨⟨i, U, rfl, hi, hAi, hU⟩, htest, rfl⟩
  simp only [Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at htest
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  generalize he_def : (fun j => code (x j)) = e at hAi ⊢
  have he' : ∀ j, e j ≤ 12 := fun j => he_def ▸ he j
  have hej : code (x j) = e j := by rw [← he_def]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = t + 4 - j := ⟨_, rfl⟩
  obtain ⟨H, hHdef⟩ : ∃ H, H = 2 ^ δ := ⟨_, rfl⟩
  have hpw : 2 ^ (t + 5 - (j + 1)) = H := by rw [show t + 5 - (j + 1) = δ by omega, hHdef]
  have hpw' : 2 ^ (t + 5 - j) = 2 * H := by
    rw [show t + 5 - j = δ + 1 by omega, pow_succ, hHdef]; ring
  rw [hpw] at hAi hU
  simp only [hpw]
  have hH1 : 1 ≤ H := hHdef ▸ Nat.one_le_two_pow
  have hHle : H ≤ 16 * 2 ^ t := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show δ ≤ t + 4 by omega)
    rw [pow_add] at this; omega
  have hmul : codePrefix e (j + 1) * H = codePrefix e j * (2 * H) + e j * H := by
    simp only [codePrefix]; ring
  have hw := width_matcher (δ := δ) (U := U) (res := res) (dec := 1) hHdef (by omega) hres le_rfl
  have hDj : D * j + 4 * δ ≤ D * (t + 4) := by
    have : D * (t + 4) = D * j + D * δ := by rw [← mul_add]; congr 1; omega
    have := Nat.mul_le_mul_right δ hD; omega
  have ec : e j ≤ 12 := he' j
  have heH : e j * H ≤ 12 * H := Nat.mul_le_mul_right _ ec
  have hcall := (hd j (by omega)).runs_call (i := 3) (r := [res, U, 2 * H, 0, 1, 0, 0]) (n := n)
    (fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (by simp only [write, List.headD, List.tail]
        exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)) (by omega)
  simp only [write, List.headD, List.tail, hej] at hcall
  have hH2 : 2 * H / 2 = H := by omega
  refine ⟨_, .seq (.assign ?_ ?_) (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (Runs.congr hcall ?_ rfl) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (.load ?_ ?_))))))),
    ⟨j, U + e j * H, ?_, by omega, ?_, ?_⟩, ?_⟩
  all_goals try simp only [write, List.headD, List.tail, Expr.eval, List.getD_cons_succ,
    List.getD_cons_zero, hH2, hpw', Nat.add_sub_cancel]
  all_goals first
    | (simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true]; ring)
    | omega
    | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)

/-- `t` back from `pw = 2 ^ (t + 5)` and `q` back from `U = 16 q + 6 pw - 6`. -/
theorem matchRestore_runs {J n t q res : ℕ} {σ : List ℕ} (hG : 4 * J + 6 + width σ ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (ht : t + 4 ≤ J) (hqt : q ≤ 2 ^ t) (hres : res ≤ 1) :
    P.Runs w W G matchRestore
      (0 :: 0 :: σ, [res, 16 * q + 6 * 2 ^ (t + 5) - 6, 2 ^ (t + 5), 0, 1, 0, 0]) n
      (q :: t :: σ, [res, 16 * q + 6 * 2 ^ (t + 5) - 6, 2 ^ (t + 5), 0, 1, t, 2 ^ (t + 5)]) := by
  obtain ⟨h1, h2, h3, h4⟩ := pow_facts ht
  have hloop := runs_double (P := P) (w := w) (n := n) (x := 6) (y := 5) (a := .reg 6) (b := .reg 2)
    (g := 0 :: 0 :: σ) (m := t)
    (st := fun i => [res, 16 * q + 6 * 2 ^ (t + 5) - 6, 2 ^ (t + 5), 0, 1, i, 32 * 2 ^ i])
    (fun i _ => by simp [write]; ring)
    (fun i _ => by
      simp only [Expr.eval, List.getD_cons_succ, List.getD_cons_zero, h4]
      rw [Nat.mul_lt_mul_left (by norm_num)]
      exact Nat.pow_lt_pow_iff_right (by norm_num))
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi
      exact fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi.le
      exact fits_of hG hW (by omega) (by omega) (by simp [write]) (by
        simp only [write, List.headD, List.tail, List.getD_cons_succ, List.getD_cons_zero]
        entries))
  simp only [pow_zero, mul_one] at hloop
  refine Runs.of_eq (.seq (.assign ?_ ?_) (.seq hloop (.seq (.store ?_ ?_) (.store ?_ ?_)))) ?_
  all_goals simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.headD, List.tail, h4]
  all_goals first
    | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
    | (congr 2; omega)

/-- **The matcher.** With `q ∈ [1, 2 ^ t]` in the hand and `t` in the place, procedure `mi`
returns whether the word at precision `t` of the digit stream `x` (of procedure `d` at the
current state `σ`) is at least `q`, and restores hand and place. Its waiting registers at a digit
request at place `j` have width `O(t + 4 - j)`: the budget is that of a digit request at the last
place `t + 4` plus a constant. -/
theorem matchBody_ret {mi J d D b t q : ℕ} {σ : List ℕ} {x : ℕ → ℤ}
    (hbody : P.body mi = matchBody d) (hG : 4 * J + 6 + width σ ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hx : ∀ j, |x j| ≤ 6) (hD : 4 ≤ D)
    (hd : ∀ j ≤ t + 4, Ret P w W G d (0 :: j :: σ) (D * j + b) (0 :: j :: σ) (code (x j)))
    (ht : t + 4 ≤ J) (hq : 0 < q) (hqt : q ≤ 2 ^ t) :
    Ret P w W G mi (q :: t :: σ) (D * (t + 4) + b + 29) (q :: t :: σ)
      (if q ≤ scoreWord x t then 1 else 0) := by
  rintro _ rfl
  rw [hbody]
  obtain ⟨h1, h2, h3, h4⟩ := pow_facts ht
  have hinit := matchInit_runs (P := P) (w := w) (n := D * (t + 4) + b + 29) hG hW ht hqt
  obtain ⟨_, hr1, ⟨j, U, res, dec, rfl, hj, hAj, hU, hres, hdec⟩, hexit⟩ :=
    matchFwd_triple (A := 16 * q + 6 * 2 ^ (t + 5) - 6) hG hW hx hD hd ht (by omega) le_rfl _
      ⟨0, 16 * q + 6 * 2 ^ (t + 5) - 6, 0, 0, rfl, by omega, by simp [codePrefix], by simp; omega,
        by omega, Or.inl ⟨rfl, rfl, by omega⟩⟩
  simp only [Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at hexit
  obtain ⟨rfl, hres'⟩ : dec = 1 ∧ res = _ := by
    rcases hdec with ⟨rfl, -⟩ | h
    · omega
    · exact h
  have hload : P.Runs w W G (.load 5 1) (0 :: j :: σ, [res, U, 2 ^ (t + 5 - j), 0, 1, 0, 0])
      (D * (t + 4) + b + 29) (0 :: j :: σ, [res, U, 2 ^ (t + 5 - j), 0, 1, j, 0]) := by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (show t + 5 - j ≤ t + 5 by omega)
    refine Runs.of_eq (.load ?_ ?_) ?_
    all_goals try simp only [write, List.headD, List.tail, List.getD_cons_succ, List.getD_cons_zero]
    all_goals exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
  obtain ⟨_, hr2, ⟨i, U', rfl, hi, hAi, hU'⟩, hexit2⟩ :=
    matchUndo_triple (A := 16 * q + 6 * 2 ^ (t + 5) - 6) hG hW hx hD hd ht hres le_rfl _
      ⟨j, U, rfl, hj, hAj, by omega⟩
  simp only [Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at hexit2
  obtain rfl : i = 0 := by omega
  simp only [codePrefix, zero_mul, add_zero, Nat.sub_zero] at hAi
  subst hAi
  refine ⟨_, .seq hinit (.seq hr1 (.seq hload (.seq hr2 (matchRestore_runs hG hW ht hqt hres)))),
    rfl, ?_⟩
  simp only [List.getD_cons_zero, hres']
  exact if_congr (le_scoreWord_iff_codePrefix x hx hq hqt).symm rfl rfl

/-! ### The count

Local registers: `0` saturated count `c`, `1` flag of the enumeration, `2` match bit, `3` the
word `q`. The count keeps `q` only across the enumeration steps `F` and `N`; it hands `q` to the
matcher and holds only `c` and the flag while the matcher runs. -/

/-- One source: hand `q` to the matcher, add its bit to the saturated count, go to the next. -/
@[expose] def countStep (N mi k : ℕ) : Stmt :=
  .seq (.store 0 (.reg 3)) <| .seq (.assign 3 (.const 0)) <| .seq (.call 2 mi []) <|
  .seq (.load 3 0) <| .seq (.store 0 (.const 0)) <|
  .seq (.assign 0
    (.sub (.add (.reg 0) (.reg 2)) (.div (.add (.reg 0) (.reg 2)) (.const (k + 1))))) <|
  .seq (.assign 2 (.const 0)) (.call 1 N [])

/-- The count: with `q` in the hand, the number of sources whose word is at least `q`, saturated
at `k`. The sources are enumerated by `F` (to the first) and `N` (to the next, or back). -/
@[expose] def countBody (F N mi k : ℕ) : Stmt :=
  .seq (.load 3 0) <| .seq (.store 0 (.const 0)) <| .seq (.call 1 F []) <|
  .seq (.loop (.const 0) (.reg 1) (countStep N mi k)) (.store 0 (.reg 3))

theorem width_four {c o m q κ p : ℕ} (hc : c < 2 ^ κ) (ho : o ≤ 1) (hm : m ≤ 1) (hq : q < 2 ^ p) :
    width [c, o, m, q] ≤ 2 * κ + 2 * p + 8 := by
  have h1 := width_cons_le [o, m, q] hc
  have h2 := width_cons_le (p := 1) [m, q] (a := o) (by omega)
  have h3 := width_cons_le (p := 1) [q] (a := m) (by omega)
  have h4 := width_cons_le [] hq
  simp only [width_nil] at h4
  omega

theorem countBody_ret {ci F N mi J κ k t q Bm Be : ℕ} {σ : List ℕ} {l : List (List ℕ)}
    {p : List ℕ → Bool} (hbody : P.body ci = countBody F N mi k)
    (hG : 4 * J + 6 + width σ ≤ G) (hGl : ∀ y ∈ l, 4 * J + 6 + width y ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hk : k < 2 ^ κ) (hκ : κ ≤ J) (ht : t ≤ J)
    (hqt : q ≤ 2 ^ t)
    (hF : Ret P w W G F (0 :: t :: σ) Be (0 :: t :: l.headD σ) (if l = [] then 0 else 1))
    (hN : ∀ i (h : i < l.length), Ret P w W G N (0 :: t :: l[i]) Be (0 :: t :: l.getD (i + 1) σ)
      (if i + 1 < l.length then 1 else 0))
    (hM : ∀ y ∈ l, Ret P w W G mi (q :: t :: y) Bm (q :: t :: y) (if p y then 1 else 0)) :
    Ret P w W G ci (q :: t :: σ) (max (2 * κ + 2 * t + 11 + Be) (2 * κ + 9 + Bm)) (q :: t :: σ)
      (min k (l.countP p)) := by
  rintro _ rfl
  rw [hbody]
  have hκJ := Nat.pow_le_pow_right (n := 2) (by norm_num) hκ
  have htJ := Nat.pow_le_pow_right (n := 2) (by norm_num) ht
  have h2 : 2 ^ (J + 10) = 1024 * 2 ^ J := by rw [pow_add]; ring
  have hq1 : q < 2 ^ (t + 1) := by have := Nat.one_le_two_pow (n := t); rw [pow_succ]; omega
  set n := max (2 * κ + 2 * t + 11 + Be) (2 * κ + 9 + Bm) with hn
  have hJ := Nat.lt_two_pow_self (n := J)
  have hstep : ∀ i (hi : i < l.length), P.Runs w W G (countStep N mi k)
      (0 :: t :: l[i], [min k ((l.take i).countP p), 1, 0, q]) n
      (0 :: t :: l.getD (i + 1) σ,
        [min k ((l.take (i + 1)).countP p), if i + 1 < l.length then 1 else 0, 0, q]) := by
    intro i hi
    have hy : l[i] ∈ l := List.getElem_mem hi
    have hGy := hGl _ hy
    have htake : (l.take (i + 1)).countP p = (l.take i).countP p + if p l[i] then 1 else 0 := by
      rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem hi]
      cases h : p l[i] <;> simp [h]
    set c := min k ((l.take i).countP p)
    set bit := if p l[i] then 1 else 0 with hbit
    have hb1 : bit ≤ 1 := by rw [hbit]; split <;> omega
    have hck : c ≤ k := min_le_left _ _
    have hck' : min k ((l.take (i + 1)).countP p) ≤ k := min_le_left _ _
    have hc' : c + bit - (c + bit) / (k + 1) = min k ((l.take (i + 1)).countP p) := by
      rw [htake]
      have : (c + bit) / (k + 1) = if c + bit = k + 1 then 1 else 0 := by
        split
        · rename_i h; rw [h, Nat.div_self (by omega)]
        · exact Nat.div_eq_of_lt (by omega)
      rw [this]; split <;> omega
    have hcM := (hM _ hy).runs_call (i := 2) (r := [c, 1, 0, 0]) (n := n)
      (fits_of hGy hW (by omega) (by omega) (by simp) (by entries))
      (by simp only [write, List.headD, List.tail]
          exact fits_of hGy hW (by omega) (by omega) (by simp) (by entries))
      (by have := width_four (p := 0) (q := 0) (m := 0) (o := 1) (κ := κ) (c := c) (by omega)
            le_rfl (by omega) (by simp)
          omega)
    have hok : (if i + 1 < l.length then 1 else 0) ≤ 1 := by split <;> omega
    have hGn : 4 * J + 6 + width (l.getD (i + 1) σ) ≤ G := by
      rw [List.getD_eq_getElem?_getD]
      cases h : l[i + 1]? with
      | none => simpa using hG
      | some y => simpa using hGl y (List.mem_of_getElem? h)
    have hcN := (hN i hi).runs_call (i := 1)
      (r := [min k ((l.take (i + 1)).countP p), 1, 0, q]) (n := n)
      (fits_of hGy hW (by omega) (by omega) (by simp) (by entries))
      (by simp only [write, List.headD, List.tail]
          exact fits_of hGn hW (by omega) (by omega) (by simp) (by entries))
      (by have := width_four (p := t + 1) (q := q) (m := 0) (o := 1) (κ := κ)
            (c := min k ((l.take (i + 1)).countP p)) (by omega) le_rfl (by omega) hq1
          omega)
    simp only [write, List.headD, List.tail] at hcM hcN
    refine Runs.of_eq (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (Runs.congr hcM ?_ rfl)
      (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
        (Runs.congr hcN ?_ rfl)))))))) rfl
    all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.headD, List.tail, hc', ← hbit]
    all_goals exact fits_of hGy hW (by omega) (by omega) (by simp) (by entries)
  have hloop : ∀ m i (hi : i + m + 1 = l.length),
      P.Runs w W G (.loop (.const 0) (.reg 1) (countStep N mi k))
        (0 :: t :: l[i], [min k ((l.take i).countP p), 1, 0, q]) n
        (0 :: t :: σ, [min k (l.countP p), 0, 0, q]) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have h := hstep i (by omega)
      simp only [show ¬i + 1 < l.length by omega, ↓reduceIte] at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
        show i + 1 = l.length by omega, List.take_length] at h
      exact .loop_lt (by simp [Expr.eval]) h (.loop_ge (h.fits_end) (by simp [Expr.eval]))
    | succ m ih =>
      intro i hi
      have h := hstep i (by omega)
      simp only [show i + 1 < l.length by omega, ↓reduceIte] at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at h
      exact .loop_lt (by simp [Expr.eval]) h (ih (i + 1) (by omega))
  have hF' := hF.runs_call (i := 1) (r := [0, 0, 0, q]) (n := n)
    (fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (by simp only [write, List.headD, List.tail]
        refine fits_of ?_ hW (by omega) (by omega) (by simp) (by split <;> entries)
        cases l with
        | nil => simpa using hG
        | cons y _ => simpa using hGl y List.mem_cons_self)
    (by have := width_four (p := t + 1) (q := q) (m := 0) (o := 0) (κ := κ) (c := 0) (by simp)
          (by omega) (by omega) hq1
        omega)
  simp only [write, List.headD, List.tail] at hF'
  have hL : P.Runs w W G (.loop (.const 0) (.reg 1) (countStep N mi k))
      (0 :: t :: l.headD σ, [0, if l = [] then 0 else 1, 0, q]) n
      (0 :: t :: σ, [min k (l.countP p), 0, 0, q]) := by
    cases l with
    | nil =>
      exact Runs.congr (.loop_ge (x := (0 :: t :: σ, [0, 0, 0, q]))
        (fits_of hG hW (by omega) (by omega) (by simp) (by entries)) (by simp [Expr.eval]))
        (by simp) (by simp)
    | cons y l' => exact Runs.congr (hloop l'.length 0 (by simp)) (by simp) rfl
  refine ⟨_, .seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.seq (Runs.congr hF' ?_ rfl)
    (.seq hL (.store ?_ ?_)))), rfl, rfl⟩
  all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.headD, List.tail]
  all_goals exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)

/-! ### The scan

Local registers: `0` the word `q`, `1` the last count, `2` found flag, `3` and `4` scratch. The
scan hands `q` to the count and keeps only the last count (below `k`) while it runs. -/

/-- One word: hand `q` to the count; stop if at least `k` sources reach it, else lower `q`. -/
@[expose] def scanStep (ci k : ℕ) : Stmt :=
  .seq (.store 0 (.reg 0)) <| .seq (.assign 0 (.const 0)) <| .seq (.call 1 ci []) <|
  .seq (.load 0 0) <| .seq (.store 0 (.const 0)) <|
  .ite (.reg 1) (.const k) (.assign 0 (.sub (.reg 0) (.const 1))) (.assign 2 (.const 1))

/-- The scan at the precision `t` in the place: `thresholdScan` from the word `2 ^ t`. -/
@[expose] def scanBody (ci k : ℕ) : Stmt :=
  .seq (.load 4 1) <| .seq (.assign 0 (.const 1)) <| .seq (.loop (.reg 3) (.reg 4) (double 0 3)) <|
  .seq (.assign 3 (.const 0)) <| .seq (.assign 4 (.const 0)) <|
  .loop (.add (.reg 2) (.sub (.const 1) (.reg 0))) (.const 1) (scanStep ci k)

theorem scanBody_ret {si ci J κ k t Bc : ℕ} {σ : List ℕ} {cnt : ℕ → ℕ}
    (hbody : P.body si = scanBody ci k) (hG : 4 * J + 6 + width σ ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (hk : k < 2 ^ κ) (hκ : κ ≤ J) (ht : t ≤ J)
    (hcnt : ∀ q, cnt q ≤ k)
    (hC : ∀ q, 0 < q → q ≤ 2 ^ t → Ret P w W G ci (q :: t :: σ) Bc (q :: t :: σ) (cnt q)) :
    Ret P w W G si (0 :: t :: σ) (Bc + 2 * κ + 6) (0 :: t :: σ) (thresholdScan cnt k (2 ^ t)) := by
  rintro _ rfl
  rw [hbody]
  have hκJ := Nat.pow_le_pow_right (n := 2) (by norm_num) hκ
  have htJ := Nat.pow_le_pow_right (n := 2) (by norm_num) ht
  have h2 : 2 ^ (J + 10) = 1024 * 2 ^ J := by rw [pow_add]; ring
  have hJ := Nat.lt_two_pow_self (n := J)
  have hloop : ∀ q c, q ≤ 2 ^ t → c ≤ k → ∃ c' f', c' ≤ k ∧ f' ≤ 1 ∧
      P.Runs w W G (.loop (.add (.reg 2) (.sub (.const 1) (.reg 0))) (.const 1) (scanStep ci k))
        (0 :: t :: σ, [q, c, 0, 0, 0]) (Bc + 2 * κ + 6)
        (0 :: t :: σ, [thresholdScan cnt k q, c', f', 0, 0]) := by
    intro q
    induction q with
    | zero =>
      intro c _ hc
      exact ⟨c, 0, hc, by omega, .loop_ge (fits_of hG hW (by omega) (by omega) (by simp)
        (by entries)) (by simp [Expr.eval])⟩
    | succ q ih =>
      intro c hq hc
      have hcall := (hC (q + 1) (by omega) hq).runs_call (i := 1) (r := [0, c, 0, 0, 0])
        (n := Bc + 2 * κ + 6)
        (fits_of hG hW (by omega) (by omega) (by simp) (by entries))
        (by simp only [write, List.headD, List.tail]
            exact fits_of hG hW (by omega) (by omega) (by simp) (by have := hcnt (q + 1); entries))
        (by have := width_cons_le [0, 0, 0] (p := κ) (a := c) (by omega)
            simp only [width_zero_cons, width_nil] at this ⊢
            omega)
      simp only [write, List.headD, List.tail] at hcall
      have ha := hcnt (q + 1)
      by_cases hlt : cnt (q + 1) < k
      · obtain ⟨c', f', hc', hf', hr⟩ := ih (cnt (q + 1)) (by omega) ha
        refine ⟨c', f', hc', hf', .loop_lt (x₁ := (0 :: t :: σ, [q, cnt (q + 1), 0, 0, 0]))
          (by simp [Expr.eval]) ?_
          (by simpa [thresholdScan, show ¬k ≤ cnt (q + 1) by omega] using hr)⟩
        refine .seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (Runs.congr hcall ?_ rfl)
          (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.ite_lt ?_ (.assign ?_ ?_))))))
        all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
          List.tail, Nat.add_sub_cancel]
        all_goals first
          | omega
          | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
      · have hts : thresholdScan cnt k (q + 1) = q + 1 := by
          simp [thresholdScan, show k ≤ cnt (q + 1) by omega]
        rw [hts]
        refine ⟨cnt (q + 1), 1, ha, le_rfl, .loop_lt (by simp [Expr.eval]) ?_
          (.loop_ge ?_ (by simp [Expr.eval]))⟩
        · refine Runs.of_eq (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_)
            (.seq (Runs.congr hcall ?_ rfl)
            (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.ite_ge ?_ (.assign ?_ ?_))))))) ?_
          all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
            List.headD, List.tail]
          all_goals first
            | omega
            | exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
        · exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)
  have hd := runs_double (P := P) (w := w) (n := Bc + 2 * κ + 6) (x := 0) (y := 3) (a := .reg 3)
    (b := .reg 4) (g := 0 :: t :: σ) (m := t) (st := fun i => [2 ^ i, 0, 0, i, t])
    (fun i _ => by simp [write]; ring)
    (fun i _ => by simp [Expr.eval])
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi
      exact fits_of hG hW (by omega) (by omega) (by simp) (by entries))
    (fun i hi => by
      have := Nat.pow_le_pow_right (n := 2) (by norm_num) hi.le
      exact fits_of hG hW (by omega) (by omega) (by simp [write]) (by
        simp only [write, List.tail, List.getD_cons_zero]
        entries))
  obtain ⟨c', f', -, -, hr⟩ := hloop (2 ^ t) 0 le_rfl (Nat.zero_le _)
  refine ⟨_, .seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (Runs.congr hd ?_ rfl)
    (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_) (Runs.congr hr ?_ rfl))))), rfl, rfl⟩
  all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.headD, List.tail, pow_zero]
  all_goals exact fits_of hG hW (by omega) (by omega) (by simp) (by entries)

/-! ### The rank digit

Local registers: `0` result, `1` residue at precision `t`, `2` flag `t > 0`, `3` scratch. -/

/-- The code of the clipped centered residue `m`. -/
@[expose] def digitOut (m : ℕ) : ℕ := if 6 < m then (if 8 < m then m - 10 else 12) else m + 6

theorem code_decode (r1 r2 t : ℕ) (h1 : r1 < 16) (h2 : r2 < 16) :
    code (max (-6) (min 6 (decodeDiffResidue 4 (r1 : ℤ) (r2 : ℤ) t))) =
      digitOut (if t = 0 then r1 else (r1 + 32 - 2 * r2) % 16) := by
  cases t <;> simp only [decodeDiffResidue, centeredResidue, code, digitOut] <;> norm_num <;>
    split_ifs <;> omega

/-- Output the code of `digitOut` of local register `0`. -/
@[expose] def outStmt : Stmt :=
  .ite (.const 6) (.reg 0) (.ite (.const 8) (.reg 0) (.assign 0 (.sub (.reg 0) (.const 10)))
    (.assign 0 (.const 12))) (.assign 0 (.add (.reg 0) (.const 6)))

/-- The rank digit at the precision `t` in the place: run the scan at `t` and at `t - 1` and
decode a digit from the two residues modulo 16. -/
@[expose] def rankBody (si : ℕ) : Stmt :=
  .seq (.call 1 si []) <| .seq (.assign 1 (.mod (.reg 1) (.const 16))) <| .seq (.load 3 1) <|
  .seq (.ite (.const 0) (.reg 3) (.seq (.store 1 (.sub (.reg 3) (.const 1))) (.assign 2 (.const 1)))
    .skip) <|
  .seq (.assign 3 (.const 0)) <| .seq (.call 0 si []) <| .seq (.load 3 1) <|
  .seq (.store 1 (.add (.reg 3) (.reg 2))) <| .seq (.assign 3 (.const 0)) <|
  .seq (.assign 0
    (.mod (.sub (.add (.reg 1) (.const 32)) (.mul (.const 2) (.mod (.reg 0) (.const 16))))
    (.const 16))) <|
  .seq (.ite (.reg 2) (.const 1) (.assign 0 (.reg 1)) .skip) outStmt

theorem runs_out {g : List ℕ} {m n : ℕ} {r : List ℕ} (hm : m < 16)
    (hfit : ∀ v ≤ 16, Fits W G (g, v :: r)) :
    P.Runs w W G outStmt (g, m :: r) n (g, digitOut m :: r) := by
  unfold outStmt digitOut
  by_cases h6 : 6 < m
  · by_cases h8 : 8 < m
    · refine Runs.of_eq (.ite_lt ?_ (.ite_lt ?_ (.assign (hfit m hm.le) ?_))) ?_
      all_goals simp only [write, Expr.eval, List.getD_cons_zero, List.tail, h6, h8, ite_true]
      first | omega | exact hfit _ (by omega)
    · refine Runs.of_eq (.ite_lt ?_ (.ite_ge ?_ (.assign (hfit m hm.le) ?_))) ?_
      all_goals simp only [write, Expr.eval, List.getD_cons_zero, List.tail, h6, h8, ite_true,
        ite_false]
      all_goals first | omega | exact hfit _ (by omega)
  · refine Runs.of_eq (.ite_ge ?_ (.assign (hfit m hm.le) ?_)) ?_
    all_goals simp only [write, Expr.eval, List.getD_cons_zero, List.tail, h6, ite_false]
    all_goals first | omega | exact hfit _ (by omega)

theorem rankBody_ret {ri si J t Bs : ℕ} {σ : List ℕ} {Nf : ℕ → ℕ}
    (hbody : P.body ri = rankBody si) (hG : 4 * J + 6 + width σ ≤ G)
    (hW : 7 * (2 * (J + 10) + 1) ≤ W) (ht : t ≤ J) (hNf : ∀ t' ≤ t, Nf t' ≤ 2 ^ J)
    (hS : ∀ t' ≤ t, Ret P w W G si (0 :: t' :: σ) Bs (0 :: t' :: σ) (Nf t')) :
    Ret P w W G ri (0 :: t :: σ) (Bs + 15) (0 :: t :: σ)
      (digitOut (if t = 0 then Nf t % 16 else (Nf t % 16 + 32 - 2 * (Nf (t - 1) % 16)) % 16)) := by
  rintro _ rfl
  rw [hbody]
  have h2 : 2 ^ (J + 10) = 1024 * 2 ^ J := by rw [pow_add]; ring
  have hJ := Nat.lt_two_pow_self (n := J)
  have hN1 := hNf t le_rfl
  have hfit : ∀ r : List ℕ, r.length ≤ 7 → (∀ v ∈ r, v < 2 ^ (J + 10)) → ∀ j ≤ J,
      Fits W G (0 :: j :: σ, r) := fun r hl hr j hj => fits_of hG hW (by omega) hj hl hr
  have hc1 := (hS t le_rfl).runs_call (i := 1) (r := []) (n := Bs + 15)
    (hfit _ (by simp) (by simp) _ ht)
    (hfit _ (by simp [write]) (by simp only [write, List.headD, List.tail]; entries) _ ht)
    (by simp only [width_nil]; omega)
  simp only [write, List.headD, List.tail] at hc1
  have hr1 : Nf t % 16 < 16 := Nat.mod_lt _ (by norm_num)
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · have hc2 := (hS 0 le_rfl).runs_call (i := 0) (r := [0, Nf 0 % 16, 0, 0]) (n := Bs + 15)
      (hfit _ (by simp) (by entries) _ ht)
      (hfit _ (by simp [write]) (by simp only [write, List.tail]; entries) _ ht)
      (by have := width_cons_le [0, 0] (p := 4) (a := Nf 0 % 16) (by norm_num; omega)
          simp only [width_zero_cons, width_nil] at this ⊢
          omega)
    simp only [write, List.tail] at hc2
    refine ⟨_, .seq (Runs.congr hc1 rfl rfl) (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_)
      (.seq (.ite_ge ?_ (.skip ?_)) (.seq (.assign ?_ ?_) (.seq (Runs.congr hc2 ?_ rfl)
      (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.ite_lt ?_ (.assign ?_ ?_))
        (Runs.congr (runs_out (m := Nf 0 % 16) (r := [Nf 0 % 16, 0, 0]) hr1
          fun v hv => hfit _ (by simp) (by entries) _ ht) ?_ rfl))))))))))), rfl, by simp⟩
    all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.headD, List.tail, Nat.add_zero]
    all_goals first
      | omega
      | exact hfit _ (by simp) (by entries) _ ht
  · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hN2 := hNf t' (by omega)
    have hc2 := (hS t' (by omega)).runs_call (i := 0) (r := [0, Nf (t' + 1) % 16, 1, 0])
      (n := Bs + 15)
      (hfit _ (by simp) (by entries) _ (by omega))
      (hfit _ (by simp [write]) (by simp only [write, List.tail]; entries) _ (by omega))
      (by have h1 := width_cons_le [1, 0] (p := 4) (a := Nf (t' + 1) % 16) (by norm_num; omega)
          have h2 := width_cons_le [0] (p := 1) (a := 1) (by norm_num)
          simp only [width_zero_cons, width_nil] at h1 h2 ⊢
          omega)
    simp only [write, List.tail] at hc2
    have hm : (Nf (t' + 1) % 16 + 32 - 2 * (Nf t' % 16)) % 16 < 16 := Nat.mod_lt _ (by norm_num)
    refine ⟨_, .seq (Runs.congr hc1 rfl rfl) (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_)
      (.seq (.ite_lt ?_ (.seq (.store ?_ ?_) (.assign ?_ ?_))) (.seq (.assign ?_ ?_)
      (.seq (Runs.congr hc2 ?_ rfl)
      (.seq (.load ?_ ?_) (.seq (.store ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.ite_ge ?_ (.skip ?_))
        (Runs.congr (runs_out (m := (Nf (t' + 1) % 16 + 32 - 2 * (Nf t' % 16)) % 16)
          (r := [Nf (t' + 1) % 16, 1, 0]) hm
          fun v hv => hfit _ (by simp) (by entries) _ ht) ?_ rfl))))))))))), rfl, by simp⟩
    all_goals try simp only [write, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
      List.headD, List.tail, Nat.add_sub_cancel]
    all_goals first
      | omega
      | exact hfit _ (by simp) (by entries) _ (by omega)

/-! ### One level -/

/-- The rank digit at the state `σ`: the pilot's digit over the sources `srcs σ`, whose score
digits are `x`. -/
@[expose] def rankDigit (srcs : List ℕ → List (List ℕ)) (x : List ℕ → ℕ → ℤ) (k : ℕ)
    (σ : List ℕ) (t : ℕ) : ℤ :=
  scoreBucketRankDigit (fun j q => (srcs σ).countP fun y => scoreWord (x y) j = q) k t

theorem abs_rankDigit_le (srcs : List ℕ → List (List ℕ)) (x : List ℕ → ℕ → ℤ) (k : ℕ)
    (σ : List ℕ) (t : ℕ) : |rankDigit srcs x k σ t| ≤ 6 := by
  simp only [rankDigit, scoreBucketRankDigit]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- **One level.** If the digit procedure `d` answers the score digits `x` at all places up to
`Jd` within the budget `D j + b`, and the enumeration steps `F`, `N` need at most `b`, then the
rank procedure `ri` answers the rank digits at all precisions `t ≤ Jd - 4` within the budget
`D t + (b + 4 D + 4 κ + 59)`, where `k < 2 ^ κ`: the same form, with the constant raised by an
amount that does not depend on `t`. -/
theorem level_ret {ri si ci mi d F N J Jd κ k D b Be : ℕ} {Ok : List ℕ → Prop}
    {srcs : List ℕ → List (List ℕ)} {x : List ℕ → ℕ → ℤ}
    (hr : P.body ri = rankBody si) (hs : P.body si = scanBody ci k)
    (hc : P.body ci = countBody F N mi k) (hm : P.body mi = matchBody d)
    (hG : ∀ σ, Ok σ → 4 * J + 6 + width σ ≤ G) (hW : 7 * (2 * (J + 10) + 1) ≤ W)
    (hk : k < 2 ^ κ) (hκ : κ ≤ J) (hD : 4 ≤ D) (hBe : Be ≤ b) (hJd : Jd ≤ J)
    (hsrc : ∀ σ, Ok σ → ∀ y ∈ srcs σ, Ok y) (hx : ∀ σ j, |x σ j| ≤ 6)
    (hd : ∀ σ, Ok σ → ∀ j ≤ Jd,
      Ret P w W G d (0 :: j :: σ) (D * j + b) (0 :: j :: σ) (code (x σ j)))
    (hF : ∀ σ, Ok σ → ∀ t ≤ J, Ret P w W G F (0 :: t :: σ) Be (0 :: t :: (srcs σ).headD σ)
      (if srcs σ = [] then 0 else 1))
    (hN : ∀ σ, Ok σ → ∀ t ≤ J, ∀ i (h : i < (srcs σ).length),
      Ret P w W G N (0 :: t :: (srcs σ)[i]) Be (0 :: t :: (srcs σ).getD (i + 1) σ)
        (if i + 1 < (srcs σ).length then 1 else 0))
    {σ : List ℕ} (hσ : Ok σ) {t : ℕ} (ht : t + 4 ≤ Jd) :
    Ret P w W G ri (0 :: t :: σ) (D * t + (b + 4 * D + 4 * κ + 59)) (0 :: t :: σ)
      (code (rankDigit srcs x k σ t)) := by
  set l := srcs σ
  let word (t' : ℕ) (y : List ℕ) := scoreWord (x y) t'
  let Nf (t' : ℕ) := thresholdScan (fun q => min k (l.countP fun y => q ≤ word t' y)) k (2 ^ t')
  have hDt : ∀ t' ≤ t, D * (t' + 4) ≤ D * (t + 4) := fun t' h => Nat.mul_le_mul_left _ (by omega)
  have hDt2 : 2 * (t + 4) ≤ D * (t + 4) := Nat.mul_le_mul_right _ (by omega)
  -- the scans at all precisions up to `t`
  have hS : ∀ t' ≤ t, Ret P w W G si (0 :: t' :: σ) (D * (t + 4) + b + 4 * κ + 44) (0 :: t' :: σ)
      (Nf t') := by
    intro t' ht'
    have hmatch : ∀ y ∈ l, ∀ q, 0 < q → q ≤ 2 ^ t' → Ret P w W G mi (q :: t' :: y)
        (D * (t' + 4) + b + 29) (q :: t' :: y) (if decide (q ≤ word t' y) then 1 else 0) := by
      intro y hy q hq hqt
      simpa using matchBody_ret hm (hG y (hsrc σ hσ y hy)) hW (hx y) hD
        (fun j hj => hd y (hsrc σ hσ y hy) j (by omega)) (by omega) hq hqt
    have := scanBody_ret (cnt := fun q => min k (l.countP fun y => q ≤ word t' y)) hs (hG σ hσ) hW
      hk hκ (by omega) (fun q => min_le_left _ _) fun q hq hqt =>
        (countBody_ret hc (hG σ hσ) (fun y hy => hG y (hsrc σ hσ y hy)) hW hk hκ (by omega) hqt
          (hF σ hσ t' (by omega)) (hN σ hσ t' (by omega)) (hmatch · · q hq hqt)).mono
          (n' := D * (t + 4) + b + 2 * κ + 38)
          (max_le (by omega) (by have := hDt t' ht'; omega))
    exact this.mono (by omega)
  have hNf : ∀ t' ≤ t, Nf t' ≤ 2 ^ J := fun t' ht' =>
    (thresholdScan_le _ _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hR := rankBody_ret hr (hG σ hσ) hW (by omega) hNf hS
  have hres : ∀ t', ((scoreBucketScan (fun q => l.countP fun y => scoreWord (x y) t' = q)
      (2 ^ t') k : ℕ) : ℤ) % 16 = ((Nf t' % 16 : ℕ) : ℤ) := by
    intro t'
    rw [← thresholdScan_eq_scoreBucketScan l (word t') k (2 ^ t') fun _ _ => min_le_left _ _]
    push_cast
    rfl
  have hv : code (rankDigit srcs x k σ t) =
      digitOut (if t = 0 then Nf t % 16 else (Nf t % 16 + 32 - 2 * (Nf (t - 1) % 16)) % 16) := by
    simp only [rankDigit, scoreBucketRankDigit]
    rw [hres, hres]
    exact code_decode _ _ _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  rw [hv]
  have : D * (t + 4) = D * t + 4 * D := by ring
  exact hR.mono (by omega)

/-! ### Nested levels -/

/-- The digits of nested levels: level `0` is the base `x₀`; level `ℓ + 1` is the rank digit over
the sources `srcs ℓ` of the digits of level `ℓ`. -/
@[expose] def tower (srcs : ℕ → List ℕ → List (List ℕ)) (x₀ : List ℕ → ℕ → ℤ) (k : ℕ) :
    ℕ → List ℕ → ℕ → ℤ
  | 0 => x₀
  | ℓ + 1 => rankDigit (srcs ℓ) (tower srcs x₀ k ℓ) k

/-- The program holds `L` levels above a base digit procedure at `0`: level `ℓ + 1` has its rank,
scan, count and matcher at `4 ℓ + 1, …, 4 ℓ + 4`, its enumeration steps at `F ℓ`, `N ℓ`, and its
matcher asks the digit procedure of level `ℓ`, which is `4 ℓ - 3` (`0` for `ℓ = 0`). -/
@[expose] def Layout (P : WithCalls) (k : ℕ) (F N : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ ℓ < L, P.body (4 * ℓ + 1) = rankBody (4 * ℓ + 2) ∧ P.body (4 * ℓ + 2) = scanBody (4 * ℓ + 3) k ∧
    P.body (4 * ℓ + 3) = countBody (F ℓ) (N ℓ) (4 * ℓ + 4) k ∧
    P.body (4 * ℓ + 4) = matchBody (4 * ℓ - 3)

/-- **Nested levels.** With a base digit procedure of budget `D j + b`, the digit procedure of
level `ℓ` answers the digits of `tower` at precisions `t ≤ J - 4 ℓ` within the budget
`D t + b + ℓ (4 D + 4 κ + 59)`. The waiting registers that a level adds are bounded by a constant
that does not depend on the precision: the bucket word never waits in a frame of the scan or of
the count during a digit request. -/
theorem tower_ret {L J κ k D b Be : ℕ} {F N : ℕ → ℕ} {Ok : List ℕ → Prop}
    {srcs : ℕ → List ℕ → List (List ℕ)} {x₀ : List ℕ → ℕ → ℤ} (hL : Layout P k F N L)
    (hG : ∀ σ, Ok σ → 4 * J + 6 + width σ ≤ G) (hW : 7 * (2 * (J + 10) + 1) ≤ W)
    (hk : k < 2 ^ κ) (hκ : κ ≤ J) (hD : 4 ≤ D) (hBe : Be ≤ b)
    (hsrc : ∀ ℓ σ, Ok σ → ∀ y ∈ srcs ℓ σ, Ok y) (hx₀ : ∀ σ j, |x₀ σ j| ≤ 6)
    (hd₀ : ∀ σ, Ok σ → ∀ j ≤ J,
      Ret P w W G 0 (0 :: j :: σ) (D * j + b) (0 :: j :: σ) (code (x₀ σ j)))
    (hF : ∀ ℓ σ, Ok σ → ∀ t ≤ J, Ret P w W G (F ℓ) (0 :: t :: σ) Be
      (0 :: t :: (srcs ℓ σ).headD σ) (if srcs ℓ σ = [] then 0 else 1))
    (hN : ∀ ℓ σ, Ok σ → ∀ t ≤ J, ∀ i (h : i < (srcs ℓ σ).length),
      Ret P w W G (N ℓ) (0 :: t :: (srcs ℓ σ)[i]) Be (0 :: t :: (srcs ℓ σ).getD (i + 1) σ)
        (if i + 1 < (srcs ℓ σ).length then 1 else 0)) :
    ∀ ℓ ≤ L, ∀ σ, Ok σ → ∀ t, t + 4 * ℓ ≤ J →
      Ret P w W G (4 * ℓ - 3) (0 :: t :: σ) (D * t + (b + ℓ * (4 * D + 4 * κ + 59)))
        (0 :: t :: σ) (code (tower srcs x₀ k ℓ σ t)) := by
  intro ℓ
  induction ℓ with
  | zero => intro _ σ hσ t ht; simpa [tower] using hd₀ σ hσ t (by omega)
  | succ ℓ ih =>
    intro hℓ σ hσ t ht
    obtain ⟨hr, hs, hc, hm⟩ := hL ℓ (by omega)
    have hx : ∀ σ j, |tower srcs x₀ k ℓ σ j| ≤ 6 := by
      cases ℓ with
      | zero => exact hx₀
      | succ ℓ => exact abs_rankDigit_le _ _ _
    have := level_ret (Jd := J - 4 * ℓ) (b := b + ℓ * (4 * D + 4 * κ + 59)) hr hs hc hm hG hW hk
      hκ hD (by omega) (by omega) (hsrc ℓ) hx
      (fun σ hσ j hj => ih (by omega) σ hσ j (by omega)) (hF ℓ) (hN ℓ) hσ (t := t) (by omega)
    rw [show 4 * (ℓ + 1) - 3 = 4 * ℓ + 1 by omega]
    exact this.mono (by ring_nf; omega)

/-- A program with one level over a constant base digit and no sources, to check that the
hypotheses of `tower_ret` can be met. -/
private def demo : WithCalls where
  procs := [.assign 0 (.const 6), rankBody 2, scanBody 3 1, countBody 5 6 4 1, matchBody 0, .skip,
    .skip]

private example (w : List Bool) (t : ℕ) (ht : t + 4 ≤ 8) :
    Ret demo w 300 100 1 [0, t] (4 * t + 79) [0, t]
      (code (tower (fun _ _ => []) (fun _ _ => 0) 1 1 [] t)) := by
  have h := tower_ret (P := demo) (w := w) (W := 300) (G := 100) (L := 1) (J := 8) (κ := 1) (k := 1)
    (D := 4) (b := 0) (Be := 0) (F := fun _ => 5) (N := fun _ => 6) (Ok := (· = []))
    (srcs := fun _ _ => []) (x₀ := fun _ _ => 0)
    (fun ℓ hℓ => by obtain rfl : ℓ = 0 := by omega
                    exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun σ hσ => by subst hσ; simp) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
    (by simp) (by simp)
    (fun σ hσ j hj => by
      subst hσ
      rintro _ rfl
      exact ⟨_, .assign (fits_of (J := 8) (by simp) (by norm_num) (by norm_num) hj (by simp)
        (by simp)) (fits_of (J := 8) (by simp) (by norm_num) (by norm_num) hj (by simp [write])
        (by simp [write, Expr.eval])), rfl, rfl⟩)
    (fun ℓ σ hσ t ht => by
      subst hσ
      rintro _ rfl
      exact ⟨_, .skip (fits_of (J := 8) (by simp) (by norm_num) (by norm_num) ht (by simp)
        (by simp)), rfl, rfl⟩)
    (fun ℓ σ hσ t ht i hi => by simp at hi)
    1 le_rfl [] rfl t (by omega)
  simpa using h

end Turing.CounterProgram.WithCalls.BucketRank
