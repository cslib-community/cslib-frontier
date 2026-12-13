/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Count
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native collision queries and least-prime collision searches

This module builds the complete native least-prime search used by Chan–He modulus selection:
`CountTriple.program` runs three charged collision-counting calls, `CollisionTest.program`
checks the three scaled collision thresholds, `Query.program` composes them into a complete
candidate query, and `Search.program` scans a prime bitmap in increasing order, retaining the
first accepted candidate or returning one to match `minOrOne`.

## Main definitions

* `CountTriple.program`: three complete native collision-count calls.
* `CollisionTest.program`: native test of all three scaled collision inequalities.
* `Query.program`: the complete native collision-count and threshold query.
* `Search.program`: a fixed native prime search using charged collision queries.

## Main results

* `CountTriple.exec`: exact counts for all three sets and charged total time.
* `CollisionTest.exec`: the exact acceptance flag in at most thirteen instructions.
* `Query.exec`: exact three-inequality acceptance, input frame, and instruction bound.
* `Search.exec`: exact minimum/default selection with native fits, frames, and charged cost.
* `Search.preserves_caller`: the upper five caller registers are preserved.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.CountTriple

open Cslib.WordRAM Cslib.WordRAM.Signed

/-- Run one full count call on each of the three arrays. -/
def program : Code .standard 64 :=
  .seq (CountCall.program 0) (.seq (CountCall.program 1) (CountCall.program 2))

/-- Count collisions in all three injectively enumerated sets in at most
`34(n₀+n₁+n₂)+15M+72` instructions, excluding halt. All caller registers except the
three results are preserved, as is all memory before the counting workspace. -/
theorem exec {w M : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ) (hM : 0 < M)
    (hmod : GenericRAM.Signed.Fits w (M : ℤ))
    (hmodreg : x.regs CountCall.modulus = encode (M : ℤ))
    (hfit : ∀ j i, i < x.regs (CountCall.length j) → GenericRAM.Signed.Fits w (values j i))
    (hs : ∀ j, Fits (w + 2) (x.regs (CountCall.source j) + x.regs (CountCall.length j)))
    (hk : ∀ j, Fits (w + 2) (x.regs CountCall.scratch + x.regs (CountCall.length j)))
    (hd : Fits (w + 2) (x.regs CountCall.histogram + M))
    (ht : ∀ j, Fits (w + 2) (x.regs (CountCall.length j) * x.regs (CountCall.length j) +
      x.regs (CountCall.length j) + 1))
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hkd : ∀ j, x.regs CountCall.scratch + x.regs (CountCall.length j) ≤
      x.regs CountCall.histogram)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y
        (34 * (x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
          x.regs (CountCall.length 2)) + 15 * M + 72) ∧
      (∀ j, y.regs (CountCall.result j) = Cslib.Algorithms.ThreeSum.ChanHe.coll
        ((Finset.range (x.regs (CountCall.length j))).image (values j)) M) ∧
      (∀ i, (28 ≤ i.val ∧ i.val < 37) ∨ 40 ≤ i.val → y.regs i = x.regs i) ∧
      ∀ a < x.regs CountCall.scratch, y.mem a = x.mem a := by
  let P (i : Fin 64) : Prop := (28 ≤ i.val ∧ i.val < 37) ∨ 40 ≤ i.val
  let R (y : Data 64) : Prop := (∀ i, P i → y.regs i = x.regs i) ∧
    ∀ a < x.regs CountCall.scratch, y.mem a = x.mem a
  have hcall (j : Fin 3) (y : Data 64) (hy : R y) :
      ∃ z, ExecWithin (w + 2) (CountCall.program j) y z
          (34 * x.regs (CountCall.length j) + 5 * M + 24) ∧ R z ∧
        z.regs (CountCall.result j) = Cslib.Algorithms.ThreeSum.ChanHe.coll
          ((Finset.range (x.regs (CountCall.length j))).image (values j)) M ∧
        ∀ i, 28 ≤ i.val → i ≠ CountCall.result j → z.regs i = y.regs i := by
    obtain ⟨hr, hm⟩ := hy
    have hl := hr (CountCall.length j) (by fin_cases j <;> decide)
    have hb := hr (CountCall.source j) (by fin_cases j <;> decide)
    have hws := hr CountCall.scratch (by decide)
    have hwh := hr CountCall.histogram (by decide)
    have hwm : y.regs CountCall.modulus = encode (M : ℤ) := by regs_frame
    obtain ⟨z, he, hzm, hzv, hzr⟩ := CountCall.exec j y (values j) hM hmod hwm
      (by simpa only [hl] using hfit j) (by simpa only [hb, hl] using hs j)
      (by simpa only [hws, hl] using hk j) (by simpa only [hwh] using hd)
      (by simpa only [hl] using ht j) (by simpa only [hb, hl, hws] using hsk j)
      (by simpa only [hws, hl, hwh] using hkd j)
      (fun i hi => by
        rw [hb, hm _ (by have := hsk j; omega)]; exact hinput j i (hl ▸ hi))
      (by simpa only [hl] using hinj j)
    refine ⟨z, by simpa only [hl] using he, ⟨fun i hi => (hzr i (by dsimp [P] at hi; omega)
      fun heq => ?_).trans (hr i hi), fun a ha => ?_⟩, by simpa only [hl] using hzv, hzr⟩
    · fin_cases j <;> exact absurd (heq ▸ hi) (by decide)
    · rw [hzm, Count.memory_before]
      exacts [hm a ha, hws.symm ▸ ha, by have := hkd j; omega]
  have hx : R x := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨a, ha, hRa, hva, hfa⟩ := hcall 0 x hx
  obtain ⟨b, hb, hRb, hvb, hfb⟩ := hcall 1 a hRa
  obtain ⟨c, hc, hRc, hvc, hfc⟩ := hcall 2 b hRb
  exact ⟨c, (ha.seq (hb.seq hc)).mono (by omega), fun j => by fin_cases j <;> regs_frame, hRc⟩

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.CountTriple

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.CollisionTest

open Cslib.WordRAM

/-- Number of candidate primes. -/
abbrev card : Fin 64 := 42
/-- Threshold for one of the three sets. -/
def threshold (j : Fin 3) : Fin 64 := ⟨44 + j.val, by omega⟩
/-- Constant zero. -/
abbrev zero : Fin 64 := 52
/-- Collision count times the number of candidate primes. -/
abbrev scaled : Fin 64 := 57
/-- Acceptance flag. -/
abbrev good : Fin 64 := 58

/-- One charged multiplication and comparison, retaining a previously false flag. -/
def compare (j : Fin 3) : Code .standard 64 :=
  let value := CountCall.result j
  let cutoff := threshold j
  ram[ scaled ← value * card;
    if cutoff < scaled then [ good ← zero ] else [ good ← good ] ]

/-- Initialize a true flag and test all three supplied collision counts. -/
def program : Code .standard 64 :=
  .seq (ram[ good ← #1 ]) (.seq (compare 0) (.seq (compare 1) (compare 2)))

private theorem exec_compare {w : ℕ} (j : Fin 3) (x : Data 64)
    (hz : x.regs zero = 0)
    (hfit : Fits w (x.regs (CountCall.result j) * x.regs card)) :
    ∃ y, ExecWithin w (compare j) x y 4 ∧
      y.regs good = (if x.regs (CountCall.result j) * x.regs card ≤ x.regs (threshold j)
        then x.regs good else 0) ∧ y.mem = x.mem ∧
      ∀ i, i ≠ scaled → i ≠ good → y.regs i = x.regs i := by
  have hcut : (x.set scaled (x.regs (CountCall.result j) * x.regs card)).regs (threshold j) =
      x.regs (threshold j) := by fin_cases j <;> rfl
  wram_exec [compare, hz, hcut] <;>
    exact ⟨by wram_simp; split_ifs <;> omega, by wram_simp,
      fun i hs hg => by wram_simp [Function.update_of_ne hs, Function.update_of_ne hg]⟩

/-- Test all three inequalities with a shared acceptance flag. The only written registers
are `scaled` and `good`; memory and every other caller register are unchanged. -/
theorem exec {w : ℕ} (x : Data 64) (h1 : Fits w 1) (hz : x.regs zero = 0)
    (hfit : ∀ j, Fits w (x.regs (CountCall.result j) * x.regs card)) :
    ∃ y, ExecWithin w program x y 13 ∧
      y.regs good = (if
        x.regs (CountCall.result 0) * x.regs card ≤ x.regs (threshold 0) ∧
        x.regs (CountCall.result 1) * x.regs card ≤ x.regs (threshold 1) ∧
        x.regs (CountCall.result 2) * x.regs card ≤ x.regs (threshold 2) then 1 else 0) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ scaled → i ≠ good → y.regs i = x.regs i := by
  let R (y : Data 64) : Prop := y.mem = x.mem ∧
    ∀ i, i ≠ scaled → i ≠ good → y.regs i = x.regs i
  have hcall (j : Fin 3) (y : Data 64) (hy : R y) :
      ∃ z, ExecWithin w (compare j) y z 4 ∧ R z ∧
        z.regs good = (if x.regs (CountCall.result j) * x.regs card ≤ x.regs (threshold j)
          then y.regs good else 0) := by
    obtain ⟨hm, hr⟩ := hy
    have hvalue : y.regs (CountCall.result j) = x.regs (CountCall.result j) :=
      hr _ (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    have hcard : y.regs card = x.regs card := hr _ (by decide) (by decide)
    have hcut : y.regs (threshold j) = x.regs (threshold j) :=
      hr _ (by fin_cases j <;> decide) (by fin_cases j <;> decide)
    obtain ⟨z, he, hf, hzm, hzr⟩ := exec_compare j y
      (by regs_frame)
      (by simpa only [hvalue, hcard] using hfit j)
    exact ⟨z, he, ⟨hzm.trans hm, fun i hs hg => (hzr i hs hg).trans (hr i hs hg)⟩,
      by simpa only [hvalue, hcard, hcut] using hf⟩
  let x₀ := x.set good 1
  have hx₀ : R x₀ := ⟨rfl, fun i _ hg => Function.update_of_ne hg _ _⟩
  obtain ⟨a, ha, hRa, hfa⟩ := hcall 0 x₀ hx₀
  obtain ⟨b, hb, hRb, hfb⟩ := hcall 1 a hRa
  obtain ⟨c, hc, hRc, hfc⟩ := hcall 2 b hRb
  refine ⟨c, ?_, ?_, hRc⟩
  · exact (ExecWithin.const h1).seq (ha.seq (hb.seq hc))
  · rw [hfc, hfb, hfa]
    change (if _ then (if _ then (if _ then 1 else 0) else 0) else 0) = _
    split_ifs <;> omega

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.CollisionTest

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Query

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum.ChanHe

/-- Count collisions and test all three inequalities. -/
def program : Code .standard 64 := .seq CountTriple.program CollisionTest.program

/-- Execute a complete three-set collision query within
`34(n₀+n₁+n₂)+15M+85` instructions. Multiplication fits are bounded by `nⱼ²·card`,
independently of the actual input collision count. The final halt is excluded. -/
theorem exec {w M : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ) (hM : 0 < M)
    (hmod : GenericRAM.Signed.Fits w (M : ℤ))
    (hmodreg : x.regs CountCall.modulus = encode (M : ℤ))
    (hfit : ∀ j i, i < x.regs (CountCall.length j) → GenericRAM.Signed.Fits w (values j i))
    (hs : ∀ j, Fits (w + 2) (x.regs (CountCall.source j) + x.regs (CountCall.length j)))
    (hk : ∀ j, Fits (w + 2) (x.regs CountCall.scratch + x.regs (CountCall.length j)))
    (hd : Fits (w + 2) (x.regs CountCall.histogram + M))
    (ht : ∀ j, Fits (w + 2) (x.regs (CountCall.length j) * x.regs (CountCall.length j) +
      x.regs (CountCall.length j) + 1))
    (hproduct : ∀ j, Fits (w + 2) (x.regs (CountCall.length j) * x.regs (CountCall.length j) *
      x.regs CollisionTest.card))
    (hz : x.regs CollisionTest.zero = 0)
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hkd : ∀ j, x.regs CountCall.scratch + x.regs (CountCall.length j) ≤
      x.regs CountCall.histogram)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y
        (34 * (x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
          x.regs (CountCall.length 2)) + 15 * M + 85) ∧
      y.regs CollisionTest.good = (if
        coll ((Finset.range (x.regs (CountCall.length 0))).image (values 0)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 0) ∧
        coll ((Finset.range (x.regs (CountCall.length 1))).image (values 1)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 1) ∧
        coll ((Finset.range (x.regs (CountCall.length 2))).image (values 2)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 2) then 1 else 0) ∧
      (∀ i, ((28 ≤ i.val ∧ i.val < 37) ∨ 40 ≤ i.val) →
        i ≠ CollisionTest.scaled → i ≠ CollisionTest.good → y.regs i = x.regs i) ∧
      ∀ a < x.regs CountCall.scratch, y.mem a = x.mem a := by
  obtain ⟨a, ha, hav, har, ham⟩ := CountTriple.exec x values hM hmod hmodreg
    hfit hs hk hd ht hsk hkd hinput hinj
  have hac : a.regs CollisionTest.card = x.regs CollisionTest.card := har _ (by decide)
  have hat (j : Fin 3) : a.regs (CollisionTest.threshold j) =
      x.regs (CollisionTest.threshold j) := har _ (by dsimp [CollisionTest.threshold]; omega)
  have h1 : Fits (w + 2) 1 := (show Fits 2 1 from by decide).mono (by omega)
  have hprod (j : Fin 3) :
      Fits (w + 2) (a.regs (CountCall.result j) * a.regs CollisionTest.card) := by
    rw [hav j, hac]
    refine (hproduct j).of_le (Nat.mul_le_mul_right _ ((coll_le_sq _ _).trans ?_))
    simpa only [pow_two] using
      Nat.mul_self_le_mul_self (Finset.card_image_le.trans_eq (Finset.card_range _))
  obtain ⟨b, hb, hbg, hbm, hbr⟩ := CollisionTest.exec a h1 (by regs_frame) hprod
  refine ⟨b, (ha.seq hb).mono (by omega), ?_, ?_, ?_⟩
  · simpa only [hav, hac, hat] using hbg
  · exact fun i hi hs hg => (hbr i hs hg).trans (har i hi)
  · exact fun i hi => hbm ▸ ham i hi

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Query

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Search

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum.ChanHe

/-- Largest candidate prime. -/
abbrev limit : Fin 64 := 40
/-- Prime bitmap base. -/
abbrev primes : Fin 64 := 41
/-- Factor multiplied by the candidate prime. -/
abbrev factor : Fin 64 := 43
/-- Current candidate. -/
abbrev cursor : Fin 64 := 47
/-- One past the largest candidate. -/
abbrev stop : Fin 64 := 48
/-- Selected prime, or the default one. -/
abbrev answer : Fin 64 := 49
/-- Whether an acceptance has already occurred. -/
abbrev found : Fin 64 := 50
/-- Constant one. -/
abbrev one : Fin 64 := 51
/-- Constant zero. -/
abbrev zero : Fin 64 := 52
/-- Constant two, for positive signed encoding. -/
abbrev two : Fin 64 := 53
/-- Unencoded candidate modulus. -/
abbrev rawModulus : Fin 64 := 54
/-- Bitmap address scratch. -/
abbrev addr : Fin 64 := 55
/-- Loaded primality bit. -/
abbrev bit : Fin 64 := 56
/-- Encoded candidate modulus. -/
abbrev modulus : Fin 64 := CountCall.modulus
/-- Acceptance flag returned by the collision query. -/
abbrev good : Fin 64 := CollisionTest.good

/-- Compute and encode the candidate modulus, then run the full collision query. -/
def query : Code .standard 64 :=
  .seq (ram[ rawModulus ← factor * cursor; modulus ← rawModulus * two ]) Query.program

/-- Record an accepted candidate, or retain the previous answer. -/
def pick : Code .standard 64 := ram[
  if good = one then [ answer ← cursor; found ← one ] else [ answer ← answer ] ]

/-- A charged instruction that retains the answer. -/
def nop : Code .standard 64 := ram[ answer ← answer ]

/-- Load a bitmap entry. -/
def load : Code .standard 64 := ram[ addr ← primes + cursor; bit ← *addr ]

/-- Before the first acceptance, run the query exactly on prime candidates. -/
def inner : Code .standard 64 :=
  .branch (.eq found zero)
    (.seq load (.branch (.eq bit one) (.seq query pick) nop)) nop

/-- One candidate and its charged cursor increment. -/
def body : Code .standard 64 := .seq inner (ram[ cursor ← cursor + one ])

/-- Initialize the selector and scan the entire bounded candidate range. -/
def program : Code .standard 64 :=
  .seq (ram[ one ← #1; zero ← #0; two ← #2; cursor ← #0;
    stop ← limit + one; answer ← one; found ← zero ]) (.loop (.lt cursor stop) body)

/-- The five upper caller registers survive the complete native search. -/
theorem preserves_caller (i : Fin 64) (hi : 59 ≤ i.val) : program.Preserves i :=
  Code.preserves_of_writeEnd (by decide) hi

private abbrev Fixed (i : Fin 64) : Prop := (28 ≤ i.val ∧ i.val ≤ 35) ∨ (40 ≤ i.val ∧ i.val ≤ 46)

private theorem body_preserves_fixed : ∀ i : Fin 64, Fixed i → body.Preserves i := by decide +kernel

private def Stable (x y : Data 64) : Prop :=
  (∀ i, Fixed i → y.regs i = x.regs i) ∧
    ∀ a < x.regs CountCall.scratch, y.mem a = x.mem a

private def Status (A : ℕ → Prop) (k : ℕ) (y : Data 64) : Prop :=
  (y.regs found = 0 ∧ y.regs answer = 1 ∧ ∀ q < k, ¬(q.Prime ∧ A q)) ∨
  (y.regs found = 1 ∧ y.regs answer < k ∧ (y.regs answer).Prime ∧ A (y.regs answer) ∧
    ∀ q < y.regs answer, ¬(q.Prime ∧ A q))

private theorem status_min {A : ℕ → Prop} [DecidablePred A] {m : ℕ} {y : Data 64}
    (h : Status A (m + 1) y) :
    y.regs answer = minOrOne {q ∈ Nat.primesLE m | A q} := by
  let S := {q ∈ Nat.primesLE m | A q}
  rcases h with ⟨hf, ha, hn⟩ | ⟨hf, hk, hp, hA, hn⟩
  · have hs : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
      simp only [S, Finset.mem_filter, Nat.primesLE_eq_filter_range, Finset.mem_range] at hq
      exact hn q hq.1.1 ⟨hq.1.2, hq.2⟩
    rw [ha]
    change 1 = minOrOne S
    simp [hs, minOrOne]
  · have hmem : y.regs answer ∈ S := by
      simp only [S, Finset.mem_filter, Nat.primesLE_eq_filter_range, Finset.mem_range]
      exact ⟨⟨hk, hp⟩, hA⟩
    have hs : S.Nonempty := ⟨_, hmem⟩
    have hmin : S.min' hs = y.regs answer :=
      le_antisymm (Finset.min'_le _ _ hmem) (Finset.le_min' _ _ _ fun q hq =>
        not_lt.mp fun hlt => by
          simp only [S, Finset.mem_filter, Nat.primesLE_eq_filter_range, Finset.mem_range] at hq
          exact hn q hlt ⟨hq.1.2, hq.2⟩)
    change y.regs answer = minOrOne S
    simp only [minOrOne, dite_eq_left hs, hmin]

private theorem exec_driver {w T : ℕ} (x : Data 64) (A : ℕ → Prop) [DecidablePred A]
    (hfit : Fits w (x.regs limit + 3))
    (haddr : Fits w (x.regs primes + (x.regs limit + 1)))
    (hbefore : x.regs primes + (x.regs limit + 1) ≤ x.regs CountCall.scratch)
    (hbitmap : ∀ q ≤ x.regs limit, x.mem (x.regs primes + q) = if q.Prime then 1 else 0)
    (hquery : ∀ y, Stable x y → y.regs cursor ≤ x.regs limit →
      y.regs zero = 0 → y.regs two = 2 → (y.regs cursor).Prime →
      ∃ z, ExecWithin w query y z T ∧
        z.regs good = (if A (y.regs cursor) then 1 else 0) ∧
        ∀ a < x.regs CountCall.scratch, z.mem a = y.mem a) :
    ∃ y, ExecWithin w program x y ((x.regs limit + 1) * (T + 15) + 9) ∧
      Stable x y ∧ y.regs answer = minOrOne {q ∈ Nat.primesLE (x.regs limit) | A q} := by
  let m := x.regs limit
  have hfixed_ne : ∀ i : Fin 64, Fixed i →
      i ≠ one ∧ i ≠ zero ∧ i ≠ two ∧ i ≠ cursor ∧ i ≠ stop ∧ i ≠ answer ∧ i ≠ found ∧
        i ≠ addr ∧ i ≠ bit := by decide +kernel
  have hst_havoc (v : Fin 64 → ℕ) (mem : ℕ → ℕ) (i : Fin 64) (hi : Fixed i) :
      ((x.set one 1).set zero 0 |>.set two 2 |>.set cursor 0 |>.set stop (m + 1)
        |>.set answer 1 |>.set found 0 |>.havoc body v mem).regs i = x.regs i := by
    have hne := hfixed_ne i hi
    rw [Data.havoc_regs_of_preserves (body_preserves_fixed i hi)]
    wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1]
  refine WP.exists_execWithin ?_
  wram_exec * [program]
  wram_loop_count (fun k y => (∀ a < x.regs CountCall.scratch, y.mem a = x.mem a) ∧ Status A k y)
    limit (m + 1) cost (T + 13) [m, Status]
  case step =>
    rintro k hk v mem hcur ⟨hmem, hstat⟩
    have hstep_neg (hn : ∀ q < k, ¬(q.Prime ∧ A q)) (hnot : ¬(k.Prime ∧ A k)) :
        ∀ q < k + 1, ¬(q.Prime ∧ A q) := fun q hq => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
      · exact hn q hlt
      · exact hnot
    rcases hstat with ⟨hf, ha, hn⟩ | ⟨hf, hlt, hp, hA, hn⟩
    · have hread : mem (x.regs primes + k) = if k.Prime then 1 else 0 := by
        rw [hmem _ (by omega)]
        exact hbitmap _ (by omega)
      by_cases hp : k.Prime
      · wram_exec * [body, inner, load, pick, nop, hcur, hf, hread, hp]
        wram_call (hquery _ ⟨fun i hi => by
            have hne := hfixed_ne i hi
            rw [Data.set_regs_of_ne hne.2.2.2.2.2.2.2.2, Data.set_regs_of_ne hne.2.2.2.2.2.2.2.1]
            exact hst_havoc v mem i hi, by wram_simp; exact hmem⟩
          (by wram_simp [hcur]; omega) (by wram_simp) (by wram_simp) (by wram_simp [hcur, hp]))
          framed with v' mem' ⟨hvg, hvmem⟩
        by_cases hA : A k
        · wram_exec * [pick, hcur, hvg, hA]
          wram_simp [Status, hcur]
          exact ⟨fun a ha' => (hvmem a ha').trans (hmem a ha'), Or.inr ⟨by omega, hp, hA, hn⟩⟩
        · wram_exec * [pick, hcur, hvg, hA]
          wram_simp [Status, hcur, hf, ha]
          exact ⟨fun a ha' => (hvmem a ha').trans (hmem a ha'),
            Or.inl (hstep_neg hn (fun h => hA h.2))⟩
      · wram_exec * [body, inner, load, pick, nop, hcur, hf, hread, hp]
        wram_simp [Status, hcur, hf, ha]
        exact ⟨hmem, Or.inl (hstep_neg hn (fun h => hp h.1))⟩
    · wram_exec * [body, inner, load, pick, nop, hcur, hf]
      wram_simp [Status, hcur, hf]
      exact ⟨hmem, Or.inr ⟨by omega, hp, hA, hn⟩⟩
  case post =>
    rintro v mem _ ⟨hmem, hstat⟩
    refine ⟨?_, ⟨fun i hi => hst_havoc v mem i hi, fun a ha => by wram_simp [hmem a ha]⟩,
      status_min (y := ⟨v, mem⟩) hstat⟩
    simp only [Nat.add_assoc, Nat.reduceAdd]
    omega

/-- The least prime whose three actual collision counts satisfy the supplied thresholds.
Every candidate query is executed by `Query.program`; the hypotheses only constrain native
input values, layout and word fits. All instructions, including the scan after acceptance,
are charged. The final halt is excluded. -/
theorem exec {w : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hfactor : 0 < x.regs factor)
    (hmod : GenericRAM.Signed.Fits w ((x.regs factor * x.regs limit : ℕ) : ℤ))
    (hfit : Fits (w + 2) (x.regs limit + 3))
    (haddr : Fits (w + 2) (x.regs primes + (x.regs limit + 1)))
    (hbefore : x.regs primes + (x.regs limit + 1) ≤ x.regs CountCall.scratch)
    (hbitmap : ∀ q ≤ x.regs limit, x.mem (x.regs primes + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (CountCall.length j) → GenericRAM.Signed.Fits w (values j i))
    (hs : ∀ j, Fits (w + 2) (x.regs (CountCall.source j) + x.regs (CountCall.length j)))
    (hk : ∀ j, Fits (w + 2) (x.regs CountCall.scratch + x.regs (CountCall.length j)))
    (hd : Fits (w + 2) (x.regs CountCall.histogram + x.regs factor * x.regs limit))
    (ht : ∀ j, Fits (w + 2) (x.regs (CountCall.length j) * x.regs (CountCall.length j) +
      x.regs (CountCall.length j) + 1))
    (hproduct : ∀ j, Fits (w + 2) (x.regs (CountCall.length j) * x.regs (CountCall.length j) *
      x.regs CollisionTest.card))
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hkd : ∀ j, x.regs CountCall.scratch + x.regs (CountCall.length j) ≤
      x.regs CountCall.histogram)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y
        ((x.regs limit + 1) * (34 * (x.regs (CountCall.length 0) +
          x.regs (CountCall.length 1) + x.regs (CountCall.length 2)) +
          15 * (x.regs factor * x.regs limit) + 102) + 9) ∧
      (∀ i, ((28 ≤ i.val ∧ i.val ≤ 35) ∨ (40 ≤ i.val ∧ i.val ≤ 46)) →
        y.regs i = x.regs i) ∧
      (∀ a < x.regs CountCall.scratch, y.mem a = x.mem a) ∧
      y.regs answer = minOrOne {q ∈ Nat.primesLE (x.regs limit) | ∀ j : Fin 3,
        coll ((Finset.range (x.regs (CountCall.length j))).image (values j))
          (x.regs factor * q) * x.regs CollisionTest.card ≤
            x.regs (CollisionTest.threshold j)} := by
  let A (q : ℕ) : Prop := ∀ j : Fin 3,
    coll ((Finset.range (x.regs (CountCall.length j))).image (values j))
      (x.regs factor * q) * x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold j)
  let T := 34 * (x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
    x.regs (CountCall.length 2)) + 15 * (x.regs factor * x.regs limit) + 87
  have hquery (y : Data 64) (hy : Stable x y) (hiq : y.regs cursor ≤ x.regs limit)
      (hz : y.regs zero = 0) (htwo : y.regs two = 2) (hp : (y.regs cursor).Prime) :
      ∃ z, ExecWithin (w + 2) query y z T ∧
        z.regs good = (if A (y.regs cursor) then 1 else 0) ∧
        ∀ a < x.regs CountCall.scratch, z.mem a = y.mem a := by
    let M := x.regs factor * y.regs cursor
    have hM : 0 < M := Nat.mul_pos hfactor hp.pos
    have hMle : M ≤ x.regs factor * x.regs limit := Nat.mul_le_mul_left _ hiq
    have hMf : GenericRAM.Signed.Fits w (M : ℤ) := hmod.of_natAbs_le hMle
    have henc : encode (M : ℤ) = 2 * M := by simp [encode]
    have hencoded : Fits (w + 2) (2 * M) := henc ▸ (encode_fits hMf).mono (by omega)
    have huf (v₁ v₂ : ℕ) (i : Fin 64) (hi : Fixed i) :
        ((y.set rawModulus v₁).set modulus v₂).regs i = x.regs i := by
      have hne : i ≠ rawModulus ∧ i ≠ modulus := by revert i hi; decide +kernel
      rw [Data.set_regs_of_ne hne.2, Data.set_regs_of_ne hne.1, hy.1 i hi]
    have hlen (v₁ v₂ : ℕ) (j : Fin 3) :
        ((y.set rawModulus v₁).set modulus v₂).regs (CountCall.length j) =
          x.regs (CountCall.length j) := huf v₁ v₂ _ (by dsimp [CountCall.length, Fixed]; omega)
    have hsrc (v₁ v₂ : ℕ) (j : Fin 3) :
        ((y.set rawModulus v₁).set modulus v₂).regs (CountCall.source j) =
          x.regs (CountCall.source j) := huf v₁ v₂ _ (by dsimp [CountCall.source, Fixed]; omega)
    have hcut (v₁ v₂ : ℕ) (j : Fin 3) :
        ((y.set rawModulus v₁).set modulus v₂).regs (CollisionTest.threshold j) =
          x.regs (CollisionTest.threshold j) :=
      huf v₁ v₂ _ (by dsimp [CollisionTest.threshold, Fixed]; omega)
    have hyf : y.regs factor = x.regs factor := hy.1 _ (by decide)
    have hscratch (v₁ v₂ : ℕ) :
        ((y.set rawModulus v₁).set modulus v₂).regs CountCall.scratch =
          x.regs CountCall.scratch := huf v₁ v₂ _ (by decide)
    have hhist (v₁ v₂ : ℕ) :
        ((y.set rawModulus v₁).set modulus v₂).regs CountCall.histogram =
          x.regs CountCall.histogram := huf v₁ v₂ _ (by decide)
    have hcard (v₁ v₂ : ℕ) :
        ((y.set rawModulus v₁).set modulus v₂).regs CollisionTest.card =
          x.regs CollisionTest.card := huf v₁ v₂ _ (by decide)
    refine WP.exists_execWithin ?_
    wram_exec * [query, hyf, htwo, hencoded, Nat.mul_comm]
    wram_call (Query.exec _ values hM hMf (by wram_simp [henc, M])
        (by simpa only [hlen] using hvalues) (by simpa only [hsrc, hlen] using hs)
        (by simpa only [hscratch, hlen] using hk)
        (by rw [hhist]; fits [hMle])
        (by simpa only [hlen] using ht) (by simpa only [hlen, hcard] using hproduct)
        (by wram_simp [hz]) (by simpa only [hsrc, hlen, hscratch] using hsk)
        (by simpa only [hscratch, hlen, hhist] using hkd)
        (fun j i hi => by
          rw [hlen] at hi
          rw [Data.set_mem, Data.set_mem, hsrc, hy.2 _ (by have := hsk j; omega)]
          exact hinput j i hi)
        (by simpa only [hlen] using hinj))
      with z ⟨hgood, _, hmem⟩
    simp only [hlen, hcard, hcut, hscratch, Data.set_mem] at hgood hmem ⊢
    refine ⟨by dsimp only [T]; omega, ?_, hmem⟩
    have hA : A (y.regs cursor) ↔
        coll ((Finset.range (x.regs (CountCall.length 0))).image (values 0)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 0) ∧
        coll ((Finset.range (x.regs (CountCall.length 1))).image (values 1)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 1) ∧
        coll ((Finset.range (x.regs (CountCall.length 2))).image (values 2)) M *
          x.regs CollisionTest.card ≤ x.regs (CollisionTest.threshold 2) := by
      simp [A, M, Fin.forall_fin_succ]
    simpa only [← hA] using hgood
  obtain ⟨y, he, hs, ha⟩ := exec_driver x A hfit haddr hbefore hbitmap hquery
  refine ⟨y, he.mono ?_, hs.1, hs.2, ha⟩
  dsimp only [T]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 9

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Search
