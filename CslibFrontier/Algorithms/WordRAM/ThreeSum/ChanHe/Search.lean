/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.PrimeTable
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Query
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop

/-!
# Native least-prime collision searches

The search scans the prime bitmap in increasing order. A candidate runs the complete native
three-set collision query. Its first acceptance is retained while the remaining candidates
are visited without further bitmap reads. If no candidate is accepted, the answer is one, matching
`ChanHe.minOrOne`.

## Main definitions

* `Search.program`: a fixed native prime search using charged collision queries.

## Main results

* `Search.exec`: exact minimum/default selection with native fits, frames and charged cost.
* `Search.preserves_caller`: the upper five caller registers are preserved.
-/

@[expose] public section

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
  refine WP.exists_execWithin ?_
  wram_exec [program]
  wram_fold (fun rest y => y.regs cursor + rest.length = m + 1 ∧
      (∀ a < x.regs CountCall.scratch, y.mem a = x.mem a) ∧ Status A (y.regs cursor) y)
    over (List.replicate (m + 1) ()) cost (fun _ => T + 13)
  case init =>
    wram_simp [m, Status]
    exact ⟨List.length_replicate, fun _ _ => trivial, Or.inl fun _ h => h.elim⟩
  case exit => rintro v mem ⟨hcur, -⟩; omega
  case step =>
    rintro _ as v mem ⟨hcur, hmem, hstat⟩
    wram_simp [Status] at hstat
    refine ⟨by omega, ?_⟩
    have hstep_neg (hn : ∀ q < v cursor, ¬(q.Prime ∧ A q))
        (hnot : ¬((v cursor).Prime ∧ A (v cursor))) :
        ∀ q < v cursor + 1, ¬(q.Prime ∧ A q) := fun q hq => by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
      · exact hn q hlt
      · exact hnot
    rcases hstat with ⟨hf, ha, hn⟩ | ⟨hf, hlt, hp, hA, hn⟩
    · have hread : mem (x.regs primes + v cursor) = if (v cursor).Prime then 1 else 0 := by
        rw [hmem _ (by omega)]; exact hbitmap _ (by omega)
      by_cases hp : (v cursor).Prime
      · wram_exec [body, inner, load, pick, nop, hf, hread, hp]
        wram_call (hquery _ ⟨fun i hi => by
            have hne := hfixed_ne i hi
            rw [Data.set_regs_of_ne hne.2.2.2.2.2.2.2.2, Data.set_regs_of_ne hne.2.2.2.2.2.2.2.1,
              Data.havoc_regs_of_preserves (body_preserves_fixed i hi)]
            wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
              hne.2.2.2.2.2.2.1], by wram_simp; exact hmem⟩
          (by wram_simp; omega) (by wram_simp) (by wram_simp) (by wram_simp [hp]))
          framed with v' mem' ⟨hvg, hvmem⟩
        by_cases hA : A (v cursor)
        · wram_exec [pick, hvg, hA]
          wram_simp [Status]
          exact ⟨by omega, fun a ha' => (hvmem a ha').trans (hmem a ha'),
            Or.inr ⟨by omega, hp, hA, hn⟩⟩
        · wram_exec [pick, hvg, hA]
          wram_simp [Status, hf, ha]
          exact ⟨by omega, fun a ha' => (hvmem a ha').trans (hmem a ha'),
            Or.inl (hstep_neg hn (fun h => hA h.2))⟩
      · wram_exec [body, inner, load, pick, nop, hf, hread, hp]
        wram_simp [Status, hf, ha]
        exact ⟨by omega, hmem, Or.inl (hstep_neg hn (fun h => hp h.1))⟩
    · wram_exec [body, inner, load, pick, nop, hf]
      wram_simp [Status, hf]
      exact ⟨by omega, hmem, Or.inr ⟨by omega, hp, hA, hn⟩⟩
  case post =>
    rintro v mem ⟨hcur, hmem, hstat⟩
    rw [hcur] at hstat
    refine ⟨by simp only [List.map_const', List.sum_replicate, List.length_replicate,
        smul_eq_mul, Nat.add_assoc, Nat.reduceAdd, m]; omega,
      ⟨fun i hi => by
        have hne := hfixed_ne i hi
        rw [Data.havoc_regs_of_preserves (body_preserves_fixed i hi)]
        wram_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
          hne.2.2.2.2.2.2.1], by wram_simp; exact hmem⟩,
      by have := status_min hstat; wram_simp at this; exact this⟩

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
    wram_exec [query, hyf, htwo, hencoded, Nat.mul_comm]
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
