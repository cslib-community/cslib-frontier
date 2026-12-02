/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.Search
import CslibFrontier.Algorithms.ThreeSum.ChanHe.SelectorBounds
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Native setup of the two Chan–He prime searches

The first search uses thresholds `3Λ|Sⱼ|²`. After saving its selected prime, native counting
at that prime provides the second thresholds `3Λ coll Sⱼ p`. Both searches use the complete
prime scan and collision queries, including explicit positive signed-modulus encoding.

## Main definitions

* `Modulus.firstSetup`: compute the first search's three thresholds.
* `Modulus.secondSetup`: compute the second thresholds from native counts.
* `Modulus.program`: compute the existing Chan–He modulus using two native minimum searches.

## Main results

* `Modulus.exec`: exact modulus, input frame and charged cost from explicit local fits.
* `Modulus.not_readsWidth`: the program does not inspect the physical word width.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Modulus

open Cslib.WordRAM Cslib.WordRAM.Signed
open Cslib.Algorithms.ThreeSum.ChanHe

/-- Collision divisor bound `Λ`. -/
abbrev digits : Fin 64 := 59
/-- First selected candidate, or one if none qualifies. -/
abbrev first : Fin 64 := 60
/-- Three times the collision divisor bound. -/
abbrev multiplier : Fin 64 := 61
/-- Unsigned product of the two selections, each defaulting to one. -/
abbrev output : Fin 64 := 62

/-- Charge all six square/threshold multiplications and the three scalar setup instructions. -/
def firstSetup : Code .standard 64 := ram[
  Search.rawModulus ← #3; multiplier ← digits * Search.rawModulus; Search.factor ← #1;
  ⟪.op (.bin .mul (CollisionTest.threshold 0) (CountCall.length 0) (CountCall.length 0))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 0) multiplier (CollisionTest.threshold 0))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 1) (CountCall.length 1) (CountCall.length 1))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 1) multiplier (CollisionTest.threshold 1))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 2) (CountCall.length 2) (CountCall.length 2))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 2) multiplier (CollisionTest.threshold 2))⟫ ]

/-- Charge all three second-threshold multiplications and their scalar setup. -/
def secondSetup : Code .standard 64 := ram[
  Search.rawModulus ← #3; multiplier ← digits * Search.rawModulus;
  ⟪.op (.bin .mul (CollisionTest.threshold 0) multiplier (CountCall.result 0))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 1) multiplier (CountCall.result 1))⟫;
  ⟪.op (.bin .mul (CollisionTest.threshold 2) multiplier (CountCall.result 2))⟫;
  Search.factor ← first ]

/-- Run both concrete searches and compute their product. The prime table and its count are
shared by all nodes and are supplied in the search ABI. -/
def program : Code .standard 64 :=
  .seq firstSetup (.seq Search.program
    (.seq (ram[ first ← Search.answer; Search.two ← #2; CountCall.modulus ← first * Search.two ])
      (.seq CountTriple.program (.seq secondSetup
        (.seq Search.program (ram[ output ← first * Search.answer ]))))))

/-- The exact data after the first setup; memory is unchanged. -/
def firstState (x : Data 64) : Data 64 :=
  ((((((((x.set Search.rawModulus 3).set multiplier (3 * x.regs digits)).set
    Search.factor 1).set (CollisionTest.threshold 0) (x.regs (CountCall.length 0) ^ 2)).set
    (CollisionTest.threshold 0) (3 * x.regs digits * x.regs (CountCall.length 0) ^ 2)).set
    (CollisionTest.threshold 1) (x.regs (CountCall.length 1) ^ 2)).set
    (CollisionTest.threshold 1) (3 * x.regs digits * x.regs (CountCall.length 1) ^ 2)).set
    (CollisionTest.threshold 2) (x.regs (CountCall.length 2) ^ 2)).set
    (CollisionTest.threshold 2) (3 * x.regs digits * x.regs (CountCall.length 2) ^ 2)

/-- First-search thresholds are computed by nine actual native instructions. -/
theorem exec_firstSetup {w : ℕ} (x : Data 64) (h3 : Fits w 3)
    (htriple : Fits w (3 * x.regs digits))
    (hsq : ∀ j, Fits w (x.regs (CountCall.length j) ^ 2))
    (hcut : ∀ j, Fits w (3 * x.regs digits * x.regs (CountCall.length j) ^ 2)) :
    ExecWithin w firstSetup x (firstState x) 9 := by
  have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
  have hc0 := hcut 0; have hc1 := hcut 1; have hc2 := hcut 2
  simp only [pow_two] at hs0 hs1 hs2 hc0 hc1 hc2
  unfold firstSetup firstState
  wram_exec [Nat.mul_comm _ 3]
  simp only [pow_two]

/-- The exact data after the second setup; memory is unchanged. -/
def secondState (x : Data 64) : Data 64 :=
  (((((x.set Search.rawModulus 3).set multiplier (3 * x.regs digits)).set
    (CollisionTest.threshold 0) (3 * x.regs digits * x.regs (CountCall.result 0))).set
    (CollisionTest.threshold 1) (3 * x.regs digits * x.regs (CountCall.result 1))).set
    (CollisionTest.threshold 2) (3 * x.regs digits * x.regs (CountCall.result 2))).set
    Search.factor (x.regs first)

/-- Second-search thresholds are computed by six actual native instructions. -/
theorem exec_secondSetup {w : ℕ} (x : Data 64) (h3 : Fits w 3)
    (htriple : Fits w (3 * x.regs digits))
    (hcut : ∀ j, Fits w (3 * x.regs digits * x.regs (CountCall.result j))) :
    ExecWithin w secondSetup x (secondState x) 6 := by
  have hc0 := hcut 0; have hc1 := hcut 1; have hc2 := hcut 2
  unfold secondSetup secondState
  wram_exec [Nat.mul_comm _ 3]

private theorem selector_bounds {m : ℕ} (hm : 1 ≤ m) (A : ℕ → Prop) [DecidablePred A] :
    1 ≤ minOrOne {q ∈ Nat.primesLE m | A q} ∧
      minOrOne {q ∈ Nat.primesLE m | A q} ≤ m :=
  minOrOne_filter_bounds hm
    (fun q hq => (Nat.prime_of_mem_primesLE hq).two_le.trans' (by decide))
    (fun _ hq => Nat.le_of_mem_primesLE hq) A

private theorem forall_three {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j => by fin_cases j; exacts [h0, h1, h2]⟩

private theorem first_selector (x : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    minOrOne {q ∈ Nat.primesLE (x.regs Search.limit) | ∀ j : Fin 3,
      coll ((Finset.range (x.regs (CountCall.length j))).image (values j)) q *
        (Nat.primesLE (x.regs Search.limit)).card ≤
          3 * x.regs digits * x.regs (CountCall.length j) ^ 2} =
      firstP (Nat.primesLE (x.regs Search.limit)) (x.regs digits)
        ((Finset.range (x.regs (CountCall.length 0))).image (values 0))
        ((Finset.range (x.regs (CountCall.length 1))).image (values 1))
        ((Finset.range (x.regs (CountCall.length 2))).image (values 2)) := by
  have hcard (j : Fin 3) : ((Finset.range (x.regs (CountCall.length j))).image (values j)).card =
      x.regs (CountCall.length j) := (Finset.card_image_of_injOn (hinj j)).trans
        (Finset.card_range _)
  simp only [firstP, hcard, forall_three]

private abbrev Parameter (i : Fin 64) : Prop :=
  (28 ≤ i.val ∧ i.val ≤ 35) ∨ (40 ≤ i.val ∧ i.val ≤ 42) ∨ i = digits

private def Same (x y : Data 64) : Prop :=
  (∀ i, Parameter i → y.regs i = x.regs i) ∧
    ∀ a < x.regs CountCall.scratch, y.mem a = x.mem a

/-- One polynomial bound for selector counters, thresholds and memory addresses. -/
def budget (x : Data 64) : ℕ :=
  let n := x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
    x.regs (CountCall.length 2)
  x.regs CountCall.histogram + x.regs CountCall.scratch + x.regs Search.primes +
    x.regs (CountCall.source 0) + x.regs (CountCall.source 1) + x.regs (CountCall.source 2) +
    (n + 1) ^ 2 * (3 * x.regs digits + x.regs CollisionTest.card + 1) +
    x.regs Search.limit ^ 2 + x.regs Search.limit + 100

private theorem budget_bounds (x : Data 64) (j : Fin 3) :
    x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤ budget x ∧
    x.regs CountCall.scratch + x.regs (CountCall.length j) ≤ budget x ∧
    x.regs CountCall.histogram + x.regs Search.limit ^ 2 ≤ budget x ∧
    x.regs Search.primes + (x.regs Search.limit + 1) ≤ budget x ∧
    x.regs Search.limit + 3 ≤ budget x ∧
    x.regs (CountCall.length j) ^ 2 + x.regs (CountCall.length j) + 1 ≤ budget x ∧
    x.regs (CountCall.length j) ^ 2 * x.regs CollisionTest.card ≤ budget x ∧
    3 * x.regs digits * x.regs (CountCall.length j) ^ 2 ≤ budget x ∧
    3 * x.regs digits ≤ budget x ∧ 3 ≤ budget x := by
  let n := x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
    x.regs (CountCall.length 2)
  let poly := (n + 1) ^ 2 * (3 * x.regs digits + x.regs CollisionTest.card + 1)
  have hn : x.regs (CountCall.length j) ≤ n := by
    fin_cases j <;> dsimp [CountCall.length, n] <;> omega
  have hs : x.regs (CountCall.source j) ≤ x.regs (CountCall.source 0) +
      x.regs (CountCall.source 1) + x.regs (CountCall.source 2) := by
    fin_cases j <;> dsimp [CountCall.source] <;> omega
  have hexp : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  have hsq : x.regs (CountCall.length j) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have hpoly : (n + 1) ^ 2 ≤ poly := Nat.le_mul_of_pos_right _ (by omega)
  have hrhs : 3 * x.regs digits + x.regs CollisionTest.card + 1 ≤ poly :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have hcard : x.regs (CountCall.length j) ^ 2 * x.regs CollisionTest.card ≤ poly :=
    Nat.mul_le_mul (by omega) (by omega)
  have hcut : 3 * x.regs digits * x.regs (CountCall.length j) ^ 2 ≤ poly :=
    Nat.mul_comm _ (x.regs (CountCall.length j) ^ 2) ▸ Nat.mul_le_mul (by omega) (by omega)
  dsimp only [budget, poly, n] at *
  omega

private theorem preserves_param : ∀ i : Fin 64, Parameter i → program.Preserves i := by
  decide +kernel

private theorem same_regs {x y : Data 64} (hy : Same x y) :
    (∀ j, y.regs (CountCall.length j) = x.regs (CountCall.length j)) ∧
    (∀ j, y.regs (CountCall.source j) = x.regs (CountCall.source j)) ∧
    y.regs CountCall.scratch = x.regs CountCall.scratch ∧
    y.regs CountCall.histogram = x.regs CountCall.histogram ∧
    y.regs Search.limit = x.regs Search.limit ∧
    y.regs Search.primes = x.regs Search.primes ∧
    y.regs CollisionTest.card = x.regs CollisionTest.card ∧
    y.regs digits = x.regs digits :=
  ⟨fun j => hy.1 _ (by dsimp [Parameter, CountCall.length]; omega),
   fun j => hy.1 _ (by dsimp [Parameter, CountCall.source]; omega),
   hy.1 _ (by decide), hy.1 _ (by decide), hy.1 _ (by decide),
   hy.1 _ (by decide), hy.1 _ (by decide), hy.1 _ (by decide)⟩

private theorem same_input {x y : Data 64} {values : Fin 3 → ℕ → ℤ} (hy : Same x y)
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i)) :
    ∀ j i, i < y.regs (CountCall.length j) →
      y.mem (y.regs (CountCall.source j) + i) = encode (values j i) := fun j i hi => by
  obtain ⟨hl, hs, -⟩ := same_regs hy
  rw [hl] at hi
  rw [hs, hy.2 _ (by have := hsk j; omega)]
  exact hinput j i hi

/-- One search with its factor bounded by the largest candidate. -/
def searchTime (x : Data 64) : ℕ :=
  (x.regs Search.limit + 1) * (34 * (x.regs (CountCall.length 0) +
    x.regs (CountCall.length 1) + x.regs (CountCall.length 2)) +
    15 * x.regs Search.limit ^ 2 + 102) + 9

private theorem exec_search {w : ℕ} (x y : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hmod : GenericRAM.Signed.Fits w ((x.regs Search.limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (budget x)) (hy : Same x y)
    (hfactor : 0 < y.regs Search.factor) (hfactorle : y.regs Search.factor ≤ x.regs Search.limit)
    (hbefore : x.regs Search.primes + (x.regs Search.limit + 1) ≤ x.regs CountCall.scratch)
    (hbitmap : ∀ q ≤ x.regs Search.limit,
      x.mem (x.regs Search.primes + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (CountCall.length j) → GenericRAM.Signed.Fits w (values j i))
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hkd : ∀ j, x.regs CountCall.scratch + x.regs (CountCall.length j) ≤
      x.regs CountCall.histogram)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    ∃ z, ExecWithin (w + 2) Search.program y z (searchTime x) ∧ Same x z ∧
      z.regs Search.answer = minOrOne {q ∈ Nat.primesLE (x.regs Search.limit) | ∀ j : Fin 3,
        coll ((Finset.range (x.regs (CountCall.length j))).image (values j))
          (y.regs Search.factor * q) * x.regs CollisionTest.card ≤
            y.regs (CollisionTest.threshold j)} := by
  obtain ⟨hl, hs, hk, hd, hm, hp, hc, -⟩ := same_regs hy
  have hb := budget_bounds x
  have hM : y.regs Search.factor * x.regs Search.limit ≤ x.regs Search.limit ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right (x.regs Search.limit) hfactorle
  obtain ⟨z, he, hr, hmem, ha⟩ := Search.exec (w := w) y values hfactor
    (hm ▸ hmod.of_natAbs_le hM)
    (by rw [hm]; fits [(hb 0).2.2.2.2.1])
    (by rw [hp, hm]; fits [(hb 0).2.2.2.1])
    (by simpa only [hp, hm, hk] using hbefore)
    (fun q hq => by rw [hp, hy.2 _ (by omega)]; exact hbitmap q (hm ▸ hq))
    (by simpa only [hl] using hvalues)
    (fun j => by rw [hs, hl]; fits [(hb j).1])
    (fun j => by rw [hk, hl]; fits [(hb j).2.1])
    (by rw [hd, hm]; fits [(hb 0).2.2.1, hM])
    (fun j => by rw [hl, ← pow_two]; fits [(hb j).2.2.2.2.2.1])
    (fun j => by rw [hl, hc, ← pow_two]; fits [(hb j).2.2.2.2.2.2.1])
    (by simpa only [hs, hl, hk] using hsk) (by simpa only [hk, hl, hd] using hkd)
    (same_input hy hsk hinput) (by simpa only [hl] using hinj)
  refine ⟨z, he.mono (by simp only [hm, hl, searchTime]; gcongr),
    ⟨fun i hi => (he.regs_eq (preserves_param i hi).2.1).trans (hy.1 i hi),
      fun a ha => (hmem a (hk ▸ ha)).trans (hy.2 a ha)⟩,
    by simpa only [hm, hl, hc] using ha⟩

/-- Both searches, a baseline collision count, scalar setup and the final product. -/
def cost (x : Data 64) : ℕ :=
  2 * searchTime x + 34 * (x.regs (CountCall.length 0) + x.regs (CountCall.length 1) +
    x.regs (CountCall.length 2)) + 15 * x.regs Search.limit + 91

/-- Compute exactly the existing Chan–He modulus with two complete native prime searches.
The prime bitmap/count is a shared input built by `PrimeTable.program`. A single polynomial
budget bounds selector counters, thresholds and addresses; input values and the maximum modulus
fit the source width. The final halt is excluded.

The interface requires `m ≥ 2` for a nonempty candidate-prime window. The intended preprocessing
caller uses `mPar n U = (wPar n U + 1) * (2 * log₂(wPar n U + 1) + 4) ≥ 4`.
The default-only window `m = 1` is outside this interface, although the selector bounds extend
to it; `m = 0` fails the default-selector upper bound. -/
theorem exec {w : ℕ} (x : Data 64) (values : Fin 3 → ℕ → ℤ)
    (hm : 2 ≤ x.regs Search.limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs Search.limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (budget x))
    (hcard : x.regs CollisionTest.card = (Nat.primesLE (x.regs Search.limit)).card)
    (hbefore : x.regs Search.primes + (x.regs Search.limit + 1) ≤ x.regs CountCall.scratch)
    (hbitmap : ∀ q ≤ x.regs Search.limit,
      x.mem (x.regs Search.primes + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < x.regs (CountCall.length j) → GenericRAM.Signed.Fits w (values j i))
    (hsk : ∀ j, x.regs (CountCall.source j) + x.regs (CountCall.length j) ≤
      x.regs CountCall.scratch)
    (hkd : ∀ j, x.regs CountCall.scratch + x.regs (CountCall.length j) ≤
      x.regs CountCall.histogram)
    (hinput : ∀ j i, i < x.regs (CountCall.length j) →
      x.mem (x.regs (CountCall.source j) + i) = encode (values j i))
    (hinj : ∀ j, Set.InjOn (values j)
      (↑(Finset.range (x.regs (CountCall.length j))) : Set ℕ)) :
    ∃ y, ExecWithin (w + 2) program x y (cost x) ∧
      (∀ i, ((28 ≤ i.val ∧ i.val ≤ 35) ∨ (40 ≤ i.val ∧ i.val ≤ 42) ∨ i = digits) →
        y.regs i = x.regs i) ∧
      (∀ a < x.regs CountCall.scratch, y.mem a = x.mem a) ∧
      y.regs first = firstP (Nat.primesLE (x.regs Search.limit)) (x.regs digits)
        ((Finset.range (x.regs (CountCall.length 0))).image (values 0))
        ((Finset.range (x.regs (CountCall.length 1))).image (values 1))
        ((Finset.range (x.regs (CountCall.length 2))).image (values 2)) ∧
      y.regs output = modulus (Nat.primesLE (x.regs Search.limit)) (x.regs digits)
        ((Finset.range (x.regs (CountCall.length 0))).image (values 0))
        ((Finset.range (x.regs (CountCall.length 1))).image (values 1))
        ((Finset.range (x.regs (CountCall.length 2))).image (values 2)) := by
  let S (j : Fin 3) := (Finset.range (x.regs (CountCall.length j))).image (values j)
  let Q := Nat.primesLE (x.regs Search.limit)
  let p := firstP Q (x.regs digits) (S 0) (S 1) (S 2)
  let q := secondP Q (x.regs digits) (S 0) (S 1) (S 2) p
  have hp : 1 ≤ p ∧ p ≤ x.regs Search.limit := selector_bounds (by omega) _
  have hq : 1 ≤ q ∧ q ≤ x.regs Search.limit := selector_bounds (by omega) _
  have hb := budget_bounds x
  have hple : p ≤ x.regs Search.limit ^ 2 := hp.2.trans (Nat.le_self_pow two_ne_zero _)
  have hpf : GenericRAM.Signed.Fits w (p : ℤ) := hmod.of_natAbs_le hple
  have henc : encode (p : ℤ) = 2 * p := by simp [encode]
  have hencoded : Fits (w + 2) (2 * p) := henc ▸ (encode_fits hpf).mono (by omega)
  have h3 : Fits (w + 2) 3 := hbudget.of_le (hb 0).2.2.2.2.2.2.2.2.2
  have h3d : Fits (w + 2) (3 * x.regs digits) := hbudget.of_le (hb 0).2.2.2.2.2.2.2.2.1
  have hne_mid : ∀ i : Fin 64, Parameter i →
      i ≠ first ∧ i ≠ Search.two ∧ i ≠ CountCall.modulus ∧ i ≠ output := by decide +kernel
  have ha : ExecWithin (w + 2) firstSetup x (firstState x) 9 :=
    exec_firstSetup x h3 h3d (fun j => by fits [(hb j).2.2.2.2.2.1])
      (fun j => hbudget.of_le (hb j).2.2.2.2.2.2.2.1)
  refine WP.exists_execWithin ?_
  unfold program
  wram_call ha
  wram_call (exec_search x (firstState x) values hmod hbudget
      ⟨fun i hi => ha.regs_eq (preserves_param i hi).1, fun _ _ => rfl⟩
      (by change 0 < 1; omega) (by change 1 ≤ _; omega)
      hbefore hbitmap hvalues hsk hkd hinput hinj) with b ⟨hbs, hbp⟩
  have hbanswer : b.regs Search.answer = p := by
    have hacut (j : Fin 3) : (firstState x).regs (CollisionTest.threshold j) =
        3 * x.regs digits * x.regs (CountCall.length j) ^ 2 := by fin_cases j <;> rfl
    simp only [show (firstState x).regs Search.factor = 1 from rfl, Nat.one_mul,
      hacut, hcard] at hbp
    exact hbp.trans (first_selector x values hinj)
  wram_exec [hbanswer, hencoded, Nat.mul_comm, show Fits (w + 2) 2 by fits]
  have hcs : Same x (((b.set first p).set Search.two 2).set CountCall.modulus (2 * p)) :=
    ⟨fun i hi => by have h := hne_mid i hi; wram_simp [h.1, h.2.1, h.2.2.1, hbs.1 i hi], hbs.2⟩
  obtain ⟨hlc, hsc, hkc, hdc, -⟩ := same_regs hcs
  wram_call (CountTriple.exec (w := w) _ values (by omega) hpf (by wram_simp [henc])
      (by simpa only [hlc] using hvalues) (fun j => by rw [hsc, hlc]; fits [(hb j).1])
      (fun j => by rw [hkc, hlc]; fits [(hb j).2.1]) (by rw [hdc]; fits [(hb 0).2.2.1, hple])
      (fun j => by rw [hlc, ← pow_two]; fits [(hb j).2.2.2.2.2.1]) ..)
      [hlc, hsc, hkc, hdc, hsk, hkd, hinj, same_input hcs hsk hinput]
    with d ⟨hdcounts, hdr, hdm⟩
  have hds : Same x d := ⟨fun i hi => (hdr i (by
      rcases hi with h | h | rfl <;> first | omega | decide)).trans (hcs.1 i hi),
    fun a ha' => (hdm a (hkc ▸ ha')).trans (hcs.2 a ha')⟩
  have hddigits : d.regs digits = x.regs digits := hds.1 _ (by decide)
  have he : ExecWithin (w + 2) secondSetup d (secondState d) 6 :=
    exec_secondSetup d h3 (hddigits.symm ▸ h3d) fun j => by
      rw [hddigits, hdcounts j, hlc j]
      have hcoll : coll (S j) p ≤ x.regs (CountCall.length j) ^ 2 := (coll_le_sq _ _).trans
        (Nat.pow_le_pow_left (Finset.card_image_le.trans_eq (Finset.card_range _)) 2)
      exact hbudget.of_le ((Nat.mul_le_mul_left _ hcoll).trans (hb j).2.2.2.2.2.2.2.1)
  wram_call he
  have hfirst : (secondState d).regs first = p := by
    change d.regs first = p; rw [hdr first (by decide)]; wram_simp
  refine WP.seq ?_
  wram_call (exec_search x (secondState d) values hmod hbudget
      ⟨fun i hi => (he.regs_eq (preserves_param i hi).2.2.2.2.1).trans (hds.1 i hi), hds.2⟩
      (by change d.regs first > 0; exact hfirst.symm ▸ hp.1)
      (by change d.regs first ≤ _; exact hfirst.symm ▸ hp.2)
      hbefore hbitmap hvalues hsk hkd hinput hinj) framed with v₃ m₃ ⟨hfs, hfq⟩
  have hecut (j : Fin 3) : (secondState d).regs (CollisionTest.threshold j) =
      3 * x.regs digits * coll (S j) p := by
    rw [← hddigits, ← show d.regs (CountCall.result j) = coll (S j) p by
      simpa only [hlc j] using hdcounts j]
    fin_cases j <;> rfl
  have hfanswer : v₃ Search.answer = q := by
    simpa only [show (secondState d).regs Search.factor = p from hfirst, hecut, hcard,
      forall_three, q, secondP] using hfq
  have hprod : Fits (w + 2) (p * q) :=
    hbudget.of_le ((show p * q ≤ x.regs Search.limit ^ 2 by
      simpa only [pow_two] using Nat.mul_le_mul hp.2 hq.2).trans (by have := (hb 0).2.2.1; omega))
  wram_exec [hfanswer, hfirst, hprod]
  refine ⟨by simp only [(same_regs hbs).1, cost]; omega,
    fun i hi => by have := (hne_mid i hi).2.2.2; wram_simp [this, hfs.1 i hi],
    hfs.2, by wram_simp [hfirst]; rfl, by wram_simp [hfirst]; rfl⟩

/-- The finite selector program never reads the word width. -/
theorem not_readsWidth : ¬program.ReadsWidth := by decide

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Modulus
