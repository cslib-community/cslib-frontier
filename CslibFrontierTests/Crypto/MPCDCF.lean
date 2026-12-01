/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.MPC.DCF
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete and Boundary Tests for Distributed Comparison Functions (DCF)

Non-vacuous exhaustive `n = 3` (domain `0..7`) evaluations and negative witnesses over `ZMod 7`
and `ZMod 2` exercising `CslibFrontier.Crypto.Protocols.MPC.DCF`:

1. **Exhaustive depth-`3` comparison checks (`ZMod 7`):** verifies `treeDCFGenOfSeeds` /
   `treeDCF.eval` across all `8` inputs `x : Fin 3 → Bool` for interior threshold `α = 5` and both
   endpoints `α = 0` and `α = 7`, as well as `bitsToNat` consistency.
2. **One-dimensional interval evaluation `[2, 6)` (`ZMod 7`):** subtracts two independent `treeDCF`
   instances via `TwoPartyDCF.intervalEval` and confirms `[0, 0, 3, 3, 3, 3, 0, 0]` across all `8`
   inputs.
3. **Invariant, table DCF, and `3`-hop PRG reduction instantiations:** non-zero incoming accumulator
   check for `treeDCF_invariant`, `tableDCF_correct` / `tableDCF_distAdvantage_eq_zero`, and
   `treeDCF_privacy_eq` / `treeDCF_privacy_le` over `ZMod 7` and `ZMod 2`.
4. **Negative boundary witness:** flipping `valCW` at tree level `1` violates `cmpFn` at `x = 4`
   (`¬ brokenTreeDCF.Correct`).
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.MPCDCF

open Cslib
open Cslib.Crypto
open Cslib.Probability
open Cslib.Crypto.Protocols.MPC.DCF

/-- Big-endian 3-bit representation of `i : Fin 8` (`bit 0` is MSB). -/
def bitsOfFin8 (i : Fin 8) : Fin 3 → Bool
  | 0 => decide (i.val / 4 % 2 = 1)
  | 1 => decide (i.val / 2 % 2 = 1)
  | 2 => decide (i.val % 2 = 1)

theorem bitsToNat_bitsOfFin8 (i : Fin 8) : bitsToNat (bitsOfFin8 i) = i.val := by
  fin_cases i <;> decide

/-- Toy deterministic seed-expanding PRG for concrete `ZMod 7` DCF tests. -/
def testPrg7 (s : BitString 4) : (BitString 4 × ZMod 7 × Bool) × (BitString 4 × ZMod 7 × Bool) :=
  let sL : BitString 4 := fun i => xor (s i) (decide (i.val = 0))
  let sR : BitString 4 := fun i => xor (s i) (decide (i.val = 1))
  let vL : ZMod 7 := if s 0 then 3 else 5
  let vR : ZMod 7 := if s 1 then 6 else 2
  ((sL, vL, s 2), (sR, vR, s 3))

/-- Non-trivial leaf converter for concrete `ZMod 7` DCF tests. -/
def testConvert7 (s : BitString 4) : ZMod 7 :=
  (if s 0 then 1 else 0) + (if s 1 then 2 else 0) + (if s 2 then 4 else 0)

def rootSeed0 : BitString 4 := fun i => decide (i.val % 2 = 0)
def rootSeed1 : BitString 4 := fun i => decide (i.val < 2)
def rootSeed2 : BitString 4 := fun i => decide (i.val = 3)
def rootSeed3 : BitString 4 := fun i => decide (1 ≤ i.val)

/-! ### 1. Exhaustive `n = 3` DCF evaluation checks over `ZMod 7` -/

theorem treeDCF_zmod7_alpha5_all :
    ∀ i : Fin 8,
      let (k₀, k₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
        (bitsOfFin8 5) (4 : ZMod 7)
      (treeDCF (n := 3) testPrg7 testConvert7).eval false k₀ (bitsOfFin8 i) +
        (treeDCF (n := 3) testPrg7 testConvert7).eval true k₁ (bitsOfFin8 i) =
        if i.val < 5 then (4 : ZMod 7) else 0 := by
  intro i
  fin_cases i <;> decide

theorem treeDCF_zmod7_alpha0_all :
    ∀ i : Fin 8,
      let (k₀, k₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
        (bitsOfFin8 0) (4 : ZMod 7)
      (treeDCF (n := 3) testPrg7 testConvert7).eval false k₀ (bitsOfFin8 i) +
        (treeDCF (n := 3) testPrg7 testConvert7).eval true k₁ (bitsOfFin8 i) = 0 := by
  intro i
  fin_cases i <;> decide

theorem treeDCF_zmod7_alpha7_all :
    ∀ i : Fin 8,
      let (k₀, k₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
        (bitsOfFin8 7) (4 : ZMod 7)
      (treeDCF (n := 3) testPrg7 testConvert7).eval false k₀ (bitsOfFin8 i) +
        (treeDCF (n := 3) testPrg7 testConvert7).eval true k₁ (bitsOfFin8 i) =
        if i.val < 7 then (4 : ZMod 7) else 0 := by
  intro i
  fin_cases i <;> decide

/-! ### 2. 1D interval evaluation `[2, 6)` over `ZMod 7` from two DCFs -/

theorem treeDCF_zmod7_interval_2_6_all :
    ∀ i : Fin 8,
      let (ka₀, ka₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
        (bitsOfFin8 2) (3 : ZMod 7)
      let (kb₀, kb₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed2 rootSeed3
        (bitsOfFin8 6) (3 : ZMod 7)
      (treeDCF (n := 3) testPrg7 testConvert7).intervalEval false ka₀ kb₀ (bitsOfFin8 i) +
        (treeDCF (n := 3) testPrg7 testConvert7).intervalEval true ka₁ kb₁ (bitsOfFin8 i) =
        if 2 ≤ i.val ∧ i.val < 6 then (3 : ZMod 7) else 0 := by
  intro i
  fin_cases i <;> decide

theorem intervalFn_2_6_symbolic (i : Fin 8) :
    intervalFn (bitsOfFin8 2) (bitsOfFin8 6) (3 : ZMod 7) (bitsOfFin8 i) =
      if 2 ≤ i.val ∧ i.val < 6 then (3 : ZMod 7) else 0 := by
  have hle : bitsToNat (bitsOfFin8 2) ≤ bitsToNat (bitsOfFin8 6) := by decide
  rw [cmpFn_sub_cmpFn_nat hle, bitsToNat_bitsOfFin8, bitsToNat_bitsOfFin8, bitsToNat_bitsOfFin8,
    show ((2 : Fin 8) : ℕ) = 2 from rfl, show ((6 : Fin 8) : ℕ) = 6 from rfl]

/-! ### 3. Invariant with non-zero accumulators, `tableDCF`, and `3`-hop PRG privacy -/

theorem treeDCF_invariant_nonzero_acc_check :
    let st₀ : DCFNode 4 := ⟨rootSeed0, true⟩
    let st₁ : DCFNode 4 := ⟨rootSeed1, false⟩
    let α : Fin 2 → Bool := ![true, false]
    let x : Fin 2 → Bool := ![false, true]
    let (cws, cwOut) := dcfGenTail testPrg7 testConvert7 st₀ st₁ (3 + 2 : ZMod 7) α (5 : ZMod 7)
    dcfEvalTail testPrg7 testConvert7 false st₀ 3 cws cwOut x +
      dcfEvalTail testPrg7 testConvert7 true st₁ 2 cws cwOut x = cmpFn α (5 : ZMod 7) x :=
  treeDCF_invariant testPrg7 testConvert7 (st₀ := ⟨rootSeed0, true⟩) (st₁ := ⟨rootSeed1, false⟩)
    rfl 3 2 ![true, false] ![false, true] (5 : ZMod 7)

theorem tableDCF_zmod7_correct : (tableDCF (n := 3) (G := ZMod 7)).Correct :=
  tableDCF_correct

theorem tableDCF_zmod7_zero_adv (b : Bool) (α₁ α₂ : Fin 3 → Bool) (β₁ β₂ : ZMod 7)
    (D : ((Fin 3 → Bool) → ZMod 7) → Experiment) :
    distAdvantage
      (do let p ← (tableDCF (n := 3) (G := ZMod 7)).gen α₁ β₁; pure (if b then p.snd else p.fst))
      (do let p ← (tableDCF (n := 3) (G := ZMod 7)).gen α₂ β₂; pure (if b then p.snd else p.fst))
      D = 0 :=
  tableDCF_distAdvantage_eq_zero b α₁ α₂ β₁ β₂ D

theorem treeDCF_zmod7_privacy_bound (b : Bool) (α : Fin 3 → Bool) (β : ZMod 7)
    (D : DCFTreeKey 4 3 (ZMod 7) → Experiment) :
    (distAdvantage (treeDCFKeyProg testPrg7 testConvert7 b α β)
      (treeDCFSimKey (κ := 4) (n := 3) (G := ZMod 7)) D : ℝ) ≤
      3 * (treeDCFPRG testPrg7).advantage
        (treeDCFReduction testPrg7 testConvert7 b α β D) := by
  simpa using treeDCF_privacy_le testPrg7 testConvert7 b α β D

def testPrg2 (s : BitString 4) : (BitString 4 × ZMod 2 × Bool) × (BitString 4 × ZMod 2 × Bool) :=
  let (l, r) := testPrg7 s
  ((l.fst, if l.snd.fst = 0 then 0 else 1, l.snd.snd),
   (r.fst, if r.snd.fst = 0 then 0 else 1, r.snd.snd))

def testConvert2 (s : BitString 4) : ZMod 2 :=
  if s 0 then 1 else 0

theorem treeDCF_zmod2_privacy_eq (b : Bool) (α : Fin 3 → Bool) (β : ZMod 2)
    (D : DCFTreeKey 4 3 (ZMod 2) → Experiment) :
    (distAdvantage (treeDCFKeyProg testPrg2 testConvert2 b α β)
      (treeDCFSimKey (κ := 4) (n := 3) (G := ZMod 2)) D : ℝ) =
      3 * (treeDCFPRG testPrg2).advantage
        (treeDCFReduction testPrg2 testConvert2 b α β D) := by
  simpa using treeDCF_privacy_eq testPrg2 testConvert2 b α β D

/-! ### 4. Negative boundary witness: corrupting `valCW` at level `1` -/

/-- Corrupt party `1`'s key by adding `1 : ZMod 7` to the level-`1` value correction word. -/
def corruptValCW1 (k : DCFTreeKey 4 3 (ZMod 7)) : DCFTreeKey 4 3 (ZMod 7) :=
  { k with
    cws := fun i =>
      if i = 1 then { k.cws i with valCW := (k.cws i).valCW + 1 } else k.cws i }

/-- Variant of `treeDCF` whose party-`1` key has corrupted `valCW` at level `1`. -/
noncomputable def brokenTreeDCF : TwoPartyDCF (DCFTreeKey 4 3 (ZMod 7)) 3 (ZMod 7) where
  gen α β := do
    let p ← (treeDCF testPrg7 testConvert7).gen α β
    pure (p.fst, corruptValCW1 p.snd)
  eval := (treeDCF testPrg7 testConvert7).eval

theorem broken_valCW_fails_cmpFn :
    let (k₀, k₁) := treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
      (bitsOfFin8 5) (4 : ZMod 7)
    (treeDCF (n := 3) testPrg7 testConvert7).eval false k₀ (bitsOfFin8 4) +
      (treeDCF (n := 3) testPrg7 testConvert7).eval true (corruptValCW1 k₁) (bitsOfFin8 4) ≠
      cmpFn (bitsOfFin8 5) (4 : ZMod 7) (bitsOfFin8 4) := by
  decide

theorem not_brokenTreeDCF_correct : ¬ brokenTreeDCF.Correct := by
  intro hc
  unfold TwoPartyDCF.Correct at hc
  rcases hpair : treeDCFGenOfSeeds testPrg7 testConvert7 rootSeed0 rootSeed1
      (bitsOfFin8 5) (4 : ZMod 7) with ⟨k₀, k₁⟩
  have hsupp :
      (k₀, corruptValCW1 k₁) ∈
        (ProbComp.eval (brokenTreeDCF.gen (bitsOfFin8 5) (4 : ZMod 7))).support := by
    simp only [brokenTreeDCF, treeDCF, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, _root_.PMF.mem_support_bind_iff, _root_.PMF.mem_support_pure_iff]
    refine ⟨(k₀, k₁), ⟨rootSeed0, Cslib.Probability.PMF.mem_support_uniformOfFintype _,
      rootSeed1, Cslib.Probability.PMF.mem_support_uniformOfFintype _, ?_⟩, rfl⟩
    simp only [hpair]
  have heq := hc (bitsOfFin8 5) (4 : ZMod 7) k₀ (corruptValCW1 k₁) hsupp (bitsOfFin8 4)
  have hfail := broken_valCW_fails_cmpFn
  rw [hpair] at hfail
  exact hfail heq

end CslibFrontierTests.Crypto.MPCDCF
