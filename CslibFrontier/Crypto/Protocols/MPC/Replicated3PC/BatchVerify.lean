/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Tactic.UniformRelabel

/-!
# Active Replicated-Share Opening and Post-Execution Batched Multiplication Verification

This module extends `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC` (`RSS3Share`, `reconstruct`,
`partyHold`, `rss3MulLocalOfHold`, `rss3MulLocal`) with active-security primitives for 3-party
2-out-of-3 replicated secret sharing (RSS) over a commutative ring or finite field, motivated by
[FurukawaLindellNofWeinstein2017], [ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017],
and [ChidaGenkinHamadaIkarashiKikuchiLindellNof2018]:

1. **Replicated-share consistency check (`rss3OpenVerify`, `rss3OpenVerifyActive`,
   `rss3OpenProtocol`):** each party `j : Fin 3` receives its missing share `x (j + 2)` from both
   `j + 1` and `j + 2` and aborts (`none`) on mismatch. Against any single actively corrupted party
   `c : Fin 3`, every non-aborting honest party reconstructs the exact secret
   (`rss3OpenVerifyActive_sound`) and any forged share triggers deterministic abort
   (`rss3OpenVerifyActive_detect`).
2. **1-round dot-product and active additive error extraction (`rss3DotProd`, `mulErr`, `dotErr`,
   `rss3MulActive`, `rss3DotProdActive`):** corrupting party `c`'s single outgoing message in
   1-round RSS multiplication or length-`M` dot-product induces an exact additive error computable
   solely from `c`'s local share view and outgoing message (`mulErr_rss3MulActive`,
   `dotErr_rss3DotProdActive`).
3. **Post-execution batched multiplication verification (`batchMulVerify`, `batchMulVerifyActive`,
   `batchMulVerifyParallel`, `batchMulTranscript`):** verifies `M` candidate triples
   `(a_m, b_m, c_m)` using one masking dot-product `(a', c')` and a uniform challenge
   `r : Fin M → F`:
   - Exact algebraic residual identity `T = (∑ m, r m * e m) - e_dot` (`batchMulVerify_T_eq`).
   - Perfect completeness (`batchMulVerify_complete`).
   - Exact soundness `1 / Fintype.card F` (`batchMulVerify_sound_eq`), active-opening soundness
     `≤ 1 / Fintype.card F` (`batchMulVerifyActive_sound_le`), and `k`-fold parallel soundness
     `(1 / Fintype.card F) ^ k` (`batchMulVerify_parallel_sound_eq`,
     `batchMulVerify_parallel_sound_le`).
   - Perfect transcript privacy (`batchMulVerify_private`).

## Scope

* Motivated by [FurukawaLindellNofWeinstein2017],
  [ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017], and
  [ChidaGenkinHamadaIkarashiKikuchiLindellNof2018], presented as standalone algebraic and
  exact-`PMF` primitives rather than source-indexed formalizations of specific cited theorems
  (proceedings PDFs were not inspected firsthand; no internal section or theorem numbers are
  claimed).
* `batchMulVerify` verifies a fixed batch of `M` candidate multiplication triples with an explicit
  random challenge vector `r : Fin M → F` rather than deriving challenges from a coin-flipping
  functionality or PRG, and `batchMulVerify_parallel_sound_eq` uses `k` independent challenge
  vectors and masking dot-products.
* Standalone 1-corrupted active simulation with abort (joint corrupt view and honest output shares
  within statistical distance `1 / Fintype.card F` of an ideal zero-error multiplication-with-abort
  execution) is proved in `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.Malicious`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OfPartyHold`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3ZeroOfPair`: assembling `RSS3Share` values from a
  single party's share pair and missing share.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerify`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerifyActive`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenSchedule`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenProtocol`: active-checked replicated-share
  opening and its synchronous `MPC.Protocol`.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3DotProdLocal`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3DotProd`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.mulErr`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.dotErr`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3MulActive`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3DotProdActive`: 1-round dot-product and active
  additive error model.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulRhoShare`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulRho`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulTShare`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulT`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerifyActive`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerifyParallel`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.BatchMulTranscript`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulTranscript`: batched multiplication verification
  and its public transcript.

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerify_honest`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerifyActive_eq_some_iff`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerifyActive_sound`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenVerifyActive_detect`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.rss3OpenProtocol_correct`: opening completeness,
  active soundness, and probability-1 tampering detection.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.reconstruct_rss3DotProd`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.mulErr_rss3MulActive`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.dotErr_rss3DotProdActive`: dot-product correctness and
  additive error extraction.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_T_eq`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_complete`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_sound_eq`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerifyActive_sound_le`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_parallel_sound_eq`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_parallel_sound_le`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.batchMulVerify_private`: residual identity,
  completeness, single/parallel/active soundness, and transcript privacy.

## References

* [J. Furukawa, Y. Lindell, A. Nof, O. Weinstein, *High-Throughput Secure Three-Party Computation
  for Malicious Adversaries and an Honest Majority*][FurukawaLindellNofWeinstein2017],
  EUROCRYPT 2017, LNCS 10211, pp. 225–255 (background motivation).
* [T. Araki, A. Barak, J. Furukawa, T. Lichter, Y. Lindell, A. Nof, K. Ohara, A. Watzman,
  O. Weinstein, *Optimized Honest-Majority MPC for Malicious Adversaries — Breaking the
  1 Billion-Gate Per Second
  Barrier*][ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017], IEEE S&P 2017,
  pp. 843–862 (background motivation).
* [K. Chida, D. Genkin, K. Hamada, D. Ikarashi, R. Kikuchi, Y. Lindell, A. Nof, *Fast Large-Scale
  Honest-Majority MPC for Malicious Adversaries*][ChidaGenkinHamadaIkarashiKikuchiLindellNof2018],
  CRYPTO 2018, LNCS 10993, pp. 34–64 (background motivation).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### 1. Cyclic assembly helpers for `RSS3Share` -/

/-- Assemble an `RSS3Share R` from party `c`'s held pair `v = (x c, x (c + 1))` and its missing
share `h = x (c + 2)`. -/
@[expose] def rss3OfPartyHold {R : Type*} (c : Fin 3) (v : R × R) (h : R) : RSS3Share R :=
  fun i => if i = c then v.1 else if i = c + 1 then v.2 else h

/-- Assemble a zero-sum `RSS3Share R` from party `c`'s coordinate pair `p = (α c, α (c + 1))`,
setting `α (c + 2) = -(p.1 + p.2)`. -/
@[expose] def rss3ZeroOfPair {R : Type*} [AddCommGroup R] (c : Fin 3) (p : R × R) : RSS3Share R :=
  rss3OfPartyHold c p (-(p.1 + p.2))

@[simp] theorem rss3OfPartyHold_self {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    rss3OfPartyHold c v h c = v.1 := by
  simp [rss3OfPartyHold]

@[simp] theorem rss3OfPartyHold_next {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    rss3OfPartyHold c v h (c + 1) = v.2 := by
  fin_cases c <;> simp [rss3OfPartyHold]

@[simp] theorem rss3OfPartyHold_prev {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    rss3OfPartyHold c v h (c + 2) = h := by
  fin_cases c <;> simp [rss3OfPartyHold]

@[simp] theorem partyHold_rss3OfPartyHold {R : Type*} (c : Fin 3) (v : R × R) (h : R) :
    partyHold (rss3OfPartyHold c v h) c = v := by
  simp [partyHold]

/-- Cyclic reconstruction identity: `reconstruct x = x c + x (c + 1) + x (c + 2)`. -/
theorem reconstruct_eq_from {R : Type*} [AddCommMonoid R] (c : Fin 3) (x : RSS3Share R) :
    reconstruct x = x c + x (c + 1) + x (c + 2) := by
  fin_cases c
  · rfl
  · change x 0 + x 1 + x 2 = x 1 + x 2 + x 0
    ac_rfl
  · change x 0 + x 1 + x 2 = x 2 + x 0 + x 1
    ac_rfl

/-- `rss3ZeroOfPair c p` always reconstructs `0`. -/
@[simp] theorem reconstruct_rss3ZeroOfPair {R : Type*} [AddCommGroup R] (c : Fin 3) (p : R × R) :
    reconstruct (rss3ZeroOfPair c p) = 0 := by
  rw [reconstruct_eq_from c, rss3ZeroOfPair, rss3OfPartyHold_self, rss3OfPartyHold_next,
    rss3OfPartyHold_prev]
  abel

/-- An `RSS3Share` over an `AddCommGroup` is uniquely determined by party `c`'s held pair and its
reconstructed secret. -/
theorem rss3Share_eq_of_partyHold_reconstruct {R : Type*} [AddCommGroup R]
    (c : Fin 3) (x : RSS3Share R) :
    rss3OfPartyHold c (partyHold x c) (reconstruct x - x c - x (c + 1)) = x := by
  funext i
  rcases (by fin_cases c <;> fin_cases i <;> decide : i = c ∨ i = c + 1 ∨ i = c + 2) with
    rfl | rfl | rfl
  · simp [partyHold]
  · simp [partyHold]
  · rw [rss3OfPartyHold_prev, reconstruct_eq_from c]
    abel

/-! ### 2. Replicated-share consistency check (`rss3OpenVerify`) -/

/-- Local replicated-share consistency check performed by a party holding `own = (x j, x (j + 1))`
upon receiving claims `fromNext` (from `j + 1`) and `fromPrev` (from `j + 2`) of its missing share
`x (j + 2)`: returns `some (own.1 + own.2 + fromNext)` iff `fromNext = fromPrev`, else `none`. -/
@[expose] def rss3OpenVerify {R : Type*} [Add R] [DecidableEq R]
    (own : R × R) (fromNext fromPrev : R) : Option R :=
  if fromNext = fromPrev then some (own.1 + own.2 + fromNext) else none

/-- Active 3-party execution of `rss3OpenVerify` on sharing `x` when single party `c : Fin 3` is
actively corrupted and sends `advMsg j` to party `j`, while each honest party forwards `x (j + 2)`.
-/
@[expose] def rss3OpenVerifyActive {R : Type*} [Add R] [DecidableEq R]
    (x : RSS3Share R) (c : Fin 3) (advMsg : Fin 3 → R) (j : Fin 3) : Option R :=
  rss3OpenVerify (partyHold x j)
    (if j + 1 = c then advMsg j else x (j + 2))
    (if j + 2 = c then advMsg j else x (j + 2))

/-- Honest `rss3OpenVerify` reconstructs `some (reconstruct x)` for every party `j`. -/
theorem rss3OpenVerify_honest {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : RSS3Share R) (j : Fin 3) :
    rss3OpenVerify (partyHold x j) (x (j + 2)) (x (j + 2)) = some (reconstruct x) := by
  simp [rss3OpenVerify, partyHold, reconstruct_eq_from j]

/-- Exact characterization of `rss3OpenVerifyActive` for any honest party `j ≠ c`: party `j`
outputs `some y` iff the corrupted party sent the true missing share `x (j + 2)` and
`y = reconstruct x`. -/
theorem rss3OpenVerifyActive_eq_some_iff {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : RSS3Share R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) (y : R) :
    rss3OpenVerifyActive x c advMsg j = some y ↔
      advMsg j = x (j + 2) ∧ y = reconstruct x := by
  have hcase : (j + 1 = c ∧ j + 2 ≠ c) ∨ (j + 1 ≠ c ∧ j + 2 = c) := by
    fin_cases c <;> fin_cases j <;> simp_all
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [rss3OpenVerifyActive, rss3OpenVerify, partyHold, h1, h2, ↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, h, reconstruct_eq_from j, h1, true_and, eq_comm]
    · simp [h]
  · simp only [rss3OpenVerifyActive, rss3OpenVerify, partyHold, h1, h2, ↓reduceIte]
    split_ifs with h
    · simp only [Option.some.injEq, h.symm, reconstruct_eq_from j, h2, true_and, eq_comm]
    · simp [Ne.symm h]

/-- **Active soundness of `rss3OpenVerifyActive`**: against any single actively corrupted party `c`,
every non-aborting honest party `j ≠ c` outputs the exact secret `reconstruct x`. -/
theorem rss3OpenVerifyActive_sound {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : RSS3Share R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) {y : R}
    (hy : rss3OpenVerifyActive x c advMsg j = some y) :
    y = reconstruct x :=
  ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp hy).2

/-- **Probability-1 tampering detection**: if corrupted party `c` sends any forged share
`advMsg j ≠ x (j + 2)` to honest party `j ≠ c`, then `rss3OpenVerifyActive` returns `none`. -/
theorem rss3OpenVerifyActive_detect {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : RSS3Share R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c)
    (htamper : advMsg j ≠ x (j + 2)) :
    rss3OpenVerifyActive x c advMsg j = none := by
  cases h : rss3OpenVerifyActive x c advMsg j with
  | none => rfl
  | some y => exact (htamper ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp h).1).elim

/-- An honest party `j ≠ c` does not abort in `rss3OpenVerifyActive` iff `c` sends `x (j + 2)`. -/
theorem rss3OpenVerifyActive_isSome_iff {R : Type*} [AddCommMonoid R] [DecidableEq R]
    (x : RSS3Share R) (c : Fin 3) (advMsg : Fin 3 → R) {j : Fin 3} (hj : j ≠ c) :
    (rss3OpenVerifyActive x c advMsg j).isSome ↔ advMsg j = x (j + 2) := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    exact ((rss3OpenVerifyActive_eq_some_iff x c advMsg hj y).mp hy).1
  · intro h
    rw [Option.isSome_iff_exists]
    exact ⟨reconstruct x, (rss3OpenVerifyActive_eq_some_iff x c advMsg hj _).mpr ⟨h, rfl⟩⟩

/-- Communication schedule for the 3-party active-checked opening protocol: every party `j` receives
its missing share `x (j + 2)` from both `j + 1` and `j + 2`. -/
@[expose, reducible] def rss3OpenSchedule (R : Type) : Schedule 3 noOracleSpec :=
  [ .message (spec := noOracleSpec) 1 0 R, .message (spec := noOracleSpec) 2 0 R,
    .message (spec := noOracleSpec) 2 1 R, .message (spec := noOracleSpec) 0 1 R,
    .message (spec := noOracleSpec) 0 2 R, .message (spec := noOracleSpec) 1 2 R ]

/-- Honest 3-party active-checked opening protocol over `MPC.Protocol`: each party `i` sends
`x (i + 1)` to `i + 2` and `x i` to `i + 1`, then verifies equality of the two received copies of
its missing share `x (i + 2)`. -/
@[expose] noncomputable def rss3OpenProtocol (R : Type) [Add R] [DecidableEq R] :
    Protocol 3 noOracleSpec (rss3OpenSchedule R)
      (fun _ => R × R) (fun _ => Unit) (fun _ => Option R) where
  sampleCoins _ := pure ()
  steps :=
    .message (sender := 1) (receiver := 0) (fun (inp, _) => inp.snd) <|
    .message (sender := 2) (receiver := 0) (fun ((inp, _), _) => inp.fst) <|
    .message (sender := 2) (receiver := 1) (fun (((inp, _), _), _) => inp.snd) <|
    .message (sender := 0) (receiver := 1) (fun ((((inp, _), _), _), _) => inp.fst) <|
    .message (sender := 0) (receiver := 2) (fun (((((inp, _), _), _), _), _) => inp.snd) <|
    .message (sender := 1) (receiver := 2) (fun ((((((inp, _), _), _), _), _), _) => inp.fst) <|
    .done fun i (((((((inp, _), m10), m20), m21), m01), m02), m12) =>
      match i with
      | 0 => rss3OpenVerify inp (m10 rfl) (m20 rfl)
      | 1 => rss3OpenVerify inp (m21 rfl) (m01 rfl)
      | 2 => rss3OpenVerify inp (m02 rfl) (m12 rfl)

/-- Honest completeness of `rss3OpenProtocol`: on consistent replicated shares of `x`, all three
parties output `some (reconstruct x)` with probability `1`. -/
theorem rss3OpenProtocol_correct {R : Type} [AddCommMonoid R] [DecidableEq R] (x : RSS3Share R) :
    ((rss3OpenProtocol R).evalWith noOracleWorld (fun i => partyHold x i)).map Prod.snd =
      PMF.pure (fun _ => some (reconstruct x)) := by
  rw [Protocol.evalWith_eq]
  simp only [rss3OpenProtocol, ProbComp.eval_pi_pure, PMF.pure_bind,
    Steps.evalWith_message, Steps.evalWith_done, PMF.pure_map]
  refine congrArg PMF.pure (funext fun i => ?_)
  fin_cases i
  · exact rss3OpenVerify_honest x 0
  · exact rss3OpenVerify_honest x 1
  · exact rss3OpenVerify_honest x 2

/-! ### 3. 1-round dot-product and active additive error extraction -/

/-- Local 3PC RSS length-`M` dot-product cross-term computed by party `i` (1 ring element). -/
@[expose] def rss3DotProdLocal {M : ℕ} {R : Type*} [Ring R]
    (va vb : Fin M → R × R) : R :=
  ∑ m, rss3MulLocalOfHold (va m) (vb m) 0

/-- Honest 1-round 3PC RSS length-`M` dot-product output sharing (communicates 1 ring element per
party, independent of `M`). -/
@[expose] def rss3DotProd {M : ℕ} {R : Type*} [Ring R]
    (a b : Fin M → RSS3Share R) (α : RSS3Share R) : RSS3Share R :=
  fun i => rss3DotProdLocal (fun m => partyHold (a m) i) (fun m => partyHold (b m) i) + α i

/-- Honest 1-round 3PC RSS dot-product reconstructs `∑ m, reconstruct (a m) * reconstruct (b m)`.
-/
theorem reconstruct_rss3DotProd {M : ℕ} {R : Type*} [CommRing R]
    (a b : Fin M → RSS3Share R) (α : RSS3Share R) (hα : reconstruct α = 0) :
    reconstruct (rss3DotProd a b α) = ∑ m, reconstruct (a m) * reconstruct (b m) := by
  have hterm (m : Fin M) :
      rss3MulLocal (a m) (b m) 0 0 + rss3MulLocal (a m) (b m) 0 1 +
        rss3MulLocal (a m) (b m) 0 2 = reconstruct (a m) * reconstruct (b m) :=
    reconstruct_rss3MulLocal (by simp)
  have hsum : reconstruct (rss3DotProd a b α) =
      (∑ m, (rss3MulLocal (a m) (b m) 0 0 + rss3MulLocal (a m) (b m) 0 1 +
        rss3MulLocal (a m) (b m) 0 2)) + reconstruct α := by
    simp only [reconstruct, rss3DotProd, rss3DotProdLocal, rss3MulLocal, Pi.zero_apply,
      Finset.sum_add_distrib]
    ring
  simp_rw [hterm] at hsum
  rw [hsum, hα, add_zero]

/-- Effective additive multiplication error `reconstruct cShare - reconstruct a * reconstruct b`. -/
@[expose] def mulErr {R : Type*} [Ring R] (a b cShare : RSS3Share R) : R :=
  reconstruct cShare - reconstruct a * reconstruct b

/-- Effective additive dot-product error
`reconstruct c' - ∑ m, reconstruct (a' m) * reconstruct (b m)`. -/
@[expose] def dotErr {M : ℕ} {R : Type*} [Ring R]
    (a' b : Fin M → RSS3Share R) (c' : RSS3Share R) : R :=
  reconstruct c' - ∑ m, reconstruct (a' m) * reconstruct (b m)

/-- Active 1-round multiplication sharing when corrupted party `c : Fin 3` replaces its outgoing
share with `advMul`. -/
@[expose] def rss3MulActive {R : Type*} [Ring R]
    (a b α : RSS3Share R) (c : Fin 3) (advMul : R) : RSS3Share R :=
  Function.update (rss3MulLocal a b α) c advMul

/-- Active 1-round dot-product sharing when corrupted party `c : Fin 3` replaces its outgoing share
with `advDot`. -/
@[expose] def rss3DotProdActive {M : ℕ} {R : Type*} [Ring R]
    (a' b : Fin M → RSS3Share R) (α' : RSS3Share R) (c : Fin 3) (advDot : R) : RSS3Share R :=
  Function.update (rss3DotProd a' b α') c advDot

/-- **Additive attack extraction (multiplication):** replacing party `c`'s outgoing multiplication
share with `advMul` induces exact additive error
`advMul - rss3MulLocalOfHold (partyHold a c) (partyHold b c) (α c)`, depending only on party `c`'s
local view and outgoing message. -/
theorem mulErr_rss3MulActive {R : Type*} [CommRing R]
    (a b α : RSS3Share R) (hα : reconstruct α = 0) (c : Fin 3) (advMul : R) :
    mulErr a b (rss3MulActive a b α c advMul) =
      advMul - rss3MulLocalOfHold (partyHold a c) (partyHold b c) (α c) := by
  unfold mulErr
  rw [← reconstruct_rss3MulLocal (α := α) hα,
    reconstruct_eq_from c (rss3MulActive a b α c advMul),
    reconstruct_eq_from c (rss3MulLocal a b α)]
  have h1 : c + 1 ≠ c := by fin_cases c <;> decide
  have h2 : c + 2 ≠ c := by fin_cases c <;> decide
  simp [rss3MulActive, rss3MulLocal, h1, h2]

/-- **Additive attack extraction (dot-product):** replacing party `c`'s outgoing dot-product share
with `advDot` induces exact additive error
`advDot - (rss3DotProdLocal (fun m => partyHold (a' m) c) (fun m => partyHold (b m) c) + α' c)`. -/
theorem dotErr_rss3DotProdActive {M : ℕ} {R : Type*} [CommRing R]
    (a' b : Fin M → RSS3Share R) (α' : RSS3Share R) (hα' : reconstruct α' = 0)
    (c : Fin 3) (advDot : R) :
    dotErr a' b (rss3DotProdActive a' b α' c advDot) =
      advDot - (rss3DotProdLocal (fun m => partyHold (a' m) c)
        (fun m => partyHold (b m) c) + α' c) := by
  unfold dotErr
  rw [← reconstruct_rss3DotProd a' b α' hα',
    reconstruct_eq_from c (rss3DotProdActive a' b α' c advDot),
    reconstruct_eq_from c (rss3DotProd a' b α')]
  have h1 : c + 1 ≠ c := by fin_cases c <;> decide
  have h2 : c + 2 ≠ c := by fin_cases c <;> decide
  simp [rss3DotProdActive, rss3DotProd, h1, h2]

/-! ### 4. Post-execution batched multiplication verification (`batchMulVerify`) -/

/-- Local RSS3 sharing of masked opening `ρ_m = r_m · a_m - a'_m`. -/
@[expose] def batchMulRhoShare {M : ℕ} {F : Type*} [Ring F]
    (a a' : Fin M → RSS3Share F) (r : Fin M → F) (m : Fin M) : RSS3Share F :=
  fun i => r m * a m i - a' m i

/-- Reconstructed masked opening `ρ_m = r_m · reconstruct (a m) - reconstruct (a' m)`. -/
@[expose] def batchMulRho {M : ℕ} {F : Type*} [Ring F]
    (a a' : Fin M → RSS3Share F) (r : Fin M → F) (m : Fin M) : F :=
  reconstruct (batchMulRhoShare a a' r m)

/-- Local RSS3 sharing of verification residual `T = (∑ m, r_m · c_m) - c' - (∑ m, ρ_m · b_m)`. -/
@[expose] def batchMulTShare {M : ℕ} {F : Type*} [Ring F]
    (b cShare : Fin M → RSS3Share F) (c' : RSS3Share F) (r ρ : Fin M → F) : RSS3Share F :=
  fun i => (∑ m, r m * cShare m i) - c' i - ∑ m, ρ m * b m i

/-- Reconstructed verification residual `T` for challenge `r`. -/
@[expose] def batchMulT {M : ℕ} {F : Type*} [Ring F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F) : F :=
  reconstruct (batchMulTShare b cShare c' r (batchMulRho a a' r))

/-- Party `c`'s cyclic decomposition of `batchMulRho a a' r m`. -/
theorem batchMulRho_eq_from {M : ℕ} {F : Type*} [Ring F]
    (a a' : Fin M → RSS3Share F) (r : Fin M → F) (c : Fin 3) (m : Fin M) :
    batchMulRho a a' r m =
      (r m * (partyHold (a m) c).1 - (partyHold (a' m) c).1) +
      (r m * (partyHold (a m) c).2 - (partyHold (a' m) c).2) +
      batchMulRhoShare a a' r m (c + 2) := by
  unfold batchMulRho
  rw [reconstruct_eq_from c]
  simp [batchMulRhoShare, partyHold]

/-- Party `c`'s missing `T`-share equals `T - T_c - T_{c+1}`. -/
theorem batchMulTShare_prev_eq {M : ℕ} {F : Type*} [Ring F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F) (c : Fin 3) :
    batchMulTShare b cShare c' r (batchMulRho a a' r) (c + 2) =
      batchMulT a b cShare a' c' r -
        batchMulTShare b cShare c' r (batchMulRho a a' r) c -
        batchMulTShare b cShare c' r (batchMulRho a a' r) (c + 1) := by
  have h := reconstruct_eq_from c (batchMulTShare b cShare c' r (batchMulRho a a' r))
  change batchMulT a b cShare a' c' r = _ at h
  rw [h]
  abel

/-- **Post-execution batched multiplication verification (`batchMulVerify`):** checks `M` candidate
triples `(a_m, b_m, c_m)` with one masking dot-product `(a', c')` and challenge `r : Fin M → F`,
accepting iff the reconstructed verification residual `batchMulT` is `0`. -/
@[expose] def batchMulVerify {M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F) : Bool :=
  decide (batchMulT a b cShare a' c' r = 0)

/-- Active-opening version of `batchMulVerify` at party `j : Fin 3` when corrupted party `c` sends
Stage-2 opening messages `advOpenRho` (for `ρ`) and Stage-3 opening messages `advOpenT` (for `T`).
Stage-2 aborts propagate into Stage 3: if either honest party (`c + 1` or `c + 2`) detects
tampering while opening `ρ`, it withholds its Stage-3 `T`-share and both honest parties abort
(`false`). Returns `false` at the corrupted party `j = c`. -/
@[expose] def batchMulVerifyActive {M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F) (j : Fin 3) : Bool :=
  if j = c then
    false
  else
    let ρShare := batchMulRhoShare a a' r
    if ∀ k : Fin 3, k ≠ c → ∀ m : Fin M,
        (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) k).isSome then
      let ρ : Fin M → F := fun m =>
        (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) j).getD 0
      let tShare := batchMulTShare b cShare c' r ρ
      match rss3OpenVerifyActive tShare c advOpenT j with
      | none => false
      | some t => decide (t = 0)
    else
      false

/-- Exact acceptance formula for an honest party `j ≠ c` under active opening messages: both honest
parties must pass Stage-2 `ρ`-opening, party `j` must pass Stage-3 `T`-opening, and `batchMulT = 0`.
-/
theorem batchMulVerifyActive_at_honest {M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F)
    {j : Fin 3} (hj : j ≠ c) :
    batchMulVerifyActive a b cShare a' c' r c advOpenRho advOpenT j =
      (decide (∀ m : Fin M, advOpenRho m (c + 1) = batchMulRhoShare a a' r m c) &&
        decide (∀ m : Fin M, advOpenRho m (c + 2) = batchMulRhoShare a a' r m (c + 1)) &&
        decide (advOpenT j = batchMulTShare b cShare c' r (batchMulRho a a' r) (j + 2)) &&
        decide (batchMulT a b cShare a' c' r = 0)) := by
  have ⟨hc1, hc2, h12, h22⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ (c + 1) + 2 = c ∧ (c + 2) + 2 = c + 1 := by
    fin_cases c <;> decide
  have hall_iff : (∀ k : Fin 3, k ≠ c → ∀ m : Fin M,
        (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c (advOpenRho m) k).isSome) ↔
      (∀ m : Fin M, advOpenRho m (c + 1) = batchMulRhoShare a a' r m c) ∧
      (∀ m : Fin M, advOpenRho m (c + 2) = batchMulRhoShare a a' r m (c + 1)) := by
    constructor
    · intro h
      exact ⟨fun m => by
          simpa [h12] using (rss3OpenVerifyActive_isSome_iff _ c _ hc1).mp (h _ hc1 m),
        fun m => by
          simpa [h22] using (rss3OpenVerifyActive_isSome_iff _ c _ hc2).mp (h _ hc2 m)⟩
    · rintro ⟨h1, h2⟩ k hk m
      rcases (by fin_cases c <;> fin_cases k <;> simp_all : k = c + 1 ∨ k = c + 2) with rfl | rfl
      · exact (rss3OpenVerifyActive_isSome_iff _ c _ hc1).mpr (by simpa [h12] using h1 m)
      · exact (rss3OpenVerifyActive_isSome_iff _ c _ hc2).mpr (by simpa [h22] using h2 m)
  dsimp only [batchMulVerifyActive]
  rw [ite_eq_right hj]
  by_cases hρ : ∀ k : Fin 3, k ≠ c → ∀ m : Fin M,
      (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c (advOpenRho m) k).isSome
  · obtain ⟨h1, h2⟩ := hall_iff.mp hρ
    have hρFun : (fun m => (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
        (advOpenRho m) j).getD 0) = batchMulRho a a' r := by
      funext m
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hρ j hj m)
      rw [hv, Option.getD_some]
      exact rss3OpenVerifyActive_sound _ c _ hj hv
    rw [ite_eq_left hρ, hρFun, decide_eq_true h1, decide_eq_true h2, Bool.true_and, Bool.true_and]
    by_cases ht : advOpenT j = batchMulTShare b cShare c' r (batchMulRho a a' r) (j + 2)
    · have hsome : rss3OpenVerifyActive (batchMulTShare b cShare c' r (batchMulRho a a' r))
          c advOpenT j = some (batchMulT a b cShare a' c' r) :=
        (rss3OpenVerifyActive_eq_some_iff _ c _ hj _).mpr ⟨ht, rfl⟩
      rw [hsome, decide_eq_true ht, Bool.true_and]
    · rw [rss3OpenVerifyActive_detect _ c _ hj ht, decide_eq_false ht, Bool.false_and]
  · rw [ite_eq_right hρ]
    have hnot : ¬ ((∀ m : Fin M, advOpenRho m (c + 1) = batchMulRhoShare a a' r m c) ∧
        (∀ m : Fin M, advOpenRho m (c + 2) = batchMulRhoShare a a' r m (c + 1))) :=
      mt hall_iff.mpr hρ
    by_cases h1 : ∀ m : Fin M, advOpenRho m (c + 1) = batchMulRhoShare a a' r m c
    · have h2 : ¬ ∀ m : Fin M, advOpenRho m (c + 2) = batchMulRhoShare a a' r m (c + 1) :=
        fun h2 => hnot ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

/-- If an honest party `j ≠ c` accepts under active opening tampering, then `batchMulT = 0`. -/
theorem batchMulVerifyActive_imp_T_eq_zero {M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F)
    (c : Fin 3) (advOpenRho : Fin M → Fin 3 → F) (advOpenT : Fin 3 → F)
    {j : Fin 3} (hj : j ≠ c)
    (hacc : batchMulVerifyActive a b cShare a' c' r c advOpenRho advOpenT j = true) :
    batchMulT a b cShare a' c' r = 0 := by
  rw [batchMulVerifyActive_at_honest _ _ _ _ _ _ _ _ _ hj] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  exact hacc.2

/-- **Exact residual identity (`batchMulVerify_T_eq`):**
`T = (∑ m, r m * mulErr (a m) (b m) (cShare m)) - dotErr a' b c'`. -/
theorem batchMulVerify_T_eq {M : ℕ} {F : Type*} [CommRing F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F) (r : Fin M → F) :
    batchMulT a b cShare a' c' r =
      (∑ m, r m * mulErr (a m) (b m) (cShare m)) - dotErr a' b c' := by
  unfold batchMulT batchMulTShare batchMulRho batchMulRhoShare mulErr dotErr
  simp only [reconstruct]
  let ρ : Fin M → F := fun m =>
    (r m * a m 0 - a' m 0) + (r m * a m 1 - a' m 1) + (r m * a m 2 - a' m 2)
  have hsum :
      (∑ m, r m * cShare m 0) + (∑ m, r m * cShare m 1) + (∑ m, r m * cShare m 2) -
      ((∑ m, ρ m * b m 0) + (∑ m, ρ m * b m 1) + (∑ m, ρ m * b m 2)) =
      (∑ m, r m * (cShare m 0 + cShare m 1 + cShare m 2 -
        (a m 0 + a m 1 + a m 2) * (b m 0 + b m 1 + b m 2))) +
      (∑ m, (a' m 0 + a' m 1 + a' m 2) * (b m 0 + b m 1 + b m 2)) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      dsimp only [ρ]
      ring
  calc _ = ((∑ m, r m * cShare m 0) + (∑ m, r m * cShare m 1) + (∑ m, r m * cShare m 2) -
        ((∑ m, ρ m * b m 0) + (∑ m, ρ m * b m 1) + (∑ m, ρ m * b m 2))) -
        (c' 0 + c' 1 + c' 2) := by ring
    _ = _ := by
      rw [hsum]
      ring

/-- Deterministic completeness: if every triple and the masking dot-product have zero error,
`batchMulVerify` accepts on every challenge `r`. -/
theorem batchMulVerify_complete_det {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0) (hDot : dotErr a' b c' = 0)
    (r : Fin M → F) :
    batchMulVerify a b cShare a' c' r = true := by
  simp [batchMulVerify, batchMulVerify_T_eq, hMul, hDot]

/-- **Completeness of `batchMulVerify`**: if all `M` triples and the masking dot-product are valid,
`batchMulVerify` accepts with probability `1` over uniform challenge `r : Fin M → F`. -/
theorem batchMulVerify_complete {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0) (hDot : dotErr a' b c' = 0) :
    ((PMF.uniformOfFintype (Fin M → F)).map (batchMulVerify a b cShare a' c')) true = 1 := by
  have hfn : batchMulVerify a b cShare a' c' = Function.const _ true :=
    funext (batchMulVerify_complete_det a b cShare a' c' hMul hDot)
  rw [hfn, PMF.map_const, PMF.pure_apply_self]

/-- **Exact soundness of `batchMulVerify`** (standalone exact-`PMF` primitive motivated by
[FurukawaLindellNofWeinstein2017], [ChidaGenkinHamadaIkarashiKikuchiLindellNof2018]): over any
finite field `F`, if at least one triple has nonzero error (`∃ m₀, mulErr ≠ 0`), `batchMulVerify`
accepts with probability *exactly* `1 / Fintype.card F` over uniform challenge `r : Fin M → F`. -/
theorem batchMulVerify_sound_eq {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0) :
    ((PMF.uniformOfFintype (Fin M → F)).map (batchMulVerify a b cShare a' c')) true =
      1 / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨m₀, hm₀⟩ := herr
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hpre : batchMulVerify a b cShare a' c' ⁻¹' {true} =
      {r : Fin M → F | ∑ m, r m * mulErr (a m) (b m) (cShare m) = dotErr a' b c'} := by
    ext r
    simp [batchMulVerify, batchMulVerify_T_eq, sub_eq_zero]
  rw [hpre]
  exact toOuterMeasure_uniform_linearComb_eq
    (d := fun m => mulErr (a m) (b m) (cShare m)) hm₀ (dotErr a' b c')

/-- **Active-opening soundness of `batchMulVerifyActive`**: even against an `r`-adaptive active
adversary tampering with the `ρ` and `T` openings, an honest party `j ≠ c` accepts with probability
at most `1 / Fintype.card F` whenever `∃ m₀, mulErr ≠ 0`. -/
theorem batchMulVerifyActive_sound_le {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (a b cShare a' : Fin M → RSS3Share F) (c' : RSS3Share F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0)
    (c : Fin 3) (advOpenRho : (Fin M → F) → Fin M → Fin 3 → F)
    (advOpenT : (Fin M → F) → Fin 3 → F) {j : Fin 3} (hj : j ≠ c) :
    ((PMF.uniformOfFintype (Fin M → F)).map
      (fun r => batchMulVerifyActive a b cShare a' c' r c (advOpenRho r) (advOpenT r) j)) true ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  rw [← batchMulVerify_sound_eq a b cShare a' c' herr,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (PMF.uniformOfFintype (Fin M → F)).toOuterMeasure.mono fun r hr => ?_
  have ht := batchMulVerifyActive_imp_T_eq_zero a b cShare a' c' r c
    (advOpenRho r) (advOpenT r) hj hr
  change batchMulVerify a b cShare a' c' r = true
  simp [batchMulVerify, ht]

/-- `k`-fold parallel repetition of `batchMulVerify` using `k` independent masking dot-products
`(a' l, c' l)` and independent challenges `r l : Fin M → F`. -/
@[expose] def batchMulVerifyParallel {k M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a b cShare : Fin M → RSS3Share F) (a' : Fin k → Fin M → RSS3Share F)
    (c' : Fin k → RSS3Share F) (r : Fin k → Fin M → F) : Bool :=
  decide (∀ l : Fin k, batchMulVerify a b cShare (a' l) (c' l) (r l) = true)

/-- **Exact `k`-fold parallel soundness**: repeating `batchMulVerify` `k` times in parallel with
independent uniform challenges `r : Fin k → Fin M → F` reduces the acceptance probability for any
erroneous triple to *exactly* `(1 / Fintype.card F) ^ k`. -/
theorem batchMulVerify_parallel_sound_eq {k M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b cShare : Fin M → RSS3Share F) (a' : Fin k → Fin M → RSS3Share F)
    (c' : Fin k → RSS3Share F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0) :
    ((PMF.uniformOfFintype (Fin k → Fin M → F)).map
      (batchMulVerifyParallel a b cShare a' c')) true =
      (1 / (Fintype.card F : ℝ≥0∞)) ^ k := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ← Probability.PMF.iid_uniformOfFintype, ← Probability.PMF.piFin_const]
  have hpre : batchMulVerifyParallel a b cShare a' c' ⁻¹' {true} =
      {r : Fin k → Fin M → F |
        ∀ l, r l ∈ batchMulVerify a b cShare (a' l) (c' l) ⁻¹' {true}} := by
    ext r
    simp [batchMulVerifyParallel]
  rw [hpre, Probability.PMF.toOuterMeasure_piFin_forall]
  have hcoord (l : Fin k) :
      (PMF.uniformOfFintype (Fin M → F)).toOuterMeasure
        (batchMulVerify a b cShare (a' l) (c' l) ⁻¹' {true}) = 1 / (Fintype.card F : ℝ≥0∞) := by
    rw [← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
    exact batchMulVerify_sound_eq a b cShare (a' l) (c' l) herr
  simp [hcoord]

/-- **`k`-fold parallel active soundness (`≤ (1 / Fintype.card F) ^ k`)**: even against arbitrary
adaptive opening tampering across all `k` parallel checks, an honest party `j ≠ c` accepts with
probability at most `(1 / Fintype.card F) ^ k` whenever `∃ m₀, mulErr ≠ 0`. -/
theorem batchMulVerify_parallel_sound_le {k M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b cShare : Fin M → RSS3Share F) (a' : Fin k → Fin M → RSS3Share F)
    (c' : Fin k → RSS3Share F)
    (herr : ∃ m₀ : Fin M, mulErr (a m₀) (b m₀) (cShare m₀) ≠ 0)
    (c : Fin 3) (advOpenRho : (Fin k → Fin M → F) → Fin k → Fin M → Fin 3 → F)
    (advOpenT : (Fin k → Fin M → F) → Fin k → Fin 3 → F) {j : Fin 3} (hj : j ≠ c) :
    ((PMF.uniformOfFintype (Fin k → Fin M → F)).map (fun r =>
      decide (∀ l : Fin k, batchMulVerifyActive a b cShare (a' l) (c' l) (r l)
        c (advOpenRho r l) (advOpenT r l) j = true))) true ≤
      (1 / (Fintype.card F : ℝ≥0∞)) ^ k := by
  rw [← batchMulVerify_parallel_sound_eq a b cShare a' c' herr,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  refine (PMF.uniformOfFintype (Fin k → Fin M → F)).toOuterMeasure.mono fun r hr => ?_
  have hall : ∀ l : Fin k, batchMulVerifyActive a b cShare (a' l) (c' l) (r l)
      c (advOpenRho r l) (advOpenT r l) j = true := of_decide_eq_true hr
  change batchMulVerifyParallel a b cShare a' c' r = true
  rw [batchMulVerifyParallel, decide_eq_true_eq]
  intro l
  simp [batchMulVerify, batchMulVerifyActive_imp_T_eq_zero a b cShare (a' l) (c' l) (r l)
    c (advOpenRho r l) (advOpenT r l) hj (hall l)]

/-- Public verification transcript of `batchMulVerify`: challenge `r`, masked openings `ρ`, and
verification residual `T`. -/
@[ext] structure BatchMulTranscript (M : ℕ) (F : Type*) where
  /-- Public random challenge vector `r : Fin M → F`. -/
  challenge : Fin M → F
  /-- Masked openings `ρ_m = r_m · a_m - a'_m`. -/
  maskedA : Fin M → F
  /-- Verification residual `T`. -/
  residual : F

/-- Public verification transcript produced by `batchMulVerify` using honest masking dot-product
`c' = rss3DotProd a' b α'`. -/
@[expose] def batchMulTranscript {M : ℕ} {F : Type*} [CommRing F]
    (a b cShare : Fin M → RSS3Share F) (α' : RSS3Share F)
    (ra' : (Fin M → F) × (Fin M → RSS3Share F)) : BatchMulTranscript M F :=
  let r := ra'.1
  let a' := ra'.2
  let c' := rss3DotProd a' b α'
  ⟨r, batchMulRho a a' r, batchMulT a b cShare a' c' r⟩

private def rss3SecretVecAddHom (M : ℕ) (F : Type) [CommRing F] :
    (Fin M → RSS3Share F) →+ (Fin M → F) where
  toFun a' m := reconstruct (a' m)
  map_zero' := by
    funext m
    simp [reconstruct]
  map_add' x y := by
    funext m
    exact reconstruct_add (x m) (y m)

private theorem rss3SecretVecAddHom_surjective (M : ℕ) (F : Type) [CommRing F] :
    Function.Surjective (rss3SecretVecAddHom M F) := by
  intro s
  refine ⟨fun m i => if i = 0 then s m else 0, ?_⟩
  funext m
  simp [rss3SecretVecAddHom, reconstruct]

private def batchMulMaskEquiv {M : ℕ} {F : Type} [CommRing F]
    (a : Fin M → RSS3Share F) :
    ((Fin M → F) × (Fin M → F)) ≃ ((Fin M → F) × (Fin M → F)) where
  toFun p := (p.1, fun m => p.1 m * reconstruct (a m) - p.2 m)
  invFun p := (p.1, fun m => p.1 m * reconstruct (a m) - p.2 m)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- **Perfect transcript privacy (`batchMulVerify_private`)**: for valid triples (`∀ m, mulErr = 0`)
and a fresh uniform masking vector `a' : Fin M → RSS3Share F` with honest masking dot-product, the
public verification transcript has exact distribution `⟨r, u, 0⟩` where `(r, u)` is uniform on
`(Fin M → F) × (Fin M → F)` — perfectly independent of `(a, b, cShare, α')`. -/
theorem batchMulVerify_private {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    (a b cShare : Fin M → RSS3Share F) (α' : RSS3Share F)
    (hMul : ∀ m, mulErr (a m) (b m) (cShare m) = 0)
    (hα' : reconstruct α' = 0) :
    (PMF.uniformOfFintype ((Fin M → F) × (Fin M → RSS3Share F))).map
        (batchMulTranscript a b cShare α') =
      (PMF.uniformOfFintype ((Fin M → F) × (Fin M → F))).map (fun p => ⟨p.1, p.2, 0⟩) := by
  have htr : batchMulTranscript a b cShare α' =
      (fun p : (Fin M → F) × (Fin M → F) => (⟨p.1, p.2, 0⟩ : BatchMulTranscript M F)) ∘
        (batchMulMaskEquiv a) ∘
        (Prod.map id (rss3SecretVecAddHom M F)) := by
    funext ⟨r, a'⟩
    have hdot : dotErr a' b (rss3DotProd a' b α') = 0 := by
      simp [dotErr, reconstruct_rss3DotProd a' b α' hα']
    have hT : batchMulT a b cShare a' (rss3DotProd a' b α') r = 0 := by
      rw [batchMulVerify_T_eq]
      simp [hMul, hdot]
    have hρ : batchMulRho a a' r = fun m => r m * reconstruct (a m) - reconstruct (a' m) := by
      funext m
      simp only [batchMulRho, batchMulRhoShare, reconstruct]
      ring
    simp only [batchMulTranscript, Function.comp_apply, Prod.map_apply, id_eq,
      batchMulMaskEquiv, Equiv.coe_fn_mk, rss3SecretVecAddHom, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, hT, hρ]
  rw [htr, ← PMF.map_comp, ← PMF.map_comp]
  have hprod : (PMF.uniformOfFintype ((Fin M → F) × (Fin M → RSS3Share F))).map
      (Prod.map id (rss3SecretVecAddHom M F)) =
      PMF.uniformOfFintype ((Fin M → F) × (Fin M → F)) := by
    let hom : ((Fin M → F) × (Fin M → RSS3Share F)) →+ ((Fin M → F) × (Fin M → F)) :=
      AddMonoidHom.prodMap (AddMonoidHom.id _) (rss3SecretVecAddHom M F)
    exact PMF.uniformOfFintype_map_addHom hom
      (Function.Surjective.prodMap Function.surjective_id (rss3SecretVecAddHom_surjective M F))
  rw [hprod]
  relabel_uniform (batchMulMaskEquiv a)

end Cslib.Crypto.Protocols.MPC.Replicated3PC
