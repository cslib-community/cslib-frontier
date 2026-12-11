/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Protocols.BCS.Interactive
public import CslibFrontier.Crypto.Protocols.FRI.Protocol
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBound

/-!
# Smooth FRI Round-by-Round Soundness, Summed IOP Soundness, and BCS ROM Composition

This module proves unconditional round-by-round soundness
(`Cslib.Crypto.Protocols.BCS.IOPRoundByRoundSoundness`) and query-round escape bounds for the
multi-round smooth `l⁽ⁱ⁾ = 2 ^ stepLog i ≥ 2` FRI IOP `Cslib.Crypto.Protocols.FRI.friSmoothIOP`
(including fixed 2-to-1 schedules via `Cslib.Crypto.Protocols.FRI.FRISmoothParams.binary`;
[BenSassonBentovHoreshRiabzev2018], [BenSassonCarmonIshaiKoppartySaraf2020]), together with
conditional per-round commit-phase escape, summed commit-phase and full interactive FRI soundness
(via `CslibFrontier.Crypto.Protocols.BCS.Interactive`, mirroring the commit-phase bad-event sum in
the proof of Lemma 8.2 in [BenSassonCarmonIshaiKoppartySaraf2020, Section 8.2.1, p. 42] and its
combination with the query phase in the proof of Theorem 8.3 on p. 40), and two-channel BCS
random-oracle composition steps parameterized by per-round curve proximity-gap or
escape-probability hypotheses ([BenSassonChiesaSpooner2016], [ChiesaYogev2024]).

## Overview of the smooth integer-weight round-by-round invariant

For smooth parameters `params : FRISmoothParams F` (per-round arities `l⁽ⁱ⁾ = params.arity i =
2 ^ params.stepLog i ≥ 2`, cumulative log-reduction `params.cumLog i`, active domain size
`params.domainSize i = 2 ^ (d - cumLog i)`), an input word `stmt : OracleTable params.d F`, and any
partial verifier transcript `pref : List (OracleTable params.d F × FRIChal F params.d params.q)`
of length `i ≤ m`:

* `friSmoothTargetWord params stmt pref i hi : Fin (params.domainSize i) → F` is the expected
  round-`i` word: `stmt` at `i = 0`, and the `l⁽ⁱ⁻¹⁾`-to-1 coset folding `foldWord` of the
  `(i - 1)`-th prover oracle `π_{i-1}` at `z_{i-1}` for `i ≥ 1`.
* `friSmoothPreWeight params stmt pref i hi : Fin (params.domainSize i) → ℕ` is the pre-filter
  integer fiber weight before the round-`i` oracle check `π_i(j) = friSmoothTargetWord ...`:
  identically `1` at `i = 0`, and for `i ≥ 1` the `pushWeight` fiberwise sum of the previous round's
  filtered weight `friSmoothOracleFilterWeight`. It satisfies `friSmoothPreWeight ... j ≤
  2 ^ params.cumLog i` and `∑ j, friSmoothPreWeight ... j ≤ 2 ^ d` unconditionally for arbitrary
  malicious oracles, while applying the round-`i` oracle check yields `friSmoothOracleFilterWeight`,
  counting the exact number of initial starting points above `j` satisfying
  `friSmoothPrefixPasses ... i` (`card_filter_friSmoothPrefixPasses_eq`).
* A transcript prefix of length `i ≤ m` is **doomed** (`friSmoothDoomed params B stmt pref`) if
  every codeword `c ∈ params.rsCode i` has `friSmoothPreWeight`-weighted agreement at most `B` with
  `friSmoothTargetWord`. A complete transcript of length `m + 1` is doomed if at least one of the
  `q` queried starting points fails `friSmoothTranscriptSingleAccepts`.

## Main definitions

* `Cslib.Crypto.Protocols.FRI.friSmoothTargetWord`,
  `Cslib.Crypto.Protocols.FRI.friSmoothPreWeight`,
  `Cslib.Crypto.Protocols.FRI.friSmoothOracleFilterWeight`,
  `Cslib.Crypto.Protocols.FRI.friSmoothNextWeight`,
  `Cslib.Crypto.Protocols.FRI.friSmoothPrefixPasses`,
  `Cslib.Crypto.Protocols.FRI.friSmoothTranscriptSingleAccepts`,
  `Cslib.Crypto.Protocols.FRI.friSmoothFinalPasses`: smooth transcript state, pushed-forward fiber
  weights, and starting-point acceptance predicates.
* `Cslib.Crypto.Protocols.FRI.friSmoothCommitDoomed`,
  `Cslib.Crypto.Protocols.FRI.friSmoothDoomed`, `Cslib.Crypto.Protocols.FRI.friSmoothGoodStep`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitGame`,
  `Cslib.Crypto.Protocols.FRI.friSmoothRoundEscape`, `Cslib.Crypto.Protocols.FRI.friSmoothSumError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothSupRBRError`,
  `Cslib.Crypto.Protocols.FRI.friSmoothRBRError`: smooth round-by-round predicates, commit game, and
  summed / uniform escape error expressions.
* `Cslib.Crypto.Protocols.FRI.WeightedCurveGapPerRound`,
  `Cslib.Crypto.Protocols.FRI.WeightedCurveGapBound`,
  `Cslib.Crypto.Protocols.FRI.WeightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.UniqueCurveGapHypothesis`: polymorphic per-round degree-`(l⁽ⁱ⁾ - 1)`
  curve proximity-gap and escape-probability contracts (degree-`1` lines when `l⁽ⁱ⁾ = 2` under
  `FRISmoothParams.binary`).
* `Cslib.Crypto.Protocols.FRI.encZMod`, `Cslib.Crypto.Protocols.FRI.decZMod`: unsigned
  little-endian binary symbol codec for `ZMod p`.

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothIOP_rbrSound`: unconditional round-by-round soundness
  invariant for smooth FRI.
* `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothPrefixPasses_eq`,
  `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothFinalPasses_le`,
  `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed`, &
  `Cslib.Crypto.Protocols.FRI.friSmoothQueryRound_escape_le`: unconditional starting-point counting
  and query-round escape bound `≤ (B / 2 ^ d) ^ q`.
* `Cslib.Crypto.Protocols.FRI.friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothCommitGame_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.weightedCurveGapPerRound_of_uniqueCurveGap`, &
  `Cslib.Crypto.Protocols.FRI.weightedCurveGapBound_of_uniqueCurveGap`: conditional smooth commit,
  summed interactive IOP, and unique-decoding curve-upgrade steps.
* `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound`,
  `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_weightedCurveGap`,
  `FRI.friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveGap`, &
  `Cslib.Crypto.Protocols.FRI.friSmoothBCS_romSoundness_bound_of_uniqueCurveGap`: conditional
  two-channel BCS ROM compositions.
-/

public section

namespace Cslib.Crypto.Protocols.FRI

section

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

/-! ### Smooth Parameter and Domain Helpers -/

section SmoothParamHelpers

variable {F : Type} [Field F]

/-- Cumulative fiber-size product identity `2 ^ cumLog i * domainSize i = 2 ^ d` for `i ≤ m`. -/
theorem FRISmoothParams.two_pow_cumLog_mul_domainSize (params : FRISmoothParams F)
    {i : ℕ} (hi : i ≤ params.m) :
    2 ^ params.cumLog i * params.domainSize i = 2 ^ params.d := by
  have := params.cumLog_le_d hi
  simp only [FRISmoothParams.domainSize, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- Cumulative dimension scaling identity `2 ^ cumLog i * dim i = dim 0` for `i ≤ m`. -/
theorem FRISmoothParams.two_pow_cumLog_mul_dim (params : FRISmoothParams F)
    {i : ℕ} (hi : i ≤ params.m) :
    2 ^ params.cumLog i * params.dim i = params.dim 0 := by
  have hle := params.cumLog_le_totalLog hi
  simp only [FRISmoothParams.dim, FRISmoothParams.cumLog, friCumLog_zero, Nat.sub_zero,
    FRISmoothParams.totalLog] at hle ⊢
  rw [mul_left_comm, ← pow_add]
  exact congrArg (params.kFinal * 2 ^ ·) (by omega)

/-- Every round Reed–Solomon dimension `params.dim r` is at least `1`. -/
theorem FRISmoothParams.one_le_dim (params : FRISmoothParams F) (r : ℕ) : 1 ≤ params.dim r :=
  Nat.mul_pos params.hkPos (Nat.pow_pos (by omega))

/-- Each active round dimension fits inside its active coset size (`r ≤ m`). -/
theorem FRISmoothParams.dim_le_domainSize (params : FRISmoothParams F)
    {r : ℕ} (hr : r ≤ params.m) :
    params.dim r ≤ params.domainSize r := by
  have htot : params.totalLog ≤ params.d := params.htotal
  have hle : params.cumLog r ≤ params.totalLog := params.cumLog_le_totalLog hr
  refine (Nat.mul_le_mul_right _ params.hkLe).trans_eq ?_
  rw [FRISmoothParams.domainSize, ← pow_add]
  change 2 ^ ((params.d - params.totalLog) + (params.totalLog - params.cumLog r)) = _
  exact congrArg (2 ^ ·) (by omega)

/-- Transport the initial unique-decoding bound `2 * e + params.dim 0 ≤ 2 ^ params.d` to the
scaled round-`(i + 1)` unique-decoding bound
`2 * (e / 2 ^ cumLog (i + 1)) + params.dim (i + 1) ≤ params.domainSize (i + 1)`. -/
theorem FRISmoothParams.two_mul_div_add_dim_le (params : FRISmoothParams F) {e : ℕ}
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d) (i : Fin params.m) :
    2 * (e / 2 ^ params.cumLog (i.val + 1)) + params.dim (i.val + 1) ≤
      params.domainSize (i.val + 1) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (a := 2) (n := params.cumLog (i.val + 1))
    (by omega))
  rw [mul_add, mul_left_comm _ 2, params.two_pow_cumLog_mul_dim i.isLt,
    params.two_pow_cumLog_mul_domainSize i.isLt]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_div_le e _)) _).trans huniq

end SmoothParamHelpers

/-! ### Shared Transcript Accessors (`prefOracle`, `prefFoldScalar`, `prefQueryIdxs`) -/

section SharedTranscriptAccessors

variable {F : Type} [Field F]

/-- Read the `k`-th committed prover oracle from a transcript prefix, defaulting to the zero table
if `k ≥ pref.length`. -/
@[expose] def prefOracle {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (k : ℕ) : OracleTable d F :=
  match pref[k]? with
  | some (π, _) => π
  | none => fun _ => 0

/-- Read the `k`-th folding challenge scalar from a transcript prefix, defaulting to `0` if
`k ≥ pref.length`. -/
@[expose] def prefFoldScalar {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (k : ℕ) : F :=
  match pref[k]? with
  | some (_, c) => c.foldScalar
  | none => 0

/-- Read the `k`-th round's `q` query starting indices from a transcript prefix, defaulting to `0`
if `k ≥ pref.length`. -/
@[expose] def prefQueryIdxs {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (k : ℕ) :
    Fin q → Fin (2 ^ d) :=
  match pref[k]? with
  | some (_, c) => c.queryIdxs
  | none => fun _ => ⟨0, Nat.pow_pos (by omega)⟩

/-- Reading oracle `k < pref.length` from `pref ++ extra` matches reading it from `pref`. -/
theorem prefOracle_append_left {d q : ℕ}
    (pref extra : List (OracleTable d F × FRIChal F d q)) {k : ℕ} (hk : k < pref.length) :
    prefOracle (pref ++ extra) k = prefOracle pref k := by
  simp only [prefOracle, List.getElem?_append_left hk]

/-- Reading the newly appended oracle at index `pref.length` returns `π`. -/
theorem prefOracle_append_self {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (π : OracleTable d F) (c : FRIChal F d q) :
    prefOracle (pref ++ [(π, c)]) pref.length = π := by
  simp only [prefOracle, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero]

/-- Reading folding scalar `k < pref.length` from `pref ++ extra` matches reading it from `pref`.
-/
theorem prefFoldScalar_append_left {d q : ℕ}
    (pref extra : List (OracleTable d F × FRIChal F d q)) {k : ℕ} (hk : k < pref.length) :
    prefFoldScalar (pref ++ extra) k = prefFoldScalar pref k := by
  simp only [prefFoldScalar, List.getElem?_append_left hk]

/-- Reading the newly appended folding scalar at index `pref.length` returns `c.foldScalar`. -/
theorem prefFoldScalar_append_self {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (π : OracleTable d F) (c : FRIChal F d q) :
    prefFoldScalar (pref ++ [(π, c)]) pref.length = c.foldScalar := by
  simp only [prefFoldScalar, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero]

/-- Reading oracle `k < m + 1` from a transcript built with `List.ofFn` yields `oracles ⟨k, hk⟩`.
-/
theorem prefOracle_ofFn {m d q : ℕ}
    (oracles : Fin (m + 1) → OracleTable d F) (chals : Fin (m + 1) → FRIChal F d q)
    {k : ℕ} (hk : k < m + 1) :
    prefOracle (List.ofFn fun j : Fin (m + 1) => (oracles j, chals j)) k = oracles ⟨k, hk⟩ := by
  simp only [prefOracle, List.getElem?_ofFn, hk, ↓reduceDIte]

/-- Reading folding scalar `k < m + 1` from a transcript built with `List.ofFn` yields
`(chals ⟨k, hk⟩).foldScalar`. -/
theorem prefFoldScalar_ofFn {m d q : ℕ}
    (oracles : Fin (m + 1) → OracleTable d F) (chals : Fin (m + 1) → FRIChal F d q)
    {k : ℕ} (hk : k < m + 1) :
    prefFoldScalar (List.ofFn fun j : Fin (m + 1) => (oracles j, chals j)) k =
      (chals ⟨k, hk⟩).foldScalar := by
  simp only [prefFoldScalar, List.getElem?_ofFn, hk, ↓reduceDIte]

end SharedTranscriptAccessors

/-! ### Smooth Transcript State, Target Words, and Weight Filters -/

section SmoothTranscriptState

variable {F : Type} [Field F]

/-- Expected round-`i` word along a smooth transcript prefix `pref`: `stmt` at round `0`, and the
`l⁽ⁱ⁻¹⁾`-to-1 coset folding `foldWord` of `prefOracle pref (i - 1)` at `prefFoldScalar pref (i - 1)`
for round `i ≥ 1`. -/
@[expose] def friSmoothTargetWord (params : FRISmoothParams F) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) :
    (i : ℕ) → i ≤ params.m → Fin (params.domainSize i) → F
  | 0, _ => restrictOracle (i := 0) stmt
  | i + 1, hi =>
    let ir : Fin params.m := ⟨i, Nat.lt_of_succ_le hi⟩
    foldWord (params.g ^ (2 ^ params.cumLog i)) (params.ω ^ (2 ^ params.cumLog i))
      (fun idx : Fin (params.arity ir * params.domainSize (i + 1)) =>
        restrictOracle (i := params.cumLog i) (prefOracle pref i)
          (finCongr (params.domainSize_eq_arity_mul_succ ir).symm idx))
      (prefFoldScalar pref i)

/-- Pre-filter integer fiber weight `W̃_i : Fin (params.domainSize i) → ℕ` along a smooth transcript
prefix `pref`, prior to applying the round-`i` oracle consistency check `π_i = friSmoothTargetWord`:
identically `1` at `i = 0`, and for `i ≥ 1` the `pushWeight` fiberwise sum of the round-`(i - 1)`
filtered weight. -/
@[expose] def friSmoothPreWeight [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) :
    (i : ℕ) → i ≤ params.m → Fin (params.domainSize i) → ℕ
  | 0, _ => fun _ => 1
  | i + 1, hi =>
    let ir : Fin params.m := ⟨i, Nat.lt_of_succ_le hi⟩
    let prevTarget := friSmoothTargetWord params stmt pref i (Nat.le_of_succ_le hi)
    let prevWeight := friSmoothPreWeight params stmt pref i (Nat.le_of_succ_le hi)
    let prevOracle := restrictOracle (i := params.cumLog i) (prefOracle pref i)
    let filt : Fin (params.domainSize i) → ℕ :=
      fun y => if prevOracle y = prevTarget y then prevWeight y else 0
    pushWeight (a := params.arity ir)
      (fun idx => filt (finCongr (params.domainSize_eq_arity_mul_succ ir).symm idx))

/-- Filtered smooth round-`i` weight for an explicit prover oracle `π`: retains `friSmoothPreWeight`
on coordinates where `π` agrees with `friSmoothTargetWord`, and zeroes all other coordinates. -/
@[expose] def friSmoothOracleFilterWeight [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i ≤ params.m) (π : OracleTable params.d F)
    (j : Fin (params.domainSize i)) : ℕ :=
  if restrictOracle (i := params.cumLog i) π j = friSmoothTargetWord params stmt pref i hi j then
    friSmoothPreWeight params stmt pref i hi j
  else 0

/-- Pushed smooth round-`(i + 1)` weight induced by an explicit prover oracle `π` at round `i`
(independent of the round-`i` verifier challenge). -/
@[expose] def friSmoothNextWeight [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i < params.m) (π : OracleTable params.d F) :
    Fin (params.domainSize (i + 1)) → ℕ :=
  let ir : Fin params.m := ⟨i, hi⟩
  pushWeight (a := params.arity ir)
    (fun idx => friSmoothOracleFilterWeight params stmt pref i hi.le π
      (finCongr (params.domainSize_eq_arity_mul_succ ir).symm idx))

end SmoothTranscriptState

/-! ### Smooth Starting-Point Acceptance Predicates -/

section SmoothAcceptancePredicates

variable {F : Type} [Field F]

/-- Smooth prefix acceptance predicate for a starting index `s : Fin (2 ^ d)` through folding
rounds `0, ..., i - 1` along a transcript `pref`: round-0 binding `π_0(s) = stmt(s)` plus
`l⁽ᵏ⁾`-to-1 fiber folding checks for every `k < i`. -/
@[expose] def friSmoothPrefixPasses (params : FRISmoothParams F) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (s : Fin (2 ^ params.d)) : Prop :=
  prefOracle pref 0 s = stmt s ∧
  ∀ k : Fin params.m, k.val < i →
    foldFiber (params.g ^ (2 ^ params.cumLog k.val)) (params.ω ^ (2 ^ params.cumLog k.val))
      (fun t : Fin (params.arity k) => prefOracle pref k.val (friSmoothFiberIdx params k s t))
      (friSmoothFoldedFin params k s) (prefFoldScalar pref k.val) =
    prefOracle pref (k.val + 1) (friSmoothFoldedIdx params k s)

/-- Full single-query acceptance predicate evaluated on a smooth transcript list `pref` at starting
index `s : Fin (2 ^ d)`. -/
@[expose] def friSmoothTranscriptSingleAccepts (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (s : Fin (2 ^ params.d)) : Prop :=
  friSmoothPrefixPasses params stmt pref params.m s ∧
    prefOracle pref params.m (friSmoothFinalIdx params s) =
      friSmoothFinalCodeword params (prefOracle pref params.m) (friSmoothFinalFin params s)

/-- Smooth final-round acceptance predicate for a length-`m` prefix `pref` and final oracle `πFinal`
(manifestly independent of the final round's verifier challenge `c`). -/
@[expose] def friSmoothFinalPasses (params : FRISmoothParams F) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (πFinal : OracleTable params.d F) (s : Fin (2 ^ params.d)) : Prop :=
  (if params.m = 0 then πFinal s else prefOracle pref 0 s) = stmt s ∧
  (∀ k : Fin params.m,
    foldFiber (params.g ^ (2 ^ params.cumLog k.val)) (params.ω ^ (2 ^ params.cumLog k.val))
      (fun t : Fin (params.arity k) => prefOracle pref k.val (friSmoothFiberIdx params k s t))
      (friSmoothFoldedFin params k s) (prefFoldScalar pref k.val) =
    (if k.val + 1 = params.m then πFinal else prefOracle pref (k.val + 1))
      (friSmoothFoldedIdx params k s)) ∧
  πFinal (friSmoothFinalIdx params s) =
    friSmoothFinalCodeword params πFinal (friSmoothFinalFin params s)

/-- Decidability of the smooth prefix-acceptance predicate `friSmoothPrefixPasses`. -/
instance instDecidableFriSmoothPrefixPasses [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (s : Fin (2 ^ params.d)) :
    Decidable (friSmoothPrefixPasses params stmt pref i s) := by
  unfold friSmoothPrefixPasses
  infer_instance

/-- Decidability of the final-round smooth acceptance predicate `friSmoothFinalPasses`. -/
instance instDecidableFriSmoothFinalPasses [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (πFinal : OracleTable params.d F) (s : Fin (2 ^ params.d)) :
    Decidable (friSmoothFinalPasses params stmt pref πFinal s) := by
  unfold friSmoothFinalPasses
  infer_instance


end SmoothAcceptancePredicates

end

section

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

/-! ### Smooth Fiber-Weight Bounds -/

section SmoothWeightBounds

variable {F : Type} [Field F]

private theorem friSmoothOracleFilterWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i ≤ params.m) (π : OracleTable params.d F)
    (j : Fin (params.domainSize i)) :
    friSmoothOracleFilterWeight params stmt pref i hi π j ≤
      friSmoothPreWeight params stmt pref i hi j := by
  unfold friSmoothOracleFilterWeight
  split_ifs <;> omega

private theorem friSmoothNextWeight_le_of [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i : ℕ} (hi : i < params.m) (π : OracleTable params.d F)
    (hprev : ∀ y, friSmoothPreWeight params stmt pref i hi.le y ≤ 2 ^ params.cumLog i)
    (j : Fin (params.domainSize (i + 1))) :
    friSmoothNextWeight params stmt pref i hi π j ≤ 2 ^ params.cumLog (i + 1) := by
  refine (pushWeight_le (M := 2 ^ params.cumLog i) (fun idx =>
    (friSmoothOracleFilterWeight_le params stmt pref i hi.le π _).trans (hprev _)) j).trans_eq ?_
  rw [params.cumLog_succ ⟨i, hi⟩, FRISmoothParams.arity, ← pow_add, add_comm]

private theorem sum_friSmoothNextWeight_le_prev [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i : ℕ} (hi : i < params.m) (π : OracleTable params.d F) :
    (∑ j : Fin (params.domainSize (i + 1)), friSmoothNextWeight params stmt pref i hi π j) ≤
      ∑ y : Fin (params.domainSize i), friSmoothPreWeight params stmt pref i hi.le y := by
  rw [friSmoothNextWeight, sum_pushWeight, Equiv.sum_comp (params.fiberDomainEquiv ⟨i, hi⟩)]
  exact Finset.sum_le_sum fun y _ => friSmoothOracleFilterWeight_le params stmt pref i hi.le π y

/-- Pointwise bound on smooth pre-filter weights: `friSmoothPreWeight ... i j ≤ 2 ^ cumLog i`. -/
theorem friSmoothPreWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) :
    ∀ (i : ℕ) (hi : i ≤ params.m) (j : Fin (params.domainSize i)),
      friSmoothPreWeight params stmt pref i hi j ≤ 2 ^ params.cumLog i
  | 0, _, _ => by simp [friSmoothPreWeight, FRISmoothParams.cumLog]
  | i + 1, hi, j =>
    friSmoothNextWeight_le_of params stmt pref hi (prefOracle pref i)
      (friSmoothPreWeight_le params stmt pref i (Nat.le_of_succ_le hi)) j

/-- Pointwise bound on smooth pushed weights: `friSmoothNextWeight ... i π j ≤ 2 ^ cumLog (i + 1)`.
-/
theorem friSmoothNextWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i < params.m) (π : OracleTable params.d F)
    (j : Fin (params.domainSize (i + 1))) :
    friSmoothNextWeight params stmt pref i hi π j ≤ 2 ^ params.cumLog (i + 1) :=
  friSmoothNextWeight_le_of params stmt pref hi π
    (friSmoothPreWeight_le params stmt pref i hi.le) j

/-- Total-weight bound on smooth pre-filter weights: `∑ j, friSmoothPreWeight ... i j ≤ 2 ^ d`. -/
theorem sum_friSmoothPreWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) :
    ∀ (i : ℕ) (hi : i ≤ params.m),
      (∑ j : Fin (params.domainSize i), friSmoothPreWeight params stmt pref i hi j) ≤
        2 ^ params.d
  | 0, _ => by
    simp only [friSmoothPreWeight, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_univ, Fintype.card_fin, FRISmoothParams.domainSize, FRISmoothParams.cumLog,
      friCumLog_zero, Nat.sub_zero]
  | i + 1, hi =>
    (sum_friSmoothNextWeight_le_prev params stmt pref hi (prefOracle pref i)).trans
      (sum_friSmoothPreWeight_le params stmt pref i (Nat.le_of_succ_le hi))

/-- Total-weight bound on smooth pushed weights: `∑ j, friSmoothNextWeight ... i π j ≤ 2 ^ d`. -/
theorem sum_friSmoothNextWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i < params.m) (π : OracleTable params.d F) :
    (∑ j : Fin (params.domainSize (i + 1)), friSmoothNextWeight params stmt pref i hi π j) ≤
      2 ^ params.d :=
  (sum_friSmoothNextWeight_le_prev params stmt pref hi π).trans
    (sum_friSmoothPreWeight_le params stmt pref i hi.le)

/-- Monotonicity of filtered weighted agreement for smooth FRI: replacing `friSmoothTargetWord` and
`friSmoothPreWeight` by an arbitrary prover oracle `π` and its filtered weight
`friSmoothOracleFilterWeight` cannot increase weighted agreement with any word `c`. -/
theorem sum_agree_friSmoothOracleFilterWeight_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i ≤ params.m) (π : OracleTable params.d F)
    (c : Fin (params.domainSize i) → F) :
    (∑ j ∈ Finset.univ.filter (fun j => restrictOracle (i := params.cumLog i) π j = c j),
      friSmoothOracleFilterWeight params stmt pref i hi π j) ≤
    ∑ j ∈ Finset.univ.filter (fun j => friSmoothTargetWord params stmt pref i hi j = c j),
      friSmoothPreWeight params stmt pref i hi j := by
  simp only [Finset.sum_filter, friSmoothOracleFilterWeight]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h3 <;> try exact Nat.zero_le _
  · exact le_rfl
  · exact absurd (h2.symm.trans h1) h3


/-! ### Smooth Prefix Starting-Point Counting -/

/-- Exact `a`-way mod-splitting helper: for `0 < a` and `j < N`, `s % N = j` splits disjointly into
`∃ t : Fin a, s % (a * N) = j + t.val * N`. -/
private theorem mod_eq_iff_exists_fiberIdx {a N s j : ℕ} (ha : 0 < a) (hj : j < N) :
    s % N = j ↔ ∃ t : Fin a, s % (a * N) = j + t.val * N := by
  have hN : 0 < N := by omega
  have hmod : (s % (a * N)) % N = s % N := Nat.mod_mul_left_mod s a N
  refine ⟨fun h => ⟨⟨(s % (a * N)) / N, (Nat.div_lt_iff_lt_mul hN).mpr
    (Nat.mod_lt s (Nat.mul_pos ha hN))⟩, ?_⟩, fun ⟨t, ht⟩ => ?_⟩
  · have := Nat.div_add_mod (s % (a * N)) N; rw [hmod, h] at this; linarith
  · rw [← hmod, ht, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem friSmoothPrefixPasses_succ_iff (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {k : ℕ} (hi : k + 1 ≤ params.m) (j : Fin (params.domainSize (k + 1)))
    {s : Fin (2 ^ params.d)} (hs : s.val % params.domainSize (k + 1) = j.val) :
    friSmoothPrefixPasses params stmt pref (k + 1) s ↔
      friSmoothPrefixPasses params stmt pref k s ∧
        restrictOracle (i := params.cumLog (k + 1)) (prefOracle pref (k + 1)) j =
          friSmoothTargetWord params stmt pref (k + 1) hi j := by
  let kr : Fin params.m := ⟨k, Nat.lt_of_succ_le hi⟩
  have hfold :
      foldFiber (params.g ^ (2 ^ params.cumLog k)) (params.ω ^ (2 ^ params.cumLog k))
        (fun t : Fin (params.arity kr) => prefOracle pref k (friSmoothFiberIdx params kr s t))
        (friSmoothFoldedFin params kr s) (prefFoldScalar pref k) =
      friSmoothTargetWord params stmt pref (k + 1) hi j := by
    rw [show friSmoothFoldedFin params kr s = j from Fin.ext hs, friSmoothTargetWord,
      foldWord_apply_eq_foldFiber]
    congr 1; funext t; exact congrArg (prefOracle pref k) (Fin.ext (by
      simpa only [friSmoothFiberIdx, fiberIdx, FRISmoothParams.domainSize, finCongr_apply,
        Fin.val_cast] using congrArg (· + t.val * params.domainSize (k + 1)) hs))
  have hrhs : prefOracle pref (k + 1) (friSmoothFoldedIdx params kr s) =
      restrictOracle (i := params.cumLog (k + 1)) (prefOracle pref (k + 1)) j :=
    congrArg (prefOracle pref (k + 1)) (Fin.ext hs)
  simp only [friSmoothPrefixPasses, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨hbind, hall⟩
    exact ⟨⟨hbind, fun r hr => hall r (.inl hr)⟩,
      by have h := hall kr (.inr rfl); rwa [hfold, hrhs, eq_comm] at h⟩
  · rintro ⟨⟨hbind, hall⟩, hcur⟩
    refine ⟨hbind, fun r hr => hr.elim (hall r) fun heq => ?_⟩
    obtain rfl : r = kr := Fin.ext heq
    rwa [hfold, hrhs, eq_comm]

private theorem card_filter_friSmoothPrefixPasses_step_split [DecidableEq F]
    (params : FRISmoothParams F) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {k : ℕ} (hi : k + 1 ≤ params.m) (j : Fin (params.domainSize (k + 1))) :
    (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
      s.val % params.domainSize (k + 1) = j.val ∧
        friSmoothPrefixPasses params stmt pref k s).card =
      ∑ t : Fin (params.arity ⟨k, Nat.lt_of_succ_le hi⟩),
        (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
          s.val % params.domainSize k =
            (params.fiberDomainEquiv ⟨k, Nat.lt_of_succ_le hi⟩ (fiberIdx j t)).val ∧
            friSmoothPrefixPasses params stmt pref k s).card := by
  let kr : Fin params.m := ⟨k, Nat.lt_of_succ_le hi⟩
  let S (t : Fin (params.arity kr)) := Finset.univ.filter fun s : Fin (2 ^ params.d) =>
    s.val % params.domainSize k = (params.fiberDomainEquiv kr (fiberIdx j t)).val ∧
      friSmoothPrefixPasses params stmt pref k s
  have hsplit : params.domainSize k = params.arity kr * params.domainSize (k + 1) :=
    params.domainSize_eq_arity_mul_succ kr
  have hunion : (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
      s.val % params.domainSize (k + 1) = j.val ∧ friSmoothPrefixPasses params stmt pref k s) =
      Finset.univ.biUnion S := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, hsplit,
      FRISmoothParams.fiberDomainEquiv, finCongr_apply, Fin.val_cast, fiberIdx]
    rw [mod_eq_iff_exists_fiberIdx (lt_of_lt_of_le (by omega) (params.two_le_arity kr)) j.isLt,
      exists_and_right]
  rw [hunion]
  exact Finset.card_biUnion fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun s hs₁ hs₂ =>
    hne <| Fin.ext <| Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) <|
      Nat.add_left_cancel ((Finset.mem_filter.mp hs₁).2.1.symm.trans (Finset.mem_filter.mp hs₂).2.1)

/-- **Exact smooth starting-point counting identity**: for every round `i ≤ m` and active-domain
coordinate `j : Fin (params.domainSize i)`, the filtered weight
`friSmoothOracleFilterWeight ... i (prefOracle pref i) j` equals the exact number of initial
positions `s : Fin (2 ^ d)` with `s % params.domainSize i = j` that satisfy
`friSmoothPrefixPasses ... i s`. -/
theorem card_filter_friSmoothPrefixPasses_eq [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) :
    ∀ (i : ℕ) (hi : i ≤ params.m) (j : Fin (params.domainSize i)),
      (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
        s.val % params.domainSize i = j.val ∧ friSmoothPrefixPasses params stmt pref i s).card =
      friSmoothOracleFilterWeight params stmt pref i hi (prefOracle pref i) j
  | 0, _, j => by
    have hdom0 : params.domainSize 0 = 2 ^ params.d := by
      simp [FRISmoothParams.domainSize, FRISmoothParams.cumLog]
    let j₀ : Fin (2 ^ params.d) := ⟨j.val, hdom0 ▸ j.isLt⟩
    have hset : (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
        s.val % params.domainSize 0 = j.val ∧ friSmoothPrefixPasses params stmt pref 0 s) =
        if prefOracle pref 0 j₀ = stmt j₀ then {j₀} else ∅ := by
      ext s
      have hmod : s.val % params.domainSize 0 = j.val ↔ s = j₀ := by
        simp [hdom0, Nat.mod_eq_of_lt s.isLt, Fin.ext_iff, j₀]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmod, friSmoothPrefixPasses,
        Nat.not_lt_zero, false_implies, implies_true, and_true]
      by_cases hok : prefOracle pref 0 j₀ = stmt j₀ <;> simp +contextual [hok]
    rw [hset]
    by_cases hok : prefOracle pref 0 j₀ = stmt j₀ <;>
      simp [friSmoothOracleFilterWeight, friSmoothTargetWord, friSmoothPreWeight, restrictOracle,
        hok, j₀]
  | k + 1, hi, j => by
    simp only [friSmoothOracleFilterWeight]
    split_ifs with hmatch
    · rw [Finset.filter_congr (q := fun s => s.val % params.domainSize (k + 1) = j.val ∧
          friSmoothPrefixPasses params stmt pref k s) fun s _ => and_congr_right fun hs =>
          (friSmoothPrefixPasses_succ_iff params stmt pref hi j hs).trans (by simp [hmatch]),
        card_filter_friSmoothPrefixPasses_step_split params stmt pref hi j]
      exact Finset.sum_congr rfl fun t _ =>
        card_filter_friSmoothPrefixPasses_eq params stmt pref k (Nat.le_of_succ_le hi) _
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun s _ ⟨hs, hp⟩ =>
        hmatch ((friSmoothPrefixPasses_succ_iff params stmt pref hi j hs).mp hp).2


end SmoothWeightBounds

end

section

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

/-! ### Smooth Round-by-Round Predicates, Error Budgets, and Commit Game -/

section SmoothSoundnessDefs

variable {F : Type} [Field F]

/-- Smooth commit-round doomed predicate at round `i ≤ m`: no codeword in `params.rsCode i` achieves
`friSmoothPreWeight`-weighted agreement `> B` with `friSmoothTargetWord`. -/
@[expose] def friSmoothCommitDoomed [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (i : ℕ) (hi : i ≤ params.m) : Prop :=
  ∀ c ∈ params.rsCode i,
    (∑ j ∈ Finset.univ.filter (fun j => friSmoothTargetWord params stmt pref i hi j = c j),
      friSmoothPreWeight params stmt pref i hi j) ≤ B

/-- **Smooth FRI round-by-round doomed-state predicate**:
* For prefixes of length `i ≤ m`, `friSmoothCommitDoomed` holds at round `i`.
* For complete transcripts of length `m + 1`, at least one of the `q` queried starting positions
  fails `friSmoothTranscriptSingleAccepts`.
* For unreachable lengths `> m + 1`, holds trivially (`True`). -/
@[expose] def friSmoothDoomed [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q)) : Prop :=
  if h : pref.length ≤ params.m then
    friSmoothCommitDoomed params B stmt pref pref.length h
  else if pref.length = params.m + 1 then
    ∃ a : Fin params.q,
      ¬ friSmoothTranscriptSingleAccepts params stmt pref (prefQueryIdxs pref params.m a)
  else
    True

/-- **Smooth FRI round-by-round good-step predicate**: for `pref.length ≤ m`, extending `pref` by
`(π, c)` preserves `friSmoothDoomed`; for unreachable lengths `> m`, holds trivially (`True`) so the
escape event `{c | ¬ friSmoothGoodStep ... c}` is empty. -/
@[expose] def friSmoothGoodStep [DecidableEq F] (params : FRISmoothParams F) (B : ℕ)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (π : OracleTable params.d F) (c : FRIChal F params.d params.q) : Prop :=
  if pref.length ≤ params.m then
    friSmoothDoomed params B stmt (pref ++ [(π, c)])
  else
    True


/-- Per-round escape budget vector for single-word `(m + 1)`-round `friSmoothIOP`: `ε_commit i` in
folding rounds `0 ≤ i < m`, and `((2 ^ d - e - 1) / 2 ^ d) ^ q` in the final query round `m`. -/
@[expose] noncomputable def friSmoothRoundEscape (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) (j : Fin (params.m + 1)) : ℝ≥0∞ :=
  if hj : j.val < params.m then
    ε_commit ⟨j.val, hj⟩
  else
    (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q

/-- Summed interactive smooth FRI soundness error
`(∑ i : Fin m, ε_commit i) + ((2 ^ d - e - 1) / 2 ^ d) ^ q`. -/
@[expose] noncomputable def friSmoothSumError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i : Fin params.m, ε_commit i) +
    (((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q

/-- The sum of `friSmoothRoundEscape` over all `m + 1` rounds equals `friSmoothSumError`. -/
theorem sum_friSmoothRoundEscape_eq_friSmoothSumError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) :
    (∑ j : Fin (params.m + 1), friSmoothRoundEscape params e ε_commit j) =
      friSmoothSumError params e ε_commit := by
  rw [Fin.sum_univ_castSucc, friSmoothSumError]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [friSmoothRoundEscape, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
  · simp only [friSmoothRoundEscape, Fin.val_last, lt_irrefl, ↓reduceDIte]

/-- Uniform per-round escape error `sup_j (friSmoothRoundEscape params e ε_commit j)` across all
`m + 1` rounds of `friSmoothIOP`. -/
@[expose] noncomputable def friSmoothSupRBRError (params : FRISmoothParams F) (e : ℕ)
    (ε_commit : Fin params.m → ℝ≥0∞) : ℝ≥0∞ :=
  Finset.univ.sup (friSmoothRoundEscape params e ε_commit)

/-- Uniform per-round escape error for smooth FRI: the maximum of the commit-round error
`B_commit / |F|` and the batched query-round error `((2 ^ d - e - 1) / 2 ^ d) ^ q`. -/
@[expose] noncomputable def friSmoothRBRError [Fintype F] (params : FRISmoothParams F)
    (e B_commit : ℕ) : ℝ≥0∞ :=
  max ((B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
    ((((2 ^ params.d - e - 1 : ℕ) : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q)

/-- For a uniform commit-round error `B_commit / |F|`, `friSmoothSupRBRError` is bounded above by
`friSmoothRBRError`. -/
theorem friSmoothSupRBRError_const_le_friSmoothRBRError [Fintype F] (params : FRISmoothParams F)
    (e B_commit : ℕ) :
    friSmoothSupRBRError params e (fun _ => (B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ≤
      friSmoothRBRError params e B_commit := by
  refine Finset.sup_le fun j _ => ?_
  unfold friSmoothRoundEscape
  split_ifs
  exacts [le_max_left _ _, le_max_right _ _]


/-- Single-word smooth FRI commit-phase game: runs `m` interactive smooth folding rounds and samples
the final committed oracle `πFinal ← P pref`, returning `true` iff strictly more than `B` starting
points in `Fin (2 ^ d)` pass `friSmoothFinalPasses`. -/
@[expose] noncomputable def friSmoothCommitGame [Fintype F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) : PMF Bool :=
  (iopRunRounds P params.m []).bind fun pref =>
    (P pref).map fun πFinal =>
      letI : DecidablePred (fun s => friSmoothFinalPasses params stmt pref πFinal s) :=
        Classical.decPred _
      decide (B < (Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref πFinal s).card)


end SmoothSoundnessDefs

/-! ### Weighted Curve Gap / Escape Contracts -/

section SmoothCurveGapContracts

variable {F : Type} [Field F]

/-- **Polymorphic per-round weighted degree-`(l⁽ⁱ⁾ - 1)` curve proximity-gap contract** across all
`m` smooth FRI folding rounds at agreement threshold `B` and per-round exceptional-scalar budgets
`B_commit : Fin params.m → ℕ`. -/
@[expose] def WeightedCurveGapPerRound [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (B_commit : Fin params.m → ℕ) : Prop :=
  ∀ (i : Fin params.m) (W : Fin (params.domainSize (i.val + 1)) → ℕ),
    (∀ j, W j ≤ 2 ^ params.cumLog (i.val + 1)) →
    (∑ j, W j ≤ 2 ^ params.d) →
    ∀ (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F),
      (∀ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) →
        (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity i), u r j = v r j), W j) ≤
          B) →
      ∀ Z : Finset F,
        (∀ z ∈ Z, ∃ v ∈ params.rsCode (i.val + 1),
          B < ∑ j ∈ Finset.univ.filter
            (fun j => (∑ r : Fin (params.arity i), z ^ r.val • u r) j = v j), W j) →
        Z.card ≤ B_commit i

/-- Pointwise monotonicity of `WeightedCurveGapPerRound` in the per-round scalar budget. -/
theorem WeightedCurveGapPerRound.mono [DecidableEq F] {params : FRISmoothParams F} {B : ℕ}
    {B₁ B₂ : Fin params.m → ℕ} (hgap : WeightedCurveGapPerRound params B B₁)
    (hle : ∀ i : Fin params.m, B₁ i ≤ B₂ i) :
    WeightedCurveGapPerRound params B B₂ :=
  fun i W hW_le hW_sum u hno Z hZ =>
    (hgap i W hW_le hW_sum u hno Z hZ).trans (hle i)

/-- **Polymorphic uniform weighted curve proximity-gap contract** for all `m` smooth FRI folding
rounds at agreement threshold `B` and uniform bad-scalar budget `B_commit` (definitionally equal to
`WeightedCurveGapPerRound params B (fun _ => B_commit)`). -/
@[expose] def WeightedCurveGapBound [DecidableEq F] (params : FRISmoothParams F)
    (B B_commit : ℕ) : Prop :=
  WeightedCurveGapPerRound params B (fun _ => B_commit)

/-- **Polymorphic per-round weighted curve escape-probability contract** across all `m` smooth FRI
folding rounds at agreement threshold `B` and per-round escape probability budgets
`ε_commit : Fin params.m → ℝ≥0∞` (matching [BenSassonCarmonIshaiKoppartySaraf2020, Theorem 7.2]
with degree-`(l⁽ⁱ⁾ - 1)` curves). -/
@[expose] def WeightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) (B : ℕ) (ε_commit : Fin params.m → ℝ≥0∞) : Prop :=
  ∀ (i : Fin params.m) (W : Fin (params.domainSize (i.val + 1)) → ℕ),
    (∀ j, W j ≤ 2 ^ params.cumLog (i.val + 1)) →
    (∑ j, W j ≤ 2 ^ params.d) →
    ∀ (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F),
      (∀ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) →
        (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity i), u r j = v r j), W j) ≤
          B) →
      (PMF.uniformOfFintype F).toOuterMeasure
        {z : F | ∃ v ∈ params.rsCode (i.val + 1),
          B < ∑ j ∈ Finset.univ.filter
            (fun j => (∑ r : Fin (params.arity i), z ^ r.val • u r) j = v j), W j} ≤
        ε_commit i

/-- Pointwise monotonicity of `WeightedCurveEscapePerRound` in the per-round escape budget. -/
theorem WeightedCurveEscapePerRound.mono [Fintype F] [DecidableEq F]
    {params : FRISmoothParams F} {B : ℕ} {ε₁ ε₂ : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε₁)
    (hle : ∀ i : Fin params.m, ε₁ i ≤ ε₂ i) :
    WeightedCurveEscapePerRound params B ε₂ :=
  fun i W hW_le hW_sum u hno => (hesc i W hW_le hW_sum u hno).trans (hle i)

/-- Every integer per-round bad-scalar bound `WeightedCurveGapPerRound params B B_commit` induces a
per-round escape-probability bound `ε_commit i = B_commit i / |F|`. -/
theorem weightedCurveEscapePerRound_of_gapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params B B_commit) :
    WeightedCurveEscapePerRound params B
      (fun i => (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
  intro i W hW_le hW_sum u hno_corr
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr
    (hgap i W hW_le hW_sum u hno_corr _ fun z hz => (Finset.mem_filter.mp hz).2)) _


end SmoothCurveGapContracts

/-! ### Smooth Unique-Decoding Curve-Gap Upgrade -/

section SmoothUniqueDecodingUpgrade

variable {F : Type} [Field F]

/-- Unweighted degree-`(l⁽ⁱ⁾ - 1)` curve proximity-gap hypothesis across all `m` smooth FRI folding
rounds at unique-decoding radii `e / 2 ^ cumLog (i + 1)` (matching
[BenSassonCarmonIshaiKoppartySaraf2020, Theorem 6.1]). -/
@[expose] def UniqueCurveGapHypothesis [DecidableEq F] (params : FRISmoothParams F) (e : ℕ) :
    Prop :=
  ∀ (i : Fin params.m)
    (u : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F) (Z : Finset F),
    (params.arity i - 1) * params.domainSize (i.val + 1) < Z.card →
    (∀ z ∈ Z, ∃ v ∈ params.rsCode (i.val + 1),
      hammingDist (∑ r : Fin (params.arity i), z ^ r.val • u r) v ≤
        e / 2 ^ params.cumLog (i.val + 1)) →
    ∃ D' : Finset (Fin (params.domainSize (i.val + 1))),
      ∃ v : Fin (params.arity i) → Fin (params.domainSize (i.val + 1)) → F,
        (∀ r, v r ∈ params.rsCode (i.val + 1)) ∧
        params.domainSize (i.val + 1) - e / 2 ^ params.cumLog (i.val + 1) ≤ D'.card ∧
        ∀ j ∈ D', ∀ r : Fin (params.arity i), u r j = v r j

omit [Field F] in
private theorem hammingDist_le_div_of_weighted_agree [DecidableEq F] {N M total e : ℕ}
    (hM : 0 < M) (hMN : M * N = total) (he : e < total) {W : Fin N → ℕ} (hW : ∀ j, W j ≤ M)
    {x y : Fin N → F} (hwt : total - e - 1 < ∑ j ∈ Finset.univ.filter (fun j => x j = y j), W j) :
    hammingDist x y ≤ e / M := by
  let S := Finset.univ.filter fun j : Fin N => x j = y j
  have hsum : (∑ j ∈ S, W j) ≤ M * S.card :=
    (Finset.sum_le_sum fun j _ => hW j).trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hpart : S.card + hammingDist x y = N := by
    simpa only [S, Fintype.card_fin] using card_filter_eq_add_hammingDist x y
  have hmul : M * S.card + M * hammingDist x y = total := by rw [← mul_add, hpart, hMN]
  rw [Nat.le_div_iff_mul_le hM, mul_comm]
  change total - e - 1 < ∑ j ∈ S, W j at hwt
  omega

/-- **Conditional step (shrinking per-round smooth unique-decoding weighted upgrade)**: inside the
unique-decoding regime `2 * e + params.dim 0 ≤ 2 ^ d`, assuming `UniqueCurveGapHypothesis params e`
yields `WeightedCurveGapPerRound` via `Folding.lean`'s `weighted_agree_of_curve_many` with
telescoping budget `fun i => (params.arity i - 1) * params.domainSize (i.val + 1)` (whose sum over
all `m` rounds is `2 ^ d - 2 ^ (d - totalLog) < 2 ^ d`). This does not itself prove the unweighted
curve proximity-gap theorem. -/
theorem weightedCurveGapPerRound_of_uniqueCurveGap [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (hgap : UniqueCurveGapHypothesis params e) :
    WeightedCurveGapPerRound params (2 ^ params.d - e - 1)
      (fun i => (params.arity i - 1) * params.domainSize (i.val + 1)) := by
  intro i W hW_le _ u hno_corr Z hZ_good
  have hM_pos : 0 < 2 ^ params.cumLog (i.val + 1) := Nat.pow_pos (by omega)
  have hMN := params.two_pow_cumLog_mul_domainSize i.isLt
  have he_lt : e < 2 ^ params.d := by have := params.one_le_dim 0; omega
  by_contra! hZ_gt
  obtain ⟨D', v, hv_rs, hD'_card, hD'_agree⟩ := hgap i u Z hZ_gt fun z hz =>
    let ⟨w, hw, hwt⟩ := hZ_good z hz
    ⟨w, hw, hammingDist_le_div_of_weighted_agree hM_pos hMN he_lt hW_le hwt⟩
  refine not_lt_of_ge (hno_corr v hv_rs) <| weighted_agree_of_curve_many
    (le_trans (by omega) (params.two_le_arity i)) W u v Z _
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ <| by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_filter_le
          (Finset.univ : Finset (Fin (params.domainSize (i.val + 1)))) _) hZ_gt)
    fun z hz => ?_
  obtain ⟨w, hw_rs, hw_wt⟩ := hZ_good z hz
  have hpart := card_filter_eq_add_hammingDist
    (∑ r : Fin (params.arity i), z ^ r.val • u r) (∑ r : Fin (params.arity i), z ^ r.val • v r)
  rw [Fintype.card_fin] at hpart
  have hcard : D'.card ≤ (Finset.univ.filter fun j =>
      (∑ r : Fin (params.arity i), z ^ r.val • u r) j =
        (∑ r : Fin (params.arity i), z ^ r.val • v r) j).card :=
    Finset.card_le_card fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ => by rw [hD'_agree j hj r]
  have hcurve_rs : (∑ r : Fin (params.arity i), z ^ r.val • v r) ∈ params.rsCode (i.val + 1) :=
    Submodule.sum_mem _ fun r _ => (params.rsCode (i.val + 1)).smul_mem _ (hv_rs r)
  rw [eq_of_hammingDist_le_reedSolomon
    (cosetEval_injective params.hg params.hω (params.cumLog_le_d i.isLt))
    (by simpa only [Fintype.card_fin] using params.two_mul_div_add_dim_le huniq i)
    hw_rs hcurve_rs
    (hammingDist_le_div_of_weighted_agree hM_pos hMN he_lt hW_le hw_wt) (by omega)] at hw_wt
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw_wt

/-- **Conditional step (uniform smooth unique-decoding weighted upgrade)**: inside the
unique-decoding regime `2 * e + params.dim 0 ≤ 2 ^ d`, assuming `UniqueCurveGapHypothesis params e`
yields uniform `WeightedCurveGapBound` with round-`0` budget `2 ^ d - 2 ^ (d - firstStepLog)` via
`FRISmoothParams.arity_sub_one_mul_domainSize_le_first`. -/
theorem weightedCurveGapBound_of_uniqueCurveGap [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d)
    (hgap : UniqueCurveGapHypothesis params e) :
    WeightedCurveGapBound params (2 ^ params.d - e - 1)
      (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) :=
  (weightedCurveGapPerRound_of_uniqueCurveGap params huniq hgap).mono
    params.arity_sub_one_mul_domainSize_le_first

end SmoothUniqueDecodingUpgrade

end

section

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

section SmoothEscapeBounds

variable {F : Type} [Field F]

omit [Field F] in
private theorem prefQueryIdxs_append_self {m d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q))
    (hlen : pref.length = m) (π : OracleTable d F) (c : FRIChal F d q) :
    prefQueryIdxs (pref ++ [(π, c)]) m = c.queryIdxs := by
  simp only [prefQueryIdxs, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero]

omit [Field F] in
private theorem prefQueryIdxs_ofFn {m d q : ℕ}
    (oracles : Fin (m + 1) → OracleTable d F) (chals : Fin (m + 1) → FRIChal F d q) :
    prefQueryIdxs (List.ofFn fun j : Fin (m + 1) => (oracles j, chals j)) m =
      (chals (Fin.last m)).queryIdxs := by
  simp only [prefQueryIdxs, List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte, Fin.last]

private theorem friSmoothTargetWord_append (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref extra : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i : ℕ} (hi : i ≤ params.m) (hlen : i ≤ pref.length) :
    friSmoothTargetWord params stmt (pref ++ extra) i hi =
      friSmoothTargetWord params stmt pref i hi := by
  cases i with
  | zero => rfl
  | succ k =>
    simp only [friSmoothTargetWord, prefOracle_append_left pref extra (Nat.lt_of_succ_le hlen),
      prefFoldScalar_append_left pref extra (Nat.lt_of_succ_le hlen)]

private theorem friSmoothPreWeight_append [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref extra : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i : ℕ} (hi : i ≤ params.m) (hlen : i ≤ pref.length) :
    friSmoothPreWeight params stmt (pref ++ extra) i hi =
      friSmoothPreWeight params stmt pref i hi := by
  induction i with
  | zero => rfl
  | succ k ih =>
    have hk : k < pref.length := Nat.lt_of_succ_le hlen
    ext j
    simp only [friSmoothPreWeight, friSmoothTargetWord_append params stmt pref extra
      (Nat.le_of_succ_le hi) hk.le, ih (Nat.le_of_succ_le hi) hk.le,
      prefOracle_append_left pref extra hk]

private theorem friSmoothTargetWord_append_step (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (c : FRIChal F params.d params.q) :
    friSmoothTargetWord params stmt (pref ++ [(π, c)]) (pref.length + 1) hpm =
      foldWord (params.g ^ (2 ^ params.cumLog pref.length))
        (params.ω ^ (2 ^ params.cumLog pref.length))
        (fun idx : Fin (params.arity ⟨pref.length, hpm⟩ * params.domainSize (pref.length + 1)) =>
          restrictOracle (i := params.cumLog pref.length) π
            (params.fiberDomainEquiv ⟨pref.length, hpm⟩ idx))
        c.foldScalar := by
  simp only [friSmoothTargetWord, prefOracle_append_self, prefFoldScalar_append_self]

private theorem friSmoothPreWeight_append_step [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (c : FRIChal F params.d params.q) :
    friSmoothPreWeight params stmt (pref ++ [(π, c)]) (pref.length + 1) hpm =
      friSmoothNextWeight params stmt pref pref.length hpm π := by
  ext j
  simp only [friSmoothPreWeight, friSmoothNextWeight, friSmoothOracleFilterWeight,
    friSmoothTargetWord_append params stmt pref [(π, c)] hpm.le le_rfl,
    friSmoothPreWeight_append params stmt pref [(π, c)] hpm.le le_rfl, prefOracle_append_self]

private theorem friSmoothTranscriptSingleAccepts_append_iff (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (πFinal : OracleTable params.d F)
    (c : FRIChal F params.d params.q) (s : Fin (2 ^ params.d)) :
    friSmoothTranscriptSingleAccepts params stmt (pref ++ [(πFinal, c)]) s ↔
      friSmoothFinalPasses params stmt pref πFinal s := by
  have hpref (j : ℕ) (hj : j ≤ params.m) :
      prefOracle (pref ++ [(πFinal, c)]) j =
        if j = params.m then πFinal else prefOracle pref j := by
    split_ifs with h <;> [simp only [h, ← hlen, prefOracle_append_self];
      exact prefOracle_append_left pref [(πFinal, c)] (by omega)]
  simp only [friSmoothTranscriptSingleAccepts, friSmoothPrefixPasses, friSmoothFinalPasses,
    hpref params.m le_rfl, ↓reduceIte, hpref 0 (Nat.zero_le _), eq_comm (a := 0),
    apply_ite (fun f : OracleTable params.d F => f s), and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k => ?_
  have hk_lt : k.val < pref.length := by omega
  simp only [k.isLt, true_implies, prefOracle_append_left pref [(πFinal, c)] hk_lt,
    prefFoldScalar_append_left pref [(πFinal, c)] hk_lt, hpref (k.val + 1) k.isLt]

private theorem friSmoothTranscriptSingleAccepts_ofFn_iff (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (oracles : Fin (params.m + 1) → OracleTable params.d F)
    (chals : Fin (params.m + 1) → FRIChal F params.d params.q)
    (s : Fin (2 ^ params.d)) :
    friSmoothTranscriptSingleAccepts params stmt
        (List.ofFn fun j : Fin (params.m + 1) => (oracles j, chals j)) s ↔
      friSmoothSingleAccepts params stmt chals oracles s := by
  simp only [friSmoothTranscriptSingleAccepts, friSmoothPrefixPasses, friSmoothSingleAccepts,
    prefOracle_ofFn oracles chals (Nat.zero_lt_succ params.m),
    prefOracle_ofFn oracles chals (Nat.lt_succ_self params.m), and_assoc]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k => ?_
  simp only [k.isLt, true_implies,
    prefOracle_ofFn oracles chals (Nat.lt_succ_of_lt k.isLt),
    prefFoldScalar_ofFn oracles chals (Nat.lt_succ_of_lt k.isLt),
    prefOracle_ofFn oracles chals (Nat.succ_lt_succ k.isLt)]
  rfl

/-- **Smooth final query-acceptance counting bound**: for a length-`m` prefix `pref` and any final
oracle `πFinal`, the number of starting indices `s : Fin (2 ^ d)` satisfying `friSmoothFinalPasses`
is at most the pre-filter weighted agreement of `friSmoothTargetWord ... m` with
`friSmoothFinalCodeword params πFinal`. -/
theorem card_filter_friSmoothFinalPasses_le [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (πFinal : OracleTable params.d F) :
    (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
      friSmoothFinalPasses params stmt pref πFinal s).card ≤
    ∑ j ∈ Finset.univ.filter (fun j =>
      friSmoothTargetWord params stmt pref params.m le_rfl j =
        friSmoothFinalCodeword params πFinal j),
      friSmoothPreWeight params stmt pref params.m le_rfl j := by
  let c₀ : FRIChal F params.d params.q := ⟨0, fun _ => ⟨0, Nat.pow_pos (by omega)⟩⟩
  let pref' := pref ++ [(πFinal, c₀)]
  have hπm : prefOracle pref' params.m = πFinal := hlen ▸ prefOracle_append_self pref πFinal c₀
  have hfw (j : Fin (params.domainSize params.m)) :
      friSmoothOracleFilterWeight params stmt pref' params.m le_rfl (prefOracle pref' params.m) j =
        friSmoothOracleFilterWeight params stmt pref params.m le_rfl πFinal j := by
    simp only [friSmoothOracleFilterWeight, pref', hπm,
      friSmoothTargetWord_append params stmt pref [(πFinal, c₀)] le_rfl hlen.symm.le,
      friSmoothPreWeight_append params stmt pref [(πFinal, c₀)] le_rfl hlen.symm.le]
  rw [Finset.card_eq_sum_card_fiberwise (f := friSmoothFinalFin params)
    (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans_le
    ((Finset.sum_filter _ _).symm.trans_le
      (sum_agree_friSmoothOracleFilterWeight_le params stmt pref params.m le_rfl πFinal _))
  change (Finset.filter (fun s => friSmoothFinalFin params s = j) _).card =
    if restrictOracle (i := params.cumLog params.m) πFinal j =
        friSmoothFinalCodeword params πFinal j then
      friSmoothOracleFilterWeight params stmt pref params.m le_rfl πFinal j
    else 0
  have hidx {s : Fin (2 ^ params.d)} (hfin : friSmoothFinalFin params s = j) :
      friSmoothFinalIdx params s =
        ⟨j.val, j.isLt.trans_le (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))⟩ :=
    Fin.ext (congrArg (Fin.val (n := params.domainSize params.m)) hfin)
  split_ifs with hok
  · rw [← hfw j, ← card_filter_friSmoothPrefixPasses_eq params stmt pref' params.m le_rfl j]
    refine congrArg Finset.card (Finset.ext fun s => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← friSmoothTranscriptSingleAccepts_append_iff params stmt pref hlen πFinal c₀ s,
      friSmoothTranscriptSingleAccepts]
    refine ⟨fun ⟨⟨hp, _⟩, hfin⟩ => ⟨congrArg Fin.val hfin, hp⟩, fun ⟨hmod, hp⟩ => ?_⟩
    have hfin : friSmoothFinalFin params s = j := Fin.ext hmod
    exact ⟨⟨hp, by rwa [hfin, hidx hfin, hπm]⟩, hfin⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s hs rfl
    obtain ⟨-, -, -, heq⟩ := Finset.mem_filter.mp hs
    exact hok (by rwa [hidx rfl] at heq)


private theorem friSmoothCommitDoomed_congr_round [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i₁ i₂ : ℕ} (h : i₁ = i₂) (hi₁ : i₁ ≤ params.m) (hi₂ : i₂ ≤ params.m) :
    friSmoothCommitDoomed params B stmt pref i₁ hi₁ ↔
      friSmoothCommitDoomed params B stmt pref i₂ hi₂ :=
  h ▸ Iff.rfl

/-- **Unconditional round-by-round soundness invariant for smooth `friSmoothIOP`**: for every
distance threshold `e : ℕ`, `friSmoothIOP params` satisfies `IOPRoundByRoundSoundness` with respect
to `params.proximityLang e`, `friSmoothDoomed params (2 ^ params.d - e - 1)`, and
`friSmoothGoodStep params (2 ^ params.d - e - 1)`. -/
theorem friSmoothIOP_rbrSound [DecidableEq F] (params : FRISmoothParams F) (e : ℕ) :
    IOPRoundByRoundSoundness (friSmoothIOP params) (params.proximityLang e)
      (friSmoothDoomed params (2 ^ params.d - e - 1))
      (friSmoothGoodStep params (2 ^ params.d - e - 1)) where
  init_doomed stmt hnot := by
    simp only [friSmoothDoomed, List.length_nil, Nat.zero_le, ↓reduceDIte, friSmoothCommitDoomed,
      friSmoothTargetWord, friSmoothPreWeight, restrictOracle, FRISmoothParams.domainSize,
      friCumLog_zero, Nat.sub_zero, Fin.eta, Finset.sum_const, smul_eq_mul, mul_one]
    intro c hc
    have he_lt : e < hammingDist stmt c := Nat.lt_of_not_ge fun h => hnot ⟨c, hc, h⟩
    have hpart := Fintype.card_fin (2 ^ params.d) ▸ card_filter_eq_add_hammingDist stmt c
    change (Finset.univ.filter fun j => stmt j = c j).card ≤ 2 ^ params.d - e - 1
    omega
  step_doomed stmt pref π c _ hgood := by
    by_cases h : pref.length ≤ params.m
    · simpa only [friSmoothGoodStep, h, ↓reduceIte] using hgood
    · simp only [friSmoothDoomed, List.length_append, List.length_singleton]
      split_ifs <;> omega
  reject_of_doomed stmt oracles chals hdoomed := by
    simp only [friSmoothDoomed, List.length_ofFn, Nat.not_succ_le_self, ↓reduceDIte, ↓reduceIte,
      prefQueryIdxs_ofFn] at hdoomed
    obtain ⟨a, ha⟩ := hdoomed
    exact Bool.eq_false_iff.mpr fun hacc => ha <|
      (friSmoothTranscriptSingleAccepts_ofFn_iff params stmt oracles chals _).mpr
        ((iopVerify_friSmoothIOP_eq_true_iff params stmt chals oracles).mp hacc a)

omit [Field F] in
/-- Projecting a uniform `FRIChal F d q` onto its folding scalar `foldScalar` yields the uniform
distribution on `F`. -/
theorem uniformOfFintype_friChal_map_foldScalar [Fintype F] [Nonempty F] (d q : ℕ) :
    (PMF.uniformOfFintype (FRIChal F d q)).map FRIChal.foldScalar =
      PMF.uniformOfFintype F := by
  have : Nonempty (Fin q → Fin (2 ^ d)) := ⟨fun _ => ⟨0, Nat.two_pow_pos d⟩⟩
  have hfs : FRIChal.foldScalar = Prod.fst ∘ FRIChal.equivProd F d q := rfl
  rw [hfs, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv (FRIChal.equivProd F d q),
    Cslib.Probability.PMF.uniformOfFintype_prod_map_fst]

omit [Field F] in
/-- Cardinality of `FRIChal` elements whose `q` query starting indices all lie in `S`. -/
private theorem card_filter_queryIdxs_mem [Fintype F] {d q : ℕ}
    (S : Finset (Fin (2 ^ d))) :
    (Finset.univ.filter fun c : FRIChal F d q => ∀ a : Fin q, c.queryIdxs a ∈ S).card =
      Fintype.card F * S.card ^ q := by
  rw [← Fintype.card_subtype, Fintype.card_congr
    { toFun := fun ⟨c, hc⟩ => (c.foldScalar, fun a : Fin q => (⟨c.queryIdxs a, hc a⟩ : S))
      invFun := fun ⟨z, f⟩ => ⟨⟨z, fun a => (f a).val⟩, fun a => (f a).property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }]
  simp [Fintype.card_prod, Fintype.card_coe]

/-- When `pref.length = m` and `pref` is doomed at threshold `B`, at most `B` starting points in
`Fin (2 ^ d)` pass `friSmoothFinalPasses` against any final oracle `π`. -/
theorem card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {stmt : OracleTable params.d F}
    {pref : List (OracleTable params.d F × FRIChal F params.d params.q)}
    (hlen : pref.length = params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref π s).card ≤ B := by
  simp only [friSmoothDoomed, hlen.le, ↓reduceDIte] at hdoomed
  exact (card_filter_friSmoothFinalPasses_le params stmt pref hlen π).trans
    (((friSmoothCommitDoomed_congr_round params B stmt pref hlen hlen.le le_rfl).mp hdoomed)
      (friSmoothFinalCodeword params π) (friSmoothFinalCodeword_mem_rsCode params π))

/-- **Unconditional smooth query-round escape bound**: when `pref.length = m` and `pref` is doomed
at threshold `B`, the probability over a uniform `FRIChal` that all `q` query repetitions pass is
at most `(B / 2 ^ d) ^ q`. -/
theorem friSmoothQueryRound_escape_le [Fintype F] [DecidableEq F] (params : FRISmoothParams F)
    (B : ℕ) (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      ((B : ℝ≥0∞) / (2 ^ params.d : ℝ≥0∞)) ^ params.q := by
  classical
  let goodS := Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref π s
  have hbad_eq : {c : FRIChal F params.d params.q | ¬ friSmoothGoodStep params B stmt pref π c} =
      {c | ∀ a : Fin params.q, c.queryIdxs a ∈ goodS} := by
    ext c
    simp only [Set.mem_ofPred_eq, friSmoothGoodStep, le_rfl, ↓reduceIte, friSmoothDoomed,
      List.length_append, List.length_cons, List.length_nil, hlen, Nat.not_succ_le_self,
      ↓reduceDIte, prefQueryIdxs_append_self pref hlen π c, not_exists, not_not,
      friSmoothTranscriptSingleAccepts_append_iff params stmt pref hlen π c,
      goodS, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcard := card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed params hlen π hdoomed
  rw [hbad_eq]
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
    (α := FRIChal F params.d params.q) (P := fun c => ∀ a : Fin params.q, c.queryIdxs a ∈ goodS)
    (A := B ^ params.q) (B := (2 ^ params.d) ^ params.q)
    (Nat.pow_pos (Nat.pow_pos (by omega))) ?_).trans_eq ?_
  · rw [card_filter_queryIdxs_mem goodS, card_friChal]
    calc (2 ^ params.d) ^ params.q * (Fintype.card F * goodS.card ^ params.q)
        = goodS.card ^ params.q * (Fintype.card F * (2 ^ params.d) ^ params.q) := by ring
      _ ≤ B ^ params.q * (Fintype.card F * (2 ^ params.d) ^ params.q) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard _)
  · simp only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]


private theorem sum_agree_foldComp_le_of_commitDoomed [DecidableEq F] (params : FRISmoothParams F)
    {B : ℕ} (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (ir : Fin params.m) (π : OracleTable params.d F)
    (hcommit : friSmoothCommitDoomed params B stmt pref ir.val ir.isLt.le)
    (v : Fin (params.arity ir) → Fin (params.domainSize (ir.val + 1)) → F)
    (hv : ∀ r, v r ∈ params.rsCode (ir.val + 1)) :
    (∑ j ∈ Finset.univ.filter (fun j => ∀ r : Fin (params.arity ir),
        foldComp (params.g ^ (2 ^ params.cumLog ir.val)) (params.ω ^ (2 ^ params.cumLog ir.val))
          (fun idx => restrictOracle (i := params.cumLog ir.val) π
            (params.fiberDomainEquiv ir idx)) r j = v r j),
      friSmoothNextWeight params stmt pref ir.val ir.isLt π j) ≤ B := by
  have hpow (x : F) : (x ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir =
      x ^ (2 ^ params.cumLog (ir.val + 1)) := by
    rw [params.cumLog_succ ir, FRISmoothParams.arity, ← pow_mul, ← pow_add]
  have hωi : IsPrimitiveRoot (params.ω ^ (2 ^ params.cumLog ir.val))
      (params.arity ir * params.domainSize (ir.val + 1)) :=
    params.domainSize_eq_arity_mul_succ ir ▸
      isPrimitiveRoot_pow_two_pow params.hω (params.cumLog_le_d ir.isLt.le)
  have hv' (r : Fin (params.arity ir)) : v r ∈ reedSolomon
      (cosetPoint ((params.g ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir)
        ((params.ω ^ (2 ^ params.cumLog ir.val)) ^ params.arity ir)
        (params.domainSize (ir.val + 1))) (params.dim (ir.val + 1)) := by
    simpa only [FRISmoothParams.rsCode, FRISmoothParams.eval, cosetEval, hpow] using hv r
  let eqv := params.fiberDomainEquiv ir
  obtain ⟨c, hc_rs, -, hc_sum⟩ := exists_mem_reedSolomon_weighted_agree_lift
    (pow_ne_zero _ params.hg) (params.arity_cast_ne_zero ir) (Nat.pow_pos (by omega)) hωi
    (fun idx => restrictOracle (i := params.cumLog ir.val) π (eqv idx)) v hv'
    (fun idx => friSmoothOracleFilterWeight params stmt pref ir.val ir.isLt.le π (eqv idx))
  obtain ⟨p, hp, hpeq⟩ := mem_reedSolomon.mp hc_rs
  have hc'_rs : (c ∘ eqv.symm) ∈ params.rsCode ir.val := mem_reedSolomon.mpr
    ⟨p, (params.dim_eq_arity_mul_succ ir).symm ▸ hp, funext fun y => congrFun hpeq (eqv.symm y)⟩
  refine (hc_sum.trans_eq ?_).trans
    ((sum_agree_friSmoothOracleFilterWeight_le params stmt pref ir.val ir.isLt.le π
      (c ∘ eqv.symm)).trans (hcommit _ hc'_rs))
  simp only [Finset.sum_filter, Function.comp_apply]
  exact (Finset.sum_congr rfl fun idx _ => by simp).trans (Equiv.sum_comp eqv _)

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveEscapePerRound`)**:
when `pref.length < m` and `pref` is doomed at threshold `B`, the probability over a uniform
`FRIChal` that the `l⁽ⁱ⁾`-to-1 folded target escapes to `> B` weighted agreement with
`params.rsCode (pref.length + 1)` is at most `ε_commit ⟨pref.length, hpm⟩`. Reuses
`Folding.lean`'s `exists_mem_reedSolomon_weighted_agree_lift` and `foldWord_eq_sum_smul`. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      ε_commit ⟨pref.length, hpm⟩ := by
  let ir : Fin params.m := ⟨pref.length, hpm⟩
  have hcommit : friSmoothCommitDoomed params B stmt pref pref.length hpm.le := by
    simpa only [friSmoothDoomed, hpm.le, ↓reduceDIte] using hdoomed
  let u := foldComp (params.g ^ (2 ^ params.cumLog pref.length))
    (params.ω ^ (2 ^ params.cumLog pref.length))
    (fun idx => restrictOracle (i := params.cumLog pref.length) π (params.fiberDomainEquiv ir idx))
  let W_next := friSmoothNextWeight params stmt pref pref.length hpm π
  have hbad_eq : {c : FRIChal F params.d params.q | ¬ friSmoothGoodStep params B stmt pref π c} =
      FRIChal.foldScalar ⁻¹' {z : F | ∃ v ∈ params.rsCode (pref.length + 1),
        B < ∑ j ∈ Finset.univ.filter
          (fun j => (∑ r : Fin (params.arity ir), z ^ r.val • u r) j = v j), W_next j} := by
    ext c
    have hle' : (pref ++ [(π, c)]).length ≤ params.m := by simp [Nat.succ_le_of_lt hpm]
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, friSmoothGoodStep, hpm.le, ↓reduceIte,
      friSmoothDoomed, hle', ↓reduceDIte]
    rw [friSmoothCommitDoomed_congr_round params B stmt (pref ++ [(π, c)]) (by simp) hle' hpm]
    simp only [friSmoothCommitDoomed, friSmoothTargetWord_append_step params stmt pref hpm π c,
      friSmoothPreWeight_append_step params stmt pref hpm π c, foldWord_eq_sum_smul, not_forall,
      not_le, exists_prop, W_next, u, ir]
  rw [hbad_eq, ← PMF.toOuterMeasure_map_apply,
    uniformOfFintype_friChal_map_foldScalar params.d params.q]
  exact hesc ir W_next (friSmoothNextWeight_le params stmt pref _ hpm π)
    (sum_friSmoothNextWeight_le params stmt pref _ hpm π) u
    (sum_agree_foldComp_le_of_commitDoomed params stmt pref ir π hcommit)

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveGapPerRound`)**:
discharging `WeightedCurveGapPerRound` is left to the caller. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveGapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params B B_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      (B_commit ⟨pref.length, hpm⟩ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) stmt pref hpm π hdoomed

/-- **Conditional step (smooth commit-round escape bound assuming `WeightedCurveGapBound`)**:
discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothCommitRound_escape_le_of_weightedCurveGap [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B B_commit : ℕ}
    (hgap : WeightedCurveGapBound params B B_commit)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤
      (B_commit : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitRound_escape_le_of_weightedCurveGapPerRound params hgap stmt pref hpm π hdoomed


end SmoothEscapeBounds

end

section

open scoped BigOperators ENNReal
open Cslib.Code
open Cslib.OracleComp
open Cslib.Crypto.Protocols.BCS
open Cslib.Probability

section SmoothInteractiveSoundness

variable {F : Type} [Field F]

private theorem friSmoothCommitRound_escape_le_of_length_eq [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {B : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params B ε_commit)
    (stmt : OracleTable params.d F) (i : Fin params.m)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (π : OracleTable params.d F) (hlen : pref.length = i.val)
    (hdoomed : friSmoothDoomed params B stmt pref) :
    (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params B stmt pref π c} ≤ ε_commit i := by
  have hpm : pref.length < params.m := hlen ▸ i.isLt
  have hbound := friSmoothCommitRound_escape_le_of_weightedCurveEscapePerRound params hesc
    stmt pref hpm π hdoomed
  rwa [show (⟨pref.length, hpm⟩ : Fin params.m) = i from Fin.ext hlen] at hbound

/-- **Conditional step (indexed smooth per-round escape bound assuming
`WeightedCurveEscapePerRound`)**: discharging `WeightedCurveEscapePerRound` is left to the caller.
-/
theorem friSmoothPerRoundEscape_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ (j : Fin (params.m + 1)) pref π,
      pref.length = j.val →
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothRoundEscape params e ε_commit j := by
  intro stmt _ j pref π hlen hdoomed
  by_cases hj : j.val < params.m
  · simpa only [friSmoothRoundEscape, hj, ↓reduceDIte] using
      friSmoothCommitRound_escape_le_of_length_eq params hesc stmt ⟨j.val, hj⟩ pref π hlen hdoomed
  · have hlen_m : pref.length = params.m := hlen.trans (by omega)
    simpa only [friSmoothRoundEscape, hj, ↓reduceDIte] using
      friSmoothQueryRound_escape_le params (2 ^ params.d - e - 1) stmt pref hlen_m π hdoomed

/-- **Conditional step (all-prefix smooth `sup` RBR escape bound assuming
`WeightedCurveEscapePerRound`)**: discharging `WeightedCurveEscapePerRound` is left to the caller.
-/
theorem friSmoothRBREscape_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ pref π,
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothSupRBRError params e ε_commit :=
  iopEscape_le_sup_of_perRound (friSmoothRoundEscape params e ε_commit)
    (friSmoothPerRoundEscape_of_weightedCurveEscapePerRound params hesc)
    (fun _ _ pref _ _ hge => by
      have hgt : ¬ pref.length ≤ params.m := by omega
      simp only [friSmoothGoodStep, hgt, ↓reduceIte])

/-- **Conditional step (uniform smooth round-by-round escape bound assuming
`WeightedCurveGapBound`)**: discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothRBREscape_of_weightedCurveGap [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e B_commit : ℕ}
    (hgap : WeightedCurveGapBound params (2 ^ params.d - e - 1) B_commit) :
    ∀ stmt ∉ params.proximityLang e, ∀ pref π,
      friSmoothDoomed params (2 ^ params.d - e - 1) stmt pref →
      (PMF.uniformOfFintype (FRIChal F params.d params.q)).toOuterMeasure
        {c | ¬ friSmoothGoodStep params (2 ^ params.d - e - 1) stmt pref π c} ≤
      friSmoothRBRError params e B_commit :=
  fun stmt hfar pref π hdoomed =>
    (friSmoothRBREscape_of_weightedCurveEscapePerRound params
      (weightedCurveEscapePerRound_of_gapPerRound params hgap) stmt hfar pref π hdoomed).trans
      (friSmoothSupRBRError_const_le_friSmoothRBRError params e B_commit)

/-- **Conditional step (single-word smooth FRI commit-phase union bound assuming
`WeightedCurveEscapePerRound`)**: for `stmt ∉ params.proximityLang e`, `friSmoothCommitGame` exceeds
agreement `B = 2 ^ d - e - 1` with probability at most `∑ i : Fin params.m, ε_commit i`. -/
theorem friSmoothCommitGame_le_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    friSmoothCommitGame params (2 ^ params.d - e - 1) stmt P true ≤
      ∑ i : Fin params.m, ε_commit i := by
  have hrbr := friSmoothIOP_rbrSound params e
  refine iopCommitPhase_map_true_le_sum (hrbr.init_doomed stmt hfar) (hrbr.step_doomed stmt)
    params.m ε_commit
    (fun i pref π hlen hdoomed =>
      friSmoothCommitRound_escape_le_of_length_eq params hesc stmt i pref π hlen hdoomed)
    P _ (fun pref πFinal hlen hdoomed => ?_)
  have hcard := card_filter_friSmoothFinalPasses_le_of_friSmoothDoomed params hlen πFinal hdoomed
  have hcongr :
      (@Finset.filter _ (fun s => friSmoothFinalPasses params stmt pref πFinal s)
        (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter fun s => friSmoothFinalPasses params stmt pref πFinal s).card := by
    congr 2
  exact decide_eq_false (not_lt_of_ge (hcongr.trans_le hcard))

/-- **Conditional step (single-word smooth FRI commit-phase union bound assuming
`WeightedCurveGapPerRound`)**: specializes `friSmoothCommitGame_le_of_weightedCurveEscapePerRound`
to integer bad-scalar budgets `B_commit : Fin params.m → ℕ`. -/
theorem friSmoothCommitGame_le_of_weightedCurveGapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params (2 ^ params.d - e - 1) B_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    friSmoothCommitGame params (2 ^ params.d - e - 1) stmt P true ≤
      ∑ i : Fin params.m, (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  friSmoothCommitGame_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) hfar P

/-- **Conditional step (summed interactive soundness for single-word `friSmoothIOP` assuming
`WeightedCurveEscapePerRound`)**: for `stmt ∉ params.proximityLang e` and any adaptive prover `P`,
`iopInteractiveGame (friSmoothIOP params) stmt P true ≤ friSmoothSumError params e ε_commit`. -/
theorem friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {ε_commit : Fin params.m → ℝ≥0∞}
    (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    iopInteractiveGame (friSmoothIOP params) stmt P true ≤
      friSmoothSumError params e ε_commit :=
  (iopInteractiveGame_le_sum (friSmoothIOP_rbrSound params e)
    (friSmoothRoundEscape params e ε_commit)
    (friSmoothPerRoundEscape_of_weightedCurveEscapePerRound params hesc) hfar P).trans_eq
    (sum_friSmoothRoundEscape_eq_friSmoothSumError params e ε_commit)

/-- **Conditional step (summed interactive soundness for single-word `friSmoothIOP` assuming
`WeightedCurveGapPerRound`)**: specializes
`friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound` to integer bad-scalar budgets
`B_commit : Fin params.m → ℕ`. -/
theorem friSmoothIOP_interactiveGame_le_of_weightedCurveGapPerRound [Fintype F] [DecidableEq F]
    (params : FRISmoothParams F) {e : ℕ} {B_commit : Fin params.m → ℕ}
    (hgap : WeightedCurveGapPerRound params (2 ^ params.d - e - 1) B_commit)
    {stmt : OracleTable params.d F} (hfar : stmt ∉ params.proximityLang e)
    (P : InteractiveIOPProver params.d F (FRIChal F params.d params.q)) :
    iopInteractiveGame (friSmoothIOP params) stmt P true ≤
      friSmoothSumError params e (fun i => (B_commit i : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) :=
  friSmoothIOP_interactiveGame_le_of_weightedCurveEscapePerRound params
    (weightedCurveEscapePerRound_of_gapPerRound params hgap) hfar P


end SmoothInteractiveSoundness

end

section

open scoped BigOperators ENNReal
open Cslib.Code Cslib.OracleComp Cslib.Crypto.Protocols.BCS Cslib.Probability

section SmoothBCSROMComposition

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (params : FRISmoothParams F) {e : ℕ}

omit [Fintype F] in
private theorem bcsMTCost_friSmoothSoundnessProg {encSym : F → List Bool}
    {lang : Set (OracleTable params.d F)}
    {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F)}
    {t_MT L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    IsCostBounded bcsMTCost (bcsSoundnessProg (friSmoothIOP params) encSym lang P)
      (t_MT + params.proofOracleQueries * (L_path + 1)) :=
  isCostBounded_bcsMTCost_bcsSoundnessProg _ _ _ hMT fun x prf hmem =>
    isCostBounded_bcsMTCost_friSmoothVerifyROM params encSym x prf (hops x prf hmem)

section EscapePerRound

variable {ε_commit : Fin params.m → ℝ≥0∞}
  (hesc : WeightedCurveEscapePerRound params (2 ^ params.d - e - 1) ε_commit)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
    (OracleTable params.d F × BCSProof (params.m + 1) F)}
include hesc hdec

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness assuming
`WeightedCurveEscapePerRound`)** ([BenSassonChiesaSpooner2016],
[BenSassonCarmonIshaiKoppartySaraf2020]); discharging `WeightedCurveEscapePerRound` is left to the
caller. -/
theorem friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothSupRBRError params e ε_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound (friSmoothIOP_rbrSound params e)
    (friSmoothRBREscape_of_weightedCurveEscapePerRound params hesc) hdec 0 σ hFS hMT

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness with separate
prover/verifier Merkle budgets assuming `WeightedCurveEscapePerRound`)**; discharging
`WeightedCurveEscapePerRound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveEscapePerRound
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothSupRBRError params e ε_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveEscapePerRound params hesc hdec σ hFS
    (bcsMTCost_friSmoothSoundnessProg params hMT hops)

end EscapePerRound

section CurveGap

variable {B_commit : ℕ} (hgap : WeightedCurveGapBound params (2 ^ params.d - e - 1) B_commit)
  {encSym : F → List Bool} {decSym : List Bool → F}
  (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
  {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
    (OracleTable params.d F × BCSProof (params.m + 1) F)}
include hgap hdec

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness assuming
`WeightedCurveGapBound`)**; discharging `WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_weightedCurveGap {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e B_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  bcsROMSoundness_bound (friSmoothIOP_rbrSound params e)
    (friSmoothRBREscape_of_weightedCurveGap params hgap) hdec 0 σ hFS hMT

/-- **Conditional step (adaptive two-channel smooth BCS-FRI ROM soundness with separate
prover/verifier Merkle budgets assuming `WeightedCurveGapBound`)**; discharging
`WeightedCurveGapBound` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_prover_verifier_of_weightedCurveGap
    {t_MT t_FS L_path : ℕ} (hMT : IsCostBounded bcsMTCost P t_MT)
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hops : ∀ x prf, (x, prf) ∈ P.support → ∀ op ∈ prf.openings, op.path.length ≤ L_path) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e B_commit +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        ((t_MT + params.proofOracleQueries * (L_path + 1) : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + params.proofOracleQueries * (L_path + 1)) +
              (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveGap params hgap hdec σ hFS
    (bcsMTCost_friSmoothSoundnessProg params hMT hops)

end CurveGap

/-- **Conditional step (unique-decoding smooth BCS-FRI ROM soundness assuming
`UniqueCurveGapHypothesis`)**; discharging `UniqueCurveGapHypothesis` is left to the caller. -/
theorem friSmoothBCS_romSoundness_bound_of_uniqueCurveGap
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d) (hgap : UniqueCurveGapHypothesis params e)
    {encSym : F → List Bool} {decSym : List Bool → F}
    (hdec : Function.LeftInverse decSym encSym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec (OracleTable params.d F) (FRIChal F params.d params.q))
      (OracleTable params.d F × BCSProof (params.m + 1) F)}
    {t_FS Q_MT : ℕ} (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost
      (bcsSoundnessProg (friSmoothIOP params) encSym (params.proximityLang e) P) Q_MT) :
    bcsSoundnessGame (friSmoothIOP params) encSym (params.proximityLang e) P σ true ≤
      ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
          (friSmoothRBRError params e (2 ^ params.d - 2 ^ (params.d - params.firstStepLog)) +
            ((t_FS + (params.m + 1) : ℕ) : ℝ≥0∞) *
              ((1 : ℝ≥0∞) / Fintype.card (FRIChal F params.d params.q))) +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + (params.m + 1) * (t_FS + (params.m + 1)) : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  friSmoothBCS_romSoundness_bound_of_weightedCurveGap params
    (weightedCurveGapBound_of_uniqueCurveGap params huniq hgap) hdec σ hFS hMT

end SmoothBCSROMComposition

end

section

section SymbolEncoding

/-- Computable unsigned little-endian binary symbol encoding for `ZMod p` via `Nat.bits`,
preserving the minimal bit-list word layout `Nat.bits x.val` (distinct from the sign-magnitude
`ZMod` encoding in `Turing.MultiTapeTM.encZMod`). -/
@[expose] def encZMod {p : ℕ} (x : ZMod p) : List Bool :=
  Nat.bits x.val

/-- Computable unsigned little-endian binary symbol decoding for `ZMod p` via
`Turing.MultiTapeTM.ofBits`. -/
@[expose] def decZMod (p : ℕ) (bs : List Bool) : ZMod p :=
  (Turing.MultiTapeTM.ofBits bs : ZMod p)

/-- Round-trip inversion: `decZMod p` is a left inverse to `encZMod`. -/
theorem leftInverse_decZMod_encZMod (p : ℕ) [NeZero p] :
    Function.LeftInverse (decZMod p) (encZMod (p := p)) := by
  intro x
  simp only [decZMod, encZMod, Turing.MultiTapeTM.ofBits_bits, ZMod.natCast_zmod_val]

end SymbolEncoding

end

end Cslib.Crypto.Protocols.FRI
