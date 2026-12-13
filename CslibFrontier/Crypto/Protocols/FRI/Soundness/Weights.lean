/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.FRI.Protocol

/-!
# Smooth FRI Transcript State, Fiber Weights, and Starting-Point Counting

This module establishes the combinatorial core of the smooth multi-round FRI round-by-round
soundness invariant ([BenSassonBentovHoreshRiabzev2018];
[BenSassonCarmonIshaiKoppartySaraf2020, Section 8.2]):

* domain- and dimension-scaling identities for `Cslib.Crypto.Protocols.FRI.FRISmoothParams`;
* transcript prefix accessors (`prefOracle`, `prefFoldScalar`, `prefQueryIdxs`) and their
  append / `List.ofFn` normal-form equations;
* expected round-`i` target words `friSmoothTargetWord` and pushed-forward integer fiber weights
  `friSmoothPreWeight`, `friSmoothOracleFilterWeight`, and `friSmoothNextWeight`;
* pointwise and total-weight bounds (`friSmoothPreWeight_le`, `sum_friSmoothPreWeight_le`) and
  filtered weighted-agreement monotonicity (`sum_agree_friSmoothOracleFilterWeight_le`);
* exact counting of starting indices satisfying `friSmoothPrefixPasses`
  (`card_filter_friSmoothPrefixPasses_eq`) and the final-round starting-point upper bound
  (`card_filter_friSmoothFinalPasses_le`).

## Main definitions

* `Cslib.Crypto.Protocols.FRI.prefOracle`, `Cslib.Crypto.Protocols.FRI.prefFoldScalar`,
  `Cslib.Crypto.Protocols.FRI.prefQueryIdxs`: transcript prefix accessors.
* `Cslib.Crypto.Protocols.FRI.friSmoothTargetWord`,
  `Cslib.Crypto.Protocols.FRI.friSmoothPreWeight`,
  `Cslib.Crypto.Protocols.FRI.friSmoothOracleFilterWeight`,
  `Cslib.Crypto.Protocols.FRI.friSmoothNextWeight`: smooth transcript target words and integer
  fiber weights.
* `Cslib.Crypto.Protocols.FRI.friSmoothPrefixPasses`,
  `Cslib.Crypto.Protocols.FRI.friSmoothTranscriptSingleAccepts`,
  `Cslib.Crypto.Protocols.FRI.friSmoothFinalPasses`: starting-point acceptance predicates along a
  smooth transcript.

## Main results

* `Cslib.Crypto.Protocols.FRI.friSmoothPreWeight_le`,
  `Cslib.Crypto.Protocols.FRI.friSmoothNextWeight_le`,
  `Cslib.Crypto.Protocols.FRI.sum_friSmoothPreWeight_le`,
  `Cslib.Crypto.Protocols.FRI.sum_friSmoothNextWeight_le`,
  `Cslib.Crypto.Protocols.FRI.sum_agree_friSmoothOracleFilterWeight_le`: unconditional fiber-weight
  bounds and agreement monotonicity for arbitrary malicious prover oracles.
* `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothPrefixPasses_eq`,
  `Cslib.Crypto.Protocols.FRI.card_filter_friSmoothFinalPasses_le`: exact fiberwise starting-point
  counting and final-round acceptance bound.

## Implementation notes

* `prefOracle` and `prefFoldScalar` carry `@[simp]` append lemmas (`_append_left`, `_append_self`)
  and `List.ofFn` equations (`_ofFn`), while `prefQueryIdxs` carries `_append_self` and `_ofFn`,
  keeping transcript rewriting uniform across both this module and the round-by-round soundness
  layer.
* At successor rounds `i + 1`, `friSmoothPreWeight` is definitionally equal to `friSmoothNextWeight`
  applied to `prefOracle pref i`, allowing induction steps to reuse the one-step push-forward
  bounds without extra transport lemmas.
* This module imports only `CslibFrontier.Crypto.Protocols.FRI.Protocol` (plus `CslibFrontier.Init`)
  and adds no direct `CslibFrontier.Crypto.Protocols.BCS.Interactive`,
  `CslibFrontier.Probability.PMF.UniformBound`, `CslibFrontier.Foundations.Data.Hamming`, or
  proximity-gap imports so the weight combinatorics remain self-contained.

## References

* [E. Ben-Sasson, I. Bentov, Y. Horesh, M. Riabzev, *Fast Reed–Solomon Interactive Oracle Proofs
  of Proximity*][BenSassonBentovHoreshRiabzev2018]
* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf, *Proximity Gaps for Reed–Solomon
  Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
-/

public section

namespace Cslib.Crypto.Protocols.FRI

open scoped BigOperators
open Cslib.Code
open Cslib.Crypto.Protocols.BCS

/-! ### Smooth Parameter and Domain Helpers -/

namespace FRISmoothParams

section SmoothParamHelpers

variable {F : Type} [Field F] (params : FRISmoothParams F)

/-- The initial round-`0` active domain size equals `2 ^ params.d`. -/
theorem domainSize_zero : params.domainSize 0 = 2 ^ params.d := by
  simp [domainSize, cumLog]

/-- Cumulative fiber-size product identity `2 ^ cumLog i * domainSize i = 2 ^ d` for `i ≤ m`. -/
theorem two_pow_cumLog_mul_domainSize {i : ℕ} (hi : i ≤ params.m) :
    2 ^ params.cumLog i * params.domainSize i = 2 ^ params.d := by
  have := params.cumLog_le_d hi
  simp only [domainSize, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- Cumulative dimension scaling identity `2 ^ cumLog i * dim i = dim 0` for `i ≤ m`. -/
theorem two_pow_cumLog_mul_dim {i : ℕ} (hi : i ≤ params.m) :
    2 ^ params.cumLog i * params.dim i = params.dim 0 := by
  have hle := params.cumLog_le_totalLog hi
  simp only [dim, cumLog, friCumLog_zero, Nat.sub_zero] at hle ⊢
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hle]

/-- Every round Reed–Solomon dimension `params.dim r` is at least `1`. -/
theorem one_le_dim (r : ℕ) : 1 ≤ params.dim r :=
  Nat.mul_pos params.hkPos (Nat.pow_pos (by omega))

/-- Each active round dimension fits inside its active coset size (`r ≤ m`). -/
theorem dim_le_domainSize {r : ℕ} (hr : r ≤ params.m) :
    params.dim r ≤ params.domainSize r := by
  have htot : params.totalLog ≤ params.d := params.htotal
  have hle : params.cumLog r ≤ params.totalLog := params.cumLog_le_totalLog hr
  refine (Nat.mul_le_mul_right _ params.hkLe).trans_eq ?_
  rw [domainSize, ← pow_add]
  change 2 ^ ((params.d - params.totalLog) + (params.totalLog - params.cumLog r)) = _
  exact congrArg (2 ^ ·) (by omega)

/-- Transport the initial unique-decoding bound `2 * e + params.dim 0 ≤ 2 ^ params.d` to the
scaled round-`(i + 1)` unique-decoding bound
`2 * (e / 2 ^ cumLog (i + 1)) + params.dim (i + 1) ≤ params.domainSize (i + 1)`. -/
theorem two_mul_div_add_dim_le {e : ℕ}
    (huniq : 2 * e + params.dim 0 ≤ 2 ^ params.d) (i : Fin params.m) :
    2 * (e / 2 ^ params.cumLog (i.val + 1)) + params.dim (i.val + 1) ≤
      params.domainSize (i.val + 1) := by
  refine Nat.le_of_mul_le_mul_left ?_
    (Nat.pow_pos (a := 2) (n := params.cumLog (i.val + 1)) (by omega))
  rw [mul_add, mul_left_comm _ 2, params.two_pow_cumLog_mul_dim i.isLt,
    params.two_pow_cumLog_mul_domainSize i.isLt]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_div_le e _)) _).trans huniq

end SmoothParamHelpers

end FRISmoothParams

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
@[simp]
theorem prefOracle_append_left {d q : ℕ}
    (pref extra : List (OracleTable d F × FRIChal F d q)) {k : ℕ} (hk : k < pref.length) :
    prefOracle (pref ++ extra) k = prefOracle pref k := by
  simp [prefOracle, List.getElem?_append_left hk]

/-- Reading the newly appended oracle at index `pref.length` returns `π`. -/
@[simp]
theorem prefOracle_append_self {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (π : OracleTable d F) (c : FRIChal F d q) :
    prefOracle (pref ++ [(π, c)]) pref.length = π := by
  simp [prefOracle]

/-- Reading folding scalar `k < pref.length` from `pref ++ extra` matches reading it from `pref`.
-/
@[simp]
theorem prefFoldScalar_append_left {d q : ℕ}
    (pref extra : List (OracleTable d F × FRIChal F d q)) {k : ℕ} (hk : k < pref.length) :
    prefFoldScalar (pref ++ extra) k = prefFoldScalar pref k := by
  simp [prefFoldScalar, List.getElem?_append_left hk]

/-- Reading the newly appended folding scalar at index `pref.length` returns `c.foldScalar`. -/
@[simp]
theorem prefFoldScalar_append_self {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (π : OracleTable d F) (c : FRIChal F d q) :
    prefFoldScalar (pref ++ [(π, c)]) pref.length = c.foldScalar := by
  simp [prefFoldScalar]

omit [Field F] in
/-- Reading the newly appended query indices at index `pref.length` returns `c.queryIdxs`. -/
@[simp]
theorem prefQueryIdxs_append_self {d q : ℕ}
    (pref : List (OracleTable d F × FRIChal F d q)) (π : OracleTable d F) (c : FRIChal F d q) :
    prefQueryIdxs (pref ++ [(π, c)]) pref.length = c.queryIdxs := by
  simp [prefQueryIdxs]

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

omit [Field F] in
/-- Reading query indices `k < m + 1` from a transcript built with `List.ofFn` yields
`(chals ⟨k, hk⟩).queryIdxs`. -/
theorem prefQueryIdxs_ofFn {m d q : ℕ}
    (oracles : Fin (m + 1) → OracleTable d F) (chals : Fin (m + 1) → FRIChal F d q)
    {k : ℕ} (hk : k < m + 1) :
    prefQueryIdxs (List.ofFn fun j : Fin (m + 1) => (oracles j, chals j)) k =
      (chals ⟨k, hk⟩).queryIdxs := by
  simp only [prefQueryIdxs, List.getElem?_ofFn, hk, ↓reduceDIte]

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
    foldWord (params.g ^ (2 ^ params.cumLog i)) (params.ω ^ (2 ^ params.cumLog i))
      (fun idx : Fin (params.arity ⟨i, Nat.lt_of_succ_le hi⟩ * params.domainSize (i + 1)) =>
        restrictOracle (i := params.cumLog i) (prefOracle pref i)
          (params.fiberDomainEquiv ⟨i, Nat.lt_of_succ_le hi⟩ idx))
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
    pushWeight (a := params.arity ⟨i, Nat.lt_of_succ_le hi⟩)
      (fun idx =>
        if restrictOracle (i := params.cumLog i) (prefOracle pref i)
            (params.fiberDomainEquiv ⟨i, Nat.lt_of_succ_le hi⟩ idx) =
            friSmoothTargetWord params stmt pref i (Nat.le_of_succ_le hi)
              (params.fiberDomainEquiv ⟨i, Nat.lt_of_succ_le hi⟩ idx) then
          friSmoothPreWeight params stmt pref i (Nat.le_of_succ_le hi)
            (params.fiberDomainEquiv ⟨i, Nat.lt_of_succ_le hi⟩ idx)
        else 0)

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
  pushWeight (a := params.arity ⟨i, hi⟩)
    (fun idx => friSmoothOracleFilterWeight params stmt pref i hi.le π
      (params.fiberDomainEquiv ⟨i, hi⟩ idx))

/-- Appending extra rounds beyond round `i` leaves `friSmoothTargetWord ... i` unchanged. -/
private theorem friSmoothTargetWord_append (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref extra : List (OracleTable params.d F × FRIChal F params.d params.q))
    {i : ℕ} (hi : i ≤ params.m) (hlen : i ≤ pref.length) :
    friSmoothTargetWord params stmt (pref ++ extra) i hi =
      friSmoothTargetWord params stmt pref i hi := by
  cases i with
  | zero => rfl
  | succ k =>
    have hk : k < pref.length := Nat.lt_of_succ_le hlen
    simp [friSmoothTargetWord, hk]

/-- Appending extra rounds beyond round `i` leaves `friSmoothPreWeight ... i` unchanged. -/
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
    simp [friSmoothPreWeight, friSmoothTargetWord_append params stmt pref extra
      (Nat.le_of_succ_le hi) hk.le, ih (Nat.le_of_succ_le hi) hk.le, hk]

/-- One-step target word after appending `(π, c)` to a prefix of length `< params.m`. -/
theorem friSmoothTargetWord_append_step (params : FRISmoothParams F)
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
  simp [friSmoothTargetWord]

/-- One-step pre-filter weight after appending `(π, c)` equals `friSmoothNextWeight` for `π`. -/
theorem friSmoothPreWeight_append_step [DecidableEq F] (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hpm : pref.length < params.m) (π : OracleTable params.d F)
    (c : FRIChal F params.d params.q) :
    friSmoothPreWeight params stmt (pref ++ [(π, c)]) (pref.length + 1) hpm =
      friSmoothNextWeight params stmt pref pref.length hpm π := by
  ext j
  simp only [friSmoothPreWeight, friSmoothNextWeight, friSmoothOracleFilterWeight]
  rw [prefOracle_append_self,
    friSmoothTargetWord_append params stmt pref [(π, c)] hpm.le le_rfl,
    friSmoothPreWeight_append params stmt pref [(π, c)] hpm.le le_rfl]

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

/-- Appending the final round `(πFinal, c)` to a length-`m` prefix turns
`friSmoothTranscriptSingleAccepts` into `friSmoothFinalPasses` (independent of `c`). -/
theorem friSmoothTranscriptSingleAccepts_append_iff (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (pref : List (OracleTable params.d F × FRIChal F params.d params.q))
    (hlen : pref.length = params.m) (πFinal : OracleTable params.d F)
    (c : FRIChal F params.d params.q) (s : Fin (2 ^ params.d)) :
    friSmoothTranscriptSingleAccepts params stmt (pref ++ [(πFinal, c)]) s ↔
      friSmoothFinalPasses params stmt pref πFinal s := by
  -- Characterize `prefOracle` at every round `j ≤ m` of the appended transcript.
  have hpref (j : ℕ) (hj : j ≤ params.m) :
      prefOracle (pref ++ [(πFinal, c)]) j =
        if j = params.m then πFinal else prefOracle pref j := by
    split_ifs with h
    · rw [h, ← hlen, prefOracle_append_self]
    · exact prefOracle_append_left pref [(πFinal, c)] (by omega)
  unfold friSmoothTranscriptSingleAccepts friSmoothPrefixPasses friSmoothFinalPasses
  rw [and_assoc, hpref params.m le_rfl, ite_eq_left rfl, hpref 0 (Nat.zero_le _),
    apply_ite (fun f : OracleTable params.d F => f s)]
  simp only [eq_comm (a := 0)]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k => ?_
  have hk_lt : k.val < pref.length := hlen.symm ▸ k.isLt
  simp [k.isLt, hk_lt, hpref (k.val + 1) k.isLt]

/-- On a full transcript built via `List.ofFn`, `friSmoothTranscriptSingleAccepts` agrees with
`Protocol.lean`'s `friSmoothSingleAccepts`. -/
theorem friSmoothTranscriptSingleAccepts_ofFn_iff (params : FRISmoothParams F)
    (stmt : OracleTable params.d F)
    (oracles : Fin (params.m + 1) → OracleTable params.d F)
    (chals : Fin (params.m + 1) → FRIChal F params.d params.q)
    (s : Fin (2 ^ params.d)) :
    friSmoothTranscriptSingleAccepts params stmt
        (List.ofFn fun j : Fin (params.m + 1) => (oracles j, chals j)) s ↔
      friSmoothSingleAccepts params stmt chals oracles s := by
  unfold friSmoothTranscriptSingleAccepts friSmoothPrefixPasses friSmoothSingleAccepts
  rw [and_assoc, prefOracle_ofFn _ _ (Nat.zero_lt_succ _), prefOracle_ofFn _ _ (Nat.lt_succ_self _)]
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun k => ?_
  simp only [k.isLt, true_implies]
  rw [prefOracle_ofFn _ _ (Nat.lt_succ_of_lt k.isLt),
    prefFoldScalar_ofFn _ _ (Nat.lt_succ_of_lt k.isLt),
    prefOracle_ofFn _ _ (Nat.succ_lt_succ k.isLt)]
  rfl

end SmoothAcceptancePredicates

/-! ### Smooth Fiber-Weight Bounds -/

section SmoothWeightBounds

variable {F : Type} [Field F] [DecidableEq F] (params : FRISmoothParams F)
  (stmt : OracleTable params.d F)
  (pref : List (OracleTable params.d F × FRIChal F params.d params.q))

private theorem friSmoothOracleFilterWeight_le
    (i : ℕ) (hi : i ≤ params.m) (π : OracleTable params.d F)
    (j : Fin (params.domainSize i)) :
    friSmoothOracleFilterWeight params stmt pref i hi π j ≤
      friSmoothPreWeight params stmt pref i hi j := by
  unfold friSmoothOracleFilterWeight
  split_ifs <;> omega

private theorem friSmoothNextWeight_le_of
    {i : ℕ} (hi : i < params.m) (π : OracleTable params.d F)
    (hprev : ∀ y, friSmoothPreWeight params stmt pref i hi.le y ≤ 2 ^ params.cumLog i)
    (j : Fin (params.domainSize (i + 1))) :
    friSmoothNextWeight params stmt pref i hi π j ≤ 2 ^ params.cumLog (i + 1) := by
  refine (pushWeight_le (M := 2 ^ params.cumLog i) (fun idx =>
    (friSmoothOracleFilterWeight_le params stmt pref i hi.le π _).trans (hprev _)) j).trans_eq ?_
  rw [params.cumLog_succ ⟨i, hi⟩, FRISmoothParams.arity, ← pow_add, add_comm]

private theorem sum_friSmoothNextWeight_le_prev
    {i : ℕ} (hi : i < params.m) (π : OracleTable params.d F) :
    (∑ j : Fin (params.domainSize (i + 1)), friSmoothNextWeight params stmt pref i hi π j) ≤
      ∑ y : Fin (params.domainSize i), friSmoothPreWeight params stmt pref i hi.le y := by
  rw [friSmoothNextWeight, sum_pushWeight, Equiv.sum_comp (params.fiberDomainEquiv ⟨i, hi⟩)]
  exact Finset.sum_le_sum fun y _ => friSmoothOracleFilterWeight_le params stmt pref i hi.le π y

/-- Pointwise bound on smooth pre-filter weights: `friSmoothPreWeight ... i j ≤ 2 ^ cumLog i`. -/
theorem friSmoothPreWeight_le :
    ∀ (i : ℕ) (hi : i ≤ params.m) (j : Fin (params.domainSize i)),
      friSmoothPreWeight params stmt pref i hi j ≤ 2 ^ params.cumLog i
  | 0, _, _ => by simp [friSmoothPreWeight, FRISmoothParams.cumLog]
  | i + 1, hi, j =>
    friSmoothNextWeight_le_of params stmt pref hi (prefOracle pref i)
      (friSmoothPreWeight_le i (Nat.le_of_succ_le hi)) j

/-- Pointwise bound on smooth pushed weights: `friSmoothNextWeight ... i π j ≤ 2 ^ cumLog (i + 1)`.
-/
theorem friSmoothNextWeight_le
    (i : ℕ) (hi : i < params.m) (π : OracleTable params.d F)
    (j : Fin (params.domainSize (i + 1))) :
    friSmoothNextWeight params stmt pref i hi π j ≤ 2 ^ params.cumLog (i + 1) :=
  friSmoothNextWeight_le_of params stmt pref hi π
    (friSmoothPreWeight_le params stmt pref i hi.le) j

/-- Total-weight bound on smooth pre-filter weights: `∑ j, friSmoothPreWeight ... i j ≤ 2 ^ d`. -/
theorem sum_friSmoothPreWeight_le :
    ∀ (i : ℕ) (hi : i ≤ params.m),
      (∑ j : Fin (params.domainSize i), friSmoothPreWeight params stmt pref i hi j) ≤
        2 ^ params.d
  | 0, _ => by
    simp [friSmoothPreWeight, params.domainSize_zero]
  | i + 1, hi =>
    (sum_friSmoothNextWeight_le_prev params stmt pref hi (prefOracle pref i)).trans
      (sum_friSmoothPreWeight_le i (Nat.le_of_succ_le hi))

/-- Total-weight bound on smooth pushed weights: `∑ j, friSmoothNextWeight ... i π j ≤ 2 ^ d`. -/
theorem sum_friSmoothNextWeight_le
    (i : ℕ) (hi : i < params.m) (π : OracleTable params.d F) :
    (∑ j : Fin (params.domainSize (i + 1)), friSmoothNextWeight params stmt pref i hi π j) ≤
      2 ^ params.d :=
  (sum_friSmoothNextWeight_le_prev params stmt pref hi π).trans
    (sum_friSmoothPreWeight_le params stmt pref i hi.le)

/-- Monotonicity of filtered weighted agreement for smooth FRI: replacing `friSmoothTargetWord` and
`friSmoothPreWeight` by an arbitrary prover oracle `π` and its filtered weight
`friSmoothOracleFilterWeight` cannot increase weighted agreement with any word `c`. -/
theorem sum_agree_friSmoothOracleFilterWeight_le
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

end SmoothWeightBounds

/-! ### Smooth Prefix and Final-Round Starting-Point Counting -/

section SmoothStartingPointCounting

variable {F : Type} [Field F]

/-- Exact `a`-way mod-splitting helper: for `0 < a` and `j < N`, `s % N = j` splits disjointly into
`∃ t : Fin a, s % (a * N) = j + t.val * N`. -/
private theorem mod_eq_iff_exists_fiberIdx {a N s j : ℕ} (ha : 0 < a) (hj : j < N) :
    s % N = j ↔ ∃ t : Fin a, s % (a * N) = j + t.val * N := by
  have hN : 0 < N := Nat.zero_lt_of_lt hj
  have hmod : (s % (a * N)) % N = s % N := Nat.mod_mul_left_mod s a N
  refine ⟨fun h => ⟨⟨(s % (a * N)) / N, (Nat.div_lt_iff_lt_mul hN).mpr
    (Nat.mod_lt s (Nat.mul_pos ha hN))⟩, ?_⟩, fun ⟨t, ht⟩ => ?_⟩
  · linarith [Nat.div_add_mod (s % (a * N)) N]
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
  -- Relate the local round-`k` fiber fold at `s` to `friSmoothTargetWord` at `j`.
  have hfin : friSmoothFoldedFin params kr s = j := Fin.ext hs
  have hfold :
      foldFiber (params.g ^ (2 ^ params.cumLog k)) (params.ω ^ (2 ^ params.cumLog k))
        (fun t : Fin (params.arity kr) => prefOracle pref k (friSmoothFiberIdx params kr s t))
        (friSmoothFoldedFin params kr s) (prefFoldScalar pref k) =
      friSmoothTargetWord params stmt pref (k + 1) hi j := by
    rw [hfin, friSmoothTargetWord, foldWord_apply_eq_foldFiber]
    congr 1
    funext t
    exact congrArg (prefOracle pref k)
      (Fin.ext (congrArg (· + t.val * params.domainSize (k + 1)) hs))
  have hrhs : prefOracle pref (k + 1) (friSmoothFoldedIdx params kr s) =
      restrictOracle (i := params.cumLog (k + 1)) (prefOracle pref (k + 1)) j :=
    congrArg (prefOracle pref (k + 1)) (Fin.ext hs)
  -- Split the universal quantification over `r < k + 1` into `r < k` and `r = k`.
  simp only [friSmoothPrefixPasses, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · rintro ⟨hbind, hall⟩
    have hcur := hall kr (.inr rfl)
    exact ⟨⟨hbind, fun r hr => hall r (.inl hr)⟩, by rwa [hfold, hrhs, eq_comm] at hcur⟩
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
  -- Partition the round-`(k + 1)` fiber into `arity kr` disjoint round-`k` subfibers.
  have hunion : (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
      s.val % params.domainSize (k + 1) = j.val ∧ friSmoothPrefixPasses params stmt pref k s) =
      Finset.univ.biUnion S := by
    ext s
    rw [Finset.mem_filter, Finset.mem_biUnion]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ∃ a : Fin (params.arity kr),
      s.val % params.domainSize k = j.val + a.val * params.domainSize (k + 1) ∧ _
    rw [hsplit,
      mod_eq_iff_exists_fiberIdx (lt_of_lt_of_le (by omega) (params.two_le_arity kr)) j.isLt,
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
  | 0, hi, j => by
    -- Base case (`i = 0`): the active domain is all of `Fin (2 ^ d)`, so each fiber is `{j₀}`.
    let j₀ : Fin (2 ^ params.d) := ⟨j.val, params.domainSize_zero ▸ j.isLt⟩
    have hmod (s : Fin (2 ^ params.d)) : s.val % params.domainSize 0 = j.val ↔ s = j₀ := by
      simp [params.domainSize_zero, Nat.mod_eq_of_lt s.isLt, Fin.ext_iff, j₀]
    have hset : (Finset.univ.filter fun s : Fin (2 ^ params.d) =>
        s.val % params.domainSize 0 = j.val ∧ friSmoothPrefixPasses params stmt pref 0 s) =
        if prefOracle pref 0 j₀ = stmt j₀ then {j₀} else ∅ := by
      ext s
      by_cases hok : prefOracle pref 0 j₀ = stmt j₀ <;>
        simp +contextual [hmod, friSmoothPrefixPasses, hok]
    rw [hset]
    dsimp [friSmoothOracleFilterWeight, friSmoothTargetWord, friSmoothPreWeight]
    by_cases hok : prefOracle pref 0 j₀ = stmt j₀ <;>
      simp [hok, restrictOracle, j₀]
  | k + 1, hi, j => by
    -- Inductive step: filter by round-`(k + 1)` consistency, then sum over `arity k` subfibers.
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
  -- Extend `pref` with a dummy final challenge so `card_filter_friSmoothPrefixPasses_eq` applies.
  let c₀ : FRIChal F params.d params.q := ⟨0, fun _ => ⟨0, Nat.pow_pos (by omega)⟩⟩
  let pref' := pref ++ [(πFinal, c₀)]
  have hπm : prefOracle pref' params.m = πFinal := hlen ▸ prefOracle_append_self pref πFinal c₀
  have hfw (j : Fin (params.domainSize params.m)) :
      friSmoothOracleFilterWeight params stmt pref' params.m le_rfl (prefOracle pref' params.m) j =
        friSmoothOracleFilterWeight params stmt pref params.m le_rfl πFinal j := by
    simp only [friSmoothOracleFilterWeight, pref', hπm]
    rw [friSmoothTargetWord_append params stmt pref [(πFinal, c₀)] le_rfl hlen.symm.le,
      friSmoothPreWeight_append params stmt pref [(πFinal, c₀)] le_rfl hlen.symm.le]
  -- Sum fiberwise over `friSmoothFinalFin` and bound by filtered weighted agreement.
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
  -- Each fiber where `πFinal` matches the interpolated codeword counts exact prefix passes;
  -- mismatching fibers are empty.
  split_ifs with hok
  · rw [← hfw j, ← card_filter_friSmoothPrefixPasses_eq params stmt pref' params.m le_rfl j]
    refine congrArg Finset.card (Finset.ext fun s => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← friSmoothTranscriptSingleAccepts_append_iff params stmt pref hlen πFinal c₀ s,
      friSmoothTranscriptSingleAccepts]
    refine ⟨fun ⟨⟨hp, _⟩, hfin⟩ => ⟨congrArg Fin.val hfin, hp⟩, fun ⟨hmod, hp⟩ => ?_⟩
    have hfin : friSmoothFinalFin params s = j := Fin.ext hmod
    exact ⟨⟨hp, by rwa [hfin, hidx hfin, hπm]⟩, hfin⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s hs rfl
    obtain ⟨-, -, -, heq⟩ := Finset.mem_filter.mp hs
    exact hok (by rwa [hidx rfl] at heq)

end SmoothStartingPointCounting

end Cslib.Crypto.Protocols.FRI
