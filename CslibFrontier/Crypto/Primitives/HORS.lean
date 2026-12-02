/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# HORS Few-Time Signature Subset-Resilience Core

This module formalizes the finite-type combinatorial `r`-time subset-resilience core of the HORS
("Hash to Obtain Random Subset") few-time signature construction of Leonid Reyzin and Natan Reyzin,
*Better than BiBa: Short One-time Signatures with Fast Signing and Verifying* (ACISP 2002).

In HORS with `t` secret-key components `sk : Fin t → SK`, a map `f : SK → PK`, and a `k`-index
selector `H : M → Fin k → Fin t`:
* key generation publishes `pkGen f sk i := f (sk i)`;
* signing a message `m` reveals `sign sk H m i := sk (H m i)`;
* verification checks `verify f pk H m σ := ∀ i : Fin k, f (σ i) = pk (H m i)`.

After seeing `r` prior signatures on messages `msgs : Fin r → M`, an adversary has learned only
the secret values on `revealedIndices H msgs` (of cardinality at most `r * k`). If every index
`H mStar i` of a fresh challenge `mStar` falls inside `revealedIndices H msgs`, `forgeOfSubset`
constructs a valid signature solely from the prior transcripts without reading `sk` or inverting
`f`. Conversely, when `f` (or `pkGen f sk`) is injective, any valid signature agrees entrywise
with `sk (H mStar i)` and any signature composed solely of revealed secret keys forces
`∀ i, H mStar i ∈ revealedIndices H msgs`.

## Main definitions

* `Cslib.Crypto.Primitives.HORS.pkGen`, `Cslib.Crypto.Primitives.HORS.sign`,
  `Cslib.Crypto.Primitives.HORS.verify`: HORS key derivation, signing, and decidable verification.
* `Cslib.Crypto.Primitives.HORS.revealedIndices`: set of `Fin t` positions exposed by `r` signed
  messages.
* `Cslib.Crypto.Primitives.HORS.lookupRevealed?`,
  `Cslib.Crypto.Primitives.HORS.forgeOfSubset`: computable subset-covering forgery constructed
  purely from prior message-signature pairs.

## Main results

* `Cslib.Crypto.Primitives.HORS.verify_sign`: honest HORS signatures satisfy `verify`.
* `Cslib.Crypto.Primitives.HORS.card_revealedIndices_le`: `r` signatures reveal at most `r * k`
  indices in `Fin t`.
* `Cslib.Crypto.Primitives.HORS.forgeOfSubset_isSome_iff`,
  `Cslib.Crypto.Primitives.HORS.verify_forgeOfSubset`: `forgeOfSubset` succeeds and verifies
  whenever every target index is covered by prior signatures.
* `Cslib.Crypto.Primitives.HORS.eq_sign_of_verify_of_injective`,
  `Cslib.Crypto.Primitives.HORS.subset_of_verify_of_injective_pk`: for injective `f` (respectively
  `pkGen f sk`), valid signatures must equal `sign sk H m` and any revealed-key signature requires
  target-index coverage.
* `Cslib.Crypto.Primitives.HORS.uniformTuple_subset_eq`,
  `Cslib.Crypto.Primitives.HORS.uniformTuple_subset_revealedIndices_le`: exact `(|R| / t) ^ k`
  and `((r * k) / t) ^ k` subset-covering probability laws under uniform `k`-tuple sampling with
  replacement.
* `Cslib.Crypto.Primitives.HORS.uniformPowerset_subset_eq`,
  `Cslib.Crypto.Primitives.HORS.uniformPowerset_subset_eq_zero`,
  `Cslib.Crypto.Primitives.HORS.uniformPowerset_subset_revealedIndices_le`: exact
  `Nat.choose |R| k / Nat.choose t k` law (and `0` when `|R| < k`) under distinct `k`-subset
  sampling without replacement.
* `Cslib.Crypto.Primitives.HORS.choose_mul_pow_le_pow_mul_choose`,
  `Cslib.Crypto.Primitives.HORS.div_choose_le_div_pow`: without-replacement sampling strictly
  dominates with-replacement sampling for `s ≤ t` (`k ≤ t`).

## Scope

* This module formalizes the finite combinatorial `r`-time subset-resilience core and exact `PMF`
  covering laws of HORS (Reyzin and Reyzin, ACISP 2002) rather than computational reductions.
* Computational one-wayness of `f` (hardness of inverting `f` on unrevealed indices), PPT word
  encodings or random-oracle hashing for `H`, and adaptive chosen-message subset-resilience games
  are out of scope. Probability bounds quantify the event that a uniformly chosen target index
  tuple (`Fin k → Fin t`) or distinct `k`-subset (`Finset.powersetCard k Finset.univ`) lands inside
  a fixed set `R` of at most `r * k` revealed indices. (For a deterministic containment-free
  one-time subset word encoding, see `Cslib.Crypto.OneTimeSignature.horsSet`.)
-/

public section

namespace Cslib.Crypto.Primitives.HORS

open Cslib.Probability
open scoped ENNReal

section Scheme

/-- Derive the HORS public key `pkGen f sk i = f (sk i)` from secret key slots `sk : Fin t → SK`
and map `f : SK → PK`. -/
@[expose] def pkGen {t : ℕ} {SK PK : Type*} (f : SK → PK) (sk : Fin t → SK) : Fin t → PK :=
  fun i => f (sk i)

/-- Sign message `m` by revealing the `k` secret key components `sk (H m i)`. -/
@[expose] def sign {t k : ℕ} {M SK : Type*} (sk : Fin t → SK) (H : M → Fin k → Fin t) (m : M) :
    Fin k → SK :=
  fun i => sk (H m i)

/-- Verify a candidate HORS signature `σ` for message `m` under public key `pk`. -/
@[expose] def verify {t k : ℕ} {M SK PK : Type*} (f : SK → PK) (pk : Fin t → PK)
    (H : M → Fin k → Fin t) (m : M) (σ : Fin k → SK) : Prop :=
  ∀ i : Fin k, f (σ i) = pk (H m i)

/-- Decidable instance for HORS verification when `PK` has decidable equality. -/
instance {t k : ℕ} {M SK PK : Type*} [DecidableEq PK] (f : SK → PK) (pk : Fin t → PK)
    (H : M → Fin k → Fin t) (m : M) (σ : Fin k → SK) :
    Decidable (verify f pk H m σ) :=
  inferInstanceAs (Decidable (∀ i : Fin k, f (σ i) = pk (H m i)))

/-- Completeness: every honest HORS signature `sign sk H m` passes `verify` against `pkGen f sk`. -/
theorem verify_sign {t k : ℕ} {M SK PK : Type*} (f : SK → PK) (sk : Fin t → SK)
    (H : M → Fin k → Fin t) (m : M) :
    verify f (pkGen f sk) H m (sign sk H m) :=
  fun _ => rfl

/-- Indices in `Fin t` revealed by signing the `r` prior messages `msgs : Fin r → M`. -/
@[expose] def revealedIndices {r t k : ℕ} {M : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) : Finset (Fin t) :=
  Finset.univ.biUnion fun j : Fin r => Finset.univ.image (H (msgs j))

/-- An index belongs to `revealedIndices H msgs` iff it appears as `H (msgs j) l` for some
`(j, l)`. -/
@[simp]
theorem mem_revealedIndices_iff {r t k : ℕ} {M : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (idx : Fin t) :
    idx ∈ revealedIndices H msgs ↔ ∃ j : Fin r, ∃ l : Fin k, H (msgs j) l = idx := by
  simp [revealedIndices]

/-- Signing `r` messages reveals at most `r * k` distinct secret-key indices in `Fin t`. -/
theorem card_revealedIndices_le {r t k : ℕ} {M : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) :
    (revealedIndices H msgs).card ≤ r * k := by
  calc
    (revealedIndices H msgs).card
      ≤ ∑ j : Fin r, (Finset.univ.image (H (msgs j))).card := Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin r, k := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          (Finset.univ.image (H (msgs j))).card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_image_le
          _ = k := Fintype.card_fin k
    _ = r * k := by simp

/-- Look up a prior `(j, l)` entry matching `idx : Fin t` in message-signature pairs `(msgs, sigs)`
and return `sigs j l`. -/
@[expose] def lookupRevealed? {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) : Option SK :=
  (List.finRange r).findSome? fun j =>
    (List.finRange k).findSome? fun l =>
      if H (msgs j) l = idx then some (sigs j l) else none

private theorem lookupRevealed?_eq_none_iff {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) :
    lookupRevealed? H msgs sigs idx = none ↔ idx ∉ revealedIndices H msgs := by
  unfold lookupRevealed?
  simp only [List.findSome?_eq_none_iff, List.mem_finRange, true_implies,
    mem_revealedIndices_iff, not_exists]
  constructor
  · intro h j l hjl
    have hnone := h j l
    simp only [hjl, ↓reduceIte, reduceCtorEq] at hnone
  · intro h j l
    simp only [h j l, ↓reduceIte]

private theorem lookupRevealed?_eq_some_spec {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) {s : SK}
    (hs : lookupRevealed? H msgs sigs idx = some s) :
    ∃ j : Fin r, ∃ l : Fin k, H (msgs j) l = idx ∧ sigs j l = s := by
  unfold lookupRevealed? at hs
  rw [List.findSome?_eq_some_iff] at hs
  obtain ⟨_, j, _, _, hjl, _⟩ := hs
  rw [List.findSome?_eq_some_iff] at hjl
  obtain ⟨_, l, _, _, heq, _⟩ := hjl
  by_cases hmatch : H (msgs j) l = idx
  · simp only [hmatch, ↓reduceIte, Option.some.injEq] at heq
    exact ⟨j, l, hmatch, heq⟩
  · simp only [hmatch, ↓reduceIte, reduceCtorEq] at heq

/-- Explicitly forge a candidate signature for `mStar` using only the revealed message-signature
transcripts `(msgs, sigs)`, returning `none` if any coordinate `H mStar i` is unrevealed. -/
@[expose] def forgeOfSubset {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (mStar : M) : Option (Fin k → SK) :=
  if h : ∀ i : Fin k, (lookupRevealed? H msgs sigs (H mStar i)).isSome then
    some fun i => (lookupRevealed? H msgs sigs (H mStar i)).get (h i)
  else
    none

/-- `forgeOfSubset` returns `some` iff every target coordinate `H mStar i` lies in
`revealedIndices H msgs`. -/
theorem forgeOfSubset_isSome_iff {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (mStar : M) :
    (forgeOfSubset H msgs sigs mStar).isSome ↔ ∀ i : Fin k, H mStar i ∈ revealedIndices H msgs := by
  unfold forgeOfSubset
  split_ifs with h
  · simp only [Option.isSome_some, true_iff]
    intro i
    by_contra hnot
    have hnone := (lookupRevealed?_eq_none_iff H msgs sigs (H mStar i)).mpr hnot
    have his : (lookupRevealed? H msgs sigs (H mStar i)).isSome = true := h i
    rw [hnone] at his
    contradiction
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hcov
    apply h
    intro i
    exact Option.isSome_iff_ne_none.mpr
      (mt (lookupRevealed?_eq_none_iff H msgs sigs (H mStar i)).mp (not_not.mpr (hcov i)))

/-- Whenever every coordinate `H mStar i` is covered by `revealedIndices H msgs` and all prior
signatures `sigs j` verify under `(f, pk)`, `forgeOfSubset` constructs a verifying signature
without reading `sk` or inverting `f`. -/
theorem verify_forgeOfSubset {r t k : ℕ} {M SK PK : Type*} {f : SK → PK} {pk : Fin t → PK}
    {H : M → Fin k → Fin t} {msgs : Fin r → M} {sigs : Fin r → Fin k → SK} {mStar : M}
    (hsigs : ∀ j : Fin r, verify f pk H (msgs j) (sigs j))
    (hcov : ∀ i : Fin k, H mStar i ∈ revealedIndices H msgs) :
    ∃ σ : Fin k → SK, forgeOfSubset H msgs sigs mStar = some σ ∧ verify f pk H mStar σ := by
  have his : (forgeOfSubset H msgs sigs mStar).isSome :=
    (forgeOfSubset_isSome_iff H msgs sigs mStar).mpr hcov
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp his
  refine ⟨σ, hσ, ?_⟩
  unfold forgeOfSubset at hσ
  split_ifs at hσ with h
  injection hσ with hσeq
  intro i
  rw [← hσeq]
  dsimp only
  have hget := Option.some_get (h i)
  obtain ⟨j, l, hmatch, heq⟩ :=
    lookupRevealed?_eq_some_spec H msgs sigs (H mStar i) hget.symm
  rw [← heq, hsigs j l, hmatch]

/-- When `f` is injective, any signature accepted against `pkGen f sk` must agree entrywise with
the honest signature `sign sk H m`. -/
theorem eq_sign_of_verify_of_injective {t k : ℕ} {M SK PK : Type*} {f : SK → PK}
    (hf : Function.Injective f) {sk : Fin t → SK} {H : M → Fin k → Fin t} {m : M}
    {σ : Fin k → SK} (hver : verify f (pkGen f sk) H m σ) :
    ∀ i : Fin k, σ i = sk (H m i) :=
  fun i => hf (hver i)

/-- Converse for subset-covering attacks: when `pkGen f sk` is injective, any valid signature
whose components all come from `{sk idx | idx ∈ R}` requires `∀ i, H m i ∈ R`. -/
theorem subset_of_verify_of_injective_pk {t k : ℕ} {M SK PK : Type*} {f : SK → PK}
    {sk : Fin t → SK} (hpk : Function.Injective (pkGen f sk)) {H : M → Fin k → Fin t}
    {m : M} {σ : Fin k → SK} {R : Finset (Fin t)}
    (hver : verify f (pkGen f sk) H m σ) (hrev : ∀ i : Fin k, ∃ idx ∈ R, σ i = sk idx) :
    ∀ i : Fin k, H m i ∈ R := by
  intro i
  obtain ⟨idx, hidxR, hσ⟩ := hrev i
  have hfeq : pkGen f sk idx = pkGen f sk (H m i) := by
    calc
      pkGen f sk idx = f (sk idx) := rfl
      _ = f (σ i) := by rw [hσ]
      _ = pkGen f sk (H m i) := hver i
  exact (hpk hfeq) ▸ hidxR

end Scheme

section Probability

/-- **With-replacement `k`-tuple subset-covering law**: for a uniform index tuple
`h : Fin k → Fin t` (`NeZero t`) and fixed revealed set `R : Finset (Fin t)`, the probability that
every coordinate of `h` lies in `R` equals `(|R| / t) ^ k`. -/
theorem uniformTuple_subset_eq {t k : ℕ} [NeZero t] (R : Finset (Fin t)) :
    (PMF.uniformOfFintype (Fin k → Fin t)).toOuterMeasure {h | ∀ i : Fin k, h i ∈ R} =
      ((R.card : ℝ≥0∞) / (t : ℝ≥0∞)) ^ k := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hfilter :
      Finset.univ.filter (· ∈ {h : Fin k → Fin t | ∀ i : Fin k, h i ∈ R}) =
        Fintype.piFinset fun _ : Fin k => R := by
    ext h
    simp [Fintype.mem_piFinset]
  rw [hfilter, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  rw [Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- **With-replacement `r`-time union bound**: for `r` prior messages `msgs`, a uniform target tuple
`h : Fin k → Fin t` (`NeZero t`) lands inside `revealedIndices H msgs` with probability at most
`((r * k) / t) ^ k`. -/
theorem uniformTuple_subset_revealedIndices_le {r t k : ℕ} [NeZero t] {M : Type*}
    (H : M → Fin k → Fin t) (msgs : Fin r → M) :
    (PMF.uniformOfFintype (Fin k → Fin t)).toOuterMeasure
        {h | ∀ i : Fin k, h i ∈ revealedIndices H msgs} ≤
      (((r * k : ℕ) : ℝ≥0∞) / (t : ℝ≥0∞)) ^ k := by
  rw [uniformTuple_subset_eq]
  have hle : ((revealedIndices H msgs).card : ℝ≥0∞) ≤ ((r * k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_revealedIndices_le H msgs
  gcongr

/-- **Without-replacement `k`-subset covering law**: for `k ≤ t` and a uniform `k`-subset `S` of
`Fin t` (`Finset.powersetCard k Finset.univ`), the probability that `S ⊆ R` equals
`Nat.choose R.card k / Nat.choose t k`. -/
theorem uniformPowerset_subset_eq {t k : ℕ} (hk : k ≤ t) (R : Finset (Fin t)) :
    (PMF.uniformOfFinset ((Finset.univ : Finset (Fin t)).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ] using hk))).toOuterMeasure
        {S : Finset (Fin t) | S ⊆ R} =
      (Nat.choose R.card k : ℝ≥0∞) / (Nat.choose t k : ℝ≥0∞) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset]
  have hfilter :
      ((Finset.univ : Finset (Fin t)).powersetCard k).filter
          (· ∈ {S : Finset (Fin t) | S ⊆ R}) =
        R.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    exact and_comm
  rw [hfilter, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, div_eq_mul_inv]

/-- When fewer than `k` indices are revealed (`R.card < k`), a uniform `k`-subset of `Fin t`
cannot be covered by `R` (probability `0`). -/
theorem uniformPowerset_subset_eq_zero {t k : ℕ} (hk : k ≤ t) {R : Finset (Fin t)}
    (hR : R.card < k) :
    (PMF.uniformOfFinset ((Finset.univ : Finset (Fin t)).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ] using hk))).toOuterMeasure
        {S : Finset (Fin t) | S ⊆ R} = 0 := by
  rw [uniformPowerset_subset_eq hk R, Nat.choose_eq_zero_of_lt hR, Nat.cast_zero, ENNReal.zero_div]

/-- **Without-replacement `r`-time union bound**: for `k ≤ t` and `r` prior messages `msgs`, a
uniform distinct `k`-subset of `Fin t` is covered by `revealedIndices H msgs` with probability at
most `Nat.choose (r * k) k / Nat.choose t k`. -/
theorem uniformPowerset_subset_revealedIndices_le {r t k : ℕ} (hk : k ≤ t) {M : Type*}
    (H : M → Fin k → Fin t) (msgs : Fin r → M) :
    (PMF.uniformOfFinset ((Finset.univ : Finset (Fin t)).powersetCard k)
        (Finset.powersetCard_nonempty.mpr (by simpa [Finset.card_univ] using hk))).toOuterMeasure
        {S : Finset (Fin t) | S ⊆ revealedIndices H msgs} ≤
      (Nat.choose (r * k) k : ℝ≥0∞) / (Nat.choose t k : ℝ≥0∞) := by
  rw [uniformPowerset_subset_eq hk]
  have hle : (Nat.choose (revealedIndices H msgs).card k : ℝ≥0∞) ≤
      (Nat.choose (r * k) k : ℝ≥0∞) := by
    exact_mod_cast Nat.choose_le_choose k (card_revealedIndices_le H msgs)
  gcongr

/-- Combinatorial monotonicity comparing sampling without replacement (`Nat.choose`) against
sampling with replacement (`^ k`) in cross-multiplied natural-number form: for `s ≤ t`,
`Nat.choose s k * t ^ k ≤ s ^ k * Nat.choose t k`. -/
theorem choose_mul_pow_le_pow_mul_choose {s t k : ℕ} (hst : s ≤ t) :
    Nat.choose s k * t ^ k ≤ s ^ k * Nat.choose t k := by
  induction k with
  | zero => simp
  | succ k ih =>
      by_cases hsk : s < k + 1
      · simp [Nat.choose_eq_zero_of_lt hsk]
      · have hks : k ≤ s := by omega
        have hkt : k ≤ t := hks.trans hst
        have hsub : (s - k) * t ≤ s * (t - k) := by
          have hs : s - k + k = s := Nat.sub_add_cancel hks
          have ht : t - k + k = t := Nat.sub_add_cancel hkt
          calc
            (s - k) * t = (s - k) * (t - k + k) := by rw [ht]
            _ = (s - k) * (t - k) + (s - k) * k := by ring
            _ ≤ (s - k) * (t - k) + (t - k) * k := by
                have hdif : s - k ≤ t - k := Nat.sub_le_sub_right hst k
                gcongr
            _ = (s - k + k) * (t - k) := by ring
            _ = s * (t - k) := by rw [hs]
        have hstep :
            Nat.choose s (k + 1) * t ^ (k + 1) * (k + 1) ≤
              s ^ (k + 1) * Nat.choose t (k + 1) * (k + 1) := by
          calc
            Nat.choose s (k + 1) * t ^ (k + 1) * (k + 1)
              = (Nat.choose s (k + 1) * (k + 1)) * (t ^ k * t) := by ring
            _ = (Nat.choose s k * (s - k)) * (t ^ k * t) := by
                rw [Nat.choose_succ_right_eq s k]
            _ = (Nat.choose s k * t ^ k) * ((s - k) * t) := by ring
            _ ≤ (s ^ k * Nat.choose t k) * (s * (t - k)) := Nat.mul_le_mul ih hsub
            _ = (s ^ k * s) * (Nat.choose t k * (t - k)) := by ring
            _ = (s ^ k * s) * (Nat.choose t (k + 1) * (k + 1)) := by
                rw [← Nat.choose_succ_right_eq t k]
            _ = s ^ (k + 1) * Nat.choose t (k + 1) * (k + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)

/-- Distinct `k`-subset sampling without replacement gives covering probability at most that of
with-replacement `k`-tuple sampling for all `s ≤ t` and `k ≤ t`. -/
theorem div_choose_le_div_pow {s t k : ℕ} (hst : s ≤ t) (hk : k ≤ t) :
    (Nat.choose s k : ℝ≥0∞) / (Nat.choose t k : ℝ≥0∞) ≤
      ((s : ℝ≥0∞) / (t : ℝ≥0∞)) ^ k := by
  cases k with
  | zero => simp
  | succ k =>
      have ht0 : t ≠ 0 := by omega
      have hc0 : (Nat.choose t (k + 1) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
      have hctop : (Nat.choose t (k + 1) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have htp0 : (t ^ (k + 1) : ℝ≥0∞) ≠ 0 := by
        rw [← Nat.cast_pow]
        exact Nat.cast_ne_zero.mpr (pow_ne_zero (k + 1) ht0)
      have htptop : (t ^ (k + 1) : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
      rw [div_eq_mul_inv (s : ℝ≥0∞) (t : ℝ≥0∞), mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv]
      rw [ENNReal.div_le_iff hc0 hctop]
      have hmul :
          ((s : ℝ≥0∞) ^ (k + 1) / (t : ℝ≥0∞) ^ (k + 1)) * (Nat.choose t (k + 1) : ℝ≥0∞) =
            ((s : ℝ≥0∞) ^ (k + 1) * (Nat.choose t (k + 1) : ℝ≥0∞)) /
              (t : ℝ≥0∞) ^ (k + 1) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [hmul, ENNReal.le_div_iff_mul_le (Or.inl htp0) (Or.inl htptop)]
      exact_mod_cast choose_mul_pow_le_pow_mul_choose hst (k := k + 1)

end Probability

end Cslib.Crypto.Primitives.HORS
