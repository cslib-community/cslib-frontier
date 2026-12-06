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
import CslibFrontier.Probability.Product.Event

/-!
# HORS Few-Time Signature Subset-Resilience Core

This module formalizes the finite-type combinatorial subset-resilience core and exact `PMF`
covering laws of the HORS ("Hash to Obtain Random Subset") few-time signature construction of
Leonid Reyzin and Natan Reyzin, *Better than BiBa: Short One-time Signatures with Fast Signing and
Verifying* (ACISP 2002).

In HORS with `t` secret-key components `sk : Fin t → SK`, a map `f : SK → PK`, and a `k`-index
selector `H : M → Fin k → Fin t`:
* key generation publishes `pkGen f sk i := f (sk i)`;
* signing a message `m` reveals `sign sk H m i := sk (H m i)`;
* verification checks `verify f pk H m σ := ∀ i : Fin k, f (σ i) = pk (H m i)`.

After seeing `r` prior signatures on messages `msgs : Fin r → M`, an adversary has learned only
the secret values on `revealedIndices H msgs` (of cardinality at most `r * k`). If every index
`H mStar i` of a fresh challenge `mStar` falls inside `revealedIndices H msgs`, `forgeOfSubset`
constructs a valid signature solely from the prior transcripts without reading `sk` or inverting
`f`. Conversely, when `pkGen f sk` is injective, any valid signature composed solely of revealed
secret keys forces `∀ i, H mStar i ∈ revealedIndices H msgs`.

## Main definitions

* `Cslib.Crypto.HORS.pkGen`, `Cslib.Crypto.HORS.sign`, `Cslib.Crypto.HORS.verify`: HORS key
  derivation, signing, and decidable verification.
* `Cslib.Crypto.HORS.revealedIndices`: set of `Fin t` positions exposed by `r` signed messages.
* `Cslib.Crypto.HORS.forgeOfSubset`: computable subset-covering forgery constructed purely from
  prior message-signature pairs.

## Main results

* `Cslib.Crypto.HORS.card_revealedIndices_le`: `r` signatures reveal at most `r * k` indices in
  `Fin t`.
* `Cslib.Crypto.HORS.forgeOfSubset_isSome_iff`, `Cslib.Crypto.HORS.verify_forgeOfSubset`:
  `forgeOfSubset` succeeds and verifies whenever every target index is covered by prior
  signatures.
* `Cslib.Crypto.HORS.subset_of_verify_of_injective_pk`: for injective `pkGen f sk`, any
  revealed-key signature requires target-index coverage.
* `Cslib.Crypto.HORS.uniformTuple_subset_revealedIndices_le`: bound `((r * k) / t) ^ k` on the
  probability that a single fresh uniform `k`-tuple draw (`Fin k → Fin t`) hits the fixed revealed
  set `revealedIndices H msgs`.
* `Cslib.Crypto.HORS.uniformPowerset_subset_revealedIndices_le`: bound
  `Nat.choose (r * k) k / Nat.choose t k` on the probability that a single fresh uniform distinct
  `k`-subset draw (`Finset.powersetCard k Finset.univ`) lands inside the fixed revealed set
  `revealedIndices H msgs`.

## Scope

* This module formalizes the standalone finite combinatorial subset-resilience core and exact `PMF`
  covering laws of HORS (Reyzin and Reyzin, ACISP 2002) rather than computational reductions.
* One-wayness of `f` (hardness of inverting `f` on unrevealed indices), PPT word encodings or
  random-oracle hashing for `H`, adaptive chosen-message subset-resilience games, and
  `Signature.Scheme` wiring are out of scope. The probability bounds quantify only the event that a
  single fresh uniform draw (`Fin k → Fin t` with replacement, or `Finset.powersetCard k
  Finset.univ` without replacement) lands inside the fixed revealed set `revealedIndices H msgs`
  (of size `≤ r * k` by `card_revealedIndices_le`), not a union bound over `q` oracle or forgery
  queries. (For a deterministic containment-free one-time subset word encoding, see
  `Cslib.Crypto.OneTimeSignature.horsSet`.)
-/

public section

namespace Cslib.Crypto.HORS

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
@[simp]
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

private theorem findRevealed_eq_none_iff {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) :
    ((List.finRange r).findSome? fun j =>
      (List.finRange k).findSome? fun l =>
        if H (msgs j) l = idx then some (sigs j l) else none) = none ↔
      idx ∉ revealedIndices H msgs := by
  simp only [List.findSome?_eq_none_iff, List.mem_finRange, true_implies,
    mem_revealedIndices_iff, not_exists]
  constructor
  · intro h j l hjl
    have hnone := h j l
    simp only [hjl, ↓reduceIte, reduceCtorEq] at hnone
  · intro h j l
    simp only [h j l, ↓reduceIte]

private theorem findRevealed_isSome_iff {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) :
    ((List.finRange r).findSome? fun j =>
      (List.finRange k).findSome? fun l =>
        if H (msgs j) l = idx then some (sigs j l) else none).isSome = true ↔
      idx ∈ revealedIndices H msgs :=
  (Option.isSome_iff_ne_none.trans
    (not_congr (findRevealed_eq_none_iff H msgs sigs idx))).trans not_not

private theorem findRevealed_eq_some_spec {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (idx : Fin t) {s : SK}
    (hs : ((List.finRange r).findSome? fun j =>
      (List.finRange k).findSome? fun l =>
        if H (msgs j) l = idx then some (sigs j l) else none) = some s) :
    ∃ j : Fin r, ∃ l : Fin k, H (msgs j) l = idx ∧ sigs j l = s := by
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
  if h : ∀ i : Fin k,
      ((List.finRange r).findSome? fun j =>
        (List.finRange k).findSome? fun l =>
          if H (msgs j) l = H mStar i then some (sigs j l) else none).isSome then
    some fun i =>
      ((List.finRange r).findSome? fun j =>
        (List.finRange k).findSome? fun l =>
          if H (msgs j) l = H mStar i then some (sigs j l) else none).get (h i)
  else
    none

/-- `forgeOfSubset` returns `some` iff every target coordinate `H mStar i` lies in
`revealedIndices H msgs`. -/
theorem forgeOfSubset_isSome_iff {r t k : ℕ} {M SK : Type*} (H : M → Fin k → Fin t)
    (msgs : Fin r → M) (sigs : Fin r → Fin k → SK) (mStar : M) :
    (forgeOfSubset H msgs sigs mStar).isSome ↔ ∀ i : Fin k, H mStar i ∈ revealedIndices H msgs := by
  unfold forgeOfSubset
  split_ifs with h <;> simpa [findRevealed_isSome_iff] using h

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
    findRevealed_eq_some_spec H msgs sigs (H mStar i) hget.symm
  rw [← heq, hsigs j l, hmatch]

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

private theorem uniformTuple_subset_eq {t k : ℕ} [NeZero t] (R : Finset (Fin t)) :
    (PMF.uniformOfFintype (Fin k → Fin t)).toOuterMeasure {h | ∀ i : Fin k, h i ∈ R} =
      ((R.card : ℝ≥0∞) / (t : ℝ≥0∞)) ^ k := by
  classical
  rw [← Cslib.Probability.PMF.pi_uniformOfFintype,
    show {h : Fin k → Fin t | ∀ i, h i ∈ R} =
      {u : Fin k → Fin t | ∀ i, u i ∈ (R : Set (Fin t))} from rfl,
    Cslib.Probability.PMF.toOuterMeasure_pi_forall,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
  simp [div_eq_mul_inv]

/-- **With-replacement fixed-revealed-set bound**: for `r` prior messages `msgs`, a single fresh
uniform target tuple `h : Fin k → Fin t` (`NeZero t`) lands inside the fixed revealed set
`revealedIndices H msgs` with probability at most `((r * k) / t) ^ k`. -/
theorem uniformTuple_subset_revealedIndices_le {r t k : ℕ} [NeZero t] {M : Type*}
    (H : M → Fin k → Fin t) (msgs : Fin r → M) :
    (PMF.uniformOfFintype (Fin k → Fin t)).toOuterMeasure
        {h | ∀ i : Fin k, h i ∈ revealedIndices H msgs} ≤
      (((r * k : ℕ) : ℝ≥0∞) / (t : ℝ≥0∞)) ^ k := by
  rw [uniformTuple_subset_eq]
  have hle : ((revealedIndices H msgs).card : ℝ≥0∞) ≤ ((r * k : ℕ) : ℝ≥0∞) := by
    exact_mod_cast card_revealedIndices_le H msgs
  gcongr

private theorem uniformPowerset_subset_eq {t k : ℕ} (hk : k ≤ t) (R : Finset (Fin t)) :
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

/-- **Without-replacement fixed-revealed-set bound**: for `k ≤ t` and `r` prior messages `msgs`, a
single fresh uniform distinct `k`-subset of `Fin t` lands inside the fixed revealed set
`revealedIndices H msgs` with probability at most `Nat.choose (r * k) k / Nat.choose t k`. -/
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

end Probability

end Cslib.Crypto.HORS
