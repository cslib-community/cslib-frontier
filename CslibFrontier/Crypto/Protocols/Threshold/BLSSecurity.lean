/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Crypto.Computational.Pairing.BLS
public import CslibFrontier.Crypto.Protocols.Threshold.BLS
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.Interpolation
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Protocols.Threshold.DKG
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic Static-Corruption Threshold BLS EUF-CMA Security from Co-CDH

This module provides a computable, uniform strict oracle-PPT word-level reduction
(`threshToSingleBLSWordForger`, certified by `isOraclePPT_threshToSingleBLSWordForger`) and an
asymptotic static-corruption unforgeability step (`CoCDH.staticThreshBLSEUFCMA`) for threshold BLS
signatures in the random-oracle model under `PrimeOrderGroupFamily.CoCDH`, reusing
`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` (`Pairing.BLSSecurity`) and
`PrimeOrderGroupFamily.lagrangeWeightNat` (`DiscreteLog.Interpolation`) with zero new hardness
assumptions.

## Scope and remaining gaps vs. full Theorems 22.4–22.5 (tracked under #5684 and #5293)

This is a **static-corruption, trusted-dealer, per-message-freshness asymptotic step**, not full
[BonehShoup2023], Theorems 22.4–22.5 (no `CslibFrontierResults/` registration is claimed here):

* **Trusted Feldman dealing:** `wordThreshBLSEufCmaGame` samples the master secret `α` and the
  `threshold n` Shamir tail coefficients directly via `sampleExp` rather than running a distributed
  key-generation protocol (`Threshold.DKG`).
* **Deterministic schedule:** `(description n, numParties n, threshold n, corrupt n)` is fixed as a
  polynomial-time schedule `ThreshBLSSchedule P` (inheriting deterministic `description n` from
  `CoCDH.eufCma_blsNativeROMScheme`), rather than adversary-selected `(N, t)` or randomized group
  generation.
* **Per-message freshness:** partial-signing queries `(i, m)` with `i ∉ corrupt n` log `m` as
  signed, and a forgery `(m*, σ*)` must satisfy `!signed.contains m*` (standard EUF-CMA freshness,
  not Attack Game 22.9's threshold-quota freshness).

## Proof structure

1. **Polynomial-time Lagrange interpolation (`lagrangeBasisCoeffsNat`, `simCommitWords`,
   `simPartialSigWord`):** computes both the Feldman monomial-commitment interpolation coefficients
   and partial-signature interpolation weights modulo `q = P.G₀.order d` in polynomial time using
   pure `ℕ` modular arithmetic and `PrimeOrderGroupFamily.extractNat` / `lagrangeWeightNat`,
   reducing each simulated commitment and partial signature to two scalar multiplications and one
   group addition.
2. **Uniform strict oracle-PPT reduction (`threshToSingleBLSWordForger`,
   `isOraclePPT_threshToSingleBLSWordForger`):** extends `cfg.corrupt n` computably to `t` parties
   (`extendCorruptList`), samples `t` shares via `OracleComp.replicate t (P.G₀.sampleExp n d)`,
   interpolates the `t + 1` Feldman commitment words from the single-signer BLS challenge `pk`, and
   runs the threshold forger via stateless open oracle substitution
   (`IsOraclePPTOn.isOraclePPTOn_simulate`).
3. **Concrete game-hop bound and asymptotic security
   (`succProbability_wordThreshBLSEufCmaGame_le_bls`, `CoCDH.staticThreshBLSEUFCMA`):** replacing
   the `t` `sampleExp` tail draws and `t` `sampleExp` simulated share draws by exact uniform draws
   via `advantage_bind_iid_sampleExp_le` incurs total statistical distance at most
   `(2 * cfg.threshold n) / 2 ^ n`, while the exact-uniform middle games coincide by
   `Shamir.uniformOfFintype_map_restrict_share`. Applying
   `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme` yields `StaticThreshBLSEUFCMA`.
4. **Exact law bridge to typed `threshToSingleBLSForger` (`savedCoinThreshForger`,
   `runWith_threshToSingleBLSWordForger_eq_typed`):** equates the native single-signer BLS execution
   of `threshToSingleBLSWordForger` at every secret key `α` with the typed reduction
   `threshToSingleBLSForger` instantiated at the `sampleExp` share law and `savedCoinThreshForger`.

## Main definitions

* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSSchedule`,
  `Cslib.Crypto.Protocols.Threshold.BLS.canonShamirParams`,
  `Cslib.Crypto.Protocols.Threshold.BLS.extendCorruptList`: deterministic polynomial-time parameter
  schedule, canonical `Fin N` Shamir parameters, and computable coalition extension.
* `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSPublicInput`,
  `Cslib.Crypto.Protocols.Threshold.BLS.encThreshBLSPublicInput`,
  `Cslib.Crypto.Protocols.Threshold.BLS.ThreshBLSOracleOp`,
  `Cslib.Crypto.Protocols.Threshold.BLS.WordThreshBLSForger`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSOracle`,
  `Cslib.Crypto.Protocols.Threshold.BLS.wordThreshBLSEufCmaGame`,
  `Cslib.Crypto.Protocols.Threshold.BLS.StaticThreshBLSEUFCMA`: word-level static-corruption
  threshold BLS EUF-CMA game and asymptotic security predicate.
* `Cslib.Crypto.Protocols.Threshold.BLS.threshToSingleBLSWordForger`: explicit uniform strict
  oracle-PPT reduction from static-corruption threshold BLS to single-signer native BLS.
* `Cslib.Crypto.Protocols.Threshold.BLS.savedCoinThreshForger`: explicit-coin typed adapter for
  machine-realized threshold BLS forgers.

## Main results

* `Cslib.Crypto.Protocols.Threshold.BLS.isOraclePPT_threshToSingleBLSWordForger`: uniform strict
  oracle-PPT certificate for `threshToSingleBLSWordForger`.
* `Cslib.Crypto.Protocols.Threshold.BLS.succProbability_wordThreshBLSEufCmaGame_le_bls`:
  concrete bound `Succ_thresh ≤ Succ_BLS + (2 * threshold n) / 2 ^ n`.
* `Cslib.Crypto.Protocols.Threshold.BLS.CoCDH.staticThreshBLSEUFCMA`: asymptotic static-corruption
  trusted-dealer threshold BLS EUF-CMA security from `PrimeOrderGroupFamily.CoCDH`.
* `Cslib.Crypto.Protocols.Threshold.BLS.runWith_threshToSingleBLSWordForger_eq_typed`: exact
  per-key `PMF` law equality linking `threshToSingleBLSWordForger` to `threshToSingleBLSForger`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 15.5.1 (pp. 627–629, single-signer BLS), Section 22.1.1 (pp. 928–929, Lemma 22.1 /
  Corollary 22.2), and Section 22.2 (pp. 937–938, threshold BLS).
* A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003 (historical provenance; proceedings pages
  not directly verified).
-/

public section

namespace Cslib.Crypto.Protocols.Threshold.BLS

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.Protocols.SecretSharing
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Parameter schedule, canonical Shamir parameters, and coalition extension -/

/-- Deterministic polynomial-time parameter schedule for static-corruption threshold BLS:
group descriptions `description n`, party counts `numParties n`, Shamir thresholds `threshold n`,
and duplicate-free static corrupt coalitions `corrupt n` (`|corrupt n| ≤ threshold n < numParties n
< P.G₀.order (description n)`). Party counts and thresholds are unary polynomial-time computable
(`encUnary`) so the reduction can iterate over `t` shares and `N` parties in polynomial time. -/
structure ThreshBLSSchedule (P : PairingGroupFamily) where
  /-- Pairing group description at security parameter `n`. -/
  description : ℕ → P.G₀.Desc
  /-- Total number of parties `N` at security parameter `n`. -/
  numParties : ℕ → ℕ
  /-- Shamir polynomial degree `t` (authorized coalitions have size `≥ t + 1`). -/
  threshold : ℕ → ℕ
  /-- Duplicate-free list of statically corrupted party indices `< numParties n`. -/
  corrupt : ℕ → List ℕ
  /-- The threshold is strictly less than the number of parties. -/
  threshold_lt_numParties : ∀ n, threshold n < numParties n
  /-- The party count is strictly below the prime group order so `1, …, N` are distinct nonzero
  elements of `ZMod q`. -/
  numParties_lt_order : ∀ n, numParties n < P.G₀.order (description n)
  /-- The corrupted party list has no duplicate indices. -/
  corrupt_nodup : ∀ n, (corrupt n).Nodup
  /-- Every corrupted index is a valid party `< numParties n`. -/
  corrupt_lt : ∀ n, ∀ i ∈ corrupt n, i < numParties n
  /-- At most `threshold n` parties are corrupted. -/
  corrupt_length_le : ∀ n, (corrupt n).length ≤ threshold n
  /-- The group description schedule is polynomial-time computable from unary `n`. -/
  computableInPolyTime_description :
    ComputableInPolyTime description encUnary P.G₀.encDesc
  /-- The party count is polynomial-time computable in unary from unary `n`. -/
  computableInPolyTime_numParties :
    ComputableInPolyTime numParties encUnary encUnary
  /-- The threshold is polynomial-time computable in unary from unary `n`. -/
  computableInPolyTime_threshold :
    ComputableInPolyTime threshold encUnary encUnary
  /-- The corrupted party list is polynomial-time computable from unary `n`. -/
  computableInPolyTime_corrupt :
    ComputableInPolyTime corrupt encUnary (encList encNat)

/-- Canonical `Shamir.Params` on `Fin N` with evaluation points `i ↦ (i.val + 1 : ZMod q)`, valid
whenever `t < N < q` for prime `q`. -/
@[expose] def canonShamirParams {q : ℕ} [Fact q.Prime] (N t : ℕ) (ht : t < N) (hNq : N < q) :
    Shamir.Params (ZMod q) (Fin N) where
  threshold := t
  threshold_lt_card := by simpa only [Fintype.card_fin] using ht
  point i := (i.val + 1 : ZMod q)
  point_injective := fun i j hij => by
    have hi : i.val + 1 < q := by omega
    have hj : j.val + 1 < q := by omega
    have hval : (i.val + 1) % q = (j.val + 1) % q := by
      simpa only [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, Nat.cast_one] using hij
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero := fun i hi => by
    have h1 : i.val + 1 < q := by omega
    have h0 : (i.val + 1) % q = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (i.val + 1) q).mp (by simpa using hi))
    rw [Nat.mod_eq_of_lt h1] at h0
    omega

/-- Computably extend a duplicate-free list `corrupt` of party indices `< N` to length `t` by
appending the first `t - corrupt.length` uncorrupted indices from `List.range N`. -/
@[expose] def extendCorruptList (N t : ℕ) (corrupt : List ℕ) : List ℕ :=
  corrupt ++ ((List.range N).filter fun i => !corrupt.contains i).take (t - corrupt.length)

private theorem extendCorruptList_nodup {N t : ℕ} {corrupt : List ℕ} (hnd : corrupt.Nodup) :
    (extendCorruptList N t corrupt).Nodup := by
  unfold extendCorruptList
  refine List.nodup_append.mpr ⟨hnd, (List.nodup_range.filter _).take, fun a ha b hb hab => ?_⟩
  subst hab
  have hmem := List.mem_filter.mp (List.mem_of_mem_take hb)
  have hnot : a ∉ corrupt := by simpa [List.contains_eq_mem] using hmem.2
  exact hnot ha

private theorem extendCorruptList_lt {N t : ℕ} {corrupt : List ℕ}
    (hlt : ∀ i ∈ corrupt, i < N) {i : ℕ} (hi : i ∈ extendCorruptList N t corrupt) :
    i < N := by
  rcases List.mem_append.mp hi with h | h
  · exact hlt i h
  · exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take h)).1

private theorem extendCorruptList_length {N t : ℕ} {corrupt : List ℕ}
    (ht : t < N) (hnd : corrupt.Nodup) (hlt : ∀ i ∈ corrupt, i < N)
    (hlen : corrupt.length ≤ t) :
    (extendCorruptList N t corrupt).length = t := by
  let rest := (List.range N).filter fun i => !corrupt.contains i
  have hrest_nd : rest.Nodup := List.nodup_range.filter _
  have hrest_fin : rest.toFinset = Finset.range N \ corrupt.toFinset := by
    ext x
    simp [rest, List.contains_eq_mem]
  have hsub : corrupt.toFinset ⊆ Finset.range N := fun x hx =>
    Finset.mem_range.mpr (hlt x (List.mem_toFinset.mp hx))
  have hrest_len : rest.length = N - corrupt.length := by
    rw [← List.toFinset_card_of_nodup hrest_nd, hrest_fin, Finset.card_sdiff_of_subset hsub,
      Finset.card_range, List.toFinset_card_of_nodup hnd]
  have hmin : min (t - corrupt.length) rest.length = t - corrupt.length :=
    Nat.min_eq_left (by omega)
  simp only [extendCorruptList, List.length_append, List.length_take, rest] at *
  omega

/-- Convert a list of party indices `< N` into a `Finset (Fin N)`. -/
@[expose] def listToFinsetFin (N : ℕ) (l : List ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N => l.contains i.val

private theorem mem_listToFinsetFin {N : ℕ} {l : List ℕ} {i : Fin N} :
    i ∈ listToFinsetFin N l ↔ i.val ∈ l := by
  simp [listToFinsetFin, List.contains_eq_mem]

private theorem card_listToFinsetFin {N : ℕ} {l : List ℕ} (hnd : l.Nodup)
    (hlt : ∀ i ∈ l, i < N) :
    (listToFinsetFin N l).card = l.length := by
  have hbij : (listToFinsetFin N l).card = l.toFinset.card :=
    Finset.card_bij (fun i _ => i.val)
      (fun i hi => List.mem_toFinset.mpr (mem_listToFinsetFin.mp hi))
      (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, hlt x (List.mem_toFinset.mp hx)⟩,
        mem_listToFinsetFin.mpr (List.mem_toFinset.mp hx), rfl⟩)
  rw [hbij, List.toFinset_card_of_nodup hnd]

/-- The corrupted coalition is a subset of its computable extension `extendCorruptList`. -/
theorem subset_extendCorruptList_finset {N t : ℕ} (corrupt : List ℕ) :
    listToFinsetFin N corrupt ⊆ listToFinsetFin N (extendCorruptList N t corrupt) := by
  intro i hi
  exact mem_listToFinsetFin.mpr
    (List.mem_append_left _ (mem_listToFinsetFin.mp hi))

private theorem extendCorruptList_cfg {P : PairingGroupFamily} (cfg : ThreshBLSSchedule P) (n : ℕ) :
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    jList.Nodup ∧ (∀ j ∈ jList, j < cfg.numParties n) ∧ jList.length = cfg.threshold n :=
  ⟨extendCorruptList_nodup (cfg.corrupt_nodup n),
    fun _ h => extendCorruptList_lt (cfg.corrupt_lt n) h,
    extendCorruptList_length (cfg.threshold_lt_numParties n) (cfg.corrupt_nodup n)
      (cfg.corrupt_lt n) (cfg.corrupt_length_le n)⟩

private theorem card_extendCorruptList_finset {P : PairingGroupFamily}
    (cfg : ThreshBLSSchedule P) (n : ℕ) :
    letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
    (listToFinsetFin (cfg.numParties n)
      (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))).card =
      (canonShamirParams (q := P.G₀.order (cfg.description n)) (cfg.numParties n) (cfg.threshold n)
        (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)).threshold := by
  obtain ⟨hnd, hlt, hjlen⟩ := extendCorruptList_cfg cfg n
  rw [card_listToFinsetFin hnd hlt, hjlen]
  rfl

/-! ### Computable polynomial-time Lagrange basis coefficients and group interpolation -/

/-- Multiply a polynomial (given as a coefficient list modulo `q`) by `(X - r)` modulo `q`. -/
private def mulXSubMod (q : ℕ) (cs : List ℕ) (r : ℕ) : List ℕ :=
  let negR := (q - r % q) % q
  ((0 :: cs).zip (cs ++ [0])).map fun p => (p.1 + p.2 * negR) % q

/-- Interpret a coefficient list `cs : List ℕ` as a polynomial over `ZMod q`. -/
private noncomputable def listToPoly (q : ℕ) (cs : List ℕ) : Polynomial (ZMod q) :=
  ∑ k ∈ Finset.range cs.length, Polynomial.C (cs.getD k 0 : ZMod q) * Polynomial.X ^ k

private theorem coeff_listToPoly (q : ℕ) (cs : List ℕ) (k : ℕ) :
    (listToPoly q cs).coeff k = (cs.getD k 0 : ZMod q) := by
  unfold listToPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k < cs.length
  · rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_range.mpr hk) h)]
    simp
  · rw [Finset.sum_eq_zero fun b hb => by
      have hne : k ≠ b := fun h => hk (h ▸ Finset.mem_range.mp hb)
      simp [hne]]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

private theorem listToPoly_mulXSubMod {q : ℕ} [Fact q.Prime] (cs : List ℕ) (r : ℕ) :
    listToPoly q (mulXSubMod q cs r) =
      listToPoly q cs * (Polynomial.X - Polynomial.C (r : ZMod q)) := by
  have hneg : (((q - r % q) % q : ℕ) : ZMod q) = -(r : ZMod q) := by
    rw [ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]
  ext k
  rw [coeff_listToPoly, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
  cases k with
  | zero =>
    rw [Polynomial.coeff_mul_X_zero, coeff_listToPoly]
    cases cs with
    | nil => simp [mulXSubMod]
    | cons c tl =>
      simp only [mulXSubMod, List.cons_append, List.zip_cons_cons, List.map_cons,
        List.getD_cons_zero, ZMod.natCast_mod, Nat.cast_mul, zero_add, hneg]
      ring
  | succ j =>
    rw [Polynomial.coeff_mul_X, coeff_listToPoly, coeff_listToPoly]
    have hlen : (mulXSubMod q cs r).length = cs.length + 1 := by
      simp [mulXSubMod]
    by_cases hj : j < cs.length
    · have hj1 : j + 1 < (mulXSubMod q cs r).length := by omega
      have hzip : ((0 :: cs).zip (cs ++ [0]))[j + 1]'(by simp; omega) =
          (cs[j], (cs ++ [0])[j + 1]'(by simp; omega)) := by
        simp [List.getElem_zip]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [mulXSubMod, List.getElem_map, hzip, ZMod.natCast_mod, Nat.cast_add,
        Nat.cast_mul, hneg]
      by_cases hj' : j + 1 < cs.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some,
          List.getElem_append_left hj']
        ring
      · have hjeq : j + 1 = cs.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cs.length ≤ j + 1),
          Option.getD_none, List.getElem_append_right (by omega : cs.length ≤ j + 1)]
        simp [hjeq]
    · have hnot1 : ¬ j + 1 < (mulXSubMod q cs r).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hnot1),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : cs.length ≤ j + 1)]
      simp

/-- Monic numerator polynomial `∏_{y ∈ nodes, y ≢ x (mod q)} (X - y)` as a coefficient list
modulo `q`. -/
private def lagrangeBasisNumMod (q : ℕ) (nodes : List ℕ) (x : ℕ) : List ℕ :=
  nodes.foldl (fun cs y => if y % q = x % q then cs else mulXSubMod q cs y) [1 % q]

/-- Inverse denominator `∏_{y ∈ nodes, y ≢ x (mod q)} (x - y)⁻¹` modulo `q`. -/
private def lagrangeBasisInvDenomMod (q : ℕ) (nodes : List ℕ) (x : ℕ) : ℕ :=
  nodes.foldl
    (fun acc y =>
      if y % q = x % q then acc else acc * PrimeOrderGroupFamily.extractNat q x 1 y 0 % q)
    1

/-- Coefficient list modulo `q` of the Lagrange basis polynomial of node `x` among `nodes`. -/
private def lagrangeBasisCoeffsNat (q : ℕ) (nodes : List ℕ) (x : ℕ) : List ℕ :=
  let inv := lagrangeBasisInvDenomMod q nodes x
  (lagrangeBasisNumMod q nodes x).map fun c => c * inv % q

private theorem foldl_lagrangeBasisNumMod {q : ℕ} [Fact q.Prime] (nodes : List ℕ) (x : ℕ)
    (init : List ℕ) :
    listToPoly q
        (nodes.foldl (fun cs y => if y % q = x % q then cs else mulXSubMod q cs y) init) =
      listToPoly q init * (nodes.map fun y : ℕ =>
        if (y : ZMod q) = x then 1 else Polynomial.X - Polynomial.C (y : ZMod q)).prod := by
  induction nodes generalizing init with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
    have hiff : y % q = x % q ↔ (y : ZMod q) = x := (ZMod.natCast_eq_natCast_iff' y x q).symm
    by_cases h : (y : ZMod q) = x
    · simp only [hiff.mpr h, h, ↓reduceIte, one_mul]
    · simp only [mt hiff.mp h, h, ↓reduceIte, listToPoly_mulXSubMod, mul_assoc]

private theorem foldl_lagrangeBasisInvDenomMod {q : ℕ} [Fact q.Prime] (nodes : List ℕ) (x acc : ℕ) :
    ((nodes.foldl
        (fun acc y =>
          if y % q = x % q then acc else acc * PrimeOrderGroupFamily.extractNat q x 1 y 0 % q)
        acc : ℕ) : ZMod q) =
      acc * (nodes.map fun y : ℕ =>
        if (y : ZMod q) = x then 1 else ((x : ZMod q) - y)⁻¹).prod := by
  induction nodes generalizing acc with
  | nil => simp
  | cons y tl ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, ← mul_assoc]
    congr 1
    have hiff : y % q = x % q ↔ (y : ZMod q) = x := (ZMod.natCast_eq_natCast_iff' y x q).symm
    by_cases h : (y : ZMod q) = x
    · simp only [hiff.mpr h, h, ↓reduceIte, mul_one]
    · simp only [mt hiff.mp h, h, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
      rw [PrimeOrderGroupFamily.extractNat_cast (Ne.symm h)]
      simp

private theorem listToPoly_lagrangeBasisCoeffsNat {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnodes : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) {x : ℕ} (hx : x ∈ nodes) :
    listToPoly q (lagrangeBasisCoeffsNat q nodes x) =
      Lagrange.basis nodes.toFinset (Nat.cast : ℕ → ZMod q) x := by
  have hscale (cs : List ℕ) (inv : ℕ) :
      listToPoly q (cs.map fun c => c * inv % q) =
        Polynomial.C (inv : ZMod q) * listToPoly q cs := by
    ext k
    rw [coeff_listToPoly, Polynomial.coeff_C_mul, coeff_listToPoly]
    by_cases hk : k < cs.length
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simpa using hk : k < (cs.map fun c => c * inv % q).length),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      simp only [Option.getD_some, List.getElem_map, ZMod.natCast_mod, Nat.cast_mul]
      ring
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  have h1 : listToPoly q [1 % q] = 1 := by
    ext k
    rw [coeff_listToPoly, Polynomial.coeff_one]
    cases k with
    | zero => simp [ZMod.natCast_mod]
    | succ k => simp
  rw [lagrangeBasisCoeffsNat, hscale, lagrangeBasisNumMod, lagrangeBasisInvDenomMod,
    foldl_lagrangeBasisNumMod, foldl_lagrangeBasisInvDenomMod, h1, one_mul, Nat.cast_one, one_mul,
    ← List.prod_toFinset _ hnodes.of_map, ← List.prod_toFinset _ hnodes.of_map,
    ← Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hx),
    ← Finset.mul_prod_erase _ _ (List.mem_toFinset.mpr hx)]
  simp only [↓reduceIte, one_mul, map_prod, ← Finset.prod_mul_distrib, Lagrange.basis]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [Finset.mem_erase, List.mem_toFinset] at hy
  have hne : (y : ZMod q) ≠ x := fun h => hy.1 (List.inj_on_of_nodup_map hnodes hy.2 hx h)
  simp only [hne, ↓reduceIte, Lagrange.basisDivisor]

private theorem lagrangeBasisCoeffsNat_getD_cast {q : ℕ} [Fact q.Prime] {nodes : List ℕ}
    (hnodes : (nodes.map (Nat.cast : ℕ → ZMod q)).Nodup) {x : ℕ} (hx : x ∈ nodes) (k : ℕ) :
    ((lagrangeBasisCoeffsNat q nodes x).getD k 0 : ZMod q) =
      (Lagrange.basis nodes.toFinset (Nat.cast : ℕ → ZMod q) x).coeff k := by
  rw [← coeff_listToPoly, listToPoly_lagrangeBasisCoeffsNat hnodes hx]

/-- Weighted modular sum `∑ (node, share) ∈ nodeShares, weight node * (share % q) (mod q)`. -/
private def modWeightedSum (q : ℕ) (weight : ℕ → ℕ) (nodeShares : List (ℕ × ℕ)) : ℕ :=
  nodeShares.foldl (fun acc entry => (acc + weight entry.1 * (entry.2 % q)) % q) 0

/-- Scalar multiplier on `g₁` for the `k`-th simulated Feldman commitment. -/
private def simCommitScalarG1 (q : ℕ) (allNodes : List ℕ) (nodeShares : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  modWeightedSum q (fun node => (lagrangeBasisCoeffsNat q allNodes node).getD k 0) nodeShares

/-- Compute the `k`-th simulated Feldman commitment word in `G₁` from `pkWord` and
`nodeShares = [(j + 1, σ_j)]`. -/
private def simCommitWordAt (P : PairingGroupFamily) (d : P.G₀.Desc) (pkWord : List Bool)
    (allNodes : List ℕ) (nodeShares : List (ℕ × ℕ)) (k : ℕ) : List Bool :=
  let q := P.G₀.order d
  let c0 := (lagrangeBasisCoeffsNat q allNodes 0).getD k 0
  let c1 := simCommitScalarG1 q allNodes nodeShares k
  P.G₁.add (d, P.G₁.smul (d, c0, pkWord),
    P.G₁.smul (d, c1, P.G₁.encode d (P.G₁.generator d)))

/-- Compute the `t + 1` simulated Feldman commitment words `[C_0, …, C_t]` in `G₁`. -/
private def simCommitWords (P : PairingGroupFamily) (d : P.G₀.Desc) (t : ℕ) (pkWord : List Bool)
    (jList σList : List ℕ) : List (List Bool) :=
  let jNodes := jList.map (· + 1)
  let allNodes := 0 :: jNodes
  let nodeShares := jNodes.zip σList
  (List.range (t + 1)).map fun k => simCommitWordAt P d pkWord allNodes nodeShares k

/-- Scalar multiplier on `H(m)` for simulating party `i`'s partial signature from `(σ_full, h)`. -/
private def simPartialScalarH (q : ℕ) (allNodes : List ℕ) (nodeShares : List (ℕ × ℕ))
    (x : ℕ) : ℕ :=
  modWeightedSum q (fun node => PrimeOrderGroupFamily.lagrangeWeightNat q allNodes node x)
    nodeShares

/-- Simulate party `i`'s partial signature word in `G₀` from the full signature word `σFullWord`,
hash word `hWord`, and simulated shares `(jList, σList)`. -/
private def simPartialSigWord (P : PairingGroupFamily) (d : P.G₀.Desc) (jList σList : List ℕ)
    (σFullWord hWord : List Bool) (i : ℕ) : List Bool :=
  let q := P.G₀.order d
  let jNodes := jList.map (· + 1)
  let allNodes := 0 :: jNodes
  let nodeShares := jNodes.zip σList
  let w0 := PrimeOrderGroupFamily.lagrangeWeightNat q allNodes 0 (i + 1)
  let wH := simPartialScalarH q allNodes nodeShares (i + 1)
  P.G₀.add (d, P.G₀.smul (d, w0, σFullWord), P.G₀.smul (d, wH, hWord))

/-- Look up party `i`'s simulated share modulo `q` in `pairs = jList.zip σList`. -/
private def lookupShareMod (q : ℕ) (pairs : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  match pairs.find? fun p => p.1 == i with
  | some p => p.2 % q
  | none => 0

/-! ### Polynomial-time certificates for Lagrange basis coefficients and simulation helpers -/

private structure DescNodeParam (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  node : ℕ

private enc_structure encDescNodeParam (F : PrimeOrderGroupFamily) : DescNodeParam F where
  desc : F.encDesc,
  node : encNat

private theorem length_encList_encNat_le {l : List ℕ} {bound : ℕ}
    (hbound : ∀ c ∈ l, c < bound) :
    (encList encNat l).length ≤ l.length * (2 * (encNat bound).length + 2) + 2 := by
  induction l with
  | nil => simp [encList_nil]
  | cons c tl ih =>
    have hc : (encNat c).length ≤ (encNat bound).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (hbound c List.mem_cons_self).le
    have htl := ih fun a ha => hbound a (List.mem_cons_of_mem c ha)
    have hmul : (tl.length + 1) * (2 * (encNat bound).length + 2) =
        tl.length * (2 * (encNat bound).length + 2) + (2 * (encNat bound).length + 2) := by
      rw [Nat.add_mul, one_mul]
    rw [encList_cons, List.length_cons, hmul]
    enc_len

@[local fun_prop]
private theorem computableInPolyTime_mulXSubMod {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool} {d : α → F.Desc} {cs : α → List ℕ} {r : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hcs : ComputableInPolyTime cs input (encList encNat))
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => mulXSubMod (F.order (d a)) (cs a) (r a))
      input (encList encNat) := by
  have _ := F.computableInPolyTime_order
  realize_ppt [mulXSubMod]

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisNumMod {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisNumMod (F.order (d a)) (nodes a) (x a))
      input (encList encNat) := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  have hpar : ComputableInPolyTime (fun a => (⟨d a, x a⟩ : DescNodeParam F)) input
      (encDescNodeParam F) := by realize_ppt
  have hinit : ComputableInPolyTime (fun a => [1 % F.order (d a)]) input (encList encNat) := by
    have _ := F.computableInPolyTime_order
    realize_ppt
  have hstep : ComputableInPolyTime
      (fun arg : (DescNodeParam F × List ℕ) × ℕ =>
        let (pair, y) := arg
        let (p, cs) := pair
        if y % F.order p.desc = p.node % F.order p.desc then cs
        else mulXSubMod (F.order p.desc) cs y)
      (encProd (encProd (encDescNodeParam F) (encList encNat)) encNat) (encList encNat) := by
    have _ := F.computableInPolyTime_order
    realize_ppt
  unfold lagrangeBasisNumMod
  refine (ComputableInPolyTime.foldlWith_spec
    (encP := encDescNodeParam F) (encA := encNat) (encL := encList encNat)
    (encB := encList encNat) (par := fun a => ⟨d a, x a⟩) (list := nodes)
    (init := fun a => [1 % F.order (d a)])
    (step := fun p cs y =>
      if y % F.order p.desc = p.node % F.order p.desc then cs
      else mulXSubMod (F.order p.desc) cs y)
    hpar hnodes hinit hstep
    (fun a consumed state =>
      state.length ≤ consumed.length + 1 ∧ ∀ c ∈ state, c < F.order (d a))
    (fun a => ⟨le_rfl, fun c hc => by
      rcases List.mem_singleton.mp hc with rfl
      exact Nat.mod_lt 1 (F.prime_order (d a)).pos⟩)
    ?_
    (size := fun a => ((nodes a).length + 1) * (2 * (encNat (F.order (d a))).length + 2) + 2)
    (by
      have hlenN : PolyBounded (fun a => (input a).length) (fun a => (nodes a).length) :=
        hnodes.polyBounded_length.mono fun a => length_le_length_encList encNat (nodes a)
      have hlenQ : PolyBounded (fun a => (input a).length)
          (fun a => (encNat (F.order (d a))).length) := hq.polyBounded_length
      growth_poly)
    ?_).1
  · intro a consumed state y _ hinv
    split_ifs
    · exact ⟨hinv.1.trans (by simp), hinv.2⟩
    · refine ⟨?_, fun c hc => ?_⟩
      · have hlen : (mulXSubMod (F.order (d a)) state y).length = state.length + 1 := by
          simp [mulXSubMod]
        have := hinv.1
        simp only [List.length_append, List.length_singleton]
        omega
      · obtain ⟨pair, -, rfl⟩ := List.mem_map.mp hc
        exact Nat.mod_lt _ (F.prime_order (d a)).pos
  · intro a consumed state hpre hinv
    have hclen : state.length ≤ (nodes a).length + 1 :=
      hinv.1.trans (Nat.add_le_add_right hpre.length_le 1)
    exact (length_encList_encNat_le hinv.2).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hclen) 2)

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisInvDenomMod {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisInvDenomMod (F.order (d a)) (nodes a) (x a))
      input encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  unfold lagrangeBasisInvDenomMod
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat) (encP := encDescNodeParam F)
    (par := fun a => ⟨d a, x a⟩) (list := nodes) (init := fun _ => 1)
    (step := fun p acc y =>
      if y % F.order p.desc = p.node % F.order p.desc then acc
      else acc * PrimeOrderGroupFamily.extractNat (F.order p.desc) p.node 1 y 0 % F.order p.desc)
    (by realize_ppt) hnodes (.const 1)
    (by
      have _ := F.computableInPolyTime_order
      realize_ppt)
    (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  intro a state y _
  split_ifs
  · exact Nat.le_add_right _ _
  · have hlt := Nat.mod_lt
      (state * PrimeOrderGroupFamily.extractNat (F.order (d a)) (x a) 1 y 0)
      (F.prime_order (d a)).pos
    simp only [encNat_apply, Nat.size_eq_bits_len] at *
    exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

@[local fun_prop]
private theorem computableInPolyTime_lagrangeBasisCoeffsNat {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {nodes : α → List ℕ} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime nodes input (encList encNat))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime (fun a => lagrangeBasisCoeffsNat (F.order (d a)) (nodes a) (x a))
      input (encList encNat) := by
  have _ := F.computableInPolyTime_order
  realize_ppt [lagrangeBasisCoeffsNat]

private theorem computableInPolyTime_modWeightedSum {F : PrimeOrderGroupFamily}
    {α β : Type} {input : α ↪ List Bool} {encP : β ↪ List Bool}
    {d : α → F.Desc} {par : α → β} {nodeShares : α → List (ℕ × ℕ)} {weight : β → ℕ → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hpar : ComputableInPolyTime par input encP)
    (hshares : ComputableInPolyTime nodeShares input (encList (encProd encNat encNat)))
    (hw : ComputableInPolyTime (fun p : β × ℕ => weight p.1 p.2) (encProd encP encNat) encNat) :
    ComputableInPolyTime
      (fun a => modWeightedSum (F.order (d a)) (weight (par a)) (nodeShares a))
      input encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) input encNat :=
    F.computableInPolyTime_order.comp hd
  unfold modWeightedSum
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
    (encB := encNat) (encP := encProd F.encDesc encP)
    (par := fun a => (d a, par a)) (list := nodeShares) (init := fun _ => 0)
    (step := fun p acc entry =>
      (acc + weight p.2 entry.1 * (entry.2 % F.order p.1)) % F.order p.1)
    (by realize_ppt) hshares (.const 0)
    (by
      have _ := F.computableInPolyTime_order
      have _ : ComputableInPolyTime
          (fun x : ((F.Desc × β) × ℕ) × (ℕ × ℕ) =>
            let ⟨⟨⟨_, b⟩, _⟩, ⟨u, _⟩⟩ := x
            weight b u)
          (encProd (encProd (encProd F.encDesc encP) encNat) (encProd encNat encNat)) encNat := by
        refine hw.comp (ComputableInPolyTime.pair (enc₁ := encP) (enc₂ := encNat) ?_ ?_)
        · exact (ComputableInPolyTime.snd F.encDesc encP).comp
            ((ComputableInPolyTime.fst (encProd F.encDesc encP) encNat).comp
              (ComputableInPolyTime.fst (encProd (encProd F.encDesc encP) encNat)
                (encProd encNat encNat)))
        · exact (ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.snd (encProd (encProd F.encDesc encP) encNat)
              (encProd encNat encNat))
      realize_ppt)
    (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  intro a state entry _
  have hlt := Nat.mod_lt
    (state + weight (par a) entry.1 * (entry.2 % F.order (d a))) (F.prime_order (d a)).pos
  simp only [encNat_apply, Nat.size_eq_bits_len] at *
  exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

private structure CommitScalarParam (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  allNodes : List ℕ
  degreeIdx : ℕ

private enc_structure encCommitScalarParam (F : PrimeOrderGroupFamily) : CommitScalarParam F where
  desc : F.encDesc,
  allNodes : (encList encNat),
  degreeIdx : encUnary

@[local fun_prop]
private theorem computableInPolyTime_simCommitScalarG1 {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {allNodes : α → List ℕ} {nodeShares : α → List (ℕ × ℕ)} {k : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime allNodes input (encList encNat))
    (hshares : ComputableInPolyTime nodeShares input (encList (encProd encNat encNat)))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime
      (fun a => simCommitScalarG1 (F.order (d a)) (allNodes a) (nodeShares a) (k a))
      input encNat :=
  computableInPolyTime_modWeightedSum (encP := encCommitScalarParam F)
    (par := fun a => ⟨d a, allNodes a, k a⟩)
    (weight := fun p node => (lagrangeBasisCoeffsNat (F.order p.desc) p.allNodes node).getD
      p.degreeIdx 0)
    hd (by realize_ppt) hshares (by have _ := F.computableInPolyTime_order; realize_ppt)

private structure PartialScalarParam (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  allNodes : List ℕ
  evalPoint : ℕ

private enc_structure encPartialScalarParam (F : PrimeOrderGroupFamily) :
    PartialScalarParam F where
  desc : F.encDesc,
  allNodes : (encList encNat),
  evalPoint : encNat

@[local fun_prop]
private theorem computableInPolyTime_simPartialScalarH {F : PrimeOrderGroupFamily}
    {α : Type} {input : α ↪ List Bool}
    {d : α → F.Desc} {allNodes : α → List ℕ} {nodeShares : α → List (ℕ × ℕ)} {x : α → ℕ}
    (hd : ComputableInPolyTime d input F.encDesc)
    (hnodes : ComputableInPolyTime allNodes input (encList encNat))
    (hshares : ComputableInPolyTime nodeShares input (encList (encProd encNat encNat)))
    (hx : ComputableInPolyTime x input encNat) :
    ComputableInPolyTime
      (fun a => simPartialScalarH (F.order (d a)) (allNodes a) (nodeShares a) (x a))
      input encNat :=
  computableInPolyTime_modWeightedSum (encP := encPartialScalarParam F)
    (par := fun a => ⟨d a, allNodes a, x a⟩)
    (weight := fun p node =>
      PrimeOrderGroupFamily.lagrangeWeightNat (F.order p.desc) p.allNodes node p.evalPoint)
    hd (by realize_ppt) hshares (by have _ := F.computableInPolyTime_order; realize_ppt)

/-! ### Algebraic agreement of word-level simulation with Feldman commitments and Shamir shares -/

private theorem foldl_add_mod_cast {q : ℕ} [Fact q.Prime] {α : Type*}
    (f : α → ℕ) (l : List α) (acc : ℕ) :
    ((l.foldl (fun a e => (a + f e) % q) acc : ℕ) : ZMod q) =
      acc + (l.map fun e => (f e : ZMod q)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons e tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, ZMod.natCast_mod, Nat.cast_add]
    ring

private theorem allNodes_nodup_cast {q : ℕ} [Fact q.Prime] {N : ℕ} (hNq : N < q)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) :
    ((0 :: jList.map (· + 1)).map (Nat.cast : ℕ → ZMod q)).Nodup := by
  rw [List.map_cons, List.nodup_cons, List.map_map]
  constructor
  · intro hmem
    obtain ⟨j, hj, hzero⟩ := List.mem_map.mp hmem
    have hj1 : j + 1 < q := by have := hlt j hj; omega
    have h0 : (j + 1) % q = 0 :=
      Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (j + 1) q).mp (by simpa using hzero))
    rw [Nat.mod_eq_of_lt hj1] at h0
    omega
  · refine hnd.map_on fun a ha b hb hab => ?_
    have ha1 : a + 1 < q := by have := hlt a ha; omega
    have hb1 : b + 1 < q := by have := hlt b hb; omega
    have hmod : (a + 1) % q = (b + 1) % q := by
      simpa only [← ZMod.natCast_eq_natCast_iff', Function.comp_apply] using hab
    rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hmod
    omega

private theorem lagrangeBasis_allNodes_eq_insertNone {q : ℕ} [Fact q.Prime] {N t : ℕ}
    (ht : t < N) (hNq : N < q) {jList : List ℕ} (hlt : ∀ j ∈ jList, j < N) :
    let params := canonShamirParams N t ht hNq
    let J := listToFinsetFin N jList
    let allNodes := 0 :: jList.map (· + 1)
    Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) 0 =
      Lagrange.basis (Finset.insertNone J) params.pointOrZero none ∧
    ∀ j : Fin N, j ∈ J →
      Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) (j.val + 1) =
        Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j) := by
  intro params J allNodes
  let toNode : Option (Fin N) → ℕ
    | none => 0
    | some i => i.val + 1
  have hpoint (o : Option (Fin N)) : (toNode o : ZMod q) = params.pointOrZero o := by
    cases o <;> simp [toNode, params, canonShamirParams]
  have hbij : ∀ o ∈ Finset.insertNone J, toNode o ∈ allNodes.toFinset := by
    intro o ho
    cases o with
    | none => simp [toNode, allNodes]
    | some j =>
      simp only [toNode, allNodes, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
        List.mem_map]
      exact Or.inr ⟨j.val, mem_listToFinsetFin.mp (Finset.some_mem_insertNone.mp ho), rfl⟩
  have hbasis (o : Option (Fin N)) (ho : o ∈ Finset.insertNone J) :
      Lagrange.basis allNodes.toFinset (Nat.cast : ℕ → ZMod q) (toNode o) =
        Lagrange.basis (Finset.insertNone J) params.pointOrZero o := by
    simp only [Lagrange.basis]
    symm
    refine Finset.prod_bij (fun o' _ => toNode o') ?_ ?_ ?_ ?_
    · intro o' ho'
      rw [Finset.mem_erase] at ho' ⊢
      refine ⟨fun h => ho'.1 ?_, hbij o' ho'.2⟩
      cases o <;> cases o'
      · rfl
      · simp [toNode] at h
      · simp [toNode] at h
      · exact congrArg some (Fin.ext (by simp [toNode] at h; omega))
    · intro o₁ _ o₂ _ h
      cases o₁ <;> cases o₂
      · rfl
      · simp [toNode] at h
      · simp [toNode] at h
      · exact congrArg some (Fin.ext (by simp [toNode] at h; omega))
    · intro y hy
      rw [Finset.mem_erase] at hy
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy.2) with rfl | hmem
      · exact ⟨none,
          Finset.mem_erase.mpr ⟨fun h => hy.1 (h ▸ rfl), Finset.none_mem_insertNone⟩, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
        refine ⟨some ⟨j, hlt j hj⟩, Finset.mem_erase.mpr ⟨fun h => hy.1 (h ▸ rfl),
          Finset.some_mem_insertNone.mpr (mem_listToFinsetFin.mpr hj)⟩, rfl⟩
    · intro o' _
      rw [hpoint o, hpoint o']
  exact ⟨hbasis none Finset.none_mem_insertNone,
    fun j hj => hbasis (some j) (Finset.some_mem_insertNone.mpr hj)⟩

private theorem sum_jList_eq_finset_sum {N : ℕ} {M : Type*} [AddCommMonoid M]
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (f : Fin N → M) :
    (jList.map fun j => if hj : j < N then f ⟨j, hj⟩ else 0).sum =
      ∑ j ∈ listToFinsetFin N jList, f j := by
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_bij (fun j hj => ⟨j, hlt j (List.mem_toFinset.mp hj)⟩)
    (fun j hj => mem_listToFinsetFin.mpr (List.mem_toFinset.mp hj))
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j hj => ⟨j.val, List.mem_toFinset.mpr (mem_listToFinsetFin.mp hj), rfl⟩)
    fun j hj => by simp [hlt j (List.mem_toFinset.mp hj)]

private theorem modWeightedSum_jNodes_cast {q N t : ℕ} [Fact q.Prime]
    (ht : t < N) (hNq : N < q) {jList σList : List ℕ}
    (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N)
    (hjlen : jList.length = t) (hσlen : σList.length = t)
    (α : ZMod q) (r : Shamir.Randomness (canonShamirParams N t ht hNq))
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      (σList[idx] : ZMod q) =
        Shamir.share (canonShamirParams N t ht hNq) r α ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩)
    (wNat : ℕ → ℕ) (wField : Fin N → ZMod q)
    (hw : ∀ idx (h1 : idx < jList.length),
      (wNat (jList[idx] + 1) : ZMod q) = wField ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩) :
    (modWeightedSum q wNat ((jList.map (· + 1)).zip σList) : ZMod q) =
      ∑ j ∈ listToFinsetFin N jList,
        wField j * Shamir.share (canonShamirParams N t ht hNq) r α j := by
  rw [modWeightedSum, foldl_add_mod_cast, Nat.cast_zero, zero_add]
  have hzip : ((jList.map (· + 1)).zip σList).map (fun entry =>
      ((wNat entry.1 * (entry.2 % q) : ℕ) : ZMod q)) =
      jList.map (fun j =>
        if hj : j < N then
          wField ⟨j, hj⟩ * Shamir.share (canonShamirParams N t ht hNq) r α ⟨j, hj⟩
        else 0) := by
    apply List.ext_getElem (by simp [hjlen, hσlen])
    intro idx h1 h2
    have h1' : idx < jList.length := by simpa using h2
    have h2' : idx < σList.length := by omega
    simp only [List.getElem_map, List.getElem_zip, Nat.cast_mul, ZMod.natCast_mod,
      hlt _ (List.getElem_mem h1'), ↓reduceDIte, hw idx h1', hσ idx h1' h2']
  rw [hzip]
  exact sum_jList_eq_finset_sum hnd hlt
    (fun j => wField j * Shamir.share (canonShamirParams N t ht hNq) r α j)

private theorem simCommitWords_eq_commit (P : PairingGroupFamily) (d : P.G₀.Desc)
    {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t)
    (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (canonShamirParams N t ht hNq))
    {σList : List ℕ} (hσlen : σList.length = t)
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share (canonShamirParams N t ht hNq) r α
          ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    simCommitWords P d t (P.G₁.encode d (α • P.G₁.generator d)) jList σList =
      List.ofFn fun k : Fin (t + 1) =>
        P.G₁.encode d
          (Shamir.Feldman.commit (canonShamirParams N t ht hNq) (P.G₁.generator d) r α k) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let params := canonShamirParams N t ht hNq
  let J := listToFinsetFin N jList
  let allNodes := 0 :: jList.map (· + 1)
  have hnodup : (allNodes.map (Nat.cast : ℕ → ZMod q)).Nodup :=
    allNodes_nodup_cast (q := q) hNq hnd hlt
  obtain ⟨hb0, hbj⟩ := lagrangeBasis_allNodes_eq_insertNone (q := q) ht hNq hlt
  have hJcard : J.card = params.threshold := by rw [card_listToFinsetFin hnd hlt, hjlen]; rfl
  apply List.ext_getElem (by simp [simCommitWords])
  intro k hk1 hk2
  simp only [List.length_ofFn] at hk2
  simp only [simCommitWords, simCommitWordAt, List.getElem_map, List.getElem_range,
    List.getElem_ofFn, P.G₁.smul_encode, P.G₁.add_encode]
  congr 1
  have hc0 : ((lagrangeBasisCoeffsNat q allNodes 0).getD k 0 : ZMod q) =
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).coeff k := by
    rw [lagrangeBasisCoeffsNat_getD_cast hnodup List.mem_cons_self]
    exact congrArg (fun p => p.coeff k) hb0
  have hc1 : (simCommitScalarG1 q allNodes ((jList.map (· + 1)).zip σList) k : ZMod q) =
      ∑ j ∈ J, (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j)).coeff k *
        Shamir.share params r α j :=
    modWeightedSum_jNodes_cast ht hNq hnd hlt hjlen hσlen α r hσ _ _ fun idx h1 => by
      have hmem : jList[idx] + 1 ∈ allNodes :=
        List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.getElem_mem h1))
      rw [lagrangeBasisCoeffsNat_getD_cast hnodup hmem]
      exact congrArg (fun p => p.coeff k)
        (hbj ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩
          (mem_listToFinsetFin.mpr (List.getElem_mem h1)))
  rw [hc0, hc1, Finset.sum_smul, ← mul_smul]
  have hres := DKG.interpCoeffCommit_eq_coeff_smul params hJcard.ge (P.G₁.generator d) α r ⟨k, hk2⟩
  simp only [DKG.interpCoeffCommit, ← mul_smul] at hres
  exact hres

private theorem simPartialSigWord_eq_share (P : PairingGroupFamily) (d : P.G₀.Desc)
    {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    {jList : List ℕ} (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t)
    (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (canonShamirParams N t ht hNq))
    {σList : List ℕ} (hσlen : σList.length = t)
    (hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share (canonShamirParams N t ht hNq) r α
          ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩)
    (h : P.G₀.Carrier d) (i : Fin N) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    simPartialSigWord P d jList σList (P.G₀.encode d (α • h)) (P.G₀.encode d h) i.val =
      P.G₀.encode d (Shamir.share (canonShamirParams N t ht hNq) r α i • h) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let q := P.G₀.order d
  let params := canonShamirParams N t ht hNq
  let J := listToFinsetFin N jList
  let allNodes := 0 :: jList.map (· + 1)
  have hnodup : (allNodes.map (Nat.cast : ℕ → ZMod q)).Nodup :=
    allNodes_nodup_cast (q := q) hNq hnd hlt
  obtain ⟨hb0, hbj⟩ := lagrangeBasis_allNodes_eq_insertNone (q := q) ht hNq hlt
  have hJcard : params.threshold ≤ J.card := by
    rw [card_listToFinsetFin hnd hlt, hjlen]; rfl
  simp only [simPartialSigWord, P.G₀.smul_encode, P.G₀.add_encode]
  congr 1
  have hpt : ((i.val + 1 : ℕ) : ZMod q) = params.point i := by simp [params, canonShamirParams]
  have hw0 : (PrimeOrderGroupFamily.lagrangeWeightNat q allNodes 0 (i.val + 1) : ZMod q) =
      (Lagrange.basis (Finset.insertNone J) params.pointOrZero none).eval (params.point i) := by
    rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodup List.mem_cons_self, hpt]
    exact congrArg (fun p => p.eval (params.point i)) hb0
  have hwH : (simPartialScalarH q allNodes ((jList.map (· + 1)).zip σList) (i.val + 1) : ZMod q) =
      ∑ j ∈ J,
        (Lagrange.basis (Finset.insertNone J) params.pointOrZero (some j)).eval (params.point i) *
          Shamir.share params r α j :=
    modWeightedSum_jNodes_cast ht hNq hnd hlt hjlen hσlen α r hσ _ _ fun idx h1 => by
      have hmem : jList[idx] + 1 ∈ allNodes :=
        List.mem_cons_of_mem 0 (List.mem_map_of_mem (List.getElem_mem h1))
      rw [PrimeOrderGroupFamily.lagrangeWeightNat_cast_eq_eval_basis hnodup hmem, hpt]
      exact congrArg (fun p => p.eval (params.point i))
        (hbj ⟨jList[idx], hlt _ (List.getElem_mem h1)⟩
          (mem_listToFinsetFin.mpr (List.getElem_mem h1)))
  rw [hw0, hwH, Finset.sum_smul]
  simp_rw [mul_smul]
  exact (Shamir.share_smul_eq_eval_basis_smul_add_sum params r α hJcard i h).symm

private theorem lookupShareMod_zip_eq {q : ℕ} [Fact q.Prime] {jList σList : List ℕ}
    (hnd : jList.Nodup) (hlen : jList.length = σList.length)
    {idx : ℕ} (h1 : idx < jList.length) (h2 : idx < σList.length) :
    (lookupShareMod q (jList.zip σList) jList[idx] : ZMod q) = (σList[idx] : ZMod q) := by
  have hmem : (jList[idx], σList[idx]) ∈ jList.zip σList := by
    rw [List.mem_iff_getElem]
    exact ⟨idx, by simp [hlen, h2], by simp [List.getElem_zip]⟩
  have hsome : (jList.zip σList).find? (fun p => p.1 == jList[idx]) =
      some (jList[idx], σList[idx]) := by
    cases hfind : (jList.zip σList).find? (fun p => p.1 == jList[idx]) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind (jList[idx], σList[idx]) hmem
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hfind
      have hp_eq : p.1 = jList[idx] :=
        beq_iff_eq.mp (List.find?_some (p := fun p : ℕ × ℕ => p.1 == jList[idx]) hfind)
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp_mem
      have hk1 : k < jList.length := by simp at hk; omega
      have hk2 : k < σList.length := by omega
      have hp1 : jList[k] = jList[idx] := by
        have := congrArg Prod.fst hget
        simpa [List.getElem_zip] using this.trans hp_eq
      have hki : k = idx := (List.Nodup.getElem_inj_iff hnd).mp hp1
      subst hki
      have : p = (jList[k], σList[k]) := by simpa [List.getElem_zip] using hget.symm
      rw [this]
  simp [lookupShareMod, hsome, ZMod.natCast_mod]

/-! ### Word-level static-corruption threshold BLS EUF-CMA game -/

/-- Public input `(1ⁿ, d, commitments, corruptShares)` given to a word-level static-corruption
threshold BLS forger. -/
structure ThreshBLSPublicInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded Feldman commitments `[C_0, …, C_t]` in `G₁`. -/
  commitments : List (List Bool)
  /-- Static corrupt coalition's Shamir shares modulo `P.G₀.order d`, in `cfg.corrupt n` order. -/
  corruptShares : List ℕ

/-- Canonical framed encoding of `ThreshBLSPublicInput`: `(1ⁿ, d, commitments, corruptShares)`
with unary `secParam`, `P.G₀.encDesc`, `encList encBits`, and `encList encNat`. -/
enc_structure encThreshBLSPublicInput (P : PairingGroupFamily) : ThreshBLSPublicInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  commitments : (encList encBits),
  corruptShares : (encList encNat)

/-- Oracle channels of the word-level static-corruption threshold BLS EUF-CMA game. -/
inductive ThreshBLSOracleOp where
  /-- Partial-signing oracle taking `encProd encNat encBits (i, m)`. -/
  | partialSign
  /-- Random oracle `H : List Bool → G₀`. -/
  | hash
  deriving DecidableEq

/-- Constructive finite enumeration of `ThreshBLSOracleOp`. -/
instance instFinEnumThreshBLSOracleOp : FinEnum ThreshBLSOracleOp :=
  FinEnum.ofList [.partialSign, .hash] fun op => by cases op <;> simp

/-- A word-level static-corruption threshold BLS forger receiving `(n, d, commitments,
corruptShares)` with adaptive oracle access to `partialSign` and `hash`, outputting a candidate
`(message, signature)` word pair. -/
abbrev WordThreshBLSForger (P : PairingGroupFamily) : Type :=
  ℕ → P.G₀.Desc → List (List Bool) → List ℕ →
    FunctionOracleComp ThreshBLSOracleOp (List Bool × List Bool)

/-- A `WordThreshBLSForger` is uniform strict oracle-PPT when one oracle-PPT program handles
`encThreshBLSPublicInput P` and outputs `encProd encBits encBits`. -/
@[expose] def WordThreshBLSForger.IsOraclePPT {P : PairingGroupFamily}
    (A : WordThreshBLSForger P) : Prop :=
  IsOraclePPTOn (encThreshBLSPublicInput P) (encProd encBits encBits)
    (fun x => A x.secParam x.groupParameters x.commitments x.corruptShares)

/-- Stateful oracle for the word-level static-corruption threshold BLS EUF-CMA game: hash queries
consult `ROMSignature.oracle (P.G₀.Carrier d)`; partial-signing queries decode `(i, m)` via
`(Decoder.nat.pair Decoder.bits).decode`, return `[]` without querying or logging when `N ≤ i`,
and otherwise return `P.G₀.encode d (share_i • H(m))`, logging `m` iff `i ∉ corrupt`. -/
@[expose] noncomputable def wordThreshBLSOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (canonShamirParams N t ht hNq)) :
    ThreshBLSOracleOp × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF (List Bool)
  | (.hash, m), (cache, signed) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', signed))
  | (.partialSign, payload), (cache, signed) =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      if hi : decoded.1 < N then do
        let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) decoded.2 cache
        let s :=
          letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
          Shamir.share (canonShamirParams N t ht hNq) r α ⟨decoded.1, hi⟩
        let signed' := if corrupt.contains decoded.1 then signed else decoded.2 :: signed
        return (P.G₀.encode d (s • h), (cache', signed'))
      else
        PMF.pure ([], (cache, signed))

/-- Fixed-secret, fixed-Shamir-tail execution of the word-level static-corruption threshold BLS
EUF-CMA game. -/
private noncomputable def wordThreshBLSEufCmaAt (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ)
    (α : ZMod (P.G₀.order (cfg.description n)))
    (r : letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      Shamir.Randomness (canonShamirParams (cfg.numParties n) (cfg.threshold n)
        (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := canonShamirParams (cfg.numParties n) (cfg.threshold n)
    (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
  let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
  let corruptShares := (cfg.corrupt n).map fun i =>
    if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
  (ProbOracleComp.runWith
      (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
      (A n d commitWords corruptShares) ([], [])).bind fun ⟨⟨mStar, sigStar⟩, ⟨cache, signed⟩⟩ =>
    ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
      ((P.blsNativeROMScheme n d).verify (P.G₁.encode d (α • P.G₁.generator d)) mStar sigStar)).run
      cache).map fun ⟨verified, _⟩ => verified && !signed.contains mStar

/-- **Static-corruption word-level threshold BLS EUF-CMA game** (trusted Feldman dealer,
per-message freshness; intermediate step toward [BonehShoup2023], §22.2, tracked under `#5684`).
Samples the master secret `α ← P.G₁.toFamily.sampleExp n d` and `t` Shamir tail coefficients
via `OracleComp.replicate t (P.G₀.sampleExp n d)`, publishes the encoded Feldman commitments and
corrupt shares, runs `A` with adaptive partial-signing and random-oracle queries, and accepts iff
`(m*, σ*)` verifies under `P.blsNativeROMScheme n d` and `m*` was never queried to an honest
partial signer (`i ∉ cfg.corrupt n`). -/
@[expose] noncomputable def wordThreshBLSEufCmaGame (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ) : Game :=
  let d := cfg.description n
  letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let params := canonShamirParams (cfg.numParties n) (cfg.threshold n)
    (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun αNat =>
    (ProbComp.eval (OracleComp.replicate (cfg.threshold n) (P.G₀.sampleExp n d))).bind fun rNats =>
      let α : ZMod (P.G₀.order d) := αNat
      let r : Shamir.Randomness params := fun k => (rNats.getD k.val 0 : ZMod (P.G₀.order d))
      let C := Shamir.Feldman.commit params (P.G₁.generator d) r α
      let commitWords := List.ofFn fun k : Fin (cfg.threshold n + 1) => P.G₁.encode d (C k)
      let corruptShares := (cfg.corrupt n).map fun i =>
        if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0
      (ProbOracleComp.runWith
          (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
            (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
          (A n d commitWords corruptShares) ([], [])).bind
        fun ⟨⟨mStar, sigStar⟩, ⟨cache, signed⟩⟩ =>
        ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          ((P.blsNativeROMScheme n d).verify (P.G₁.encode d (α • P.G₁.generator d))
            mStar sigStar)).run cache).map fun ⟨verified, _⟩ =>
              verified && !signed.contains mStar

/-- **Static-corruption trusted-dealer per-message-freshness threshold BLS EUF-CMA security**:
every uniform strict oracle-PPT `WordThreshBLSForger` wins `wordThreshBLSEufCmaGame P cfg A n`
with negligible probability. This is a scoped asymptotic step (trusted Feldman dealing, fixed
deterministic schedule `cfg`, per-message freshness; tracked under `#5684` and `#5293`), not full
[BonehShoup2023], Theorems 22.4–22.5. -/
@[expose] def StaticThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))] : Prop :=
  ∀ A : WordThreshBLSForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (wordThreshBLSEufCmaGame P cfg A n)

/-! ### Explicit uniform strict oracle-PPT reduction to single-signer native BLS -/

/-- Polynomial reply-length cap computed from `d` and `G₀` encoding bound constants `(cL, kL)`. -/
@[expose] def threshReplyCap (P : PairingGroupFamily) (cL kL : ℕ) (d : P.G₀.Desc) : ℕ :=
  cL * ((P.G₀.encDesc d).length + 1) ^ kL

/-- Caller context for the stateless open threshold-BLS-to-single-BLS oracle adapter. -/
private structure ThreshToBLSCaller (P : PairingGroupFamily) where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  numParties : ℕ
  corrupt : List ℕ
  jList : List ℕ
  shares : List ℕ
  commitments : List (List Bool)
  corruptShares : List ℕ

private enc_structure encThreshToBLSCaller (P : PairingGroupFamily) : ThreshToBLSCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  numParties : encNat,
  corrupt : (encList encNat),
  jList : (encList encNat),
  shares : (encList encNat),
  commitments : (encList encBits),
  corruptShares : (encList encNat)

/-- Stateless open oracle handler simulating `ThreshBLSOracleOp` queries from single-signer native
BLS oracle channels (`false` = sign, `true` = hash) and the presampled shares `(jList, shares)`. -/
private noncomputable def threshToSingleBLSHandler (P : PairingGroupFamily) (cL kL : ℕ)
    (caller : ThreshToBLSCaller P) :
    ThreshBLSOracleOp × List Bool → FunctionOracleComp Bool (List Bool)
  | (.hash, m) =>
      List.take (threshReplyCap P cL kL caller.groupParameters) <$> ProbOracleComp.query (true, m)
  | (.partialSign, payload) =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      let i := decoded.1
      let m := decoded.2
      if i < caller.numParties then
        let d := caller.groupParameters
        let cap := threshReplyCap P cL kL d
        if caller.corrupt.contains i then do
          let hWord ← List.take cap <$> ProbOracleComp.query (true, m)
          let s := lookupShareMod (P.G₀.order d) (caller.jList.zip caller.shares) i
          return P.G₀.smul (d, s, hWord)
        else do
          let σFullWord ← List.take cap <$> ProbOracleComp.query (false, m)
          let hWord ← List.take cap <$> ProbOracleComp.query (true, m)
          return simPartialSigWord P d caller.jList caller.shares σFullWord hWord i
      else
        pure []

/-- Explicit uniform strict oracle-PPT word-level reduction from static-corruption threshold BLS to
single-signer native BLS (`DecodablePairingGroupFamily.blsNativeROMScheme`): extends
`cfg.corrupt n` computably to `cfg.threshold n` parties, samples `cfg.threshold n` shares via
`P.G₀.sampleExp n d`, interpolates the `cfg.threshold n + 1` simulated Feldman commitments in `G₁`
from the single-signer challenge `pk`, and simulates `A`'s partial-signing and hash oracles via
`ProbOracleComp.simulate`. -/
noncomputable def threshToSingleBLSWordForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (cL kL : ℕ)
    (A : WordThreshBLSForger P.toPairingGroupFamily) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pkWord => do
    let d := cfg.description n
    let t := cfg.threshold n
    let N := cfg.numParties n
    let corrupt := cfg.corrupt n
    let jList := extendCorruptList N t corrupt
    let shares ← ProbOracleComp.sample (OracleComp.replicate t (P.G₀.sampleExp n d))
    let commits := simCommitWords P.toPairingGroupFamily d t pkWord jList shares
    let q := P.G₀.order d
    let corruptShares := (shares.take corrupt.length).map (· % q)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, N, corrupt, jList, shares, commits, corruptShares⟩
    ProbOracleComp.simulate (threshToSingleBLSHandler P.toPairingGroupFamily cL kL caller)
      (A n d commits corruptShares)

/-! ### Efficiency certificate for `threshToSingleBLSWordForger` -/

@[local fun_prop]
private theorem computableInPolyTime_threshReplyCap (P : PairingGroupFamily) (cL kL : ℕ)
    {α : Type} {input : α ↪ List Bool} {d : α → P.G₀.Desc}
    (hd : ComputableInPolyTime d input P.G₀.encDesc) :
    ComputableInPolyTime (fun a => threshReplyCap P cL kL (d a)) input encUnary := by
  realize_ppt [threshReplyCap]

@[local fun_prop]
private theorem computableInPolyTime_extendCorruptList {α : Type} {input : α ↪ List Bool}
    {N t : α → ℕ} {corrupt : α → List ℕ}
    (hN : ComputableInPolyTime N input encUnary)
    (ht : ComputableInPolyTime t input encUnary)
    (hc : ComputableInPolyTime corrupt input (encList encNat)) :
    ComputableInPolyTime (fun a => extendCorruptList (N a) (t a) (corrupt a))
      input (encList encNat) := by
  have _ := ComputableInPolyTime.range_binary
  realize_ppt [extendCorruptList]

@[local fun_prop]
private theorem computableInPolyTime_simCommitWords (P : PairingGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → P.G₀.Desc} {t : α → ℕ} {pkWord : α → List Bool}
    {jList σList : α → List ℕ}
    (hd : ComputableInPolyTime d input P.G₀.encDesc)
    (ht : ComputableInPolyTime t input encUnary)
    (hpk : ComputableInPolyTime pkWord input encBits)
    (hj : ComputableInPolyTime jList input (encList encNat))
    (hσ : ComputableInPolyTime σList input (encList encNat)) :
    ComputableInPolyTime (fun a => simCommitWords P (d a) (t a) (pkWord a) (jList a) (σList a))
      input (encList encBits) := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₁.computableInPolyTime_generator
  have _ := P.G₁.computableInPolyTime_smul
  have _ := P.G₁.computableInPolyTime_add
  realize_ppt [simCommitWords, simCommitWordAt]

@[local fun_prop]
private theorem computableInPolyTime_simPartialSigWord (P : PairingGroupFamily)
    {α : Type} {input : α ↪ List Bool}
    {d : α → P.G₀.Desc} {jList σList : α → List ℕ}
    {σFullWord hWord : α → List Bool} {i : α → ℕ}
    (hd : ComputableInPolyTime d input P.G₀.encDesc)
    (hj : ComputableInPolyTime jList input (encList encNat))
    (hσ : ComputableInPolyTime σList input (encList encNat))
    (hfull : ComputableInPolyTime σFullWord input encBits)
    (hh : ComputableInPolyTime hWord input encBits)
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime
      (fun a => simPartialSigWord P (d a) (jList a) (σList a) (σFullWord a) (hWord a) (i a))
      input encBits := by
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  have _ := P.G₀.computableInPolyTime_add
  realize_ppt [simPartialSigWord]

@[local fun_prop]
private theorem computableInPolyTime_lookupShareMod {α : Type} {input : α ↪ List Bool}
    {q : α → ℕ} {pairs : α → List (ℕ × ℕ)} {i : α → ℕ}
    (hq : ComputableInPolyTime q input encNat)
    (hp : ComputableInPolyTime pairs input (encList (encProd encNat encNat)))
    (hi : ComputableInPolyTime i input encNat) :
    ComputableInPolyTime (fun a => lookupShareMod (q a) (pairs a) (i a)) input encNat := by
  realize_ppt [lookupShareMod]

private abbrev encThreshHandlerInput (P : PairingGroupFamily) :=
  encStatelessHandlerCall (encThreshToBLSCaller P) (encFinEnum ThreshBLSOracleOp)

private theorem isOraclePPTOn_threshToSingleBLSHandler (P : PairingGroupFamily) (cL kL : ℕ) :
    IsOraclePPTOn (encThreshHandlerInput P) encBits
      (fun pair => threshToSingleBLSHandler P cL kL pair.1 pair.2) := by
  have _ := (Decoder.nat.pair Decoder.bits).computableInPolyTime
  have _ := P.G₀.computableInPolyTime_order
  have _ := P.G₀.computableInPolyTime_smul
  refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum ThreshBLSOracleOp)
    (tag := fun pair : ThreshToBLSCaller P × (ThreshBLSOracleOp × List Bool) =>
      let req := pair.2; req.1)
    (branch := fun op pair =>
      let req := pair.2
      threshToSingleBLSHandler P cL kL pair.1 (op, req.2))
    (by realize_ppt [encThreshHandlerInput, encStatelessHandlerCall]) fun op => ?_).congr
    fun _ _ _ _ => rfl
  cases op with
  | hash => realize_ppt [threshToSingleBLSHandler, encThreshHandlerInput, encStatelessHandlerCall]
  | partialSign =>
    realize_ppt [threshToSingleBLSHandler, encThreshHandlerInput, encStatelessHandlerCall]

/-- `threshToSingleBLSWordForger` is uniform strict oracle-PPT whenever `A` is uniform strict
oracle-PPT. -/
theorem isOraclePPT_threshToSingleBLSWordForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (cL kL : ℕ)
    {A : WordThreshBLSForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPT (encProd encBits encBits) (threshToSingleBLSWordForger P cfg cL kL A) := by
  have _ := cfg.computableInPolyTime_description
  have _ := cfg.computableInPolyTime_numParties
  have _ := cfg.computableInPolyTime_threshold
  have _ := cfg.computableInPolyTime_corrupt
  have _ := ComputableInPolyTime.unary_to_binary.comp cfg.computableInPolyTime_numParties
  have _ := P.G₀.computableInPolyTime_order
  have hrep : IsPPTOn (encProd encUnary encBits) (encList encNat)
      (fun p : ℕ × List Bool =>
        OracleComp.replicate (cfg.threshold p.1) (P.G₀.sampleExp p.1 (cfg.description p.1))) :=
    IsPPTOn.replicate
      (program := fun p : ℕ × List Bool => P.G₀.sampleExp p.1 (cfg.description p.1))
      (by realize_ppt) (by realize_ppt)
  have hsim : IsOraclePPTOn (encThreshToBLSCaller P.toPairingGroupFamily) (encProd encBits encBits)
      (fun caller =>
        ProbOracleComp.simulate (threshToSingleBLSHandler P.toPairingGroupFamily cL kL caller)
          (A caller.secParam caller.groupParameters caller.commitments caller.corruptShares)) :=
    hA.isOraclePPTOn_simulate
      (operationEncoding := encFinEnum ThreshBLSOracleOp)
      (prepare := fun caller : ThreshToBLSCaller P.toPairingGroupFamily =>
        (⟨caller.secParam, caller.groupParameters, caller.commitments, caller.corruptShares⟩ :
          ThreshBLSPublicInput P.toPairingGroupFamily))
      (by realize_ppt) (isOraclePPTOn_threshToSingleBLSHandler P.toPairingGroupFamily cL kL)
  realize_ppt [threshToSingleBLSWordForger]

/-! ### Exact single-query simulation and concrete game-hop reduction to native BLS -/

/-- Logged BLS word-channel handler matching `runLoggedForger (routeWordProgram digestEnc _)`. -/
private noncomputable def blsLoggedWordHandler (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (skS : List Bool) :
    Bool × List Bool →
      StateT (List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d)) PMF (List Bool)
  | (false, m), (pairs, cache) => do
      let (σ, cache') ← forgerWorldImpl (P.blsNativeROMScheme n d) skS (.inl m) cache
      return (σ, ((m, σ) :: pairs, cache'))
  | (true, m), (pairs, cache) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (pairs, cache'))

private theorem runWith_runLogged_routeWord_eq (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (skS : List Bool)
    (prog : FunctionOracleComp Bool (List Bool × List Bool)) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith (forgerWorldImpl (P.blsNativeROMScheme n d) skS)
        (runLoggedForger (routeWordProgram digestEnc prog)) [] =
      (ProbOracleComp.runWith (blsLoggedWordHandler P n d skS) prog ([], [])).map
        fun res =>
          let a := res.1
          let st := res.2
          ((a, st.1), st.2) := by
  intro digestEnc
  simp only [runLoggedForger, ProbOracleComp.runWith_run_interpret, routeWordProgram]
  have hrew : ProbOracleComp.runWith
      (fun (q : List Bool ⊕ List Bool) (st : List (List Bool × List Bool) ×
          List (List Bool × P.G₀.Carrier d)) =>
        (ProbOracleComp.runWith (forgerWorldImpl (P.blsNativeROMScheme n d) skS)
          (logSigning q st.1) st.2).map fun res =>
            let inner := res.1
            (inner.1, (inner.2, res.2)))
      (routeWordProgram digestEnc prog) ([], []) =
      ProbOracleComp.runWith (blsLoggedWordHandler P n d skS) prog ([], []) := by
    rw [run_interpret_routeWordProgram]
    refine congrArg (ProbOracleComp.runWith · prog ([], [])) ?_
    funext ⟨op, word⟩ ⟨pairs, cache⟩
    cases op with
    | false =>
      simp only [blsLoggedWordHandler, wordQuery, logSigning, forgerWorldImpl,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        interp_norm, pmf_norm, StateT.run]
    | true =>
      dsimp only [blsLoggedWordHandler, wordQuery, logSigning, forgerWorldImpl, digestEnc]
      rw [map_eq_bind_pure_comp]
      simp only [interp_norm, runWith_norm, Function.comp_def]
      simp only [Bind.bind, Pure.pure, StateT.bind, StateT.pure, pmf_norm]
      rfl
  rw [← hrew]
  rfl

private theorem threshToBls_step_sim (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [Fintype (P.G₀.Carrier (cfg.description n))] {cL kL : ℕ}
    (hlen : ∀ x : P.G₀.Carrier (cfg.description n),
      (P.G₀.encode (cfg.description n) x).length ≤
        threshReplyCap P.toPairingGroupFamily cL kL (cfg.description n))
    (α : ZMod (P.G₀.order (cfg.description n)))
    (r : letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      Shamir.Randomness (canonShamirParams (cfg.numParties n) (cfg.threshold n)
        (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)))
    (σList : List ℕ) (hσlen : σList.length = cfg.threshold n)
    (hσ : ∀ idx
      (h1 : idx < (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)).length)
      (h2 : idx < σList.length),
      letI : Fact (P.G₀.order (cfg.description n)).Prime := ⟨P.G₀.prime_order _⟩
      (σList[idx] : ZMod (P.G₀.order (cfg.description n))) =
        Shamir.share (canonShamirParams (cfg.numParties n) (cfg.threshold n)
          (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)) r α
          ⟨(extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))[idx],
            extendCorruptList_lt (cfg.corrupt_lt n) (List.getElem_mem h1)⟩)
    (commits : List (List Bool)) (corruptShares : List ℕ)
    (q : ThreshBLSOracleOp × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier (cfg.description n))) :
    let d := cfg.description n
    let skS := P.G₁.toFamily.encScalar d α
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, cfg.numParties n, cfg.corrupt n, jList, σList, commits, corruptShares⟩
    (ProbOracleComp.runWith (blsLoggedWordHandler P n d skS)
        (threshToSingleBLSHandler P.toPairingGroupFamily cL kL caller q) st).map
        (fun res =>
          let a := res.1
          let s' := res.2
          (a, (s'.2, s'.1.map Prod.fst))) =
      wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
        (cfg.numParties_lt_order n) (cfg.corrupt n) α r q (st.2, st.1.map Prod.fst) := by
  intro d skS jList caller
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hsk : (ofBits skS : ZMod (P.G₀.order d)) = α := by
    simp only [skS, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk, encNat_apply,
      ofBits_bits, ZMod.natCast_zmod_val]
  have ⟨hjnd, hjlt, hjlen⟩ : jList.Nodup ∧ (∀ j ∈ jList, j < cfg.numParties n) ∧
      jList.length = cfg.threshold n := extendCorruptList_cfg cfg n
  rcases q with ⟨op, word⟩
  cases op with
  | hash =>
    simp only [threshToSingleBLSHandler, wordThreshBLSOracle, blsLoggedWordHandler,
      runWith_norm, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cache'⟩ _ => ?_
    dsimp only [caller, d]
    rw [List.take_of_length_le (hlen h)]
  | partialSign =>
    simp only [threshToSingleBLSHandler, wordThreshBLSOracle]
    rcases hdec : (Decoder.nat.pair Decoder.bits).decode word with ⟨i, m⟩
    dsimp only
    by_cases hi : i < cfg.numParties n
    · simp only [hi, ↓reduceIte, ↓reduceDIte, caller]
      by_cases hcor : (cfg.corrupt n).contains i
      · simp only [hcor, ↓reduceIte, blsLoggedWordHandler, runWith_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cache'⟩ _ => ?_
        have himem : i ∈ jList :=
          List.mem_append_left _ (List.contains_iff_mem.mp hcor)
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himem
        have hidx2 : idx < σList.length := hσlen.symm ▸ hjlen ▸ hidx
        have hlook := lookupShareMod_zip_eq (q := P.G₀.order d) hjnd
          (hjlen.trans hσlen.symm) hidx hidx2
        dsimp only [d]
        rw [List.take_of_length_le (hlen h), P.G₀.smul_encode, hlook, hσ idx hidx hidx2]
      · simp only [hcor, Bool.false_eq_true, ↓reduceIte, blsLoggedWordHandler, forgerWorldImpl,
          DecodablePairingGroupFamily.blsNativeROMScheme, runWith_norm, interp_norm, pmf_norm]
        refine PMF.bind_congr_on_support _ _ _ fun ⟨h, cache'⟩ hres => ?_
        dsimp only [ROMSignature.oracle, StateT.run] at hres
        have hhit := ROMSignature.run_oracle_of_lookup_eq_some
          ((@RandomOracle.mem_support_memoize_lookup (List Bool) (P.G₀.Carrier d)
            instBEqOfDecidableEq _ _ m _ _ _ hres).1)
        change ((ROMSignature.oracle (P.G₀.Carrier d) m).run cache').bind _ = _
        rw [hhit, PMF.pure_bind]
        dsimp only [d]
        simp only [P.G₀.smul_encode, hsk, List.map_cons]
        rw [List.take_of_length_le (hlen (α • h)), List.take_of_length_le (hlen h)]
        rw [simPartialSigWord_eq_share P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
          (cfg.numParties_lt_order n) hjnd hjlt hjlen α r hσlen hσ h ⟨i, hi⟩]
    · simp [hi, caller, runWith_norm]

/-- Per-secret execution equality between `threshToSingleBLSWordForger` (with fixed share list
`σList`) and `wordThreshBLSOracle` (with the interpolated Shamir tail `r`). -/
private theorem runWith_threshToSingleBLS_fixed_eq (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [Fintype (P.G₀.Carrier (cfg.description n))] {cL kL : ℕ}
    (hlen : ∀ x : P.G₀.Carrier (cfg.description n),
      (P.G₀.encode (cfg.description n) x).length ≤
        threshReplyCap P.toPairingGroupFamily cL kL (cfg.description n))
    (A : WordThreshBLSForger P.toPairingGroupFamily)
    (α : ZMod (P.G₀.order (cfg.description n))) (σList : List ℕ)
    (hσlen : σList.length = cfg.threshold n) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let params := canonShamirParams (cfg.numParties n) (cfg.threshold n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let J := listToFinsetFin (cfg.numParties n) jList
    let hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
    let σJ : J → ZMod (P.G₀.order d) := fun j =>
      (lookupShareMod (P.G₀.order d) (jList.zip σList) j.val.val : ZMod (P.G₀.order d))
    let r := Shamir.interpCoeffs params J hJcard.le α σJ
    let pkWord := P.G₁.encode d (α • P.G₁.generator d)
    let commits := simCommitWords P.toPairingGroupFamily d (cfg.threshold n) pkWord jList σList
    let corruptShares := (σList.take (cfg.corrupt n).length).map (· % P.G₀.order d)
    let caller : ThreshToBLSCaller P.toPairingGroupFamily :=
      ⟨n, d, cfg.numParties n, cfg.corrupt n, jList, σList, commits, corruptShares⟩
    (ProbOracleComp.runWith (blsLoggedWordHandler P n d (P.G₁.toFamily.encScalar d α))
        (ProbOracleComp.simulate (threshToSingleBLSHandler P.toPairingGroupFamily cL kL caller)
          (A n d commits corruptShares)) ([], [])).map
        (fun res =>
          let a := res.1
          let s' := res.2
          (a, (s'.2, s'.1.map Prod.fst))) =
      ProbOracleComp.runWith
        (wordThreshBLSOracle P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
          (cfg.numParties_lt_order n) (cfg.corrupt n) α r)
        (A n d
          (List.ofFn fun k : Fin (cfg.threshold n + 1) =>
            P.G₁.encode d (Shamir.Feldman.commit params (P.G₁.generator d) r α k))
          ((cfg.corrupt n).map fun i =>
            if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0))
        ([], []) := by
  intro d params jList J hJcard σJ r pkWord commits corruptShares caller
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have ⟨hjnd, hjlt, hjlen⟩ : jList.Nodup ∧ (∀ j ∈ jList, j < cfg.numParties n) ∧
      jList.length = cfg.threshold n := extendCorruptList_cfg cfg n
  have hσ : ∀ idx (h1 : idx < jList.length) (h2 : idx < σList.length),
      (σList[idx] : ZMod (P.G₀.order d)) =
        Shamir.share params r α ⟨jList[idx], hjlt _ (List.getElem_mem h1)⟩ := by
    intro idx h1 h2
    have hmem : (⟨jList[idx], hjlt _ (List.getElem_mem h1)⟩ : Fin (cfg.numParties n)) ∈ J :=
      mem_listToFinsetFin.mpr (List.getElem_mem h1)
    rw [show Shamir.share params r α ⟨jList[idx], _⟩ = σJ ⟨⟨jList[idx], _⟩, hmem⟩ from
      Shamir.share_interpCoeffs params J hJcard.le α σJ ⟨⟨jList[idx], _⟩, hmem⟩]
    exact (lookupShareMod_zip_eq (q := P.G₀.order d) hjnd (by omega) h1 h2).symm
  have hcommits : commits = List.ofFn fun k : Fin (cfg.threshold n + 1) =>
      P.G₁.encode d (Shamir.Feldman.commit params (P.G₁.generator d) r α k) :=
    simCommitWords_eq_commit P.toPairingGroupFamily d (cfg.threshold_lt_numParties n)
      (cfg.numParties_lt_order n) hjnd hjlt hjlen α r hσlen hσ
  have hcorShares : corruptShares = (cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0 := by
    have hclen : (cfg.corrupt n).length ≤ σList.length := hσlen ▸ cfg.corrupt_length_le n
    apply List.ext_getElem (by simp [corruptShares, Nat.min_eq_left hclen])
    intro idx h1 h2
    have hidxC : idx < (cfg.corrupt n).length := by simpa using h2
    have hlti := cfg.corrupt_lt n _ (List.getElem_mem hidxC)
    simp only [corruptShares, List.getElem_map, List.getElem_take, hlti, ↓reduceDIte]
    have hidxS : idx < σList.length := lt_of_lt_of_le hidxC hclen
    rw [(ZMod.val_natCast (n := P.G₀.order d) σList[idx]).symm,
      hσ idx (hjlen.symm ▸ hσlen ▸ hidxS) hidxS]
    simp [jList, extendCorruptList, List.getElem_append_left hidxC]
  rw [hcommits, hcorShares, ProbOracleComp.runWith_simulate]
  simpa only [List.map_nil] using ProbOracleComp.runWith_map_state _ _
    (represent := fun s : List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d) =>
      (s.2, s.1.map Prod.fst))
    (fun q s => threshToBls_step_sim P cfg n hlen α r σList hσlen hσ commits corruptShares q s)
    (A n d _ _) ([], [])

private theorem eval_wordEufCmaGame_threshToSingleBLS_eq (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (n : ℕ)
    [∀ m, Fintype (P.G₀.Carrier (cfg.description m))] {cL kL : ℕ}
    (hlen : ∀ x : P.G₀.Carrier (cfg.description n),
      (P.G₀.encode (cfg.description n) x).length ≤
        threshReplyCap P.toPairingGroupFamily cL kL (cfg.description n))
    (A : WordThreshBLSForger P.toPairingGroupFamily) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let params := canonShamirParams (cfg.numParties n) (cfg.threshold n)
      (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    let J := listToFinsetFin (cfg.numParties n) jList
    let hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
    wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (P.blsNativeROMScheme n d)
        (threshToSingleBLSWordForger P cfg cL kL A n) =
      (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun αNat =>
        (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) (cfg.threshold n)).bind fun σFin =>
          let α : ZMod (P.G₀.order d) := αNat
          let σJ : J → ZMod (P.G₀.order d) := fun j =>
            (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val :
              ZMod (P.G₀.order d))
          wordThreshBLSEufCmaAt P cfg A n α (Shamir.interpCoeffs params J hJcard.le α σJ) := by
  intro d params jList J hJcard
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold wordEufCmaGame worldGame
  simp only [eval_world_worldRealize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [show (P.blsNativeROMScheme n d).keyGen = ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
      from rfl,
    PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.bind_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun αNat _ => ?_
  dsimp only [Function.comp_def]
  let α : ZMod (P.G₀.order d) := αNat
  rw [runWith_runLogged_routeWord_eq P n d (P.G₁.toFamily.encScalar d α)]
  dsimp only [threshToSingleBLSWordForger]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_replicate_iid, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun σFin _ => ?_
  have hfixed := runWith_threshToSingleBLS_fixed_eq P cfg n hlen A α (List.ofFn σFin)
    List.length_ofFn
  dsimp only [wordThreshBLSEufCmaAt, Function.comp_def]
  rw [← hfixed, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sigStar⟩, ⟨pairs, cache⟩⟩ _ => ?_
  dsimp only [Function.comp_def]
  rw [PMF.map]
  rfl

private def equivJ_of_extendCorruptList {N t : ℕ} {jList : List ℕ}
    (hnd : jList.Nodup) (hlt : ∀ j ∈ jList, j < N) (hjlen : jList.length = t) :
    Fin t ≃ listToFinsetFin N jList :=
  { toFun := fun k => ⟨⟨jList[k.val]'(by omega), hlt _ (List.getElem_mem _)⟩,
      mem_listToFinsetFin.mpr (List.getElem_mem _)⟩
    invFun := fun j =>
      ⟨jList.idxOf j.val.val, by
        rw [← hjlen]
        exact List.idxOf_lt_length_of_mem (mem_listToFinsetFin.mp j.property)⟩
    left_inv := fun k => Fin.ext (List.Nodup.idxOf_getElem hnd k.val (by omega))
    right_inv := fun j => Subtype.ext (Fin.ext (List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (mem_listToFinsetFin.mp j.property)))) }

private theorem map_iid_lookupShareMod (P : PairingGroupFamily)
    (cfg : ThreshBLSSchedule P) (n : ℕ) (μ : PMF (ZMod (P.G₀.order (cfg.description n)))) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    (PMF.iid μ (cfg.threshold n)).map
        (fun (f : Fin (cfg.threshold n) → ZMod (P.G₀.order d))
          (j : listToFinsetFin (cfg.numParties n) jList) =>
          (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn fun k => (f k).val)) j.val.val :
            ZMod (P.G₀.order d))) =
      PMF.pi fun _ : listToFinsetFin (cfg.numParties n) jList => μ := by
  intro d jList
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨hnd, hlt, hjlen⟩ := extendCorruptList_cfg cfg n
  let e : Fin (cfg.threshold n) ≃ listToFinsetFin (cfg.numParties n) jList :=
    equivJ_of_extendCorruptList hnd hlt hjlen
  have hfun : (fun (f : Fin (cfg.threshold n) → ZMod (P.G₀.order d))
        (j : listToFinsetFin (cfg.numParties n) jList) =>
        (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn fun k => (f k).val)) j.val.val :
          ZMod (P.G₀.order d))) = fun f j => f (e.symm j) := by
    funext f j
    let idx := (e.symm j).val
    have hidx1 : idx < jList.length := by rw [hjlen]; exact (e.symm j).isLt
    have hidx2 : idx < (List.ofFn fun k : Fin (cfg.threshold n) => (f k).val).length := by
      rw [List.length_ofFn]; exact (e.symm j).isLt
    have hget : jList[idx]'hidx1 = j.val.val := by simp [e, equivJ_of_extendCorruptList, idx]
    rw [← hget, lookupShareMod_zip_eq (q := P.G₀.order d) hnd
      (by rw [hjlen, List.length_ofFn]) hidx1 hidx2]
    simp [idx]
  rw [hfun]
  ext σ
  rw [PMF.map_apply, tsum_eq_single (fun k => σ (e k))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.iid_eq_pi, PMF.pi_apply]
    exact Equiv.prod_comp e fun j => μ (σ j)
  · intro f hf
    refine ite_eq_right fun hEq => absurd ?_ hf
    funext k
    exact Eq.symm (by simpa only [Equiv.symm_apply_apply] using congrFun hEq (e k))

private theorem lookupShareMod_ofFn_eq_val (P : PairingGroupFamily)
    (cfg : ThreshBLSSchedule P) (n : ℕ) (σFin : Fin (cfg.threshold n) → ℕ)
    (j : listToFinsetFin (cfg.numParties n)
      (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n))) :
    let d := cfg.description n
    let jList := extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)
    (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val : ZMod (P.G₀.order d)) =
      (lookupShareMod (P.G₀.order d)
        (jList.zip (List.ofFn fun k : Fin (cfg.threshold n) =>
          ((σFin k : ZMod (P.G₀.order d))).val))
        j.val.val : ZMod (P.G₀.order d)) := by
  intro d jList
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hnd : jList.Nodup := extendCorruptList_nodup (cfg.corrupt_nodup n)
  have hjlen : jList.length = cfg.threshold n :=
    extendCorruptList_length (cfg.threshold_lt_numParties n) (cfg.corrupt_nodup n)
      (cfg.corrupt_lt n) (cfg.corrupt_length_le n)
  obtain ⟨idx, hidx, hjget⟩ := List.mem_iff_getElem.mp (mem_listToFinsetFin.mp j.property)
  have hidx2 : idx < cfg.threshold n := hjlen ▸ hidx
  have hlen1 : jList.length = (List.ofFn σFin).length := by rw [hjlen, List.length_ofFn]
  have hlen2 : jList.length =
      (List.ofFn fun k : Fin (cfg.threshold n) => ((σFin k : ZMod (P.G₀.order d))).val).length := by
    rw [hjlen, List.length_ofFn]
  rw [← hjget,
    lookupShareMod_zip_eq (q := P.G₀.order d) hnd hlen1 hidx (by simpa using hidx2),
    lookupShareMod_zip_eq (q := P.G₀.order d) hnd hlen2 hidx (by simpa using hidx2)]
  simp

private theorem interpCoeffs_restrict_share {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) {J : Finset Party}
    (hJ : J.card = params.threshold) (α : F) (r : Shamir.Randomness params) :
    Shamir.interpCoeffs params J hJ.le α (fun j : J => Shamir.share params r α j) = r := by
  classical
  have hinj : Set.InjOn (fun j : J => params.point j.val) ↑(Finset.univ : Finset J) :=
    fun a _ b _ h => Subtype.ext (params.point_injective h)
  have hpoly : Shamir.Polynomial.tailPolynomial params.threshold r =
      Shamir.Polynomial.tailPolynomial params.threshold
        (Shamir.interpCoeffs params J hJ.le α fun j : J => Shamir.share params r α j) := by
    rw [Shamir.tailPolynomial_interpCoeffs]
    refine (Lagrange.eq_interpolate hinj (by
      simpa [hJ] using Shamir.Polynomial.tailPolynomial_degree_lt params.threshold r)).trans ?_
    refine (congrArg (Lagrange.interpolate Finset.univ (fun j : J => params.point j.val)) ?_).trans
      (Lagrange.eq_interpolate hinj (by
        simpa [hJ] using Shamir.interpTailPolynomial_degree_lt params J hJ.le α _)).symm
    funext j
    rw [Shamir.interpTailPolynomial_eval, Shamir.share, Shamir.Polynomial.sharingPolynomial_eval,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (params.point_nonzero j.val)]
  exact (Polynomial.degreeLTEquiv F params.threshold).symm.injective (Subtype.ext hpoly.symm)

/-- Concrete game-hop reduction bound: for any `cL, kL` bounding `(P.G₀.encode d x).length`,
`wordThreshBLSEufCmaGame` succeeds with probability at most `wordEufCmaGame` of
`threshToSingleBLSWordForger` against `P.blsNativeROMScheme`, plus
`(2 * cfg.threshold n) / 2 ^ n`. -/
theorem succProbability_wordThreshBLSEufCmaGame_le_bls (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ m, Fintype (P.G₀.Carrier (cfg.description m))]
    (cL kL : ℕ) (A : WordThreshBLSForger P.toPairingGroupFamily) (n : ℕ)
    (hlen : ∀ x : P.G₀.Carrier (cfg.description n),
      (P.G₀.encode (cfg.description n) x).length ≤
        threshReplyCap P.toPairingGroupFamily cL kL (cfg.description n)) :
    (Game.succProbability (wordThreshBLSEufCmaGame P cfg A n) : ℝ) ≤
      (Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (cfg.description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (cfg.description n))
        (threshToSingleBLSWordForger P cfg cL kL A n)) : ℝ) +
        (2 * cfg.threshold n : ℝ) / 2 ^ n := by
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let t := cfg.threshold n
  let params := canonShamirParams (cfg.numParties n) t
    (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let jList := extendCorruptList (cfg.numParties n) t (cfg.corrupt n)
  let J := listToFinsetFin (cfg.numParties n) jList
  have hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
  let idealGame : Game := (ProbComp.eval (P.G₁.toFamily.sampleExp n d)).bind fun αNat =>
    (PMF.uniformOfFintype (Shamir.Randomness params)).bind fun r =>
      wordThreshBLSEufCmaAt P cfg A n (αNat : ZMod (P.G₀.order d)) r
  let targetGame : Game := wordEufCmaGame ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (P.blsNativeROMScheme n d) (threshToSingleBLSWordForger P cfg cL kL A n)
  have h01 : Game.advantage (wordThreshBLSEufCmaGame P cfg A n) idealGame ≤ (t : ℝ≥0) / 2 ^ n := by
    unfold wordThreshBLSEufCmaGame
    simp only [ProbComp.eval_replicate_iid, PMF.bind_map]
    peel_binds αNat
    have hbd := P.G₀.advantage_bind_iid_sampleExp_le n d t
      (wordThreshBLSEufCmaAt P cfg A n (αNat : ZMod (P.G₀.order d)))
    rw [PMF.iid_uniformOfFintype] at hbd
    refine (congrArg (fun g => Game.advantage g _ ≤ _)
      (PMF.bind_congr_on_support _ _ _ fun a _ =>
        congrArg (wordThreshBLSEufCmaAt P cfg A n (αNat : ZMod (P.G₀.order d)))
          (funext fun k => ?_))).mpr hbd
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show k.val < cfg.threshold n from k.isLt, ↓reduceDIte, Option.getD_some]
    rfl
  have h12 : Game.advantage idealGame targetGame ≤ (t : ℝ≥0) / 2 ^ n := by
    dsimp only [targetGame]
    rw [eval_wordEufCmaGame_threshToSingleBLS_eq P cfg n hlen A, Game.advantage_comm]
    peel_binds αNat
    let α : ZMod (P.G₀.order d) := αNat
    let kFn : (Fin t → ZMod (P.G₀.order d)) → Game := fun f =>
      wordThreshBLSEufCmaAt P cfg A n α (Shamir.interpCoeffs params J hJcard.le α fun j =>
        (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn fun k : Fin t => (f k).val))
          j.val.val : ZMod (P.G₀.order d)))
    have hmid : (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) t).bind kFn =
        (PMF.uniformOfFintype (Shamir.Randomness params)).bind
          (wordThreshBLSEufCmaAt P cfg A n α) := by
      have h1 : (PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) t).bind kFn =
          (PMF.pi fun _ : J => PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun σJ =>
            wordThreshBLSEufCmaAt P cfg A n α (Shamir.interpCoeffs params J hJcard.le α σJ) := by
        rw [← map_iid_lookupShareMod P.toPairingGroupFamily cfg n, PMF.bind_map]
        rfl
      rw [h1, PMF.pi_uniformOfFintype,
        ← Shamir.uniformOfFintype_map_restrict_share params J hJcard.le α, PMF.bind_map]
      simp_rw [Function.comp_def, interpCoeffs_restrict_share params hJcard α]
    have hbd := P.G₀.advantage_bind_iid_sampleExp_le n d t kFn
    rw [hmid] at hbd
    refine (congrArg (fun g => Game.advantage g _ ≤ _)
      (PMF.bind_congr_on_support _ _ _ fun σFin _ => ?_)).mpr hbd
    dsimp only [kFn]
    congr 2
    funext j
    exact lookupShareMod_ofFn_eq_val P.toPairingGroupFamily cfg n σFin j
  have hcoe : (Game.advantage (wordThreshBLSEufCmaGame P cfg A n) targetGame : ℝ) ≤
      (2 * t : ℝ) / 2 ^ n := by
    game_trans idealGame using [h01, h12]
  rw [Game.coe_advantage] at hcoe
  linarith [(abs_le.mp hcoe).2]

/-! ### Asymptotic static-corruption threshold BLS EUF-CMA security from co-CDH -/

/-- **Static-corruption trusted-dealer per-message-freshness threshold BLS EUF-CMA security from
co-CDH**: an asymptotic security step toward [BonehShoup2023], §22.2 (Theorems 22.4–22.5, tracked
under `#5684` and `#5293`, not full Theorems 22.4–22.5: uses trusted Feldman dealing, deterministic
polynomial-time parameter schedule `cfg`, and per-message freshness rather than DKG or Attack Game
22.9 quota freshness). If `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (cfg.description n))` holds, then
threshold BLS satisfies `StaticThreshBLSEUFCMA P cfg` against every uniform strict oracle-PPT word
forger, by direct reduction (`threshToSingleBLSWordForger`) to
`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`. -/
theorem CoCDH.staticThreshBLSEUFCMA (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    [∀ n, Fintype (P.G₀.Carrier (cfg.description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (cfg.description n)) :
    StaticThreshBLSEUFCMA P cfg := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (cfg.description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using
        cfg.computableInPolyTime_description.polyBounded_length.exists_le)
  have htPB : PolynomiallyBounded cfg.threshold :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using
        cfg.computableInPolyTime_threshold.polyBounded_length.exists_le)
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPB
  obtain ⟨cL, kL, hlen⟩ := P.G₀.exists_length_encode_le
  intro A hA
  have hneg := hEuf.negligible (threshToSingleBLSWordForger P cfg cL kL A)
    (isOraclePPT_threshToSingleBLSWordForger P cfg cL kL hA)
  negligible using fun n =>
    succProbability_wordThreshBLSEufCmaGame_le_bls P cfg cL kL A n (hlen (cfg.description n))

/-! ### Exact per-key law bridge to typed `threshToSingleBLSForger` -/

/-- Route a `ThreshBLSOracleOp` query from a word machine into the typed threshold BLS oracle
specification `(Fin N × List Bool) ⊕ List Bool`, returning `[]` without making any oracle call on
out-of-range party indices `N ≤ i`. -/
private def routeThreshQuery (P : PairingGroupFamily) (d : P.G₀.Desc) (N : ℕ) :
    ThreshBLSOracleOp → List Bool →
      OracleComp (ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
        (P.G₀.Carrier d) (P.G₀.Carrier d)) (List Bool)
  | .hash, m =>
      P.G₀.encode d <$> OracleComp.query
        (spec := ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
          (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inr m)
  | .partialSign, payload =>
      let decoded := (Decoder.nat.pair Decoder.bits).decode payload
      if hi : decoded.1 < N then
        P.G₀.encode d <$> OracleComp.query
          (spec := ROMSignature.ForgerSpec (Fin N × List Bool) (List Bool)
            (P.G₀.Carrier d) (P.G₀.Carrier d)) (.inl (⟨decoded.1, hi⟩, decoded.2))
      else
        pure []

/-- Explicit-coin typed `ThreshBLSForger` obtained by replaying a coin-tape machine `machine` on
the encoded `ThreshBLSPublicInput`, routing its queries through `routeThreshQuery`, and decoding its
final signature word via `(P.decode₀ d ·).getD 0`. -/
noncomputable def savedCoinThreshForger (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (c deg budget n : ℕ) :
    let d := cfg.description n
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    ThreshBLSForger P.toPairingGroupFamily d
      (canonShamirParams (cfg.numParties n) (cfg.threshold n)
        (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
      (listToFinsetFin (cfg.numParties n) (cfg.corrupt n)) where
  Coins := List Bool
  coins := BitString.uniformList budget
  forge C corruptShares coins :=
    let d := cfg.description n
    let commitWords := List.ofFn fun idx : Fin (cfg.threshold n + 1) => P.G₁.encode d (C idx)
    let corruptShareNats := (cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then
        if hmem : (⟨i, hi⟩ : Fin (cfg.numParties n)) ∈
            listToFinsetFin (cfg.numParties n) (cfg.corrupt n) then
          (corruptShares ⟨⟨i, hi⟩, hmem⟩).val
        else 0
      else 0
    let input := encThreshBLSPublicInput P.toPairingGroupFamily
      ⟨n, d, commitWords, corruptShareNats⟩
    (fun outWord =>
      let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
      (decoded.1, (P.decode₀ d decoded.2).getD 0)) <$>
      machine.runCoins (routeThreshQuery P.toPairingGroupFamily d (cfg.numParties n))
        (coins.take (c * (input.length + 1) ^ deg)) input

private theorem run_routeThreshQuery_eq_wordThreshOracle (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (canonShamirParams N t ht hNq))
    (op : ThreshBLSOracleOp) (word : List Bool)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (OracleComp.interpret
        (threshBLSHandler P d (canonShamirParams N t ht hNq) (listToFinsetFin N corrupt) α r)
        (routeThreshQuery P d N op word)).run st =
      wordThreshBLSOracle P d ht hNq corrupt α r (op, word) st := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  cases op with
  | hash =>
    simp only [routeThreshQuery, wordThreshBLSOracle, threshBLSHandler, interp_norm]
    simp [StateT.run, Bind.bind, Pure.pure, Functor.map, pmf_norm]
  | partialSign =>
    simp only [routeThreshQuery, wordThreshBLSOracle]
    by_cases hi : ((Decoder.nat.pair Decoder.bits).decode word).1 < N
    · simp only [hi, ↓reduceDIte, interp_norm, threshBLSHandler]
      simp only [StateT.run, Bind.bind, Pure.pure, Functor.map, pmf_norm, mem_listToFinsetFin,
        List.contains_eq_mem, decide_eq_true_eq]
    · simp only [hi, ↓reduceDIte, interp_norm]
      rfl

private theorem runWith_runCoins_routeThreshQuery (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {N t : ℕ} (ht : t < N) (hNq : N < P.G₀.order d)
    (corrupt : List ℕ) (α : ZMod (P.G₀.order d))
    (r : letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
      Shamir.Randomness (canonShamirParams N t ht hNq))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (tape input : List Bool) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    (ProbOracleComp.runWith
      (wordThreshBLSOracle P.toPairingGroupFamily d ht hNq corrupt α r)
      (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) ([], [])).map
        (fun res =>
          let ⟨outWord, st⟩ := res
          let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
          ((decoded.1, (P.decode₀ d decoded.2).getD 0), st)) =
      (OracleComp.interpret
        (threshBLSHandler P.toPairingGroupFamily d (canonShamirParams N t ht hNq)
          (listToFinsetFin N corrupt) α r)
        ((fun outWord =>
            let decoded := (Decoder.bits.pair Decoder.bits).decode outWord
            (decoded.1, (P.decode₀ d decoded.2).getD 0)) <$>
          machine.runCoins (routeThreshQuery P.toPairingGroupFamily d N) tape input)).run
        ([], []) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let rawProg := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : ThreshBLSOracleOp × List Bool => List Bool)
      (op, w))
    tape input
  rw [show machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun req => ProbOracleComp.query req) rawProg by
      simp only [rawProg, MultiTapePTM.interpret_runCoins, OracleComp.interpret_query],
    show machine.runCoins (routeThreshQuery P.toPairingGroupFamily d N) tape input =
      OracleComp.interpret (fun req => routeThreshQuery P.toPairingGroupFamily d N req.1 req.2)
        rawProg by
      simp only [rawProg, MultiTapePTM.interpret_runCoins, OracleComp.interpret_query],
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret,
    OracleComp.interpret_map, StateT.run_map, OracleComp.interpret_interpret]
  congr 3
  funext ⟨op, w⟩ st
  rw [ProbOracleComp.interpret_query]
  exact (run_routeThreshQuery_eq_wordThreshOracle P.toPairingGroupFamily d ht hNq corrupt α r
    op w st).symm

/-- Exact per-key `PMF` law equality linking the certified word-level reduction
`threshToSingleBLSWordForger` to the typed reduction `threshToSingleBLSForger` instantiated at the
`sampleExp` share law and `savedCoinThreshForger`: for every secret key `α` and every machine
realizing `A` with coin budget `budget` on the supported `(cfg, n)` public inputs, running
`threshToSingleBLSWordForger` in the native BLS world (`forgerWorldImpl (P.blsNativeROMScheme n d)`)
and decoding the candidate signature word equals running `threshToSingleBLSForger` in the typed BLS
world (`P.blsTypedROMScheme d`). -/
theorem runWith_threshToSingleBLSWordForger_eq_typed (P : DecodablePairingGroupFamily)
    (cfg : ThreshBLSSchedule P.toPairingGroupFamily) (cL kL : ℕ)
    (A : WordThreshBLSForger P.toPairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control ThreshBLSOracleOp)
    (c deg budget n : ℕ) [Fintype (P.G₀.Carrier (cfg.description n))]
    (hlen : ∀ x : P.G₀.Carrier (cfg.description n),
      (P.G₀.encode (cfg.description n) x).length ≤
        threshReplyCap P.toPairingGroupFamily cL kL (cfg.description n))
    (hreal : ∀ (commits : List (List Bool)) (corruptShares : List ℕ),
      commits.length = cfg.threshold n + 1 →
      corruptShares.length = (cfg.corrupt n).length →
      ∀ (Store : Type)
        (oracle : ThreshBLSOracleOp × List Bool → StateT Store PMF (List Bool)) (s : Store),
        ProbOracleComp.runWith oracle
          (encProd encBits encBits <$> A n (cfg.description n) commits corruptShares) s =
          (BitString.uniformList budget).bind fun coins =>
            let input := encThreshBLSPublicInput P.toPairingGroupFamily
              ⟨n, cfg.description n, commits, corruptShares⟩
            ProbOracleComp.runWith oracle
              (machine.runCoins (fun op w => ProbOracleComp.query (op, w))
                (coins.take (c * (input.length + 1) ^ deg)) input) s)
    (α : ZMod (P.G₀.order (cfg.description n))) :
    (ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n (cfg.description n))
          (P.G₁.toFamily.encScalar (cfg.description n) α))
        (runLoggedForger (routeWordProgram
          ⟨P.G₀.encode (cfg.description n), P.G₀.encode_injective (cfg.description n)⟩
          (threshToSingleBLSWordForger P cfg cL kL A n
            (P.G₁.encode (cfg.description n) (α • P.G₁.generator (cfg.description n))))))
        []).map
        (fun res =>
          let ⟨⟨msig, pairs⟩, cache⟩ := res
          ((msig.1, (P.decode₀ (cfg.description n) msig.2).getD 0), cache, pairs.map Prod.fst)) =
      (threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
          (@canonShamirParams (P.G₀.order (cfg.description n))
            ⟨P.G₀.prime_order (cfg.description n)⟩
            (cfg.numParties n) (cfg.threshold n)
            (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
          (listToFinsetFin (cfg.numParties n) (cfg.corrupt n))
          (J := listToFinsetFin (cfg.numParties n)
            (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
          (subset_extendCorruptList_finset (cfg.corrupt n))
          (savedCoinThreshForger P cfg machine c deg budget n)
          ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).coins.bind fun coins =>
        (OracleComp.interpret
          (ROMSignature.handler (P.blsTypedROMScheme (cfg.description n)) α)
          ((threshToSingleBLSForger P.toPairingGroupFamily (cfg.description n)
            (@canonShamirParams (P.G₀.order (cfg.description n))
              ⟨P.G₀.prime_order (cfg.description n)⟩
              (cfg.numParties n) (cfg.threshold n)
              (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n))
            (listToFinsetFin (cfg.numParties n) (cfg.corrupt n))
            (J := listToFinsetFin (cfg.numParties n)
              (extendCorruptList (cfg.numParties n) (cfg.threshold n) (cfg.corrupt n)))
            (subset_extendCorruptList_finset (cfg.corrupt n))
            (savedCoinThreshForger P cfg machine c deg budget n)
            ((ProbComp.eval (P.G₀.sampleExp n (cfg.description n))).map
              (Nat.cast : ℕ → ZMod (P.G₀.order (cfg.description n))))).forge
            (α • P.G₁.generator (cfg.description n)) coins)).run ([], []) := by
  let d := cfg.description n
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let t := cfg.threshold n
  let params := canonShamirParams (cfg.numParties n) t
    (cfg.threshold_lt_numParties n) (cfg.numParties_lt_order n)
  let I := listToFinsetFin (cfg.numParties n) (cfg.corrupt n)
  let jList := extendCorruptList (cfg.numParties n) t (cfg.corrupt n)
  let J := listToFinsetFin (cfg.numParties n) jList
  let hIJ : I ⊆ J := subset_extendCorruptList_finset (cfg.corrupt n)
  let shareLaw : PMF (ZMod (P.G₀.order d)) :=
    (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))
  have hJcard : J.card = params.threshold := card_extendCorruptList_finset cfg n
  rw [run_threshToSingleBLSForger_eq P.toPairingGroupFamily d params I hIJ hJcard _ shareLaw α,
    runWith_runLogged_routeWord_eq P n d (P.G₁.toFamily.encScalar d α)]
  dsimp only [threshToSingleBLSWordForger, savedCoinThreshForger]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbComp.eval_replicate_iid, pmf_norm]
  have hpi : (PMF.iid (ProbComp.eval (P.G₀.sampleExp n d)) t).map
      (fun (σFin : Fin t → ℕ) (j : J) =>
        (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val :
          ZMod (P.G₀.order d))) = PMF.pi fun _ : J => shareLaw := by
    rw [← map_iid_lookupShareMod P.toPairingGroupFamily cfg n, PMF.iid_map, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun σFin => funext fun j =>
      lookupShareMod_ofFn_eq_val P.toPairingGroupFamily cfg n σFin j)
  simp_rw [← hpi, PMF.bind_map]
  pmf_swap with σFin
  dsimp only [Function.comp_def]
  let σJ : J → ZMod (P.G₀.order d) := fun j =>
    (lookupShareMod (P.G₀.order d) (jList.zip (List.ofFn σFin)) j.val.val : ZMod (P.G₀.order d))
  let r := Shamir.interpCoeffs params J hJcard.le α σJ
  let Store := List (List Bool × P.G₀.Carrier d) × List (List Bool)
  let post : (List Bool × List Bool) × Store → _ := fun ⟨⟨m, sig⟩, st⟩ =>
    ((m, (P.decode₀ d sig).getD 0), st)
  let postW : List Bool × Store → _ := fun ⟨w, st⟩ =>
    let dec := (Decoder.bits.pair Decoder.bits).decode w
    ((dec.1, (P.decode₀ d dec.2).getD 0), st)
  have hcomp : postW ∘ Prod.map (encProd encBits encBits) id = post := by
    funext ⟨⟨m, sig⟩, st⟩
    simp only [Function.comp_def, Prod.map, id_eq, post, postW,
      (Decoder.bits.pair Decoder.bits).decode_enc]
  refine (PMF.map_comp .. ▸ congrArg (PMF.map post) (runWith_threshToSingleBLS_fixed_eq P cfg n
    hlen A α (List.ofFn σFin) List.length_ofFn)).trans ?_
  rw [← hcomp, ← PMF.map_comp, ← ProbOracleComp.runWith_map,
    hreal _ _ List.length_ofFn (by simp), PMF.map_bind]
  peel_binds coins
  have hcorMatch : ((cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then
        if hmem : (⟨i, hi⟩ : Fin (cfg.numParties n)) ∈ I then (σJ ⟨⟨i, hi⟩, hIJ hmem⟩).val else 0
      else 0) = (cfg.corrupt n).map fun i =>
      if hi : i < cfg.numParties n then (Shamir.share params r α ⟨i, hi⟩).val else 0 :=
    List.map_congr_left fun i hiC => by
      have hi := cfg.corrupt_lt n i hiC
      have hmem : (⟨i, hi⟩ : Fin (cfg.numParties n)) ∈ I := mem_listToFinsetFin.mpr hiC
      simp only [hi, hmem, ↓reduceDIte, r]
      exact congrArg ZMod.val
        (Shamir.share_interpCoeffs params J hJcard.le α σJ ⟨⟨i, hi⟩, hIJ hmem⟩).symm
  rw [hcorMatch]
  exact runWith_runCoins_routeThreshQuery P d (cfg.threshold_lt_numParties n)
    (cfg.numParties_lt_order n) (cfg.corrupt n) α r machine _ _

end Cslib.Crypto.Protocols.Threshold.BLS
