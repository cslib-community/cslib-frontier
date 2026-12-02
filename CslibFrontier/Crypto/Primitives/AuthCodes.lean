/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import Mathlib.Data.Finset.Density

/-!
# Unconditional Authentication Codes

Simmons and Stinson information-theoretic authentication codes (`A`-codes), Cartesian codes,
deception-probability lower bounds, key-size lower bounds, and tight optimality of the affine
construction over a finite field via pairwise independent hashing.

Following Simmons (CRYPTO 1984, 1985) and Stinson (1990), an authentication code `AuthCode S M K`
encodes each source state `s : S` under key `k : K` as an authenticated message `c.encode k s : M`
injectively per key. An adversary attempts either impersonation (forging a message `m : M` before
observing traffic) or substitution (replacing an observed message `m : M` with `m' ≠ m`).

## Main definitions

* `Cslib.Crypto.Primitives.AuthCodes.AuthCode`: finite-key authentication code with injective
  per-key encoding.
* `Cslib.Crypto.Primitives.AuthCodes.AuthCode.valid`,
  `Cslib.Crypto.Primitives.AuthCodes.AuthCode.consistentKeys`: message validity and keys
  consistent with an observed message.
* `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.toAuthCode`: Cartesian authentication codes
  with explicit `(state, tag)` separation.
* `Cslib.Crypto.Primitives.AuthCodes.impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.subJointProb`,
  `Cslib.Crypto.Primitives.AuthCodes.subCondProb`: impersonation, joint substitution, and
  transcript-conditioned substitution probabilities under uniform keys.
* `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode` and
  `Cslib.Crypto.Primitives.AuthCodes.linearAuthCode`: optimal two-parameter affine Cartesian code
  and degenerate one-parameter linear code over a field `F`.

## Main results

* `Cslib.Crypto.Primitives.AuthCodes.subCondProb_mul_impProb`: Bayes conditioning identity relating
  `subCondProb`, `impProb`, and `subJointProb`.
* `Cslib.Crypto.Primitives.AuthCodes.sum_impProb` and
  `Cslib.Crypto.Primitives.AuthCodes.exists_impProb_ge`: Simmons impersonation sum identity
  `∑ m, impProb c m = |S|` and pigeonhole lower bound `|S| / |M| ≤ impProb c m`.
* `Cslib.Crypto.Primitives.AuthCodes.sum_subCondProb_erase` and
  `Cslib.Crypto.Primitives.AuthCodes.exists_subCondProb_ge`: conditional substitution sum identity
  `∑ m' ≠ m, subCondProb c m m' hm = |S| - 1` and lower bound `(|S| - 1) / (|M| - 1)`.
* `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sum_impProb`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.exists_impProb_ge`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sum_subCondProb`, and
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.exists_subCondProb_ge`: Cartesian deception
  bounds `1 / |T|`.
* `Cslib.Crypto.Primitives.AuthCodes.card_le_card_key_mul_source`,
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.card_tag_le_card_key`, and
  `Cslib.Crypto.Primitives.AuthCodes.CartesianAuthCode.sq_card_tag_le_card_key`: Stinson key-size
  lower bounds `|M| ≤ |K| * |S|`, `|T| ≤ |K|`, and `|T|^2 ≤ |K|`.
* `Cslib.Crypto.Primitives.AuthCodes.impProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.subCondProb_of_isPairwiseIndependentHash`,
  `Cslib.Crypto.Primitives.AuthCodes.isPairwiseIndependentHash_affineAuthCode`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_consistentKeys_nonempty`,
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_impProb`, and
  `Cslib.Crypto.Primitives.AuthCodes.affineAuthCode_subCondProb`: pairwise-independent Cartesian
  codes achieve `|F|⁻¹` impersonation and substitution probabilities, instantiated by
  `affineAuthCode F` via `Cslib.Probability.isPairwiseIndependentHash_affineHash`.
* `Cslib.Crypto.Primitives.AuthCodes.linearAuthCode_impProb_nonzero`,
  `Cslib.Crypto.Primitives.AuthCodes.linearAuthCode_impProb_zero`,
  `Cslib.Crypto.Primitives.AuthCodes.linearAuthCode_consistentKeys_nonempty`, and
  `Cslib.Crypto.Primitives.AuthCodes.linearAuthCode_subCondProb_eq_one`: linear tags fail both at
  `s = 0` (`impProb = 1`) and under substitution (`subCondProb = 1` for all `s ≠ 0`).

## Scope

This module covers unconditional information-theoretic bounds for finite authentication codes,
bridges to `Cslib.Probability.IsPairwiseIndependentHash`, the optimal affine field code, and the
linear counterexample. Confidentiality/secrecy, splitting attacks, multiple-message authentication,
and computational MACs are out of scope.
-/

public section

namespace Cslib.Crypto.Primitives.AuthCodes

open scoped ENNReal
open Cslib.Probability
open Cslib.Probability.PMF (uniformOfFintype uniformOfFinset toOuterMeasure_uniformOfFintype
  toOuterMeasure_uniformOfFinset)

variable {S M T K : Type*}

/-! ### Authentication Codes and Deception Probabilities -/

/-- An authentication code mapping source states `S` under keys `K` into authenticated messages
`M` injectively per key. -/
structure AuthCode (S M K : Type*) where
  /-- Authenticated encoding map `encode k s`. -/
  encode : K → S → M
  /-- Every key encodes distinct source states to distinct messages. -/
  encode_injective : ∀ k, Function.Injective (encode k)

namespace AuthCode

/-- A message `m : M` is valid under key `k : K` when it encodes some source state `s : S`. -/
@[expose] def valid (c : AuthCode S M K) (k : K) (m : M) : Prop :=
  ∃ s, c.encode k s = m

instance [Fintype S] [DecidableEq M] (c : AuthCode S M K) (k : K) (m : M) :
    Decidable (c.valid k m) :=
  inferInstanceAs (Decidable (∃ s, c.encode k s = m))

/-- All keys in `K` under which `m : M` is valid. -/
@[expose] def consistentKeys [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m : M) : Finset K :=
  Finset.univ.filter fun k => c.valid k m

end AuthCode

/-- A Cartesian authentication code where each authenticated message explicitly appends a tag
`tag k s : T` to the plaintext state `s : S`. -/
structure CartesianAuthCode (S T K : Type*) where
  /-- Tag generation function `tag k s`. -/
  tag : K → S → T

/-- View a Cartesian authentication code as an `AuthCode` encoding `s` as `(s, tag k s)`. -/
@[expose] def CartesianAuthCode.toAuthCode (c : CartesianAuthCode S T K) :
    AuthCode S (S × T) K where
  encode k s := (s, c.tag k s)
  encode_injective _ _ _ h := (Prod.mk.inj h).left

/-- Impersonation success probability of message `m` under a uniformly sampled key `k : K`. -/
@[expose] noncomputable def impProb [Fintype K] [Nonempty K]
    (c : AuthCode S M K) (m : M) : ℝ≥0∞ :=
  (uniformOfFintype K).toOuterMeasure {k | c.valid k m}

/-- Joint probability that a uniformly sampled key `k : K` validates both `m` and `m'`. -/
@[expose] noncomputable def subJointProb [Fintype K] [Nonempty K]
    (c : AuthCode S M K) (m m' : M) : ℝ≥0∞ :=
  (uniformOfFintype K).toOuterMeasure {k | c.valid k m ∧ c.valid k m'}

/-- Conditional substitution probability that `m'` is valid given a uniformly chosen key from the
nonempty set `c.consistentKeys m`. -/
@[expose] noncomputable def subCondProb [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) : ℝ≥0∞ :=
  (uniformOfFinset (c.consistentKeys m) hm).toOuterMeasure {k | c.valid k m'}

private theorem impProb_eq_card_mul_inv [Fintype K] [Nonempty K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m : M) :
    impProb c m = ((c.consistentKeys m).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  simpa [impProb, AuthCode.consistentKeys] using
    toOuterMeasure_uniformOfFintype {k : K | c.valid k m}

private theorem subCondProb_eq_card_mul_inv [Fintype K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) :
    subCondProb c m m' hm =
      (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) *
        ((c.consistentKeys m).card : ℝ≥0∞)⁻¹ := by
  classical
  simpa [subCondProb] using
    toOuterMeasure_uniformOfFinset (c.consistentKeys m) hm {k : K | c.valid k m'}

/-- Bayes conditioning identity: `subCondProb c m m' hm * impProb c m = subJointProb c m m'`. -/
theorem subCondProb_mul_impProb [Fintype K] [Nonempty K] [Fintype S] [DecidableEq M]
    (c : AuthCode S M K) (m m' : M) (hm : (c.consistentKeys m).Nonempty) :
    subCondProb c m m' hm * impProb c m = subJointProb c m m' := by
  classical
  rw [subCondProb_eq_card_mul_inv, impProb_eq_card_mul_inv, subJointProb,
    toOuterMeasure_uniformOfFintype]
  have hpos : ((c.consistentKeys m).card : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr hm.card_pos.ne'
  have htop : ((c.consistentKeys m).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset :
      Finset.univ.filter (fun k : K => k ∈ {k | c.valid k m ∧ c.valid k m'}) =
        (c.consistentKeys m).filter fun k => c.valid k m' := by
    ext k
    simp [AuthCode.consistentKeys]
  calc
    (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) *
          ((c.consistentKeys m).card : ℝ≥0∞)⁻¹ *
        (((c.consistentKeys m).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹)
        = (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) *
            (((c.consistentKeys m).card : ℝ≥0∞)⁻¹ * ((c.consistentKeys m).card : ℝ≥0∞)) *
            (Fintype.card K : ℝ≥0∞)⁻¹ := by ring
    _ = ((Finset.univ.filter fun k : K =>
          k ∈ {k | c.valid k m ∧ c.valid k m'}).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.inv_mul_cancel hpos htop, mul_one, hset]

/-! ### Counting Identities and Simmons/Stinson Lower Bounds -/

private theorem exists_div_card_le_of_sum_eq {ι : Type*}
    (s : Finset ι) (hne : s.Nonempty) (f : ι → ℝ≥0∞) (c : ℝ≥0∞)
    (hc : c ≠ ⊤) (hsum : ∑ i ∈ s, f i = c) :
    ∃ i ∈ s, c / (s.card : ℝ≥0∞) ≤ f i := by
  by_contra hlt
  push Not at hlt
  have htop : ∀ i ∈ s, f i ≠ ⊤ := fun i hi => ne_top_of_lt (lt_of_lt_of_le (hlt i hi) le_top)
  have hb_top : c / (s.card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top hc (Nat.cast_ne_zero.mpr hne.card_pos.ne')
  have hstrict :
      ∑ i ∈ s, (f i).toNNReal < ∑ _i ∈ s, (c / (s.card : ℝ≥0∞)).toNNReal :=
    Finset.sum_lt_sum
      (fun i hi => le_of_lt ((ENNReal.toNNReal_lt_toNNReal (htop i hi) hb_top).mpr (hlt i hi)))
      ⟨hne.choose, hne.choose_spec,
        (ENNReal.toNNReal_lt_toNNReal (htop _ hne.choose_spec) hb_top).mpr
          (hlt _ hne.choose_spec)⟩
  have hlhs : ((∑ i ∈ s, (f i).toNNReal : NNReal) : ℝ≥0∞) = c := by
    rw [ENNReal.ofNNReal_finsetSum,
      Finset.sum_congr rfl fun i hi => ENNReal.coe_toNNReal (htop i hi), hsum]
  have hrhs : ((∑ _i ∈ s, (c / (s.card : ℝ≥0∞)).toNNReal : NNReal) : ℝ≥0∞) = c := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_toNNReal hb_top, div_eq_mul_inv, mul_comm c _, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hne.card_pos.ne')
        (ENNReal.natCast_ne_top _),
      one_mul]
  have hcast :
      ((∑ i ∈ s, (f i).toNNReal : NNReal) : ℝ≥0∞) <
        ((∑ _i ∈ s, (c / (s.card : ℝ≥0∞)).toNNReal : NNReal) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hstrict
  rw [hlhs, hrhs] at hcast
  exact lt_irrefl c hcast

private theorem eq_of_sum_eq_card_mul_of_le {ι : Type*} [Fintype ι]
    (f : ι → ℝ≥0∞) (b : ℝ≥0∞) (hb : b ≠ ⊤)
    (hsum : ∑ i : ι, f i = (Fintype.card ι : ℝ≥0∞) * b)
    (hle : ∀ i : ι, f i ≤ b) (i : ι) : f i = b := by
  by_contra hne
  have hlt : f i < b := lt_of_le_of_ne (hle i) hne
  have htop : ∀ j : ι, f j ≠ ⊤ := fun j =>
    ne_top_of_lt (lt_of_le_of_lt (hle j) (lt_top_iff_ne_top.mpr hb))
  have hstrict : ∑ j : ι, (f j).toNNReal < ∑ _j : ι, b.toNNReal :=
    Finset.sum_lt_sum
      (fun j _ => (ENNReal.toNNReal_le_toNNReal (htop j) hb).mpr (hle j))
      ⟨i, Finset.mem_univ i, (ENNReal.toNNReal_lt_toNNReal (htop i) hb).mpr hlt⟩
  have hcast :
      ((∑ j : ι, (f j).toNNReal : NNReal) : ℝ≥0∞) <
        ((∑ _j : ι, b.toNNReal : NNReal) : ℝ≥0∞) :=
    ENNReal.coe_lt_coe.mpr hstrict
  have hlhs : ((∑ j : ι, (f j).toNNReal : NNReal) : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) * b := by
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_congr rfl fun j _ => ENNReal.coe_toNNReal (htop j),
      hsum]
  have hrhs : ((∑ _j : ι, b.toNNReal : NNReal) : ℝ≥0∞) = (Fintype.card ι : ℝ≥0∞) * b := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_toNNReal hb]
  rw [hlhs, hrhs] at hcast
  exact lt_irrefl _ hcast

private theorem card_filter_valid_eq [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (k : K) :
    (Finset.univ.filter fun m : M => c.valid k m).card = Fintype.card S := by
  have himg : Finset.univ.filter (fun m : M => c.valid k m) = Finset.univ.image (c.encode k) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨_, s, hs⟩ => ⟨s, Finset.mem_univ s, hs⟩,
      fun ⟨s, _, hs⟩ => ⟨Finset.mem_univ m, s, hs⟩⟩
  rw [himg, Finset.card_image_of_injective Finset.univ (c.encode_injective k), Finset.card_univ]

/-- **Simmons impersonation sum identity**: summing impersonation probabilities over all messages
in `M` equals `|S|`. -/
theorem sum_impProb [Fintype K] [Nonempty K] [Fintype S] [Fintype M]
    (c : AuthCode S M K) :
    ∑ m : M, impProb c m = (Fintype.card S : ℝ≥0∞) := by
  classical
  simp only [impProb_eq_card_mul_inv]
  rw [← Finset.sum_mul]
  have hcount :
      ∑ m : M, ((c.consistentKeys m).card : ℝ≥0∞) =
        ∑ k : K, ((Finset.univ.filter fun m : M => c.valid k m).card : ℝ≥0∞) := by
    exact_mod_cast
      (calc
        ∑ m : M, (c.consistentKeys m).card
            = ∑ m : M, ∑ k : K, (if c.valid k m then 1 else 0) := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [AuthCode.consistentKeys, Finset.card_filter]
        _ = ∑ k : K, ∑ m : M, (if c.valid k m then 1 else 0) := Finset.sum_comm
        _ = ∑ k : K, (Finset.univ.filter fun m : M => c.valid k m).card := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.card_filter])
  rw [hcount]
  simp only [card_filter_valid_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_assoc, mul_comm (Fintype.card S : ℝ≥0∞), ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _),
    one_mul]

/-- **Simmons impersonation lower bound**: there always exists a message `m : M` whose
impersonation probability is at least `|S| / |M|`. -/
theorem exists_impProb_ge [Fintype K] [Nonempty K] [Fintype S] [Fintype M] [Nonempty M]
    (c : AuthCode S M K) :
    ∃ m : M, (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) ≤ impProb c m := by
  have h := exists_div_card_le_of_sum_eq (Finset.univ : Finset M) Finset.univ_nonempty
    (impProb c) (Fintype.card S : ℝ≥0∞) (ENNReal.natCast_ne_top _) (sum_impProb c)
  rcases h with ⟨m, _, hm⟩
  exact ⟨m, by simpa using hm⟩

/-- **Simmons substitution sum identity**: conditioned on any valid message `m`, summing
`subCondProb` over all distinct messages `m' ≠ m` equals `|S| - 1`. -/
theorem sum_subCondProb_erase [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (c : AuthCode S M K) (m : M) (hm : (c.consistentKeys m).Nonempty) :
    ∑ m' ∈ Finset.univ.erase m, subCondProb c m m' hm = ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) := by
  simp only [subCondProb_eq_card_mul_inv]
  rw [← Finset.sum_mul]
  have hswap :
      ∑ m' ∈ Finset.univ.erase m, ((c.consistentKeys m).filter fun k => c.valid k m').card =
        ∑ k ∈ c.consistentKeys m,
          ((Finset.univ.erase m).filter fun m' => c.valid k m').card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcard : ∀ k ∈ c.consistentKeys m,
      ((Finset.univ.erase m).filter fun m' => c.valid k m').card = Fintype.card S - 1 := by
    intro k hk
    have hvm : c.valid k m := (Finset.mem_filter.mp hk).right
    have himg :
        (Finset.univ.erase m).filter (fun m' => c.valid k m') =
          (Finset.univ.filter fun m' : M => c.valid k m').erase m := by
      ext m'
      simp [Finset.mem_erase, and_comm]
    rw [himg, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩),
      card_filter_valid_eq]
  have hnat :
      ∑ m' ∈ Finset.univ.erase m, ((c.consistentKeys m).filter fun k => c.valid k m').card =
        (c.consistentKeys m).card * (Fintype.card S - 1) := by
    rw [hswap, Finset.sum_congr rfl fun k hk => hcard k hk, Finset.sum_const, smul_eq_mul]
  have hcast :
      ∑ m' ∈ Finset.univ.erase m,
          (((c.consistentKeys m).filter fun k => c.valid k m').card : ℝ≥0∞) =
        ((c.consistentKeys m).card : ℝ≥0∞) * ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  rw [hcast, mul_comm ((c.consistentKeys m).card : ℝ≥0∞), mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.card_pos.ne')
      (ENNReal.natCast_ne_top _),
    mul_one]

/-- **Simmons substitution lower bound**: when `1 < |M|`, for every observable message `m` there
exists `m' ≠ m` whose conditional substitution probability is at least `(|S| - 1) / (|M| - 1)`. -/
theorem exists_subCondProb_ge [Fintype K] [Fintype S] [Fintype M] [DecidableEq M]
    (hM : 1 < Fintype.card M) (c : AuthCode S M K) (m : M)
    (hm : (c.consistentKeys m).Nonempty) :
    ∃ m' ≠ m, ((Fintype.card S - 1 : ℕ) : ℝ≥0∞) / ((Fintype.card M - 1 : ℕ) : ℝ≥0∞) ≤
      subCondProb c m m' hm := by
  have : Nonempty M := ⟨m⟩
  have hcard_erase : (Finset.univ.erase m).card = Fintype.card M - 1 := by
    simp [Finset.card_erase_of_mem]
  have hne : (Finset.univ.erase m).Nonempty :=
    Finset.card_pos.mp (by rw [hcard_erase]; omega)
  have h := exists_div_card_le_of_sum_eq (Finset.univ.erase m) hne
    (fun m' => subCondProb c m m' hm) ((Fintype.card S - 1 : ℕ) : ℝ≥0∞)
    (ENNReal.natCast_ne_top _) (sum_subCondProb_erase c m hm)
  rcases h with ⟨m', hm', hle⟩
  rw [hcard_erase] at hle
  exact ⟨m', (Finset.mem_erase.mp hm').left, hle⟩

namespace CartesianAuthCode

/-- For every source state `s`, impersonation probabilities across tags sum to `1` in a Cartesian
authentication code. -/
theorem sum_impProb [Fintype K] [Nonempty K] [Fintype T]
    (c : CartesianAuthCode S T K) (s : S) :
    ∑ t : T, impProb c.toAuthCode (s, t) = 1 := by
  classical
  have hpart : ∀ k : K,
      ∑ t : T, (if c.toAuthCode.valid k (s, t) then 1 else 0) = 1 := by
    intro k
    have hiff : ∀ t : T, c.toAuthCode.valid k (s, t) ↔ t = c.tag k s := by
      intro t
      simp [AuthCode.valid, CartesianAuthCode.toAuthCode, eq_comm]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnat :
      ∑ t : T, (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card =
        Fintype.card K := by
    calc
      ∑ t : T, (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card
          = ∑ t : T, ∑ k : K, (if c.toAuthCode.valid k (s, t) then 1 else 0) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.card_filter]
      _ = ∑ k : K, ∑ t : T, (if c.toAuthCode.valid k (s, t) then 1 else 0) := Finset.sum_comm
      _ = Fintype.card K := by
            simp only [hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hterm : ∀ t : T,
      impProb c.toAuthCode (s, t) =
        ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
    intro t
    simpa [impProb] using toOuterMeasure_uniformOfFintype {k : K | c.toAuthCode.valid k (s, t)}
  simp only [hterm]
  rw [← Finset.sum_mul]
  have hcast :
      (∑ t : T, ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞)) =
        (Fintype.card K : ℝ≥0∞) := by
    exact_mod_cast hnat
  rw [hcast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)]

/-- For every source state `s` in a Cartesian code, some tag `t : T` achieves impersonation
probability at least `|T|⁻¹`. -/
theorem exists_impProb_ge [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    (c : CartesianAuthCode S T K) (s : S) :
    ∃ t : T, (Fintype.card T : ℝ≥0∞)⁻¹ ≤ impProb c.toAuthCode (s, t) := by
  have h := exists_div_card_le_of_sum_eq (Finset.univ : Finset T) Finset.univ_nonempty
    (fun t => impProb c.toAuthCode (s, t)) 1 ENNReal.one_ne_top (sum_impProb c s)
  rcases h with ⟨t, _, ht⟩
  refine ⟨t, ?_⟩
  simpa [one_div] using ht

/-- Conditioned on a valid Cartesian message `(s, t)`, substitution probabilities across tags for
any target state `s'` sum to `1`. -/
theorem sum_subCondProb [Fintype K] [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (c : CartesianAuthCode S T K) (s s' : S) (t : T)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    ∑ t' : T, subCondProb c.toAuthCode (s, t) (s', t') hm = 1 := by
  simp only [subCondProb_eq_card_mul_inv]
  rw [← Finset.sum_mul]
  have hpart : ∀ k : K,
      ∑ t' : T, (if c.toAuthCode.valid k (s', t') then 1 else 0) = 1 := by
    intro k
    have hiff : ∀ t' : T, c.toAuthCode.valid k (s', t') ↔ t' = c.tag k s' := by
      intro t'
      simp [AuthCode.valid, CartesianAuthCode.toAuthCode, eq_comm]
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnat :
      ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', t')).card =
        (c.toAuthCode.consistentKeys (s, t)).card := by
    calc
      ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
            fun k => c.toAuthCode.valid k (s', t')).card
          = ∑ t' : T, ∑ k ∈ c.toAuthCode.consistentKeys (s, t),
              (if c.toAuthCode.valid k (s', t') then 1 else 0) := by
            refine Finset.sum_congr rfl fun t' _ => ?_
            rw [Finset.card_filter]
      _ = ∑ k ∈ c.toAuthCode.consistentKeys (s, t),
            ∑ t' : T, (if c.toAuthCode.valid k (s', t') then 1 else 0) := Finset.sum_comm
      _ = (c.toAuthCode.consistentKeys (s, t)).card := by
            simp only [hpart, Finset.sum_const, smul_eq_mul, mul_one]
  have hcast :
      ∑ t' : T, (((c.toAuthCode.consistentKeys (s, t)).filter
          fun k => c.toAuthCode.valid k (s', t')).card : ℝ≥0∞) =
        ((c.toAuthCode.consistentKeys (s, t)).card : ℝ≥0∞) := by
    exact_mod_cast hnat
  rw [hcast, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm.card_pos.ne')
    (ENNReal.natCast_ne_top _)]

/-- Conditioned on a valid Cartesian message `(s, t)`, for every target state `s'` some tag `t'`
achieves conditional substitution probability at least `|T|⁻¹`. -/
theorem exists_subCondProb_ge [Fintype K] [Fintype S] [DecidableEq S]
    [Fintype T] [Nonempty T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (s s' : S) (t : T) (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    ∃ t' : T, (Fintype.card T : ℝ≥0∞)⁻¹ ≤ subCondProb c.toAuthCode (s, t) (s', t') hm := by
  have h := exists_div_card_le_of_sum_eq (Finset.univ : Finset T) Finset.univ_nonempty
    (fun t' => subCondProb c.toAuthCode (s, t) (s', t') hm) 1 ENNReal.one_ne_top
    (sum_subCondProb c s s' t hm)
  rcases h with ⟨t', _, ht'⟩
  refine ⟨t', ?_⟩
  simpa [one_div] using ht'

end CartesianAuthCode

/-! ### Stinson Key-Size Lower Bounds -/

/-- **Stinson key-size bound (general A-codes)**: any authentication code achieving
`impProb c m ≤ |S| / |M|` across all `m : M` satisfies `|M| ≤ |K| * |S|`. -/
theorem card_le_card_key_mul_source [Fintype K] [Nonempty K] [Fintype S] [Nonempty S]
    [Fintype M] [Nonempty M] (c : AuthCode S M K)
    (hopt : ∀ m : M, impProb c m ≤ (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) :
    Fintype.card M ≤ Fintype.card K * Fintype.card S := by
  classical
  have hmul : (Fintype.card M : ℝ≥0∞) *
      ((Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞)) = (Fintype.card S : ℝ≥0∞) := by
    rw [div_eq_mul_inv, mul_comm (Fintype.card S : ℝ≥0∞), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _),
      one_mul]
  have hb_top : (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have heq : ∀ m : M, impProb c m = (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) :=
    eq_of_sum_eq_card_mul_of_le (impProb c) _ hb_top ((sum_impProb c).trans hmul.symm) hopt
  have hpos : ∀ m : M, 1 ≤ (c.consistentKeys m).card := by
    intro m
    by_contra hm0
    have hzero : (c.consistentKeys m).card = 0 := by omega
    have hz : impProb c m = 0 := by simp [impProb_eq_card_mul_inv, hzero]
    rw [heq m] at hz
    have hne : (Fintype.card S : ℝ≥0∞) / (Fintype.card M : ℝ≥0∞) ≠ 0 :=
      ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
        ENNReal.natCast_ne_top _⟩
    exact hne hz
  calc
    Fintype.card M
        = ∑ _m : M, 1 := by simp
    _ ≤ ∑ m : M, (c.consistentKeys m).card :=
          Finset.sum_le_sum fun m _ => hpos m
    _ = ∑ k : K, (Finset.univ.filter fun m : M => c.valid k m).card := by
          simp only [AuthCode.consistentKeys, Finset.card_filter]
          exact Finset.sum_comm
    _ = Fintype.card K * Fintype.card S := by
          simp [card_filter_valid_eq]

namespace CartesianAuthCode

private theorem card_consistentKeys_of_impProb_le [Fintype K] [Nonempty K]
    [Fintype T] [Nonempty T] (c : CartesianAuthCode S T K)
    (s : S) (hopt : ∀ t : T, impProb c.toAuthCode (s, t) ≤ (Fintype.card T : ℝ≥0∞)⁻¹)
    (t : T) [DecidablePred fun k : K => c.toAuthCode.valid k (s, t)] :
    (Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card * Fintype.card T =
      Fintype.card K := by
  have hmul : (Fintype.card T : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have heq : impProb c.toAuthCode (s, t) = (Fintype.card T : ℝ≥0∞)⁻¹ :=
    eq_of_sum_eq_card_mul_of_le (fun u => impProb c.toAuthCode (s, u))
      (Fintype.card T : ℝ≥0∞)⁻¹
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      ((sum_impProb c s).trans hmul.symm) hopt t
  have himp :
      impProb c.toAuthCode (s, t) =
        ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) *
          (Fintype.card K : ℝ≥0∞)⁻¹ := by
    classical
    simpa [impProb] using toOuterMeasure_uniformOfFintype {k : K | c.toAuthCode.valid k (s, t)}
  rw [himp] at heq
  have hmulK :
      ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) =
        (Fintype.card K : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ := by
    calc
      ((Finset.univ.filter fun k : K => c.toAuthCode.valid k (s, t)).card : ℝ≥0∞)
          = (((Finset.univ.filter fun k : K =>
              c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) * (Fintype.card K : ℝ≥0∞)⁻¹) *
              (Fintype.card K : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), mul_one]
      _ = (Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card K : ℝ≥0∞) := by rw [heq]
      _ = (Fintype.card K : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ := mul_comm _ _
  have hcast :
      (((Finset.univ.filter fun k : K =>
          c.toAuthCode.valid k (s, t)).card * Fintype.card T : ℕ) : ℝ≥0∞) =
        (Fintype.card K : ℝ≥0∞) := by
    calc
      (((Finset.univ.filter fun k : K =>
          c.toAuthCode.valid k (s, t)).card * Fintype.card T : ℕ) : ℝ≥0∞)
          = ((Finset.univ.filter fun k : K =>
              c.toAuthCode.valid k (s, t)).card : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞) := by
            push_cast; rfl
      _ = ((Fintype.card K : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹) * (Fintype.card T : ℝ≥0∞) := by
            rw [hmulK]
      _ = (Fintype.card K : ℝ≥0∞) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
              (ENNReal.natCast_ne_top _), mul_one]
  exact Nat.cast_injective hcast

/-- **Stinson impersonation key-size bound (Cartesian codes)**: any Cartesian code with
`impProb ≤ |T|⁻¹` across all tags for some `s : S` satisfies `|T| ≤ |K|`. -/
theorem card_tag_le_card_key [Fintype K] [Nonempty K] [Fintype T] [Nonempty T]
    (c : CartesianAuthCode S T K) (s : S)
    (himp : ∀ t : T, impProb c.toAuthCode (s, t) ≤ (Fintype.card T : ℝ≥0∞)⁻¹) :
    Fintype.card T ≤ Fintype.card K := by
  classical
  have hprod := card_consistentKeys_of_impProb_le c s himp (Classical.arbitrary T)
  have hpos :
      0 < (Finset.univ.filter fun k : K =>
        c.toAuthCode.valid k (s, Classical.arbitrary T)).card := by
    by_contra h0
    have hz :
        (Finset.univ.filter fun k : K =>
          c.toAuthCode.valid k (s, Classical.arbitrary T)).card = 0 := by omega
    rw [hz, zero_mul] at hprod
    exact Fintype.card_ne_zero hprod.symm
  calc
    Fintype.card T = 1 * Fintype.card T := (one_mul _).symm
    _ ≤ (Finset.univ.filter fun k : K =>
          c.toAuthCode.valid k (s, Classical.arbitrary T)).card * Fintype.card T :=
          Nat.mul_le_mul_right _ hpos
    _ = Fintype.card K := hprod

/-- **Stinson key-size bound (Cartesian codes)**: any Cartesian code achieving `impProb ≤ |T|⁻¹`
and `subCondProb ≤ |T|⁻¹` from `(s, t)` to `s'` satisfies `|T| ^ 2 ≤ |K|`. -/
theorem sq_card_tag_le_card_key [Fintype K] [Nonempty K] [Fintype S] [DecidableEq S]
    [Fintype T] [Nonempty T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (s s' : S) (t : T)
    (himp : ∀ u : T, impProb c.toAuthCode (s, u) ≤ (Fintype.card T : ℝ≥0∞)⁻¹)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty)
    (hsub : ∀ t' : T, subCondProb c.toAuthCode (s, t) (s', t') hm ≤ (Fintype.card T : ℝ≥0∞)⁻¹) :
    Fintype.card T ^ 2 ≤ Fintype.card K := by
  have hmul : (Fintype.card T : ℝ≥0∞) * (Fintype.card T : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  have heq : ∀ t' : T,
      subCondProb c.toAuthCode (s, t) (s', t') hm = (Fintype.card T : ℝ≥0∞)⁻¹ :=
    eq_of_sum_eq_card_mul_of_le (fun t' => subCondProb c.toAuthCode (s, t) (s', t') hm)
      (Fintype.card T : ℝ≥0∞)⁻¹
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      ((sum_subCondProb c s s' t hm).trans hmul.symm) hsub
  have hpos : ∀ t' : T,
      1 ≤ ((c.toAuthCode.consistentKeys (s, t)).filter
        fun k => c.toAuthCode.valid k (s', t')).card := by
    intro t'
    by_contra h0
    have hz : ((c.toAuthCode.consistentKeys (s, t)).filter
        fun k => c.toAuthCode.valid k (s', t')).card = 0 := by omega
    have hzero : subCondProb c.toAuthCode (s, t) (s', t') hm = 0 := by
      simp [subCondProb_eq_card_mul_inv, hz]
    rw [heq t'] at hzero
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _) hzero
  have hsub_le : Fintype.card T ≤ (c.toAuthCode.consistentKeys (s, t)).card := by
    calc
      Fintype.card T
          = ∑ _t' : T, 1 := by simp
      _ ≤ ∑ t' : T, ((c.toAuthCode.consistentKeys (s, t)).filter
            fun k => c.toAuthCode.valid k (s', t')).card :=
            Finset.sum_le_sum fun t' _ => hpos t'
      _ = ∑ k ∈ c.toAuthCode.consistentKeys (s, t),
            (Finset.univ.filter fun t' : T => c.toAuthCode.valid k (s', t')).card := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
      _ = (c.toAuthCode.consistentKeys (s, t)).card := by
            have h1 : ∀ k : K,
                (Finset.univ.filter fun t' : T => c.toAuthCode.valid k (s', t')).card = 1 := by
              intro k
              have hiff : ∀ t' : T, c.toAuthCode.valid k (s', t') ↔ t' = c.tag k s' := by
                intro t'
                simp [AuthCode.valid, CartesianAuthCode.toAuthCode, eq_comm]
              simp only [hiff, Finset.filter_eq', Finset.mem_univ, ↓reduceIte,
                Finset.card_singleton]
            simp [h1]
  have hprod : (c.toAuthCode.consistentKeys (s, t)).card * Fintype.card T = Fintype.card K :=
    card_consistentKeys_of_impProb_le c s himp t
  calc
    Fintype.card T ^ 2
        = Fintype.card T * Fintype.card T := sq _
    _ ≤ (c.toAuthCode.consistentKeys (s, t)).card * Fintype.card T :=
          Nat.mul_le_mul_right _ hsub_le
    _ = Fintype.card K := hprod

end CartesianAuthCode

/-! ### Pairwise-Independent Hashes and Optimal Affine Construction -/

private theorem card_filter_eq_inv_of_dens_eq {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Prop) [DecidablePred P] (n : ℕ) (hn : 0 < n)
    (hd : Finset.dens (Finset.univ.filter P) = (n : ℚ≥0)⁻¹) :
    ((Finset.univ.filter P).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ = (n : ℝ≥0∞)⁻¹ := by
  have hrat : ((Finset.univ.filter P).card : ℚ≥0) / (Fintype.card α : ℚ≥0) = (n : ℚ≥0)⁻¹ := by
    simpa [Finset.dens_eq_card_div_card] using hd
  have hn_q : (n : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hα_q : (Fintype.card α : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (Finset.univ.filter P).card * n = Fintype.card α := by
    have hq : ((Finset.univ.filter P).card : ℚ≥0) * n = Fintype.card α := by
      have hdiv := (div_eq_iff hα_q).mp hrat
      calc
        ((Finset.univ.filter P).card : ℚ≥0) * n
            = ((n : ℚ≥0)⁻¹ * Fintype.card α) * n := by rw [hdiv]
        _ = ((n : ℚ≥0)⁻¹ * n) * Fintype.card α := by ring
        _ = Fintype.card α := by rw [inv_mul_cancel₀ hn_q, one_mul]
    exact_mod_cast hq
  have hcast : ((Finset.univ.filter P).card : ℝ≥0∞) * (n : ℝ≥0∞) = (Fintype.card α : ℝ≥0∞) := by
    exact_mod_cast hmul
  calc
    ((Finset.univ.filter P).card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹
        = (((Finset.univ.filter P).card : ℝ≥0∞) * (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) *
            (Fintype.card α : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc ((Finset.univ.filter P).card : ℝ≥0∞),
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _),
            mul_one]
    _ = ((Fintype.card α : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) * (n : ℝ≥0∞)⁻¹ := by
          rw [hcast]
          ring
    _ = (n : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), one_mul]

/-- Any Cartesian code whose tag function is pairwise independent achieves exact impersonation
probability `|T|⁻¹` on every `(s, t)`. -/
theorem impProb_of_isPairwiseIndependentHash [Fintype K] [Nonempty K]
    [Fintype T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) (s : S) (t : T) :
    impProb c.toAuthCode (s, t) = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  classical
  have hvalid : ∀ k : K, c.toAuthCode.valid k (s, t) ↔ c.tag k s = t := fun k => by
    simp [AuthCode.valid, CartesianAuthCode.toAuthCode]
  have hfilter :
      Finset.univ.filter (fun k : K => k ∈ {k | c.toAuthCode.valid k (s, t)}) =
        Finset.univ.filter fun k => c.tag k s = t := by
    ext k
    simp [hvalid]
  rw [impProb, toOuterMeasure_uniformOfFintype, hfilter]
  have hT : 0 < Fintype.card T := Fintype.card_pos_iff.mpr ⟨t⟩
  exact card_filter_eq_inv_of_dens_eq (fun k => c.tag k s = t) (Fintype.card T) hT
    (hh.dens_filter_apply_eq s t)

/-- Any Cartesian code whose tag function is pairwise independent achieves exact conditional
substitution probability `|T|⁻¹` for every `s ≠ s'`. -/
theorem subCondProb_of_isPairwiseIndependentHash [Fintype K] [Nonempty K] [Fintype S]
    [DecidableEq S] [Fintype T] [DecidableEq T] (c : CartesianAuthCode S T K)
    (hh : IsPairwiseIndependentHash c.tag) {s s' : S} (hs : s ≠ s') (t t' : T)
    (hm : (c.toAuthCode.consistentKeys (s, t)).Nonempty) :
    subCondProb c.toAuthCode (s, t) (s', t') hm = (Fintype.card T : ℝ≥0∞)⁻¹ := by
  have hvalid : ∀ k u v, c.toAuthCode.valid k (u, v) ↔ c.tag k u = v := fun k u v => by
    simp [AuthCode.valid, CartesianAuthCode.toAuthCode]
  have himp := impProb_of_isPairwiseIndependentHash c hh s t
  have : Nonempty T := ⟨t⟩
  have hT2 : 0 < Fintype.card T ^ 2 := sq_pos_of_pos Fintype.card_pos
  have hjoint : subJointProb c.toAuthCode (s, t) (s', t') = ((Fintype.card T : ℝ≥0∞) ^ 2)⁻¹ := by
    rw [subJointProb, toOuterMeasure_uniformOfFintype]
    have hset :
        (Finset.univ.filter fun k : K => k ∈ {k | c.toAuthCode.valid k (s, t) ∧
          c.toAuthCode.valid k (s', t')}) =
          Finset.univ.filter fun k : K => c.tag k s = t ∧ c.tag k s' = t' := by
      ext k
      simp [hvalid]
    rw [hset]
    have hcard := card_filter_eq_inv_of_dens_eq (fun k => c.tag k s = t ∧ c.tag k s' = t')
      (Fintype.card T ^ 2) hT2
      (by simpa [Nat.cast_pow] using hh.dens_filter_apply_eq_and_apply_eq hs t t')
    simpa [Nat.cast_pow] using hcard
  have hmul :
      subCondProb c.toAuthCode (s, t) (s', t') hm * (Fintype.card T : ℝ≥0∞)⁻¹ =
        (Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ := by
    calc
      subCondProb c.toAuthCode (s, t) (s', t') hm * (Fintype.card T : ℝ≥0∞)⁻¹
          = subCondProb c.toAuthCode (s, t) (s', t') hm * impProb c.toAuthCode (s, t) := by
            rw [himp]
      _ = subJointProb c.toAuthCode (s, t) (s', t') :=
            subCondProb_mul_impProb c.toAuthCode (s, t) (s', t') hm
      _ = ((Fintype.card T : ℝ≥0∞) ^ 2)⁻¹ := hjoint
      _ = (Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹ := by
            rw [sq, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
              (Or.inl (ENNReal.natCast_ne_top _))]
  calc
    subCondProb c.toAuthCode (s, t) (s', t') hm
        = (subCondProb c.toAuthCode (s, t) (s', t') hm * (Fintype.card T : ℝ≥0∞)⁻¹) *
            (Fintype.card T : ℝ≥0∞) := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]
    _ = ((Fintype.card T : ℝ≥0∞)⁻¹ * (Fintype.card T : ℝ≥0∞)⁻¹) * (Fintype.card T : ℝ≥0∞) := by
          rw [hmul]
    _ = (Fintype.card T : ℝ≥0∞)⁻¹ := by
          rw [mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _), mul_one]

/-- Optimal affine Cartesian authentication code over a field `F`, with key `(a, b) : F × F`
and tag `a * s + b`. -/
@[expose] def affineAuthCode (F : Type*) [Mul F] [Add F] : CartesianAuthCode F F (F × F) where
  tag k s :=
    match k with
    | (a, b) => a * s + b

private def affineSeedEquiv (F : Type*) : (F × F) ≃ (Matrix Unit Unit F × (Unit → F)) where
  toFun p :=
    match p with
    | (a, b) => (Matrix.of (fun _ _ => a), fun _ => b)
  invFun q :=
    match q with
    | (A, v) => (A () (), v ())
  left_inv p := match p with | (_, _) => rfl
  right_inv q := match q with
    | (_, _) => by
      apply Prod.ext
      · ext i j; rfl
      · ext i; rfl

/-- `affineAuthCode F` is pairwise independent over any finite field `F`, proved by delegating
directly to `Cslib.Probability.isPairwiseIndependentHash_affineHash`. -/
theorem isPairwiseIndependentHash_affineAuthCode (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    IsPairwiseIndependentHash (affineAuthCode F).tag := by
  have hh0 : IsPairwiseIndependentHash
      (fun (k : F × F) (s : F) =>
        affineHash (affineSeedEquiv F k) (fun _ : Unit => s)) :=
    (isPairwiseIndependentHash_affineHash (F := F) (m := Unit) (n := Unit)).comp_seedEquiv
      (affineSeedEquiv F) |>.comp fun s₁ s₂ h => congrFun h ()
  have heval : ∀ (k : F × F) (s : F),
      (affineAuthCode F).tag k s =
        affineHash (affineSeedEquiv F k) (fun _ : Unit => s) () := by
    intro ⟨a, b⟩ s
    simp [affineAuthCode, affineHash, affineSeedEquiv, Matrix.mulVec, dotProduct]
  refine ⟨fun s t => ?_, fun {s₁ s₂} hs t₁ t₂ => ?_⟩
  · have hfilt :
        (Finset.univ.filter fun k : F × F => (affineAuthCode F).tag k s = t) =
          Finset.univ.filter fun k : F × F =>
            affineHash (affineSeedEquiv F k) (fun _ : Unit => s) = fun _ => t := by
      ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, heval]
      exact ⟨fun h => funext fun _ => h, fun h => congrFun h ()⟩
    rw [hfilt, hh0.dens_filter_apply_eq]
    simp [Fintype.card_congr (Equiv.funUnique Unit F)]
  · have hfilt :
        (Finset.univ.filter fun k : F × F =>
            (affineAuthCode F).tag k s₁ = t₁ ∧ (affineAuthCode F).tag k s₂ = t₂) =
          Finset.univ.filter fun k : F × F =>
            affineHash (affineSeedEquiv F k) (fun _ : Unit => s₁) = (fun _ => t₁) ∧
              affineHash (affineSeedEquiv F k) (fun _ : Unit => s₂) = (fun _ => t₂) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, heval]
      exact ⟨fun ⟨h₁, h₂⟩ => ⟨funext fun _ => h₁, funext fun _ => h₂⟩,
        fun ⟨h₁, h₂⟩ => ⟨congrFun h₁ (), congrFun h₂ ()⟩⟩
    rw [hfilt, hh0.dens_filter_apply_eq_and_apply_eq hs]
    simp [Fintype.card_congr (Equiv.funUnique Unit F)]

/-- Every `(s, t)` in `affineAuthCode F` has a nonempty consistent key set (e.g. `(0, t)`). -/
theorem affineAuthCode_consistentKeys_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (s t : F) :
    ((affineAuthCode F).toAuthCode.consistentKeys (s, t)).Nonempty := by
  refine ⟨(0, t), ?_⟩
  simp [AuthCode.consistentKeys, AuthCode.valid, CartesianAuthCode.toAuthCode, affineAuthCode]

/-- Impersonation probability in `affineAuthCode F` is exact `(Fintype.card F)⁻¹`. -/
theorem affineAuthCode_impProb (F : Type*) [Field F] [Fintype F] (s t : F) :
    impProb (affineAuthCode F).toAuthCode (s, t) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  exact impProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) s t

/-- Conditional substitution probability in `affineAuthCode F` for `s ≠ s'` is exact
`(Fintype.card F)⁻¹`. -/
theorem affineAuthCode_subCondProb (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s s' : F} (hss' : s ≠ s') (t t' : F) :
    subCondProb (affineAuthCode F).toAuthCode (s, t) (s', t')
        (affineAuthCode_consistentKeys_nonempty F s t) =
      (Fintype.card F : ℝ≥0∞)⁻¹ :=
  subCondProb_of_isPairwiseIndependentHash (affineAuthCode F)
    (isPairwiseIndependentHash_affineAuthCode F) hss' t t'
    (affineAuthCode_consistentKeys_nonempty F s t)

/-! ### Negative Structural Boundary: Linear One-Key Tags -/

/-- Degenerate one-parameter linear Cartesian code over `F` with `tag a s := a * s`. -/
@[expose] def linearAuthCode (F : Type*) [Mul F] : CartesianAuthCode F F F where
  tag a s := a * s

/-- On nonzero source states `s ≠ 0`, `linearAuthCode F` still achieves optimal `|F|⁻¹`
impersonation probability. -/
theorem linearAuthCode_impProb_nonzero (F : Type*) [Field F] [Fintype F]
    {s : F} (hs : s ≠ 0) (t : F) :
    impProb (linearAuthCode F).toAuthCode (s, t) = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have huniq :
      (linearAuthCode F).toAuthCode.consistentKeys (s, t) = {t * s⁻¹} := by
    ext a
    rw [AuthCode.consistentKeys, Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, AuthCode.valid, CartesianAuthCode.toAuthCode,
      linearAuthCode]
    constructor
    · rintro ⟨x, hx⟩
      rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
      simp [hs]
    · rintro rfl
      exact ⟨s, by simp [hs]⟩
  rw [impProb_eq_card_mul_inv, huniq, Finset.card_singleton, Nat.cast_one, one_mul]

/-- On `s = 0`, `linearAuthCode F` deterministically authenticates `(0, 0)` with probability `1`. -/
theorem linearAuthCode_impProb_zero (F : Type*) [Field F] [Fintype F] :
    impProb (linearAuthCode F).toAuthCode (0, 0) = 1 := by
  classical
  have hall : (linearAuthCode F).toAuthCode.consistentKeys (0, 0) = Finset.univ := by
    ext a
    rw [AuthCode.consistentKeys, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, iff_true, AuthCode.valid,
      CartesianAuthCode.toAuthCode, linearAuthCode]
    exact ⟨0, by simp⟩
  rw [impProb_eq_card_mul_inv, hall, Finset.card_univ,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]

/-- Every observed nonzero message `(s, t)` (`s ≠ 0`) under `linearAuthCode F` admits a consistent
key witness `t * s⁻¹`. -/
theorem linearAuthCode_consistentKeys_nonempty (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s : F} (hs : s ≠ 0) (t : F) :
    ((linearAuthCode F).toAuthCode.consistentKeys (s, t)).Nonempty := by
  refine ⟨t * s⁻¹, ?_⟩
  rw [AuthCode.consistentKeys, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, s, ?_⟩
  simp [CartesianAuthCode.toAuthCode, linearAuthCode, hs]

/-- Observing any nonzero `(s, t)` (`s ≠ 0`) under `linearAuthCode F` uniquely determines the key
`a = t * s⁻¹`, making substitution to `(s', t * s⁻¹ * s')` succeed with probability `1`. -/
theorem linearAuthCode_subCondProb_eq_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {s : F} (hs : s ≠ 0) (t s' : F) :
    subCondProb (linearAuthCode F).toAuthCode (s, t) (s', t * s⁻¹ * s')
        (linearAuthCode_consistentKeys_nonempty F hs t) = 1 := by
  have hsub :
      ((linearAuthCode F).toAuthCode.consistentKeys (s, t)).filter
          (fun k => (linearAuthCode F).toAuthCode.valid k (s', t * s⁻¹ * s')) =
        (linearAuthCode F).toAuthCode.consistentKeys (s, t) := by
    ext a
    rw [Finset.mem_filter, and_iff_left_iff_imp, AuthCode.consistentKeys, Finset.mem_filter]
    rintro ⟨_, x, hx⟩
    rcases Prod.mk.inj hx with ⟨rfl, rfl⟩
    refine ⟨s', ?_⟩
    simp [CartesianAuthCode.toAuthCode, linearAuthCode, hs]
  rw [subCondProb_eq_card_mul_inv, hsub,
    ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (linearAuthCode_consistentKeys_nonempty F hs t).card_pos.ne')
      (ENNReal.natCast_ne_top _)]

end Cslib.Crypto.Primitives.AuthCodes
