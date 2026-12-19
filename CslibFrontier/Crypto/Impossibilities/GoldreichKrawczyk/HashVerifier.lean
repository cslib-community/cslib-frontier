/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Polynomial.Modular
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Foundations.Data.BitString.Binary
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Probability.KWiseIndependent.Coupling
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import Mathlib.NumberTheory.Bertrand

/-!
# Polynomial-Time `m`-Wise Independent Hash Verifier for Goldreich–Krawczyk

This companion module supplies the polynomial-time `(q + 1)`-wise independent hash verifier and
lazy-random-oracle equivalence used in `CslibFrontier.Crypto.Impossibilities.GoldreichKrawczyk`
(following the Goldreich–Krawczyk averaging step [GoldreichKrawczyk1996]).

Given a key `aux : List Bool` encoding `(p, [c₀, …, c_{m-1}])` via `encProd encNat (encList encNat)`
and a bit-string commitment `a : List Bool`, `evalPolyHashBits chalLen aux a`:
1. decodes `(p, coeffs)` in polynomial time using `polyHashKeyDecoder`,
2. embeds `a` injectively as `ofBits (a ++ [true])`,
3. evaluates `∑_{j < m} c_j · z^j mod p` in polynomial time via `Polynomial.evalCoeffListMod`, and
4. outputs the `chalLen` low-order bits via `BitString.lowBits`.

## Main results

* `Cslib.Crypto.Impossibilities.computableInPolyTime_evalPolyHashBits`: `evalPolyHashBits` is
  polynomial-time computable in `(chalLen, aux, a)`.
* `Cslib.Crypto.Impossibilities.length_encodePolyHashKey_le`: when `p ≤ 2 ^ (M + 1)`, every
  `m`-coefficient key has length at most `(m + 1) * (2 * (M + 2) + 1)`.
* `Cslib.Crypto.Impossibilities.evalWithChallengeOracle_polynomialHash_eq_lazyChallenge`: for any
  `m`-query-bounded program whose queries have length at most `L` with prime `p ≥ 2 ^ (L + 1)`,
  averaging over a uniform degree-`< m` polynomial over `ZMod p` equals running against the lazy
  random oracle `lazyChallengeHandler (zmodLowBitsDist p k)`.
* `Cslib.Crypto.Impossibilities.uniform_polynomialHash_eval_eq`: for `m ≥ 1` and ANY bit string `a`
  (of arbitrary length), the marginal distribution at `a` equals `zmodLowBitsDist p k`.
* `Cslib.Crypto.Impossibilities.advantage_runWith_lazyChallenge_zmod_le`: `m` lazy draws from
  `zmodLowBitsDist p k` vs `BitString.uniformList k` have distinguishing advantage at most
  `m * (2 ^ k / p)`.
-/

public section

namespace Cslib.Crypto.Impossibilities

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped BigOperators NNReal Probability

/-! ### Challenge-oracle evaluation and lazy random oracle -/

/-- Evaluate a single-oracle `FunctionOracleComp Unit β` against a deterministic challenge function
`f : List Bool → List Bool`. -/
@[expose] noncomputable def evalWithChallengeOracle {β : Type} (f : List Bool → List Bool)
    (prog : FunctionOracleComp Unit β) : PMF β :=
  ProbComp.eval (prog.run fun req => pure (f req.2))

/-- Lazy random-oracle handler sampling each fresh commitment's challenge independently from
`chalDist : PMF (List Bool)` and memoizing repeated commitments. -/
@[expose] noncomputable def lazyChallengeHandler (chalDist : PMF (List Bool)) :
    (Unit × List Bool) → List (List Bool × List Bool) →
      PMF (List Bool × List (List Bool × List Bool))
  | ((), a), cache => Cslib.memoize (fun _ => chalDist) a cache

/-! ### Polynomial-time keyed polynomial hash evaluator -/

/-- Total polynomial-time decoder for a polynomial-hash key `(prime, coeffs)`. -/
@[expose] def polyHashKeyDecoder : Decoder (encProd encNat (encList encNat)) :=
  Decoder.pair Decoder.nat (Decoder.list Decoder.nat)

/-- Evaluate the polynomial hash keyed by `aux` on commitment `a`, emitting `chalLen` bits. -/
@[expose] def evalPolyHashBits (chalLen : ℕ) (aux a : List Bool) : List Bool :=
  let key := polyHashKeyDecoder.decode aux
  BitString.lowBits chalLen
    (Polynomial.evalCoeffListMod key.1 (ofBits (a ++ [true])) key.2)

/-- `evalPolyHashBits` always outputs a bit string of exact length `chalLen`. -/
@[simp, scoped grind =]
theorem length_evalPolyHashBits (chalLen : ℕ) (aux a : List Bool) :
    (evalPolyHashBits chalLen aux a).length = chalLen := by
  simp [evalPolyHashBits]

/-- `evalPolyHashBits` is polynomial-time computable in `(chalLen, aux, a)`. -/
theorem computableInPolyTime_evalPolyHashBits {β : Type} {enc : β ↪ List Bool}
    {chalLen : β → ℕ} {aux a : β → List Bool}
    (hc : ComputableInPolyTime chalLen enc encUnary)
    (haux : ComputableInPolyTime aux enc encBits)
    (ha : ComputableInPolyTime a enc encBits) :
    ComputableInPolyTime (fun x => evalPolyHashBits (chalLen x) (aux x) (a x)) enc encBits := by
  have hkey : ComputableInPolyTime (fun x => polyHashKeyDecoder.decode (aux x)) enc
      (encProd encNat (encList encNat)) :=
    polyHashKeyDecoder.computableInPolyTime.comp haux
  have hp : ComputableInPolyTime (fun x => (polyHashKeyDecoder.decode (aux x)).1) enc encNat :=
    (ComputableInPolyTime.fst encNat (encList encNat)).comp hkey
  have hl : ComputableInPolyTime (fun x => (polyHashKeyDecoder.decode (aux x)).2) enc
      (encList encNat) :=
    (ComputableInPolyTime.snd encNat (encList encNat)).comp hkey
  have hz : ComputableInPolyTime (fun x => ofBits (a x ++ [true])) enc encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.bitsAppend ha (ComputableInPolyTime.const [true]))
  exact ComputableInPolyTime.bitsLow hc (ComputableInPolyTime.evalCoeffListMod hp hz hl)

/-- Encode a modulus `p` and coefficient vector `c : Fin m → ZMod p` as a key word. -/
@[expose] def encodePolyHashKey {p m : ℕ} (c : Fin m → ZMod p) : List Bool :=
  encProd encNat (encList encNat) (p, List.ofFn fun i : Fin m => (c i).val)

/-- On an encoded key `(p, c)`, `evalPolyHashBits` computes the `chalLen` low-order bits of
`polynomialHash c (ofBits (a ++ [true]) : ZMod p)`. -/
theorem evalPolyHashBits_encodePolyHashKey {p m : ℕ} [NeZero p] (chalLen : ℕ)
    (c : Fin m → ZMod p) (a : List Bool) :
    evalPolyHashBits chalLen (encodePolyHashKey c) a =
      BitString.lowBits chalLen
        (polynomialHash c (ofBits (a ++ [true]) : ZMod p)).val := by
  unfold evalPolyHashBits encodePolyHashKey
  rw [polyHashKeyDecoder.decode_enc]
  dsimp only
  let l : List ℕ := List.ofFn fun i : Fin m => (c i).val
  let r : ℕ := Polynomial.evalCoeffListMod p (ofBits (a ++ [true])) l
  have hr_lt : r < p := Polynomial.evalCoeffListMod_lt_modulus _ l
  have hr_cast : (r : ZMod p) = polynomialHash c (ofBits (a ++ [true]) : ZMod p) := by
    rw [Polynomial.natCast_evalCoeffListMod]
    let P : Polynomial (ZMod p) := Polynomial.ofCoeffList (l.map Nat.cast)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hl0 : l = [] := by simp [l]
      simp [hl0, polynomialHash]
    · have hdeg : P.natDegree < m := by
        have hle := Polynomial.natDegree_ofCoeffList_le (l.map (Nat.cast : ℕ → ZMod p))
        have hlen : (l.map (Nat.cast : ℕ → ZMod p)).length = m := by simp [l]
        rw [hlen] at hle
        dsimp only [P]
        omega
      have hcoeff : (fun j : Fin m => P.coeff j) = c := by
        funext j
        simp [P, l, Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD, j.isLt]
      rw [← polynomialHash_eq_eval P hdeg, hcoeff]
  have hval : r = (polynomialHash c (ofBits (a ++ [true]) : ZMod p)).val := by
    rw [← hr_cast, ZMod.val_natCast_of_lt hr_lt]
  change BitString.lowBits chalLen r = _
  rw [hval]

private theorem length_encList_encNat_le (l : List ℕ) {B : ℕ}
    (hB : ∀ x ∈ l, (encNat x).length ≤ B) :
    (encList encNat l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : (encNat x).length ≤ B := hB x (List.mem_cons_self ..)
    have hxs : (encList encNat xs).length ≤ xs.length * (2 * B + 1) :=
      ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
    simp only [encList_cons, List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- Polynomial length bound on `encodePolyHashKey c` whenever `p ≤ 2 ^ (M + 1)`. -/
theorem length_encodePolyHashKey_le {p m M : ℕ} [NeZero p] (hp : p ≤ 2 ^ (M + 1))
    (c : Fin m → ZMod p) :
    (encodePolyHashKey c).length ≤ (m + 1) * (2 * (M + 2) + 1) := by
  have hp_lt : p < 2 ^ (M + 2) :=
    hp.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hp_len : (encNat p).length ≤ M + 2 := length_encNat_le_of_lt_two_pow hp_lt
  have hlist_len : (encList encNat (List.ofFn fun i : Fin m => (c i).val)).length ≤
      m * (2 * (M + 2) + 1) := by
    have h := length_encList_encNat_le (List.ofFn fun i : Fin m => (c i).val) (B := M + 2)
      fun x hx => by
        simp only [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact length_encNat_le_of_lt_two_pow ((ZMod.val_lt (c i)).trans hp_lt)
    simpa only [List.length_ofFn] using h
  simp only [encodePolyHashKey, length_encProd]
  nlinarith

/-! ### Injectivity of `ofBits (a ++ [true])` into `ZMod p` -/

/-- `ofBits (a ++ [true])` is at least `2 ^ a.length`. -/
theorem two_pow_le_ofBits_append_true (a : List Bool) : 2 ^ a.length ≤ ofBits (a ++ [true]) := by
  rw [ofBits_append]
  have h1 : ofBits [true] = 1 := rfl
  rw [h1, mul_one]
  omega

/-- `ofBits (a ++ [true])` is strictly less than `2 ^ (a.length + 1)`. -/
theorem ofBits_append_true_lt (a : List Bool) : ofBits (a ++ [true]) < 2 ^ (a.length + 1) := by
  simpa only [List.length_append, List.length_singleton] using ofBits_lt_two_pow (a ++ [true])

/-- `a ↦ ofBits (a ++ [true])` is injective on all bit strings. -/
theorem ofBits_append_true_injective :
    Function.Injective (fun a : List Bool => ofBits (a ++ [true])) := by
  intro u v huv
  dsimp only at huv
  have hlen : u.length = v.length := by
    have h1 : 2 ^ u.length < 2 ^ (v.length + 1) :=
      (two_pow_le_ofBits_append_true u).trans_lt (huv ▸ ofBits_append_true_lt v)
    have h2 : 2 ^ v.length < 2 ^ (u.length + 1) :=
      (two_pow_le_ofBits_append_true v).trans_lt (huv.symm ▸ ofBits_append_true_lt u)
    have hlt1 : u.length < v.length + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h1
    have hlt2 : v.length < u.length + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
    omega
  have happ : u ++ [true] = v ++ [true] :=
    ofBits_injective_of_length_eq (by simp [hlen]) huv
  exact List.append_inj_left' happ rfl

/-- On bit strings of length at most `L`, `a ↦ (ofBits (a ++ [true]) : ZMod p)` is injective
whenever `2 ^ (L + 1) ≤ p`. -/
theorem natCast_ofBits_append_true_inj {p L : ℕ} (hp : 2 ^ (L + 1) ≤ p)
    {a b : List Bool} (ha : a.length ≤ L) (hb : b.length ≤ L)
    (h : (ofBits (a ++ [true]) : ZMod p) = (ofBits (b ++ [true]) : ZMod p)) : a = b := by
  have ha_lt : ofBits (a ++ [true]) < p :=
    (ofBits_append_true_lt a).trans_le
      ((Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ ha)).trans hp)
  have hb_lt : ofBits (b ++ [true]) < p :=
    (ofBits_append_true_lt b).trans_le
      ((Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hb)).trans hp)
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  exact ofBits_append_true_injective hval

/-! ### Low-order bits of uniform `ZMod p` vs `BitString.uniformList k` -/

/-- Distribution of the `k` low-order bits of a uniformly random element of `ZMod p`. -/
@[expose] noncomputable def zmodLowBitsDist (p k : ℕ) [NeZero p] : PMF (List Bool) :=
  (PMF.uniformOfFintype (ZMod p)).map fun y => BitString.lowBits k y.val

private theorem card_filter_lowBits_bounds {p k : ℕ} [NeZero p] {w : List Bool}
    (hw : w.length = k) :
    p / 2 ^ k ≤ (Finset.univ.filter fun y : ZMod p => BitString.lowBits k y.val = w).card ∧
      (Finset.univ.filter fun y : ZMod p => BitString.lowBits k y.val = w).card ≤
        p / 2 ^ k + 1 := by
  let r : ℕ := BitString.lsbValue w
  have hr_lt : r < 2 ^ k := hw ▸ BitString.lsbValue_lt w
  have hr_bits : BitString.lowBits k r = w := hw ▸ BitString.lowBits_lsbValue w
  constructor
  · let f : ℕ → ZMod p := fun t => ((t * 2 ^ k + r : ℕ) : ZMod p)
    have hmem : ∀ t ∈ Finset.range (p / 2 ^ k),
        f t ∈ Finset.univ.filter fun y : ZMod p => BitString.lowBits k y.val = w := by
      intro t ht
      have ht_lt : t < p / 2 ^ k := Finset.mem_range.mp ht
      have hlt_p : t * 2 ^ k + r < p := by
        have h1 : (t + 1) * 2 ^ k ≤ (p / 2 ^ k) * 2 ^ k := Nat.mul_le_mul_right _ ht_lt
        have h2 : (p / 2 ^ k) * 2 ^ k ≤ p := Nat.div_mul_le_self p (2 ^ k)
        have h3 : t * 2 ^ k + r < (t + 1) * 2 ^ k := by rw [Nat.succ_mul]; omega
        omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, ZMod.val_natCast_of_lt hlt_p]
      rw [← BitString.lowBits_mod_two_pow, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt,
        hr_bits]
    have hinj : Set.InjOn f (Finset.range (p / 2 ^ k)) := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hlt1 : t₁ * 2 ^ k + r < p := by
        have h1 : (t₁ + 1) * 2 ^ k ≤ (p / 2 ^ k) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Finset.mem_range.mp ht₁)
        have h2 : (p / 2 ^ k) * 2 ^ k ≤ p := Nat.div_mul_le_self p (2 ^ k)
        rw [Nat.succ_mul] at h1; omega
      have hlt2 : t₂ * 2 ^ k + r < p := by
        have h1 : (t₂ + 1) * 2 ^ k ≤ (p / 2 ^ k) * 2 ^ k :=
          Nat.mul_le_mul_right _ (Finset.mem_range.mp ht₂)
        have h2 : (p / 2 ^ k) * 2 ^ k ≤ p := Nat.div_mul_le_self p (2 ^ k)
        rw [Nat.succ_mul] at h1; omega
      have hv := congrArg ZMod.val heq
      simp only [f, ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      have hpos : 0 < 2 ^ k := by positivity
      exact Nat.eq_of_mul_eq_mul_right hpos (by omega)
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn f hmem hinj
  · let g : ZMod p → ℕ := fun y => y.val / 2 ^ k
    have hmem : ∀ y ∈ Finset.univ.filter (fun y : ZMod p => BitString.lowBits k y.val = w),
        g y ∈ Finset.range (p / 2 ^ k + 1) := by
      intro y _
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt y).le))
    have hinj : Set.InjOn g
        (Finset.univ.filter fun y : ZMod p => BitString.lowBits k y.val = w) := by
      intro y₁ hy₁ y₂ hy₂ hdiv
      have h1 : BitString.lowBits k (y₁.val % 2 ^ k) = w := by
        rw [BitString.lowBits_mod_two_pow]
        exact (Finset.mem_filter.mp hy₁).2
      have h2 : BitString.lowBits k (y₂.val % 2 ^ k) = w := by
        rw [BitString.lowBits_mod_two_pow]
        exact (Finset.mem_filter.mp hy₂).2
      have hmod1 : y₁.val % 2 ^ k = r := by
        rw [← BitString.lsbValue_lowBits (Nat.mod_lt _ (by positivity)), h1]
      have hmod2 : y₂.val % 2 ^ k = r := by
        rw [← BitString.lsbValue_lowBits (Nat.mod_lt _ (by positivity)), h2]
      apply ZMod.val_injective
      dsimp only [g] at hdiv
      rw [← Nat.div_add_mod y₁.val (2 ^ k), ← Nat.div_add_mod y₂.val (2 ^ k), hdiv, hmod1, hmod2]
    simpa only [Finset.card_range] using Finset.card_le_card_of_injOn g hmem hinj

/-- Pointwise probability difference between `zmodLowBitsDist p k` and `BitString.uniformList k`. -/
theorem abs_toReal_zmodLowBitsDist_sub_uniformList {p k : ℕ} [NeZero p] (w : List Bool) :
    |(zmodLowBitsDist p k w).toReal - (BitString.uniformList k w).toReal| ≤
      if w.length = k then (1 : ℝ) / p else 0 := by
  by_cases hw : w.length = k
  · simp only [hw, ↓reduceIte]
    have hmap : (zmodLowBitsDist p k w).toReal =
        ((Finset.univ.filter fun y : ZMod p => BitString.lowBits k y.val = w).card : ℝ) / p := by
      simp only [zmodLowBitsDist, PMF.map_apply, tsum_fintype, Finset.sum_ite,
        Finset.sum_const_zero, add_zero, PMF.uniformOfFintype_apply, ZMod.card, Finset.sum_const,
        nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        div_eq_mul_inv]
      congr 3
      ext y
      simp [eq_comm]
    have hunif : (BitString.uniformList k w).toReal = 1 / (2 : ℝ) ^ k := by
      simp [BitString.uniformList_apply, hw, one_div]
    obtain ⟨hlo, hhi⟩ := card_filter_lowBits_bounds (p := p) (k := k) hw
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv_le : ((p / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ p := by
      exact_mod_cast Nat.div_mul_le_self p (2 ^ k)
    have hdiv_gt : (p : ℝ) < ((p / 2 ^ k : ℕ) + 1 : ℝ) * (2 : ℝ) ^ k := by
      have hlt : p < (p / 2 ^ k + 1) * 2 ^ k := by
        have hdm := Nat.div_add_mod p (2 ^ k)
        have hml := Nat.mod_lt p (show 0 < 2 ^ k by positivity)
        rw [Nat.mul_comm (2 ^ k)] at hdm
        rw [Nat.succ_mul]
        omega
      exact_mod_cast hlt
    have hlo_r : ((p / 2 ^ k : ℕ) : ℝ) / p ≤ (zmodLowBitsDist p k w).toReal := by
      rw [hmap]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) hp_pos.le
    have hhi_r : (zmodLowBitsDist p k w).toReal ≤ (((p / 2 ^ k : ℕ) : ℝ) + 1) / p := by
      rw [hmap]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hhi) hp_pos.le
    rw [hunif, abs_le]
    have hq1 : 1 / (2 : ℝ) ^ k - ((p / 2 ^ k : ℕ) : ℝ) / p ≤ 1 / p := by
      rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ h2_pos hp_pos]
      nlinarith
    have hq2 : (((p / 2 ^ k : ℕ) : ℝ) + 1) / p - 1 / (2 : ℝ) ^ k ≤ 1 / p := by
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      have : ((p / 2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) / (2 : ℝ) ^ k :=
        (le_div_iff₀ h2_pos).mpr hdiv_le
      have hmul : (1 / (2 : ℝ) ^ k + 1 / p) * p = (p : ℝ) / (2 : ℝ) ^ k + 1 := by
        field_simp
      linarith
    constructor <;> linarith
  · simp only [hw, ↓reduceIte]
    have h1 : zmodLowBitsDist p k w = 0 := by
      rw [zmodLowBitsDist, PMF.map_apply, tsum_eq_zero_iff]
      intro y
      have hne : w ≠ BitString.lowBits k y.val := fun h => hw (by rw [h, BitString.length_lowBits])
      simp [hne]
    have h2 : BitString.uniformList k w = 0 := by simp [BitString.uniformList_apply, hw]
    simp [h1, h2]

/-- Total-variation bound for a single bind step comparing `zmodLowBitsDist p k` to
`BitString.uniformList k`. -/
theorem abs_bind_zmodLowBitsDist_sub_uniformList {p k : ℕ} [NeZero p]
    (f : List Bool → PMF Bool) :
    |((zmodLowBitsDist p k).bind f true).toReal -
        ((BitString.uniformList k).bind f true).toReal| ≤
      (2 : ℝ) ^ k / p := by
  let S : Finset (List Bool) := Finset.univ.image (List.ofFn (n := k))
  have hS_mem : ∀ w : List Bool, w ∈ S ↔ w.length = k := fun w => by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      simp
    · intro hlen
      refine ⟨fun i => w[i.val]'(by omega), ?_⟩
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp
  have hS_card : S.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hsum_eq (μ : PMF (List Bool)) (hsupp : ∀ w, w ∉ S → μ w = 0) :
      ((μ.bind f) true).toReal = ∑ w ∈ S, (μ w).toReal * (f w true).toReal := by
    rw [PMF.bind_apply, tsum_eq_sum (s := S) fun w hw => by rw [hsupp w hw, zero_mul]]
    rw [ENNReal.toReal_sum fun w _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact Finset.sum_congr rfl fun w _ => ENNReal.toReal_mul
  have hsupp1 : ∀ w, w ∉ S → zmodLowBitsDist p k w = 0 := fun w hw => by
    have hne : w.length ≠ k := fun h => hw ((hS_mem w).mpr h)
    rw [zmodLowBitsDist, PMF.map_apply, tsum_eq_zero_iff]
    intro y
    have : w ≠ BitString.lowBits k y.val := fun h => hne (by rw [h, BitString.length_lowBits])
    simp [this]
  have hsupp2 : ∀ w, w ∉ S → BitString.uniformList k w = 0 := fun w hw => by
    have hne : w.length ≠ k := fun h => hw ((hS_mem w).mpr h)
    simp [BitString.uniformList_apply, hne]
  rw [hsum_eq (zmodLowBitsDist p k) hsupp1, hsum_eq (BitString.uniformList k) hsupp2,
    ← Finset.sum_sub_distrib]
  calc |∑ w ∈ S, ((zmodLowBitsDist p k w).toReal * (f w true).toReal -
          (BitString.uniformList k w).toReal * (f w true).toReal)|
      ≤ ∑ w ∈ S, |((zmodLowBitsDist p k w).toReal - (BitString.uniformList k w).toReal) *
          (f w true).toReal| := by
        simpa only [← sub_mul] using Finset.abs_sum_le_sum_abs _ S
    _ ≤ ∑ w ∈ S, (1 : ℝ) / p := by
        refine Finset.sum_le_sum fun w hw => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        have hf1 : (f w true).toReal ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)).trans_eq ENNReal.toReal_one
        have habs := abs_toReal_zmodLowBitsDist_sub_uniformList (p := p) (k := k) w
        rw [ite_eq_left ((hS_mem w).mp hw)] at habs
        exact (mul_le_of_le_one_right (abs_nonneg _) hf1).trans habs
    _ = (2 : ℝ) ^ k / p := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one_div]
        norm_cast

/-! ### Exact equivalence between `m`-wise independent polynomial hash and lazy random oracle -/

/-- Lazy handler sampling raw `ZMod p` field elements and returning their `k` low-order bits. -/
private noncomputable def lazyZModHandler (p k : ℕ) [NeZero p] :
    (Unit × List Bool) → List (List Bool × ZMod p) →
      PMF (List Bool × List (List Bool × ZMod p))
  | ((), a), cache =>
    match cache.lookup a with
    | some y => PMF.pure (BitString.lowBits k y.val, cache)
    | none =>
      (PMF.uniformOfFintype (ZMod p)).map fun y => (BitString.lowBits k y.val, (a, y) :: cache)

/-- Finset of degree-`< m` coefficient vectors consistent with a cache of `(commit, y)` pairs. -/
private def consistentCoeffs (p m : ℕ) [NeZero p] (cache : List (List Bool × ZMod p)) :
    Finset (Fin m → ZMod p) :=
  Finset.univ.filter fun c =>
    ∀ e ∈ cache, polynomialHash c (ofBits (e.1 ++ [true]) : ZMod p) = e.2

private theorem lookup_eq_some_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnodup : (l.map Prod.fst).Nodup) {e : α × β} (he : e ∈ l) :
    l.lookup e.1 = some e.2 := by
  induction l with
  | nil => cases he
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp he with rfl | htl
    · simp only [List.lookup, beq_self_eq_true]
    · have hne : e.1 ≠ hd.1 := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨e, htl, rfl⟩)
      simp only [List.lookup, beq_false_of_ne hne]
      exact ih hnodup.2 htl

private theorem not_mem_map_fst_of_lookup_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} (hlook : l.lookup a = none) :
    a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.lookup] at hlook
    by_cases h : a = hd.1
    · rw [h, beq_self_eq_true] at hlook
      cases hlook
    · rw [beq_false_of_ne h] at hlook
      simp [h, ih hlook]

private theorem lookup_map_snd {α β γ : Type} [BEq α] (f : β → γ)
    (l : List (α × β)) (a : α) :
    (l.map fun e => (e.1, f e.2)).lookup a = (l.lookup a).map f := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.lookup]
    cases (a == hd.1)
    · exact ih
    · rfl

private theorem pmf_bind_congr_support {α β : Type} (μ : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · rw [h a ha]
  · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
    simp [h0]

private theorem card_consistentCoeffs {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (cache : List (List Bool × ZMod p))
    (hnodup : (cache.map Prod.fst).Nodup)
    (hlen : ∀ e ∈ cache, e.1.length ≤ L)
    (hsize : cache.length ≤ m) :
    (consistentCoeffs p m cache).card * p ^ cache.length = p ^ m := by
  let emb : List Bool → ZMod p := fun a => (ofBits (a ++ [true]) : ZMod p)
  have hinj_cache : ∀ e₁ ∈ cache, ∀ e₂ ∈ cache, emb e₁.1 = emb e₂.1 → e₁ = e₂ := by
    intro e₁ h₁ e₂ h₂ heq
    have ha : e₁.1 = e₂.1 :=
      natCast_ofBits_append_true_inj hp (hlen e₁ h₁) (hlen e₂ h₂) heq
    have h1 := lookup_eq_some_of_mem_nodup hnodup h₁
    have h2 := lookup_eq_some_of_mem_nodup hnodup h₂
    have hval : some e₁.2 = some e₂.2 := h1.symm.trans (ha ▸ h2)
    exact Prod.ext ha (Option.some.inj hval)
  let T : Finset (ZMod p) := (cache.map fun e => emb e.1).toFinset
  have hT_nodup : (cache.map fun e => emb e.1).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup.of_map]
    exact hinj_cache
  have hT_card : T.card = cache.length := by
    rw [List.toFinset_card_of_nodup hT_nodup, List.length_map]
  have hT_le : T.card ≤ m := hT_card.le.trans hsize
  have hmem_T : ∀ z ∈ T, ∃ e ∈ cache, emb e.1 = z := by
    intro z hz
    simpa [T] using hz
  let yFun : T → ZMod p := fun z => (hmem_T z.val z.property).choose.2
  have hfilt : consistentCoeffs p m cache =
      Finset.univ.filter (fun c : Fin m → ZMod p => T.restrict (polynomialHash c) = yFun) := by
    ext c
    simp only [consistentCoeffs, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
      Finset.restrict, Subtype.forall]
    constructor
    · intro hc z hz
      have hspec := (hmem_T z hz).choose_spec
      have h1 := hc _ hspec.1
      change polynomialHash c (emb (hmem_T z hz).choose.1) = yFun ⟨z, hz⟩ at h1
      rwa [hspec.2] at h1
    · intro hc e he
      have hz : emb e.1 ∈ T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
      have hspec := (hmem_T (emb e.1) hz).choose_spec
      have heq_e := hinj_cache _ hspec.1 e he hspec.2
      simpa only [yFun, heq_e] using hc (emb e.1) hz
  have hdens := (isKWiseIndependentHash_polynomialHash (F := ZMod p) m).dens_filter_restrict_eq
    hT_le yFun
  rw [← hfilt, Finset.dens, Fintype.card_fun, Fintype.card_fin, ZMod.card, hT_card] at hdens
  have hp_pos : (0 : ℚ≥0) < (p : ℚ≥0) ^ cache.length := by
    have : 0 < p := NeZero.pos p
    positivity
  have hpm_pos : (0 : ℚ≥0) < (p : ℚ≥0) ^ m := by
    have : 0 < p := NeZero.pos p
    positivity
  have hq : ((consistentCoeffs p m cache).card : ℚ≥0) * (p : ℚ≥0) ^ cache.length =
      (p : ℚ≥0) ^ m := by
    have hmul := congrArg (· * ((p : ℚ≥0) ^ m * (p : ℚ≥0) ^ cache.length)) hdens
    field_simp [hp_pos.ne', hpm_pos.ne'] at hmul
    simpa only [Nat.cast_pow] using hmul
  exact_mod_cast hq

private theorem consistentCoeffs_nonempty {p m L : ℕ} [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (cache : List (List Bool × ZMod p))
    (hnodup : (cache.map Prod.fst).Nodup)
    (hlen : ∀ e ∈ cache, e.1.length ≤ L)
    (hsize : cache.length ≤ m) :
    (consistentCoeffs p m cache).Nonempty := by
  have hcard := card_consistentCoeffs hp cache hnodup hlen hsize
  have hpos : 0 < (consistentCoeffs p m cache).card := by
    by_contra h0
    have hz : (consistentCoeffs p m cache).card = 0 := by omega
    rw [hz, zero_mul] at hcard
    have : 0 < p ^ m := pow_pos (NeZero.pos p) m
    omega
  exact Finset.card_pos.mp hpos

private theorem uniformOfFinset_consistentCoeffs_step {p m L : ℕ} [Fact p.Prime]
    (hp : 2 ^ (L + 1) ≤ p) (cache : List (List Bool × ZMod p))
    (hnodup : (cache.map Prod.fst).Nodup)
    (hlen : ∀ e ∈ cache, e.1.length ≤ L)
    {a : List Bool} (ha_len : a.length ≤ L) (hlook : cache.lookup a = none)
    (hsize : cache.length + 1 ≤ m) :
    let hne := consistentCoeffs_nonempty hp cache hnodup hlen (by omega)
    PMF.uniformOfFinset (consistentCoeffs p m cache) hne =
      (PMF.uniformOfFintype (ZMod p)).bind fun y =>
        have hnodup' : (((a, y) :: cache).map Prod.fst).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨not_mem_map_fst_of_lookup_none hlook, hnodup⟩
        have hlen' : ∀ e ∈ (a, y) :: cache, e.1.length ≤ L := by
          intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact ha_len
          · exact hlen e he'
        PMF.uniformOfFinset (consistentCoeffs p m ((a, y) :: cache))
          (consistentCoeffs_nonempty hp ((a, y) :: cache) hnodup' hlen'
            (by simpa using hsize)) := by
  intro hne
  have hcard0 := card_consistentCoeffs (m := m) hp cache hnodup hlen (by omega)
  ext c
  rw [PMF.bind_apply, PMF.uniformOfFinset_apply]
  by_cases hc : c ∈ consistentCoeffs p m cache
  · rw [ite_eq_left hc]
    let y₀ : ZMod p := polynomialHash c (ofBits (a ++ [true]) : ZMod p)
    rw [tsum_eq_single y₀]
    · have hnodup' : (((a, y₀) :: cache).map Prod.fst).Nodup := by
        simp only [List.map_cons, List.nodup_cons]
        exact ⟨not_mem_map_fst_of_lookup_none hlook, hnodup⟩
      have hlen' : ∀ e ∈ (a, y₀) :: cache, e.1.length ≤ L := by
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ha_len
        · exact hlen e he'
      have hc' : c ∈ consistentCoeffs p m ((a, y₀) :: cache) := by
        simp only [consistentCoeffs, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · rfl
        · exact hc e he'
      have hcard1 := card_consistentCoeffs hp ((a, y₀) :: cache) hnodup' hlen'
        (by simpa using hsize)
      simp only [List.length_cons, pow_succ] at hcard1
      have hrel : (consistentCoeffs p m ((a, y₀) :: cache)).card * p =
          (consistentCoeffs p m cache).card := by
        have hpos : 0 < p ^ cache.length := pow_pos (NeZero.pos p) _
        have hmul : ((consistentCoeffs p m ((a, y₀) :: cache)).card * p) * p ^ cache.length =
            (consistentCoeffs p m cache).card * p ^ cache.length := by
          calc ((consistentCoeffs p m ((a, y₀) :: cache)).card * p) * p ^ cache.length
              = (consistentCoeffs p m ((a, y₀) :: cache)).card * (p ^ cache.length * p) := by
                  ring
            _ = p ^ m := hcard1
            _ = (consistentCoeffs p m cache).card * p ^ cache.length := hcard0.symm
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      have hrel_enn : ((consistentCoeffs p m ((a, y₀) :: cache)).card : ENNReal) * (p : ENNReal) =
          ((consistentCoeffs p m cache).card : ENNReal) := by exact_mod_cast hrel
      rw [PMF.uniformOfFintype_apply, PMF.uniformOfFinset_apply, ite_eq_left hc', ZMod.card,
        ← hrel_enn, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top p))
          (Or.inr (Nat.cast_ne_zero.mpr (NeZero.ne p))), mul_comm]
    · intro y hy
      have hnot : c ∉ consistentCoeffs p m ((a, y) :: cache) := by
        simp only [consistentCoeffs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
        exact ⟨(a, y), List.mem_cons_self .., Ne.symm hy⟩
      rw [PMF.uniformOfFinset_apply, ite_eq_right hnot, mul_zero]
  · rw [ite_eq_right hc]
    symm
    rw [tsum_eq_zero_iff]
    intro y
    have hnot : c ∉ consistentCoeffs p m ((a, y) :: cache) := fun h =>
      hc (by
        simp only [consistentCoeffs, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact fun e he => h e (List.mem_cons_of_mem _ he))
    rw [PMF.uniformOfFinset_apply, ite_eq_right hnot, mul_zero]

private theorem evalWithChallengeOracle_sample_bind {β : Type} (f : List Bool → List Bool) (n : ℕ)
    (cont : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inl n) →
      FunctionOracleComp Unit β) :
    evalWithChallengeOracle f (OracleComp.query (Sum.inl n) >>= cont) =
      (ProbComp.unifOracle n).bind fun x => evalWithChallengeOracle f (cont x) := by
  change ProbComp.eval ((ProbOracleComp.sample (ProbComp.unifFin n) >>= cont).run _) = _
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbComp.eval_bind,
    ProbComp.eval_unifFin]
  rfl

private theorem evalWithChallengeOracle_query_bind {β : Type} (f : List Bool → List Bool)
    (a : List Bool) (cont : List Bool → FunctionOracleComp Unit β) :
    evalWithChallengeOracle f (OracleComp.query (Sum.inr ((), a)) >>= cont) =
      evalWithChallengeOracle f (cont (f a)) := by
  change ProbComp.eval
    ((ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), a) >>=
      cont).run _) = _
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.pure_bind]
  rfl

private theorem runWith_sample_bind {β State : Type}
    (handler : (Unit × List Bool) → State → PMF (List Bool × State)) (n : ℕ)
    (cont : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inl n) →
      FunctionOracleComp Unit β) (st : State) :
    ProbOracleComp.runWith handler (OracleComp.query (Sum.inl n) >>= cont) st =
      (ProbComp.unifOracle n).bind fun x => ProbOracleComp.runWith handler (cont x) st := by
  change ProbOracleComp.runWith handler
    (ProbOracleComp.sample (ProbComp.unifFin n) >>= cont) st = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
    ProbComp.eval_unifFin]
  rfl

private theorem runWith_query_bind {β State : Type}
    (handler : (Unit × List Bool) → State → PMF (List Bool × State)) (a : List Bool)
    (cont : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inr ((), a)) →
      FunctionOracleComp Unit β) (st : State) :
    ProbOracleComp.runWith handler (OracleComp.query (Sum.inr ((), a)) >>= cont) st =
      (handler ((), a) st).bind fun res => ProbOracleComp.runWith handler (cont res.1) res.2 := by
  change ProbOracleComp.runWith handler
    (ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), a) >>= cont) st = _
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]

private theorem bind_consistentCoeffs_query_congr {β : Type} {p m k : ℕ} [NeZero p]
    (cache : List (List Bool × ZMod p)) (hne : (consistentCoeffs p m cache).Nonempty)
    {a : List Bool} {y : ZMod p} (hmem : (a, y) ∈ cache)
    (cont : List Bool → FunctionOracleComp Unit β) :
    (PMF.uniformOfFinset (consistentCoeffs p m cache) hne).bind (fun c =>
        evalWithChallengeOracle (fun b => evalPolyHashBits k (encodePolyHashKey c) b)
          (OracleComp.query (Sum.inr ((), a)) >>= cont)) =
      (PMF.uniformOfFinset (consistentCoeffs p m cache) hne).bind (fun c =>
        evalWithChallengeOracle (fun b => evalPolyHashBits k (encodePolyHashKey c) b)
          (cont (BitString.lowBits k y.val))) := by
  refine pmf_bind_congr_support _ fun c hc => ?_
  rw [PMF.mem_support_uniformOfFinset_iff] at hc
  have hpoly : polynomialHash c (ofBits (a ++ [true]) : ZMod p) = y :=
    (Finset.mem_filter.mp hc).2 (a, y) hmem
  rw [evalWithChallengeOracle_query_bind, evalPolyHashBits_encodePolyHashKey, hpoly]

private theorem evalWithChallengeOracle_polynomialHash_eq_lazyZMod {β : Type} {p m L k : ℕ}
    [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (prog : FunctionOracleComp Unit β) {r : ℕ} (hQ : prog.IsQueryBounded r)
    (hL : prog.QueriesSatisfy (fun q => q.2.length ≤ L))
    (cache : List (List Bool × ZMod p))
    (hnodup : (cache.map Prod.fst).Nodup)
    (hlen : ∀ e ∈ cache, e.1.length ≤ L)
    (hsize : cache.length + r ≤ m) :
    (PMF.uniformOfFinset (consistentCoeffs p m cache)
        (consistentCoeffs_nonempty hp cache hnodup hlen (by omega))).bind
      (fun c => evalWithChallengeOracle
        (fun a => evalPolyHashBits k (encodePolyHashKey c) a) prog) =
      (ProbOracleComp.runWith (lazyZModHandler p k) prog cache).map Prod.fst := by
  induction hQ generalizing cache with
  | pure b r =>
    simp [evalWithChallengeOracle, ProbOracleComp.runWith_pure, PMF.bind_const]
  | liftBind q cont r' _ ih =>
    have hqL : Sum.elim (fun _ => True) (fun q : Unit × List Bool => q.2.length ≤ L) q ∧
        ∀ a, OracleComp.QueriesSatisfy
          (Sum.elim (fun _ => True) (fun q : Unit × List Bool => q.2.length ≤ L)) (cont a) := by
      have h := OracleComp.QueriesSatisfy.liftBind_iff.mp hL
      exact ⟨h.1, fun a => by simpa only [pure, PFunctor.FreeM.bind] using h.2 a⟩
    cases q with
    | inl n =>
      rw [runWith_sample_bind, PMF.map_bind,
        show (fun c : Fin m → ZMod p => evalWithChallengeOracle
          (fun a => evalPolyHashBits k (encodePolyHashKey c) a)
          (OracleComp.query (Sum.inl n) >>= cont)) =
          (fun c : Fin m → ZMod p => (ProbComp.unifOracle n).bind fun x =>
            evalWithChallengeOracle (fun a => evalPolyHashBits k (encodePolyHashKey c) a) (cont x))
          from funext fun c => evalWithChallengeOracle_sample_bind _ n cont]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun x =>
        ih x (hqL.2 x) cache hnodup hlen (by simpa using hsize))
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have ha_len : a.length ≤ L := hqL.1
      rw [runWith_query_bind, PMF.map_bind]
      simp only [lazyZModHandler]
      cases hlook : cache.lookup a with
      | some y =>
        simp only [PMF.pure_bind]
        have hmem_e : (a, y) ∈ cache := by
          obtain ⟨before, after, hlist, _⟩ := List.lookup_eq_some_iff.mp hlook
          simp [hlist]
        rw [bind_consistentCoeffs_query_congr cache _ hmem_e]
        exact ih (BitString.lowBits k y.val) (hqL.2 _) cache hnodup hlen (by simp at hsize; omega)
      | none =>
        rw [uniformOfFinset_consistentCoeffs_step hp cache hnodup hlen ha_len hlook
          (by simp at hsize; omega), PMF.bind_bind, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun y => ?_)
        have hnodup' : (((a, y) :: cache).map Prod.fst).Nodup := by
          simp only [List.map_cons, List.nodup_cons]
          exact ⟨not_mem_map_fst_of_lookup_none hlook, hnodup⟩
        have hlen' : ∀ e ∈ (a, y) :: cache, e.1.length ≤ L := fun e he => by
          rcases List.mem_cons.mp he with rfl | he'
          · exact ha_len
          · exact hlen e he'
        rw [bind_consistentCoeffs_query_congr ((a, y) :: cache) _ (List.mem_cons_self ..)]
        exact ih (BitString.lowBits k y.val) (hqL.2 _) ((a, y) :: cache)
          hnodup' hlen' (by simp at hsize ⊢; omega)

private theorem runWith_lazyZMod_eq_lazyChallenge {β : Type} (p k : ℕ) [NeZero p]
    (prog : FunctionOracleComp Unit β) (cache : List (List Bool × ZMod p)) :
    (ProbOracleComp.runWith (lazyZModHandler p k) prog cache).map Prod.fst =
      (ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k)) prog
        (cache.map fun e => (e.1, BitString.lowBits k e.2.val))).map Prod.fst := by
  induction prog generalizing cache with
  | pure b => simp [ProbOracleComp.runWith_pure]
  | liftBind q cont ih =>
    cases q with
    | inl n =>
      have h1 := runWith_sample_bind (lazyZModHandler p k) n cont cache
      have h2 := runWith_sample_bind (lazyChallengeHandler (zmodLowBitsDist p k)) n cont
        (cache.map fun e => (e.1, BitString.lowBits k e.2.val))
      change (ProbOracleComp.runWith _ (OracleComp.query (Sum.inl n) >>= cont) _).map Prod.fst =
        (ProbOracleComp.runWith _ (OracleComp.query (Sum.inl n) >>= cont) _).map Prod.fst
      rw [h1, h2, PMF.map_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x => ih x cache)
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      have h1 := runWith_query_bind (lazyZModHandler p k) a cont cache
      have h2 := runWith_query_bind (lazyChallengeHandler (zmodLowBitsDist p k)) a cont
        (cache.map fun e => (e.1, BitString.lowBits k e.2.val))
      change (ProbOracleComp.runWith _
          (OracleComp.query (spec := probOracleSpec fun _ : Unit × List Bool => List Bool)
            (Sum.inr ((), a)) >>= cont) _).map Prod.fst =
        (ProbOracleComp.runWith _
          (OracleComp.query (spec := probOracleSpec fun _ : Unit × List Bool => List Bool)
            (Sum.inr ((), a)) >>= cont) _).map Prod.fst
      rw [h1, h2, PMF.map_bind, PMF.map_bind]
      simp only [lazyZModHandler, lazyChallengeHandler, Cslib.memoize,
        lookup_map_snd (fun y : ZMod p => BitString.lowBits k y.val)]
      cases hlook : cache.lookup a with
      | some y =>
        simp only [Option.map_some, PMF.monad_pure_eq_pure, PMF.pure_bind]
        exact ih (BitString.lowBits k y.val) cache
      | none =>
        simp only [Option.map_none, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind,
          PMF.pure_bind]
        conv_rhs =>
          arg 1
          rw [zmodLowBitsDist]
        rw [PMF.bind_map, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun y => ?_)
        simpa only [Function.comp_def, List.map_cons] using
          ih (BitString.lowBits k y.val) ((a, y) :: cache)

/-- **Exact `m`-query polynomial-hash to lazy-oracle equivalence**: for any `m`-query-bounded
program `prog` whose queries have length at most `L`, with prime `p ≥ 2 ^ (L + 1)`, evaluating
`prog` against a uniform degree-`< m` polynomial hash over `ZMod p` produces the exact same output
distribution as running `prog` against `lazyChallengeHandler (zmodLowBitsDist p k)`. -/
theorem evalWithChallengeOracle_polynomialHash_eq_lazyChallenge {β : Type} {p m L k : ℕ}
    [Fact p.Prime] (hp : 2 ^ (L + 1) ≤ p)
    (prog : FunctionOracleComp Unit β) (hQ : prog.IsQueryBounded m)
    (hL : prog.QueriesSatisfy (fun q => q.2.length ≤ L)) :
    (PMF.uniformOfFintype (Fin m → ZMod p)).bind (fun c =>
        evalWithChallengeOracle (fun a => evalPolyHashBits k (encodePolyHashKey c) a) prog) =
      (ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k)) prog []).map
        Prod.fst := by
  have huniv : consistentCoeffs p m [] = Finset.univ := by
    ext c
    simp [consistentCoeffs]
  have h1 := evalWithChallengeOracle_polynomialHash_eq_lazyZMod (m := m) (k := k) hp prog hQ hL []
    (by simp) (by simp) (by simp)
  have h2 := runWith_lazyZMod_eq_lazyChallenge p k prog []
  have hfin : PMF.uniformOfFinset (consistentCoeffs p m [])
      (consistentCoeffs_nonempty hp [] (by simp) (by simp) (by simp)) =
      PMF.uniformOfFintype (Fin m → ZMod p) := by
    ext c
    simp [PMF.uniformOfFinset_apply, PMF.uniformOfFintype_apply, huniv]
  rw [← hfin, h1, h2]
  rfl

/-- **1-wise marginal uniformity on arbitrary-length commitments**: for `m ≥ 1` and any bit string
`a` of arbitrary length, `evalPolyHashBits k (encodePolyHashKey c) a` under a uniform
`c : Fin m → ZMod p` is distributed as `zmodLowBitsDist p k`. -/
theorem uniform_polynomialHash_eval_eq {p m : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (k : ℕ)
    (a : List Bool) :
    (PMF.uniformOfFintype (Fin m → ZMod p)).map
        (fun c => evalPolyHashBits k (encodePolyHashKey c) a) =
      zmodLowBitsDist p k := by
  let z : ZMod p := (ofBits (a ++ [true]) : ZMod p)
  have hcomp :
      (PMF.uniformOfFintype (Fin m → ZMod p)).map
        (fun c => evalPolyHashBits k (encodePolyHashKey c) a) =
      ((PMF.uniformOfFintype (Fin m → ZMod p)).map (fun c => polynomialHash c z)).map
        (fun y => BitString.lowBits k y.val) := by
    rw [PMF.map_comp]
    refine congrArg (fun f => (PMF.uniformOfFintype (Fin m → ZMod p)).map f) (funext fun c => ?_)
    exact evalPolyHashBits_encodePolyHashKey k c a
  rw [hcomp, zmodLowBitsDist]
  congr 1
  have hkw := (isKWiseIndependentHash_polynomialHash (F := ZMod p) m).comp
    (e := fun _ : Unit => z) (fun _ _ _ => rfl)
  have hpi := uniformOfFintype_map_of_isKWise hkw (by simp [hm])
  have heq : (PMF.uniformOfFintype (Fin m → ZMod p)).map (fun c => polynomialHash c z) =
      ((PMF.uniformOfFintype (Fin m → ZMod p)).map (fun c (_ : Unit) => polynomialHash c z)).map
        (fun f => f ()) := by
    rw [PMF.map_comp]
    rfl
  rw [heq, hpi]
  let e : (Unit → ZMod p) ≃ ZMod p := Equiv.funUnique Unit (ZMod p)
  change (PMF.uniformOfFintype (Unit → ZMod p)).map e = PMF.uniformOfFintype (ZMod p)
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-! ### `m`-query hybrid bound between `zmodLowBitsDist p k` and `BitString.uniformList k` -/

private theorem advantage_bind_zmod_sub_uniform_le {p k : ℕ} [NeZero p] {g₁ g₂ : List Bool → Game}
    {ε : ℝ} (hε : 0 ≤ ε) (hinner : ∀ c, (Game.advantage (g₁ c) (g₂ c) : ℝ) ≤ ε) :
    (Game.advantage ((zmodLowBitsDist p k).bind g₁) ((BitString.uniformList k).bind g₂) : ℝ) ≤
      ε + (2 : ℝ) ^ k / p := by
  let hybrid : Game := (zmodLowBitsDist p k).bind g₂
  have htri : (Game.advantage ((zmodLowBitsDist p k).bind g₁)
      ((BitString.uniformList k).bind g₂) : ℝ) ≤
      (Game.advantage ((zmodLowBitsDist p k).bind g₁) hybrid : ℝ) +
        (Game.advantage hybrid ((BitString.uniformList k).bind g₂) : ℝ) := by
    exact_mod_cast Game.advantage_triangle ((zmodLowBitsDist p k).bind g₁) hybrid
      ((BitString.uniformList k).bind g₂)
  have h1 : (Game.advantage ((zmodLowBitsDist p k).bind g₁) hybrid : ℝ) ≤ ε :=
    NNReal.coe_le_coe.mpr (Game.advantage_bind_le_nnreal (zmodLowBitsDist p k) g₁ g₂
      (ε := ⟨ε, hε⟩) fun c => NNReal.coe_le_coe.mp (hinner c))
  have h2 : (Game.advantage hybrid ((BitString.uniformList k).bind g₂) : ℝ) ≤ (2 : ℝ) ^ k / p := by
    rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability]
    exact abs_bind_zmodLowBitsDist_sub_uniformList g₂
  linarith

/-- Hybrid bound: running an `m`-query-bounded Boolean program against
`lazyChallengeHandler (zmodLowBitsDist p k)` versus `lazyChallengeHandler (BitString.uniformList k)`
changes the acceptance probability by at most `m * (2 ^ k / p)`. -/
theorem advantage_runWith_lazyChallenge_zmod_le {p k m : ℕ} [NeZero p]
    (prog : FunctionOracleComp Unit Bool) (hQ : prog.IsQueryBounded m)
    (cache : List (List Bool × List Bool)) :
    (Game.advantage
      ((ProbOracleComp.runWith (lazyChallengeHandler (zmodLowBitsDist p k)) prog cache).map
        Prod.fst)
      ((ProbOracleComp.runWith (lazyChallengeHandler (BitString.uniformList k)) prog cache).map
        Prod.fst) : ℝ) ≤
      (m : ℝ) * ((2 : ℝ) ^ k / p) := by
  induction hQ generalizing cache with
  | pure b m =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map, Game.advantage_self, NNReal.coe_zero]
    positivity
  | liftBind q cont m' _ ih =>
    cases q with
    | inl n =>
      rw [runWith_sample_bind, runWith_sample_bind, PMF.map_bind, PMF.map_bind]
      simp only [Sum.elim_inl, add_zero]
      exact NNReal.coe_le_coe.mpr (Game.advantage_bind_le_nnreal (ProbComp.unifOracle n) _ _
        (ε := ⟨(m' : ℝ) * ((2 : ℝ) ^ k / p), by positivity⟩)
        fun x => NNReal.coe_le_coe.mp (ih x cache))
    | inr uq =>
      rcases uq with ⟨⟨⟩, a⟩
      rw [runWith_query_bind, runWith_query_bind, PMF.map_bind, PMF.map_bind]
      simp only [lazyChallengeHandler, Cslib.memoize, Sum.elim_inr]
      have hcast : ((m' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ k / p) =
          (m' : ℝ) * ((2 : ℝ) ^ k / p) + (2 : ℝ) ^ k / p := by
        push_cast
        ring
      cases hlook : cache.lookup a with
      | some c =>
        simp only [PMF.monad_pure_eq_pure, PMF.pure_bind]
        have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k / p := by positivity
        linarith [ih c cache]
      | none =>
        simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
        rw [hcast]
        exact advantage_bind_zmod_sub_uniform_le (by positivity) fun c => ih c ((a, c) :: cache)

/-! ### Bertrand prime existence -/

/-- For every `M : ℕ`, there exists a prime `p` with `2 ^ M < p ≤ 2 ^ (M + 1)`. -/
theorem exists_prime_two_pow_lt_le (M : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 ^ M < p ∧ p ≤ 2 ^ (M + 1) := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ M) (by positivity)
  refine ⟨p, hp, hgt, ?_⟩
  simpa only [pow_succ, mul_comm] using hle

end Cslib.Crypto.Impossibilities
