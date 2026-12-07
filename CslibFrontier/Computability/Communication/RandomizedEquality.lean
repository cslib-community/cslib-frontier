/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Communication.Equality
import CslibFrontier.Computability.Communication.Newman
import CslibFrontier.Computability.Communication.Rectangle
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-way communication separation for equality (`R^{pub} ≪ R^{priv} ≪ D`)

This module formalizes the classical three-way separation between public-coin randomized,
private-coin randomized, and deterministic two-party communication complexity on the `n`-bit
equality function `Cslib.Communication.equality` [KushilevitzNisan1997] (Chapter 3, Examples 3.9
and 3.13, Theorem 3.14):

1. **Exact public-coin complexity (`R^{pub}_{1/3}(EQ) = 2`):**
   - For any finite type `X` and `k : ℕ`, Alice sends `k` shared-randomness hash bits and Bob
     announces whether all `k` match (`eqHashProtocol`), giving a `(k + 1)`-bit public-coin
     protocol with one-sided error `1 / 2 ^ k` (`PublicCoin.ecomplexityFun_equality_two_pow_le`,
     [KushilevitzNisan1997, Example 3.13]).
   - Mixing `1 / 3` constant `false` (depth `0`) with `2 / 3` of the 1-bit hash protocol (depth
     `2`) gives a 2-bit public-coin protocol with two-sided error `1 / 3`
     (`PublicCoin.ecomplexityFun_equality_one_third_le`).
   - Any protocol of depth `≤ 1` depends on at most one player's input and therefore errs on at
     least `2` of the `4` pairs `{(a, a), (a, b), (b, a), (b, b)}` for `a ≠ b`; Yao's averaging
     argument (`PublicCoin.Solves.exists_distributionalError_le`) forces `2` bits for every error
     `ε < 1 / 2` (`PublicCoin.two_le_ecomplexityFun_equality`), yielding the exact value
     `PublicCoin.ecomplexityFun (1 / 3) (equality : X → X → Bool) = 2` whenever `1 < |X|`
     (`PublicCoin.ecomplexityFun_equality_one_third`).
2. **Private-coin upper bound (`R^{priv}_{1/3}(EQ_n) ≤ ⌈log₂ n⌉ + 9`):**
   Combining the `3`-hash one-sided public-coin protocol (depth `4`, error `1 / 8`) with Newman's
   theorem (`PrivateCoin.ecomplexity_le_add_clog`, [Newman1991], [KushilevitzNisan1997,
   Theorem 3.14]) at `δ = 1 / 5` yields
   `PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
   Nat.clog 2 n + 9` (`PrivateCoin.ecomplexityFun_equality_le_clog_add`).
3. **Private-coin lower bound (`R^{priv}_ε(EQ_n) = Ω(log n)` — [KushilevitzNisan1997,
   Chapter 3, Example 3.9]):**
   For any private-coin protocol `P : PrivateCoin a b X X Bool` of depth `c`, its leaf rectangles
   factor the acceptance probability as `acc(x, y) = ∑_{ℓ ∈ T} p_A(x, ℓ) · p_B(y, ℓ)` over at most
   `2 ^ c` accepting leaves, independent of the private coin counts `a, b`. Whenever `P` solves
   `equality` with error `ε < 1 / 2`, distinct inputs `x ≠ y` satisfy
   `1 - 2 ε ≤ ∑_{ℓ ∈ T} |p_A(x, ℓ) - p_A(y, ℓ)|`. Rounding each coordinate `p_A(x, ℓ) ∈ [0, 1]` to
   a uniform grid of `M = ⌊|T| / (1 - 2 ε)⌋₊ + 1` buckets yields an injection `X ↪ (T → Fin M)`
   and hence `|X| ≤ (⌊2 ^ c / (1 - 2 ε)⌋₊ + 1) ^ (2 ^ c)`
   (`PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality`). On `BitString n` at `ε = 1 / 3`,
   this yields both `Nat.clog 2 n ≤ 2 * R^{priv}_{1/3}(EQ_n) + 1`
   (`PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one`) and the `(1 - o(1)) log₂ n`
   bound `Nat.log 2 n ≤ R^{priv}_{1/3}(EQ_n) + Nat.clog 2 (Nat.log 2 n + 1)`
   (`PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log`), proving asymptotic tightness of
   Newman's `O(log n)` public-to-private overhead (`PrivateCoin.ecomplexity_le_add_clog`).
4. **Combined three-way separation (`threeWay_equality_separation`,
   `strict_threeWay_equality_separation`, `exists_mul_threeWay_equality_separation`):**
   Assembles the exact deterministic (`n + 1`), logarithmic private-coin (`Θ(log n)`), and
   constant public-coin (`2`) bounds, strict inequality `2 < R^{priv}_{1/3}(EQ_n) < n + 1` for all
   `n ≥ 33`, and arbitrary multiplicative separation for large `n`.

## Main definitions

* `Cslib.Communication.eqHashProtocol`, `Cslib.Communication.eqHashPublicCoin`: `(k + 1)`-bit
  public-coin equality protocol with one-sided error `1 / 2 ^ k`.
* `Cslib.Communication.eqTwoBitPublicCoin`: `2`-bit public-coin equality protocol with two-sided
  error `1 / 3`.

## Main results

* `Cslib.Communication.PublicCoin.ecomplexityFun_equality_two_pow_le`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_equality_one_third_le`,
  `Cslib.Communication.PublicCoin.two_le_ecomplexityFun_equality`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_equality_one_third`: public-coin bounds and exact
  value `R^{pub}_{1/3}(EQ) = 2`.
* `Cslib.Communication.PrivateCoin.ecomplexityFun_equality_le_clog_add`: Newman `O(log n)`
  private-coin upper bound for `equality`.
* `Cslib.Communication.PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality`,
  `Cslib.Communication.PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one`,
  `Cslib.Communication.PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log`:
  `Ω(log n)` private-coin lower bound ([KushilevitzNisan1997, Chapter 3, Example 3.9]) and
  tightness of Newman's theorem ([KushilevitzNisan1997, Theorem 3.14]).
* `Cslib.Communication.threeWay_equality_separation`,
  `Cslib.Communication.strict_threeWay_equality_separation`,
  `Cslib.Communication.exists_mul_threeWay_equality_separation`: combined three-way separation.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 3, Examples 3.9 & 3.13,
  Theorem 3.14][KushilevitzNisan1997]
* [I. Newman, *Private vs. common random bits in communication complexity*][Newman1991]
-/

public section

namespace Cslib.Communication

open Finset Probability

/-! ### 1. Public-coin protocols and exact `R^{pub}_{1/3}(EQ) = 2` -/

section PublicCoinEquality

variable {X : Type*}

/-- Deterministic `(k + 1)`-bit equality test parameterized by `k` hash functions `h`: Alice sends
`fun i => h i x` and Bob announces whether `h i x = h i y` for every `i : Fin k`. -/
@[expose] def eqHashProtocol {k : ℕ} (h : Fin k → X → Bool) : Protocol X X Bool :=
  Protocol.aliceSend k (fun x i => h i x) fun m =>
    Protocol.bob (fun y => decide (∀ i, m i = h i y)) (.output false) (.output true)

@[simp] theorem run_eqHashProtocol {k : ℕ} (h : Fin k → X → Bool) (x y : X) :
    (eqHashProtocol h).run x y = decide (∀ i, h i x = h i y) := by
  dsimp only [eqHashProtocol]
  rw [Protocol.run_aliceSend, Protocol.run_bob]
  cases decide (∀ i, h i x = h i y) <;> rfl

theorem depth_eqHashProtocol_le {k : ℕ} (h : Fin k → X → Bool) :
    (eqHashProtocol h).depth ≤ k + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp

/-- Public-coin `(k + 1)`-bit equality protocol drawing `k` independent uniform random functions
`X → Bool`. -/
noncomputable def eqHashPublicCoin (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    PublicCoin X X Bool :=
  (PMF.uniformOfFintype (Fin k → X → Bool)).map eqHashProtocol

/-- Public-coin `2`-bit equality protocol with two-sided error `1 / 3`: outputs `false` with
probability `1 / 3` (`t = 0`, depth `0`) and runs the 1-bit hash test with probability `2 / 3`
(`t ≠ 0`, depth `2`). -/
noncomputable def eqTwoBitPublicCoin (X : Type*) [Fintype X] [DecidableEq X] :
    PublicCoin X X Bool :=
  (PMF.uniformOfFintype (Fin 3 × (X → Bool))).map fun p =>
    if p.1 = 0 then Protocol.output false else eqHashProtocol (k := 1) (fun _ => p.2)

private theorem two_mul_card_hash_eq [Fintype X] [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    2 * #{h : X → Bool | h x = h y} = Fintype.card (X → Bool) := by
  let flip : (X → Bool) → (X → Bool) := fun h => Function.update h x (!h x)
  have hinv : Function.Involutive flip := fun h => by
    funext z
    by_cases hz : z = x
    · subst hz; simp [flip]
    · simp [flip, hz]
  have hbij : #{h : X → Bool | h x = h y} = #{h : X → Bool | ¬h x = h y} := by
    refine Finset.card_bij (fun h _ => flip h) (fun h hh => ?_)
      (fun h₁ _ h₂ _ heq => hinv.injective heq) (fun h hh => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      simp only [flip, Function.update_self, Function.update_of_ne hxy.symm, hh,
        Bool.not_eq_self, not_false_eq_true]
    · refine ⟨flip h, ?_, hinv h⟩
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      simp only [flip, Function.update_self, Function.update_of_ne hxy.symm]
      cases hx : h x <;> cases hy : h y <;> simp_all
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (X → Bool)))
    (fun h => h x = h y)
  simp only [card_univ] at hsum
  omega

private theorem two_pow_mul_card_hash_pi_eq [Fintype X] [DecidableEq X] (k : ℕ) {x y : X}
    (hxy : x ≠ y) :
    2 ^ k * #{h : Fin k → X → Bool | ∀ i, h i x = h i y} = Fintype.card (Fin k → X → Bool) := by
  set S : Finset (X → Bool) := univ.filter fun h => h x = h y
  have hpi : #{h : Fin k → X → Bool | ∀ i, h i x = h i y} = #S ^ k := by
    have hset : (univ.filter fun h : Fin k → X → Bool => ∀ i, h i x = h i y) =
        Fintype.piFinset fun _ : Fin k => S := by
      ext h
      simp [S]
    rw [hset, Fintype.card_piFinset_const]
  rw [hpi, ← mul_pow, two_mul_card_hash_eq hxy]
  have hcard : Fintype.card (Fin k → X → Bool) = Fintype.card (X → Bool) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  exact hcard.symm

theorem eqHashPublicCoin_depth_le [Fintype X] [DecidableEq X] (k : ℕ) :
    (eqHashPublicCoin X k).depth ≤ k + 1 :=
  PMF.maxCost_map_le_of_le Protocol.depth eqHashProtocol _ fun h _ =>
    Nat.cast_le.2 (depth_eqHashProtocol_le h)

theorem eqHashPublicCoin_solves [Fintype X] [DecidableEq X] (k : ℕ) :
    (eqHashPublicCoin X k).Solves (1 / (2 : ℝ) ^ k)
      (fun x y z => equality x y = z) Set.univ Set.univ := by
  intro x _ y _
  rw [PublicCoin.errorProb, eqHashPublicCoin, PMF.errorProb, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_toReal]
  have hpre : eqHashProtocol ⁻¹' {p : Protocol X X Bool | ¬equality x y = p.run x y} =
      {h : Fin k → X → Bool | ¬equality x y = decide (∀ i, h i x = h i y)} := by
    ext h; simp [run_eqHashProtocol]
  rw [hpre]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Set.mem_ofPred_eq]
  by_cases hxy : x = y
  · subst hxy
    have hzero : (∑ h : Fin k → X → Bool,
        if ¬equality x x = decide (∀ i, h i x = h i x) then
          ((Fintype.card (Fin k → X → Bool) : ℝ))⁻¹
        else 0) = 0 := by
      refine sum_eq_zero fun h _ => ?_
      simp [equality]
    rw [hzero]
    positivity
  · have hfilt : (univ.filter fun h : Fin k → X → Bool =>
        ¬equality x y = decide (∀ i, h i x = h i y)) =
        univ.filter fun h : Fin k → X → Bool => ∀ i, h i x = h i y := by
      ext h
      simp [equality, hxy]
    have hsum : (∑ h : Fin k → X → Bool,
        if ¬equality x y = decide (∀ i, h i x = h i y) then
          ((Fintype.card (Fin k → X → Bool) : ℝ))⁻¹
        else 0) =
        (#{h : Fin k → X → Bool | ∀ i, h i x = h i y} : ℝ) /
          (Fintype.card (Fin k → X → Bool) : ℝ) := by
      rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum]
    have hcard : (2 : ℝ) ^ k * (#{h : Fin k → X → Bool | ∀ i, h i x = h i y} : ℝ) =
        (Fintype.card (Fin k → X → Bool) : ℝ) := by
      exact_mod_cast two_pow_mul_card_hash_pi_eq k hxy
    have hpos : (0 : ℝ) < Fintype.card (Fin k → X → Bool) := by positivity
    rw [div_le_iff₀ hpos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    field_simp
    linarith

/-- **Public-coin one-sided upper bound for `equality`**: for any finite type `X` and `k : ℕ`,
`equality` has a `(k + 1)`-bit public-coin protocol with one-sided error `1 / 2 ^ k`. -/
theorem PublicCoin.ecomplexityFun_equality_two_pow_le [Finite X] [DecidableEq X] (k : ℕ) :
    PublicCoin.ecomplexityFun (1 / (2 : ℝ) ^ k) (equality : X → X → Bool) ≤ k + 1 := by
  have := Fintype.ofFinite X
  exact (PublicCoin.ecomplexity_le_depth (eqHashPublicCoin_solves k)).trans
    (eqHashPublicCoin_depth_le k)

theorem eqTwoBitPublicCoin_depth_le [Fintype X] [DecidableEq X] :
    (eqTwoBitPublicCoin X).depth ≤ 2 := by
  refine PMF.maxCost_map_le_of_le Protocol.depth _ _ fun p _ => ?_
  by_cases h0 : p.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact Nat.cast_le.2 (depth_eqHashProtocol_le (k := 1) fun _ => p.2)

theorem eqTwoBitPublicCoin_solves [Fintype X] [DecidableEq X] :
    (eqTwoBitPublicCoin X).Solves (1 / 3)
      (fun x y z => equality x y = z) Set.univ Set.univ := by
  intro x _ y _
  rw [PublicCoin.errorProb, eqTwoBitPublicCoin, PMF.errorProb, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, Fintype.card_fin, Set.mem_preimage, Set.mem_ofPred_eq]
  set N : ℕ := Fintype.card (X → Bool)
  have hNpos : (0 : ℝ) < N := by dsimp only [N]; positivity
  by_cases hxy : x = y
  · subst hxy
    have hset : (univ.filter fun p : Fin 3 × (X → Bool) =>
        ¬equality x x =
          (if p.1 = 0 then Protocol.output false
            else eqHashProtocol (k := 1) fun _ => p.2).run x x) =
        ({0} : Finset (Fin 3)) ×ˢ (univ : Finset (X → Bool)) := by
      ext ⟨t, h⟩
      fin_cases t <;> simp [equality]
    have hsum : (∑ p : Fin 3 × (X → Bool),
        if ¬equality x x =
            (if p.1 = 0 then Protocol.output false
              else eqHashProtocol (k := 1) fun _ => p.2).run x x then
          ((3 * N : ℕ) : ℝ)⁻¹
        else 0) = (N : ℝ) / ((3 * N : ℕ) : ℝ) := by
      rw [← sum_filter, hset, sum_const, card_product, card_singleton, card_univ, one_mul,
        nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum]
    push_cast
    field_simp
    rfl
  · have hset : (univ.filter fun p : Fin 3 × (X → Bool) =>
        ¬equality x y =
          (if p.1 = 0 then Protocol.output false
            else eqHashProtocol (k := 1) fun _ => p.2).run x y) =
        ({1, 2} : Finset (Fin 3)) ×ˢ (univ.filter fun h : X → Bool => h x = h y) := by
      ext ⟨t, h⟩
      fin_cases t <;> simp [equality, hxy]
    have hcard :
        #(({1, 2} : Finset (Fin 3)) ×ˢ (univ.filter fun h : X → Bool => h x = h y)) = N := by
      rw [card_product, card_pair (by decide)]
      exact two_mul_card_hash_eq hxy
    have hsum : (∑ p : Fin 3 × (X → Bool),
        if ¬equality x y =
            (if p.1 = 0 then Protocol.output false
              else eqHashProtocol (k := 1) fun _ => p.2).run x y then
          ((3 * N : ℕ) : ℝ)⁻¹
        else 0) = (N : ℝ) / ((3 * N : ℕ) : ℝ) := by
      rw [← sum_filter, hset, sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
    rw [hsum]
    push_cast
    field_simp
    rfl

/-- **Public-coin `2`-bit upper bound at error `1 / 3`**: `R^{pub}_{1/3}(EQ) ≤ 2` on every finite
type `X`. -/
theorem PublicCoin.ecomplexityFun_equality_one_third_le [Finite X] [DecidableEq X] :
    PublicCoin.ecomplexityFun (1 / 3) (equality : X → X → Bool) ≤ 2 := by
  have := Fintype.ofFinite X
  exact (PublicCoin.ecomplexity_le_depth (eqTwoBitPublicCoin_solves (X := X))).trans
    (eqTwoBitPublicCoin_depth_le (X := X))

private theorem depth_le_one_eq_const_left_or_right {Y Z : Type*} (p : Protocol X Y Z)
    (hd : p.depth ≤ 1) :
    (∀ x y₁ y₂, p.run x y₁ = p.run x y₂) ∨ (∀ x₁ x₂ y, p.run x₁ y = p.run x₂ y) := by
  cases p with
  | output z => exact Or.inl fun _ _ _ => rfl
  | alice send p₀ p₁ =>
    left
    simp only [Protocol.depth_alice] at hd
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ => intro x _ _; simp
      | alice _ _ _ => simp at hd
      | bob _ _ _ => simp at hd
    | alice _ _ _ => simp at hd
    | bob _ _ _ => simp at hd
  | bob send p₀ p₁ =>
    right
    simp only [Protocol.depth_bob] at hd
    cases p₀ with
    | output z₀ =>
      cases p₁ with
      | output z₁ => intro _ _ y; simp
      | alice _ _ _ => simp at hd
      | bob _ _ _ => simp at hd
    | alice _ _ _ => simp at hd
    | bob _ _ _ => simp at hd

private theorem two_le_card_err_of_ignore_second [DecidableEq X] {a b : X} (hab : a ≠ b)
    (g : X → X → Bool) (hconst : ∀ x y₁ y₂, g x y₁ = g x y₂) :
    let fpair : Bool × Bool → X × X := fun q => (if q.1 then a else b, if q.2 then a else b)
    2 ≤ #{q : Bool × Bool | ¬equality (fpair q).1 (fpair q).2 = g (fpair q).1 (fpair q).2} := by
  intro fpair
  set S : Finset (Bool × Bool) := univ.filter fun q : Bool × Bool =>
    ¬equality (fpair q).1 (fpair q).2 = g (fpair q).1 (fpair q).2
  have h1 := hconst a a b
  have h2 := hconst b a b
  have hmem1 : (true, true) ∈ S ∨ (true, false) ∈ S := by
    by_cases ha : g a a = true
    · right
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, Bool.false_eq_true, ← h1, ha, equality, hab, decide_false,
        not_false_eq_true]
    · left
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, equality, decide_true, Bool.true_eq]
      exact ha
  have hmem2 : (false, false) ∈ S ∨ (false, true) ∈ S := by
    by_cases hb : g b b = true
    · right
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, Bool.false_eq_true, h2, hb, equality, hab.symm, decide_false,
        not_false_eq_true]
    · left
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [Bool.false_eq_true, ↓reduceIte, equality, decide_true, Bool.true_eq]
      exact hb
  rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2' <;>
    exact (card_pair (by decide)).symm.trans_le
      (card_le_card (insert_subset h1' (singleton_subset_iff.2 h2')))

/-- **Public-coin lower bound for `equality`**: for any finite type `X` with at least two elements
and any error `ε < 1 / 2`, every public-coin protocol computing `equality` needs at least `2`
bits. -/
theorem PublicCoin.two_le_ecomplexityFun_equality [Fintype X] [DecidableEq X]
    (hX : 1 < Fintype.card X) {ε : ℝ} (hε : ε < 1 / 2) :
    2 ≤ PublicCoin.ecomplexityFun ε (equality : X → X → Bool) := by
  rw [PublicCoin.ecomplexityFun, PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hX
  let fpair : Bool × Bool → X × X := fun q => (if q.1 then a else b, if q.2 then a else b)
  let ν : PMF (X × X) := (PMF.uniformOfFintype (Bool × Bool)).map fpair
  obtain ⟨p, hp_supp, hp_err⟩ :=
    hμ.exists_distributionalError_le ν fun _ _ => ⟨trivial, trivial⟩
  suffices h2 : 2 ≤ p.depth from (Nat.cast_le.2 h2).trans (PublicCoin.depth_le_depth hp_supp)
  by_contra hlt
  have hd : p.depth ≤ 1 := by omega
  have herr_ge : (1 / 2 : ℝ) ≤ p.distributionalError ν (fun x y z => equality x y = z) := by
    rw [Protocol.distributionalError, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_apply_toReal]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Fintype.card_prod, Fintype.card_bool, Set.mem_preimage, Set.mem_ofPred_eq]
    set S : Finset (Bool × Bool) := univ.filter fun q : Bool × Bool =>
      ¬equality (fpair q).1 (fpair q).2 = p.run (fpair q).1 (fpair q).2
    have hcount : 2 ≤ #S := by
      rcases depth_le_one_eq_const_left_or_right p hd with hL | hR
      · exact two_le_card_err_of_ignore_second hab p.run hL
      · have hswap := two_le_card_err_of_ignore_second hab (fun x y => p.run y x)
          (fun x y₁ y₂ => hR y₁ y₂ x)
        have hbij : #{q : Bool × Bool |
              ¬equality (fpair q).1 (fpair q).2 = p.run (fpair q).2 (fpair q).1} = #S := by
          refine Finset.card_bij (fun q _ => (q.2, q.1)) (fun q hq => ?_)
            (fun q₁ _ q₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
          · simp only [S, mem_filter, mem_univ, true_and, fpair] at hq ⊢
            simpa only [equality, eq_comm] using hq
          · simp only [S, mem_filter, mem_univ, true_and, fpair] at hq ⊢
            simpa only [equality, eq_comm] using hq
        exact hbij ▸ hswap
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hcountR : (2 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hcount
    change (1 / 2 : ℝ) ≤ (#S : ℝ) * ((2 * 2 : ℕ) : ℝ)⁻¹
    norm_num
    linarith
  linarith

/-- **Exact public-coin communication complexity of `equality` at error `1 / 3`**: for every
finite type `X` with at least two elements, `R^{pub}_{1/3}(EQ) = 2`. -/
theorem PublicCoin.ecomplexityFun_equality_one_third [Fintype X] [DecidableEq X]
    (hX : 1 < Fintype.card X) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : X → X → Bool) = 2 :=
  le_antisymm PublicCoin.ecomplexityFun_equality_one_third_le
    (PublicCoin.two_le_ecomplexityFun_equality hX (by norm_num))

end PublicCoinEquality

/-! ### 2. Private-coin `O(log n)` upper bound via Newman's theorem -/

section PrivateCoinUpper

/-- **Private-coin upper bound for `n`-bit `equality`**: Newman's theorem applied to the `3`-hash
one-sided public-coin protocol (depth `4`, error `1 / 8`) with `δ = 1 / 5` yields
`R^{priv}_{1/3}(EQ_n) ≤ ⌈log₂ n⌉ + 9`. -/
theorem PrivateCoin.ecomplexityFun_equality_le_clog_add (n : ℕ) :
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      Nat.clog 2 n + 9 := by
  have hanti : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      PrivateCoin.ecomplexityFun (1 / 8 + 1 / 5)
        (equality : BitString n → BitString n → Bool) :=
    PrivateCoin.ecomplexity_anti (by norm_num)
  have hnew := PrivateCoin.ecomplexity_le_add_clog
    (X := BitString n) (Y := BitString n) (Z := Bool)
    (R := fun x y z => equality x y = z) (A := Set.univ) (B := Set.univ)
    (n := n) (by simp) (by simp) (ε := 1 / 8) (δ := 1 / 5) (by norm_num)
  have hpub :
      PublicCoin.ecomplexityFun (1 / 8) (equality : BitString n → BitString n → Bool) ≤ 4 := by
    have h := PublicCoin.ecomplexityFun_equality_two_pow_le (X := BitString n) 3
    rw [show (1 : ℝ) / (2 : ℝ) ^ 3 = 1 / 8 by norm_num] at h
    exact h.trans_eq (by norm_num)
  have hceil : ⌈(n : ℝ) / (1 / 5 : ℝ) ^ 2⌉₊ = 25 * n := by
    have hrew : (n : ℝ) / (1 / 5 : ℝ) ^ 2 = ((25 * n : ℕ) : ℝ) := by push_cast; ring
    rw [hrew, Nat.ceil_natCast]
  have hclog : Nat.clog 2 (25 * n) ≤ Nat.clog 2 n + 5 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine Nat.clog_le_of_le_pow ?_
      calc 25 * n ≤ 32 * n := by omega
        _ = 2 ^ 5 * n := by norm_num
        _ ≤ 2 ^ 5 * 2 ^ Nat.clog 2 n :=
            Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two n)
        _ = 2 ^ (Nat.clog 2 n + 5) := by rw [pow_add, mul_comm]
  refine hanti.trans (hnew.trans ?_)
  rw [hceil]
  calc PublicCoin.ecomplexityFun (1 / 8) (equality : BitString n → BitString n → Bool) +
        (Nat.clog 2 (25 * n) : ℕ∞)
      ≤ 4 + (Nat.clog 2 n + 5 : ℕ) := by
        gcongr
    _ = (Nat.clog 2 n : ℕ∞) + 9 := by
        push_cast
        ring

end PrivateCoinUpper

/-! ### 3. Private-coin `Ω(log n)` lower bound ([KushilevitzNisan1997, Chapter 3, Example 3.9]) -/

section PrivateCoinLower

private theorem abs_sub_le_inv_of_bucket_eq {M : ℕ} (hM : 1 ≤ M) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (heq : min (M - 1) ⌊(M : ℝ) * p⌋₊ = min (M - 1) ⌊(M : ℝ) * q⌋₊) :
    |p - q| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMp_nn : 0 ≤ (M : ℝ) * p := mul_nonneg hMpos.le hp0
  have hMq_nn : 0 ≤ (M : ℝ) * q := mul_nonneg hMpos.le hq0
  have hdiff : |(M : ℝ) * p - (M : ℝ) * q| ≤ 1 := by
    set j := min (M - 1) ⌊(M : ℝ) * p⌋₊
    by_cases hj : j < M - 1
    · have hpj : ⌊(M : ℝ) * p⌋₊ = j := by
        have hlt : ⌊(M : ℝ) * p⌋₊ < M - 1 := by
          by_contra hge
          have : j = M - 1 := min_eq_left (Nat.le_of_not_lt hge)
          omega
        exact (min_eq_right hlt.le).symm
      have hqj : ⌊(M : ℝ) * q⌋₊ = j := by
        have hlt : ⌊(M : ℝ) * q⌋₊ < M - 1 := by
          by_contra hge
          have : j = M - 1 := heq.trans (min_eq_left (Nat.le_of_not_lt hge))
          omega
        exact (min_eq_right hlt.le).symm.trans heq.symm
      have hp_lo : (j : ℝ) ≤ (M : ℝ) * p := hpj ▸ Nat.floor_le hMp_nn
      have hp_hi : (M : ℝ) * p < (j : ℝ) + 1 := hpj ▸ Nat.lt_floor_add_one _
      have hq_lo : (j : ℝ) ≤ (M : ℝ) * q := hqj ▸ Nat.floor_le hMq_nn
      have hq_hi : (M : ℝ) * q < (j : ℝ) + 1 := hqj ▸ Nat.lt_floor_add_one _
      rw [abs_le]
      constructor <;> linarith
    · have hj_eq : j = M - 1 := le_antisymm (min_le_left _ _) (Nat.le_of_not_lt hj)
      have hp_ge : M - 1 ≤ ⌊(M : ℝ) * p⌋₊ := hj_eq ▸ min_le_right _ _
      have hq_ge : M - 1 ≤ ⌊(M : ℝ) * q⌋₊ := (hj_eq.symm.trans heq) ▸ min_le_right _ _
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM, Nat.cast_one]
      have hp_lo : (M : ℝ) - 1 ≤ (M : ℝ) * p :=
        hM1 ▸ (Nat.cast_le.2 hp_ge).trans (Nat.floor_le hMp_nn)
      have hq_lo : (M : ℝ) - 1 ≤ (M : ℝ) * q :=
        hM1 ▸ (Nat.cast_le.2 hq_ge).trans (Nat.floor_le hMq_nn)
      have hp_hi : (M : ℝ) * p ≤ (M : ℝ) := by nlinarith
      have hq_hi : (M : ℝ) * q ≤ (M : ℝ) := by nlinarith
      rw [abs_le]
      constructor <;> linarith
  have habs : (M : ℝ) * |p - q| ≤ 1 := by
    have : (M : ℝ) * |p - q| = |(M : ℝ) * p - (M : ℝ) * q| := by
      rw [← mul_sub, abs_mul, abs_of_pos hMpos]
    linarith
  exact (le_div_iff₀ hMpos).2 (by linarith)

open Classical in
/-- **Product-of-marginals leaf factorization for private-coin protocols**: for any
`P : PrivateCoin a b X Y Bool`, the probability that `P` outputs `true` on `(x, y)` equals
`∑ ℓ ∈ T, p_A(x, ℓ) * p_B(y, ℓ)` over accepting leaves `T`. -/
private theorem acceptProb_eq_sum_leafMarginals {a b : ℕ} {X Y : Type*}
    (P : PrivateCoin a b X Y Bool) (x : X) (y : Y) :
    let T : Finset (Fin P.leafCount) := univ.filter fun ℓ => P.leafOutput ℓ = true
    let pA : X → Fin P.leafCount → ℝ := fun u ℓ =>
      (#{rA : BitString a | (u, rA) ∈ P.leafAlice ℓ} : ℝ) / (2 : ℝ) ^ a
    let pB : Y → Fin P.leafCount → ℝ := fun v ℓ =>
      (#{rB : BitString b | (v, rB) ∈ P.leafBob ℓ} : ℝ) / (2 : ℝ) ^ b
    ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
      {r | P.run (x, r.1) (y, r.2) = true}).toReal =
      ∑ ℓ ∈ T, pA x ℓ * pB y ℓ := by
  intro T pA pB
  rw [PMF.toOuterMeasure_apply_toReal]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_prod, BitString.card, Set.mem_ofPred_eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard_split :
      #{r : BitString a × BitString b | P.run (x, r.1) (y, r.2) = true} =
      ∑ ℓ ∈ T, #{rA : BitString a | (x, rA) ∈ P.leafAlice ℓ} *
        #{rB : BitString b | (y, rB) ∈ P.leafBob ℓ} := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := univ.filter fun r : BitString a × BitString b => P.run (x, r.1) (y, r.2) = true)
      (t := T) (f := fun r => P.leaf (x, r.1) (y, r.2)) fun r hr => by
        rw [Finset.mem_coe, mem_filter] at hr ⊢
        exact ⟨mem_univ _, by rw [← Protocol.run_eq_leafOutput_leaf]; exact hr.2⟩
    rw [hfib]
    refine sum_congr rfl fun ℓ hℓ => ?_
    have hℓ_out : P.leafOutput ℓ = true := (mem_filter.1 hℓ).2
    have hprod :
        ((univ.filter fun r : BitString a × BitString b => P.run (x, r.1) (y, r.2) = true).filter
          fun r => P.leaf (x, r.1) (y, r.2) = ℓ) =
        (univ.filter fun rA : BitString a => (x, rA) ∈ P.leafAlice ℓ) ×ˢ
          (univ.filter fun rB : BitString b => (y, rB) ∈ P.leafBob ℓ) := by
      ext ⟨rA, rB⟩
      simp only [mem_filter, mem_univ, true_and, mem_product, Protocol.leaf_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [Protocol.run_eq_leafOutput h.1 h.2, hℓ_out]
    rw [hprod, card_product]
  rw [hcard_split, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun ℓ _ => ?_
  dsimp only [pA, pB]
  push_cast
  ring

open Classical in
/-- **Private-coin finite-set cardinality bound for `equality`** ([KushilevitzNisan1997, Chapter 3,
Example 3.9]): if a private-coin protocol `P : PrivateCoin a b X X Bool` solves `equality` on a
finite type `X` with error `ε < 1 / 2`, then
`|X| ≤ (⌊2 ^ P.depth / (1 - 2 ε)⌋₊ + 1) ^ (2 ^ P.depth)`, independent of the numbers `a, b` of
private random bits. -/
theorem PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality {a b : ℕ} {X : Type*}
    [Fintype X] [DecidableEq X] {P : PrivateCoin a b X X Bool} {ε : ℝ} (hε : ε < 1 / 2)
    (hP : P.Solves ε (fun x y z => equality x y = z) Set.univ Set.univ) :
    Fintype.card X ≤ (⌊(2 ^ P.depth : ℝ) / (1 - 2 * ε)⌋₊ + 1) ^ (2 ^ P.depth) := by
  let T : Finset (Fin P.leafCount) := univ.filter fun ℓ => P.leafOutput ℓ = true
  let pA : X → Fin P.leafCount → ℝ := fun u ℓ =>
    (#{rA : BitString a | (u, rA) ∈ P.leafAlice ℓ} : ℝ) / (2 : ℝ) ^ a
  let pB : X → Fin P.leafCount → ℝ := fun v ℓ =>
    (#{rB : BitString b | (v, rB) ∈ P.leafBob ℓ} : ℝ) / (2 : ℝ) ^ b
  have hpA_nn (u : X) (ℓ : Fin P.leafCount) : 0 ≤ pA u ℓ := by dsimp only [pA]; positivity
  have hpA_le1 (u : X) (ℓ : Fin P.leafCount) : pA u ℓ ≤ 1 := by
    dsimp only [pA]
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, BitString.card])
  have hpB_nn (v : X) (ℓ : Fin P.leafCount) : 0 ≤ pB v ℓ := by dsimp only [pB]; positivity
  have hpB_le1 (v : X) (ℓ : Fin P.leafCount) : pB v ℓ ≤ 1 := by
    dsimp only [pB]
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_filter_le _ _).trans_eq (by rw [card_univ, BitString.card])
  have hacc_diag (x : X) : 1 - ε ≤ ∑ ℓ ∈ T, pA x ℓ * pB x ℓ := by
    have herr : P.errorProb (fun u v z => equality u v = z) x x ≤ ε := hP x trivial x trivial
    have hcomp :
        ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
          {r | P.run (x, r.1) (x, r.2) = true}).toReal +
        P.errorProb (fun u v z => equality u v = z) x x = 1 := by
      rw [PrivateCoin.errorProb, PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Set.mem_ofPred_eq, equality, decide_true, Bool.true_eq, Bool.not_eq_true]
      rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        ← add_mul]
      have htot := card_filter_add_card_filter_not
        (s := (univ : Finset (BitString a × BitString b)))
        (fun r => P.run (x, r.1) (x, r.2) = true)
      simp only [Bool.not_eq_true, card_univ] at htot
      have htotR : ((#{r : BitString a × BitString b | P.run (x, r.1) (x, r.2) = true} : ℝ) +
          #{r : BitString a × BitString b | P.run (x, r.1) (x, r.2) = false}) =
          (Fintype.card (BitString a × BitString b) : ℝ) := by exact_mod_cast htot
      rw [htotR, mul_inv_cancel₀ (by positivity)]
    rw [← acceptProb_eq_sum_leafMarginals P x x]
    linarith
  have hacc_off {x y : X} (hxy : x ≠ y) : ∑ ℓ ∈ T, pA x ℓ * pB y ℓ ≤ ε := by
    have herr : P.errorProb (fun u v z => equality u v = z) x y ≤ ε := hP x trivial y trivial
    have heq : P.errorProb (fun u v z => equality u v = z) x y =
        ((PMF.uniformOfFintype (BitString a × BitString b)).toOuterMeasure
          {r | P.run (x, r.1) (y, r.2) = true}).toReal := by
      rw [PrivateCoin.errorProb]
      congr 2
      ext r
      simp [equality, hxy]
    rw [← acceptProb_eq_sum_leafMarginals P x y, ← heq]
    exact herr
  have hsep {x y : X} (hxy : x ≠ y) : 1 - 2 * ε ≤ ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| := by
    have hd := hacc_diag y
    have ho := hacc_off hxy
    have hdiff : ∑ ℓ ∈ T, pA y ℓ * pB y ℓ - ∑ ℓ ∈ T, pA x ℓ * pB y ℓ ≤
        ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun ℓ _ => ?_
      have hfac : pA y ℓ * pB y ℓ - pA x ℓ * pB y ℓ = (pA y ℓ - pA x ℓ) * pB y ℓ := by ring
      rw [hfac]
      calc (pA y ℓ - pA x ℓ) * pB y ℓ
          ≤ |pA y ℓ - pA x ℓ| * pB y ℓ :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hpB_nn y ℓ)
        _ ≤ |pA y ℓ - pA x ℓ| * 1 :=
            mul_le_mul_of_nonneg_left (hpB_le1 y ℓ) (abs_nonneg _)
        _ = |pA x ℓ - pA y ℓ| := by rw [mul_one, abs_sub_comm]
    linarith
  set M : ℕ := ⌊(#T : ℝ) / (1 - 2 * ε)⌋₊ + 1
  have hM1 : 1 ≤ M := Nat.succ_pos _
  let bucket : X → (T → Fin M) := fun x ℓ =>
    ⟨min (M - 1) ⌊(M : ℝ) * pA x ℓ.val⌋₊, by omega⟩
  have hinj : Function.Injective bucket := by
    intro x y hxy_eq
    by_contra hne
    have hsum_le : ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ| ≤ (#T : ℝ) / (M : ℝ) := by
      calc ∑ ℓ ∈ T, |pA x ℓ - pA y ℓ|
          ≤ ∑ _ℓ ∈ T, (1 / (M : ℝ)) := by
            refine sum_le_sum fun ℓ hℓ => ?_
            have hbe := congrArg Fin.val (congrFun hxy_eq ⟨ℓ, hℓ⟩)
            exact abs_sub_le_inv_of_bucket_eq hM1 (hpA_nn x ℓ) (hpA_le1 x ℓ)
              (hpA_nn y ℓ) (hpA_le1 y ℓ) hbe
        _ = (#T : ℝ) / (M : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one_div]
    have hlt_M : (#T : ℝ) / (1 - 2 * ε) < (M : ℝ) := by
      dsimp only [M]
      push_cast
      exact Nat.lt_floor_add_one _
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hγpos : (0 : ℝ) < 1 - 2 * ε := by linarith
    have hlt_γ : (#T : ℝ) / (M : ℝ) < 1 - 2 * ε := by
      rw [div_lt_iff₀ hMpos]
      have := (div_lt_iff₀ hγpos).1 hlt_M
      linarith
    linarith [hsep hne]
  have hcard_le : Fintype.card X ≤ M ^ #T := by
    have h := Fintype.card_le_of_injective bucket hinj
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
  have hT_le : #T ≤ 2 ^ P.depth :=
    ((card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])).trans
      P.leafCount_le_two_pow_depth
  have hM_le : M ≤ ⌊(2 ^ P.depth : ℝ) / (1 - 2 * ε)⌋₊ + 1 := by
    refine Nat.add_le_add_right (Nat.floor_mono ?_) 1
    exact div_le_div_of_nonneg_right (by exact_mod_cast hT_le) (by linarith)
  exact hcard_le.trans ((Nat.pow_le_pow_left hM_le #T).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) hT_le))

/-- **Bit-string private-coin depth lower bound for `equality` at `ε = 1 / 3`**: every private-coin
protocol of depth `c` solving `n`-bit `equality` with error `1 / 3` satisfies
`n ≤ (c + 2) * 2 ^ c`. -/
theorem PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality {a b n : ℕ}
    {P : PrivateCoin a b (BitString n) (BitString n) Bool}
    (hP : P.Solves (1 / 3) (fun x y z => equality x y = z) Set.univ Set.univ) :
    n ≤ (P.depth + 2) * 2 ^ P.depth := by
  have hcard := PrivateCoin.card_le_pow_two_pow_depth_of_solves_equality (by norm_num) hP
  rw [BitString.card] at hcard
  have hbase : ⌊(2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ))⌋₊ + 1 ≤ 2 ^ (P.depth + 2) := by
    have heq : (2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ)) = ((3 * 2 ^ P.depth : ℕ) : ℝ) := by
      push_cast; ring
    rw [heq, Nat.floor_natCast, pow_add]
    have h1 : 1 ≤ 2 ^ P.depth := Nat.one_le_two_pow
    norm_num
    omega
  have hpow : 2 ^ n ≤ 2 ^ ((P.depth + 2) * 2 ^ P.depth) := by
    calc 2 ^ n ≤ (⌊(2 ^ P.depth : ℝ) / (1 - 2 * (1 / 3 : ℝ))⌋₊ + 1) ^ (2 ^ P.depth) := hcard
      _ ≤ (2 ^ (P.depth + 2)) ^ (2 ^ P.depth) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((P.depth + 2) * 2 ^ P.depth) := (pow_mul 2 _ _).symm
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 hpow

/-- **Private-coin `Ω(log n)` lower bound for `equality`** (linear `Nat.clog` form): for all
`n : ℕ`, `⌈log₂ n⌉ ≤ 2 * R^{priv}_{1/3}(EQ_n) + 1`. -/
theorem PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one (n : ℕ) :
    (Nat.clog 2 n : ℕ∞) ≤
      2 * PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) + 1 := by
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨a, b, P, hP, hdepth⟩ := PrivateCoin.ecomplexity_le_iff.1 h.le
    have hn : n ≤ (P.depth + 2) * 2 ^ P.depth :=
      PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality hP
    have hc2 : P.depth + 2 ≤ 2 ^ (P.depth + 1) := by
      have h1 : P.depth + 1 < 2 ^ (P.depth + 1) := (P.depth + 1).lt_two_pow_self
      omega
    have hpow : n ≤ 2 ^ (2 * c + 1) := by
      calc n ≤ (P.depth + 2) * 2 ^ P.depth := hn
        _ ≤ 2 ^ (P.depth + 1) * 2 ^ P.depth := Nat.mul_le_mul_right _ hc2
        _ = 2 ^ (2 * P.depth + 1) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * c + 1) := Nat.pow_le_pow_right Nat.one_lt_two.le (by omega)
    have hclog : Nat.clog 2 n ≤ 2 * c + 1 := Nat.clog_le_of_le_pow hpow
    exact_mod_cast hclog

/-- **Sharp `(1 - o(1)) log₂ n` private-coin lower bound for `equality`** ([KushilevitzNisan1997,
Chapter 3, Example 3.9]): for every `n : ℕ`,
`⌊log₂ n⌋ ≤ R^{priv}_{1/3}(EQ_n) + ⌈log₂ (⌊log₂ n⌋ + 1)⌉`, proving asymptotic tightness of
Newman's `O(log n)` public-to-private theorem ([Newman1991], [KushilevitzNisan1997, Theorem 3.14],
`PrivateCoin.ecomplexity_le_add_clog`). -/
theorem PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log (n : ℕ) :
    (Nat.log 2 n : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) +
        Nat.clog 2 (Nat.log 2 n + 1) := by
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top => simp
  | coe c =>
    obtain ⟨a, b, P, hP, hdepth⟩ := PrivateCoin.ecomplexity_le_iff.1 h.le
    by_cases hle : Nat.log 2 n ≤ c
    · exact_mod_cast hle.trans (Nat.le_add_right _ _)
    · have hlt : c < Nat.log 2 n := Nat.lt_of_not_ge hle
      have hn_pos : 0 < n := by
        by_contra h0
        have : n = 0 := by omega
        subst this
        simp at hlt
      have hn : n ≤ (c + 2) * 2 ^ c :=
        (PrivateCoin.le_add_two_mul_two_pow_depth_of_solves_equality hP).trans
          (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.one_lt_two.le hdepth))
      have hpow : 2 ^ Nat.log 2 n ≤ 2 ^ (c + Nat.clog 2 (Nat.log 2 n + 1)) := by
        calc 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
          _ ≤ (c + 2) * 2 ^ c := hn
          _ ≤ (Nat.log 2 n + 1) * 2 ^ c := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 2 ^ Nat.clog 2 (Nat.log 2 n + 1) * 2 ^ c :=
              Nat.mul_le_mul_right _ (Nat.le_pow_clog Nat.one_lt_two _)
          _ = 2 ^ (c + Nat.clog 2 (Nat.log 2 n + 1)) := by rw [← pow_add, add_comm]
      have hnat : Nat.log 2 n ≤ c + Nat.clog 2 (Nat.log 2 n + 1) :=
        (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 hpow
      exact_mod_cast hnat

end PrivateCoinLower

/-! ### 4. Combined three-way separation (`R^{pub} ≪ R^{priv} ≪ D`) -/

section ThreeWaySeparation

/-- **Kushilevitz–Nisan three-way communication separation on `n`-bit `equality`**
([KushilevitzNisan1997], Chapter 3): for every `0 < n`,
* public-coin complexity at error `1 / 3` is exactly `2`;
* private-coin complexity at error `1 / 3` is `Θ(log n)` (between `⌈log₂ n⌉ / 2` /
  `⌊log₂ n⌋ - ⌈log₂(⌊log₂ n⌋ + 1)⌉` and `⌈log₂ n⌉ + 9`);
* deterministic complexity is exactly `n + 1`. -/
theorem threeWay_equality_separation {n : ℕ} (hn : 0 < n) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) = 2 ∧
    (Nat.clog 2 n : ℕ∞) ≤
      2 * PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) + 1 ∧
    (Nat.log 2 n : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) +
        Nat.clog 2 (Nat.log 2 n + 1) ∧
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ≤
      Nat.clog 2 n + 9 ∧
    Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) = n + 1 := by
  have hcard : 1 < Fintype.card (BitString n) := by
    rw [BitString.card]
    exact Nat.one_lt_two_pow hn.ne'
  refine ⟨PublicCoin.ecomplexityFun_equality_one_third hcard,
    PrivateCoin.clog_le_two_mul_ecomplexityFun_equality_add_one n,
    PrivateCoin.log_le_ecomplexityFun_equality_add_clog_log n,
    PrivateCoin.ecomplexityFun_equality_le_clog_add n, ?_⟩
  exact ecomplexity_equality hn

/-- **Strict three-way separation for all `n ≥ 33`**:
`R^{pub}_{1/3}(EQ_n) = 2 < R^{priv}_{1/3}(EQ_n) < D(EQ_n) = n + 1`. -/
theorem strict_threeWay_equality_separation {n : ℕ} (hn : 33 ≤ n) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) <
      PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ∧
    PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) <
      Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) := by
  obtain ⟨hpub, hpriv_lo, _, hpriv_hi, hdet⟩ := threeWay_equality_separation (by omega : 0 < n)
  rw [hpub, hdet]
  have hclog_ge : 6 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega : 2 ^ 5 < n)
  have hclog_lt : Nat.clog 2 n + 9 < n + 1 := by
    have hlt_pow : Nat.clog 2 n ≤ n - 9 := by
      refine Nat.clog_le_of_le_pow ?_
      have hbase : ∀ m : ℕ, 33 ≤ m → m ≤ 2 ^ (m - 9) := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          by_cases hk : k = 32
          · subst hk; decide
          · have hk33 : 33 ≤ k := by omega
            have hih := ih hk33
            have hsub : k + 1 - 9 = (k - 9) + 1 := by omega
            rw [hsub, pow_succ]
            omega
      exact hbase n hn
    omega
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top =>
    exfalso
    rw [h] at hpriv_hi
    exact absurd hpriv_hi (by simp)
  | coe c =>
    rw [h] at hpriv_lo hpriv_hi
    have hc_lo : Nat.clog 2 n ≤ 2 * c + 1 := by exact_mod_cast hpriv_lo
    have hc_hi : c ≤ Nat.clog 2 n + 9 := by exact_mod_cast hpriv_hi
    exact ⟨by exact_mod_cast (by omega : 2 < c), by exact_mod_cast (by omega : c < n + 1)⟩

/-- **Arbitrary multiplicative three-way separation**: for every factor `K : ℕ`, there exists `N`
such that for all `n ≥ N`, `K * R^{pub}_{1/3}(EQ_n) < R^{priv}_{1/3}(EQ_n)` and
`K * R^{priv}_{1/3}(EQ_n) < D(EQ_n)`. -/
theorem exists_mul_threeWay_equality_separation (K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (K : ℕ∞) * PublicCoin.ecomplexityFun (1 / 3)
          (equality : BitString n → BitString n → Bool) <
        PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool) ∧
      (K : ℕ∞) * PrivateCoin.ecomplexityFun (1 / 3)
          (equality : BitString n → BitString n → Bool) <
        Protocol.ecomplexityFun (equality : BitString n → BitString n → Bool) := by
  let M : ℕ := max (4 * K + 2) (10 * (K + 1))
  refine ⟨2 ^ M + 1, fun n hn => ?_⟩
  obtain ⟨hpub, hpriv_lo, _, hpriv_hi, hdet⟩ :=
    threeWay_equality_separation (n := n) (by have : 0 < 2 ^ M := Nat.two_pow_pos M; omega)
  rw [hpub, hdet]
  have hclog_ge : M + 1 ≤ Nat.clog 2 n :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).2 (by omega : 2 ^ M < n)
  cases h : PrivateCoin.ecomplexityFun (1 / 3) (equality : BitString n → BitString n → Bool)
    using ENat.recTopCoe with
  | top =>
    exfalso
    rw [h] at hpriv_hi
    exact absurd hpriv_hi (by simp)
  | coe c =>
    rw [h] at hpriv_lo hpriv_hi
    have hc_lo : Nat.clog 2 n ≤ 2 * c + 1 := by exact_mod_cast hpriv_lo
    have hc_hi : c ≤ Nat.clog 2 n + 9 := by exact_mod_cast hpriv_hi
    have hM1 : 4 * K + 2 ≤ M := le_max_left _ _
    have hM2 : 10 * (K + 1) ≤ M := le_max_right _ _
    have h1 : K * 2 < c := by omega
    have hlog_linear : ∀ k : ℕ, 10 * (K + 1) ≤ k → K * (k + 9) < 2 ^ (k - 1) + 1 := by
      intro k hk
      induction k with
      | zero => omega
      | succ j ih =>
        by_cases hj : j < 10 * (K + 1)
        · have hj_eq : j + 1 = 10 * (K + 1) := by omega
          rw [hj_eq]
          have hsub : 10 * (K + 1) - 1 = 10 * K + 9 := by omega
          rw [hsub]
          have hpow1 : 2 ^ (10 * K + 9) = 512 * (2 ^ 10) ^ K := by
            rw [pow_add, pow_mul]
            norm_num
            ring
          have hpow2 : ∀ t : ℕ, (t + 1) ^ 2 ≤ (2 ^ 10) ^ t := by
            intro t
            induction t with
            | zero => norm_num
            | succ t iht =>
              have hstep : (t + 2) ^ 2 ≤ 1024 * (t + 1) ^ 2 := by
                have hL : (t + 2) ^ 2 = t * t + 4 * t + 4 := by ring
                have hR : 1024 * (t + 1) ^ 2 = 1024 * (t * t) + 2048 * t + 1024 := by ring
                omega
              calc (t + 1 + 1) ^ 2 = (t + 2) ^ 2 := by ring
                _ ≤ 1024 * (t + 1) ^ 2 := hstep
                _ ≤ 1024 * (2 ^ 10) ^ t := Nat.mul_le_mul_left _ iht
                _ = (2 ^ 10) ^ (t + 1) := by rw [pow_succ]; norm_num; ring
          have hquad : K * (10 * (K + 1) + 9) ≤ 20 * (K + 1) ^ 2 := by nlinarith
          have hbig : 20 * (K + 1) ^ 2 < 512 * (2 ^ 10) ^ K + 1 := by
            have hK2 := hpow2 K
            have : 1 ≤ (2 ^ 10) ^ K := Nat.one_le_pow _ _ (by decide)
            nlinarith
          omega
        · have hih := ih (Nat.le_of_not_lt hj)
          have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
          rw [hsub, pow_succ]
          have hK_le : K < 2 ^ (j - 1) := by
            have h1' : K ≤ j - 1 := by omega
            exact h1'.trans_lt (j - 1).lt_two_pow_self
          have : K * (j + 1 + 9) = K * (j + 9) + K := by ring
          omega
    have hclog_lt_n : K * (Nat.clog 2 n + 9) < n + 1 := by
      have hclog_ge2 : 10 * (K + 1) ≤ Nat.clog 2 n := by omega
      have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n := by
        have hpos : 0 < Nat.clog 2 n := by omega
        exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).1 (Nat.sub_lt hpos Nat.one_pos)
      have hstep := hlog_linear (Nat.clog 2 n) hclog_ge2
      omega
    have h2 : K * c < n + 1 := (Nat.mul_le_mul_left K hc_hi).trans_lt hclog_lt_n
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end ThreeWaySeparation

end Cslib.Communication
