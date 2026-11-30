/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP.Games
public import CslibFrontier.Probability.BitString.AffineHash.Word

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Foundations.Data.BitString.WordCount

/-!
# Public coins emulate a count over private coins

The emulation of private coins by public coins of [Goldwasser and Sipser][GoldwasserSipser1986]
([Arora and Barak, Theorem 8.8][AroraBarak07]), for an arbitrary `0`/`1` payoff. Let `g : GameShape`
be a game shape (`Cslib.Complexity.GamePlayer`) and `V : List Bool → Bool` a payoff on complete
transcripts. The count `Cslib.Complexity.GameShape.evalNat g fun t => (V t).toNat` sums over the
verifier's messages and maximizes over the prover's. A public-coin game of shape
`Emulation.shape B Z g` lets the prover prove lower bounds on this count to the verifier.

At a verifier move of `n` bits, the public-coin verifier sends the seed of an affine hash to `B`
bits of strings of `n + Z` bits (`Cslib.BitString.LinearHash.hashZero`). The prover answers with a
claim, the number `b ≤ B` of `true` bits in a block of `B` bits, a message `m` of `n` bits and
padding `z` of `Z` bits. The claim `b` says that the continuation after `m` has count at least
`2 ^ b`. With the current claim `κ`, the prover's answer must hash to zero and the first
`Z + κ - (b + K)` bits of `z` must be `false`. At a prover move the prover sends the prover's
message. At the end the verifier accepts when the last claim is `0` and `V` accepts the transcript
(`Cslib.Complexity.Emulation.check`).

* **Soundness** (`Cslib.Complexity.Emulation.value_le`): for `B ≤ K`, `μ > 0` and an initial
  claim `κ ≤ K`, the value is at most `c (B + 1) 2 ^ K / (μ 2 ^ B) + μ ^ c N / 2 ^ κ`, where `c`
  is the number of verifier moves and `N` the count.
* **Completeness** (`Cslib.Complexity.Emulation.one_sub_le_value`): for `B ≤ K`, `B + K ≤ Z`,
  at most `B` verifier bits and an initial claim `κ ≤ B` with `2 ^ κ ≤ N`, the value is at least
  `1 - c (B + 1) 2 ^ B / 2 ^ K`.

## Main definitions

* `Cslib.Complexity.Emulation.shape`, `Cslib.Complexity.Emulation.shapePoly`: the public-coin
  game shape.
* `Cslib.Complexity.Emulation.check`: the public-coin verifier.
* `Cslib.Complexity.Emulation.countFrom`: the count after a transcript prefix.

## Main results

* `Cslib.Complexity.Emulation.value_le`: soundness.
* `Cslib.Complexity.Emulation.one_sub_le_value`: completeness.
* `Cslib.Complexity.Emulation.computableInPolyTime_shape`,
  `Cslib.Complexity.Emulation.computableInPolyTime_check`: the emulated shape and verifier run in
  polynomial time for dynamic game shapes.

## References

* [S. Goldwasser, M. Sipser, *Private coins versus public coins in interactive proof
  systems*][GoldwasserSipser1986]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft of January
  2007][AroraBarak07]
-/

@[expose] public section

namespace Cslib.Complexity

open Finset Turing.MultiTapeTM BitString.LinearHash GameShape

namespace Emulation

open IPGame

/-! ### The public-coin game -/

/-- The public-coin shape emulating a private-coin shape: a verifier move of `n` bits becomes
a verifier hash seed of `B (n + Z) + B` bits followed by a prover claim, message and padding of
`B + (n + Z)` bits, and a prover move of `n` bits stays a prover move of `n` bits. -/
def shape (B Z : ℕ) : GameShape → GameShape
  | [] => []
  | (.verifier, n) :: g => (.verifier, B * (n + Z) + B) :: (.prover, B + (n + Z)) :: shape B Z g
  | (.prover, n) :: g => (.prover, n) :: shape B Z g

/-- The move pattern of `Cslib.Complexity.Emulation.shape`. -/
def pattern : List GamePlayer → List GamePlayer
  | [] => []
  | .verifier :: π => .verifier :: .prover :: pattern π
  | .prover :: π => .prover :: pattern π

theorem map_fst_shape (B Z : ℕ) (g : GameShape) :
    (shape B Z g).map Prod.fst = pattern (g.map Prod.fst) := by
  fun_induction shape B Z g <;> simp [pattern, *]

theorem pattern_append (π σ : List GamePlayer) : pattern (π ++ σ) = pattern π ++ pattern σ := by
  fun_induction pattern π <;> simp [pattern, *]

/-- The polynomial public-coin shape emulating a polynomial private-coin shape. -/
noncomputable def shapePoly (B Z : Polynomial ℕ) : List (GamePlayer × Polynomial ℕ) →
    List (GamePlayer × Polynomial ℕ)
  | [] => []
  | (.verifier, n) :: G =>
      (.verifier, B * (n + Z) + B) :: (.prover, B + (n + Z)) :: shapePoly B Z G
  | (.prover, n) :: G => (.prover, n) :: shapePoly B Z G

theorem evalShape_shapePoly (B Z : Polynomial ℕ) (G : List (GamePlayer × Polynomial ℕ)) (n : ℕ) :
    evalShape (shapePoly B Z G) n = shape (B.eval n) (Z.eval n) (evalShape G n) := by
  fun_induction shapePoly B Z G with
  | case1 => rfl
  | _ =>
    simp only [evalShape_cons, shape, Polynomial.eval_add, Polynomial.eval_mul, *]

theorem map_fst_shapePoly (B Z : Polynomial ℕ) (G : List (GamePlayer × Polynomial ℕ)) :
    (shapePoly B Z G).map Prod.fst = pattern (G.map Prod.fst) := by
  fun_induction shapePoly B Z G <;> simp [pattern, *]

/-- The public-coin verifier emulating the count of the payoff `V` on the shape `g`, with current
claim `κ` and transcript prefix `p`, on the public-coin messages `w`. -/
def check (B Z K : ℕ) (V : List Bool → Bool) :
    GameShape → ℕ → List Bool → List Bool → Bool
  | [], κ, p, _ => decide (κ = 0) && V p
  | (.verifier, n) :: g, κ, p, w =>
    let r := w.take (B * (n + Z) + B)
    let y := w.drop (B * (n + Z) + B)
    let b := (y.take B).count true
    let x := (y.drop B).take (n + Z)
    hashZero B (n + Z) r x &&
      (!((x.drop n).take (Z + κ - (b + K))).any fun b => b) &&
      check B Z K V g b (p ++ x.take n) ((y.drop B).drop (n + Z))
  | (.prover, n) :: g, κ, p, w => check B Z K V g κ (p ++ w.take n) (w.drop n)

/-- The count of the payoff `V` on the shape `g` after the transcript prefix `p`. -/
def countFrom (g : GameShape) (V : List Bool → Bool) (p : List Bool) : ℕ :=
  evalNat g fun t => (V (p ++ t)).toNat

theorem countFrom_nil (V : List Bool → Bool) (p : List Bool) :
    countFrom [] V p = (V p).toNat := by
  simp [countFrom]

theorem countFrom_verifier (n : ℕ) (g : GameShape) (V : List Bool → Bool) (p : List Bool) :
    countFrom ((.verifier, n) :: g) V p = ∑ m : Fin n → Bool, countFrom g V (p ++ List.ofFn m) := by
  simp [countFrom, evalNat_verifier, List.append_assoc]

theorem countFrom_prover (n : ℕ) (g : GameShape) (V : List Bool → Bool) (p : List Bool) :
    countFrom ((.prover, n) :: g) V p =
      univ.sup fun y : Fin n → Bool => countFrom g V (p ++ List.ofFn y) := by
  simp [countFrom, evalNat_prover, List.append_assoc]

theorem countFrom_le_two_pow (g : GameShape) (V : List Bool → Bool) (p : List Bool) :
    countFrom g V p ≤ 2 ^ verifierBits g :=
  evalNat_le_two_pow g _ fun _ => Bool.toNat_le _

theorem check_nil (B Z K : ℕ) (V : List Bool → Bool) (κ : ℕ) (p w : List Bool) :
    check B Z K V [] κ p w = (decide (κ = 0) && V p) := rfl

theorem check_prover_ofFn (B Z K : ℕ) (V : List Bool → Bool) (n : ℕ) (g : GameShape)
    (κ : ℕ) (p : List Bool) (y : Fin n → Bool) (t : List Bool) :
    check B Z K V ((.prover, n) :: g) κ p (List.ofFn y ++ t) =
      check B Z K V g κ (p ++ List.ofFn y) t := by
  simp only [check, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn]

theorem check_verifier_ofFn (B Z K : ℕ) (V : List Bool → Bool) (n : ℕ) (g : GameShape)
    (κ : ℕ) (p : List Bool) (r : Fin (B * (n + Z) + B) → Bool) (c : Fin B → Bool)
    (m : Fin n → Bool) (z : Fin Z → Bool) (t : List Bool) :
    check B Z K V ((.verifier, n) :: g) κ p
        (List.ofFn r ++ (List.ofFn c ++ (List.ofFn m ++ List.ofFn z) ++ t)) =
      (hashZero B (n + Z) (List.ofFn r) (List.ofFn m ++ List.ofFn z) &&
        (!((List.ofFn z).take (Z + κ - ((List.ofFn c).count true + K))).any fun b => b) &&
        check B Z K V g ((List.ofFn c).count true) (p ++ List.ofFn m) t) := by
  have hlen : (List.ofFn m ++ List.ofFn z).length = n + Z := by simp
  rw [List.append_assoc (List.ofFn c)]
  simp only [check, List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
    List.take_left' hlen, List.drop_left' hlen]

/-- Values of `a && F t` for a constant `a`. -/
private theorem value_and_left (h : GameShape) (a : Bool) (F : List Bool → Bool) :
    evalRat true h (fun t => ((a && F t).toNat : ℚ)) =
      (a.toNat : ℚ) * evalRat true h fun t => ((F t).toNat : ℚ) := by
  cases a
  · simpa using evalRat_const true h 0
  · simp

private theorem value_verifier_inner (B Z K : ℕ) (V : List Bool → Bool) (n : ℕ)
    (g : GameShape) (κ : ℕ) (p : List Bool) (r : Fin (B * (n + Z) + B) → Bool)
    (c : Fin B → Bool) (m : Fin n → Bool) (z : Fin Z → Bool) :
    evalRat true (shape B Z g) (fun t => ((check B Z K V ((.verifier, n) :: g) κ p
        (List.ofFn r ++ (List.ofFn (Fin.append c (Fin.append m z)) ++ t))).toNat : ℚ)) =
      ((affineHash (affineSeedEquiv B (n + Z) r) (Fin.append m z) = 0 ∧
          (!((List.ofFn z).take (Z + κ - ((List.ofFn c).count true + K))).any fun b => b) = true :
          Bool).toNat : ℚ) *
        evalRat true (shape B Z g) fun t =>
          ((check B Z K V g ((List.ofFn c).count true) (p ++ List.ofFn m) t).toNat : ℚ) := by
  have hx : hashZero B (n + Z) (List.ofFn r) (List.ofFn m ++ List.ofFn z) =
      decide (affineHash (affineSeedEquiv B (n + Z) r) (Fin.append m z) = 0) := by
    rw [← List.ofFn_fin_append, Bool.eq_iff_iff, hashZero_ofFn, decide_eq_true_iff]
  simp only [List.ofFn_fin_append, check_verifier_ofFn, hx, value_and_left]
  congr 1

private theorem exists_eq_append (B n Z : ℕ) (y : Fin (B + (n + Z)) → Bool) :
    ∃ (c : Fin B → Bool) (m : Fin n → Bool) (z : Fin Z → Bool),
      y = Fin.append c (Fin.append m z) :=
  ⟨fun i => y (Fin.castAdd _ i), fun i => y (Fin.natAdd B (Fin.castAdd Z i)),
    fun i => y (Fin.natAdd B (Fin.natAdd n i)), by
      conv_lhs => rw [← Fin.append_castAdd_natAdd (f := y)]
      congr 1
      exact (Fin.append_castAdd_natAdd (f := fun i => y (Fin.natAdd B i))).symm⟩

private theorem value_verifier (B Z K : ℕ) (V : List Bool → Bool) (n : ℕ) (g : GameShape)
    (κ : ℕ) (p : List Bool) :
    evalRat true (shape B Z ((.verifier, n) :: g))
        (fun t => ((check B Z K V ((.verifier, n) :: g) κ p t).toNat : ℚ)) =
      (∑ r : Fin (B * (n + Z) + B) → Bool, univ.sup' univ_nonempty fun y : Fin (B + (n + Z)) →
        Bool => evalRat true (shape B Z g) fun t => ((check B Z K V ((.verifier, n) :: g) κ p
          (List.ofFn r ++ (List.ofFn y ++ t))).toNat : ℚ)) / 2 ^ (B * (n + Z) + B) := by
  rw [shape, evalRat_verifier]
  simp only [evalRat_prover_true]

/-- Padding of `Z` bits whose first `d` bits are `false`. -/
private theorem card_padding (Z d : ℕ) :
    #{z : Fin Z → Bool | (!((List.ofFn z).take d).any fun b => b) = true} = 2 ^ (Z - d) := by
  have hmin : ∀ z : Fin Z → Bool, (List.ofFn z).take d = (List.ofFn z).take (min d Z) := by
    grind [List.take_eq_take_min, List.length_ofFn]
  simp only [hmin,
    BitString.card_filter_take (min_le_right d Z) fun w => (!w.any fun b => b) = true,
    BitString.card_filter_not_any, mul_one]
  exact congrArg (2 ^ ·) (by omega)

/-! ### Soundness -/

/-- **Soundness of the emulation.** With `c` verifier moves, a count `N` after the prefix `p` and
the claim `κ ≤ K`, the prover wins the public-coin game with probability at most
`c (B + 1) 2 ^ K / (μ 2 ^ B) + μ ^ c N / 2 ^ κ`, for every `μ > 0`. -/
theorem value_le (B Z K μ : ℕ) (hBK : B ≤ K) (hμ : 0 < μ) (V : List Bool → Bool)
    (g : GameShape) (κ : ℕ) (hκ : κ ≤ K) (p : List Bool) :
    evalRat true (shape B Z g) (fun t => ((check B Z K V g κ p t).toNat : ℚ)) ≤
      verifierMoves g * ((B + 1) * 2 ^ K / (μ * 2 ^ B)) +
        μ ^ verifierMoves g * countFrom g V p / 2 ^ κ := by
  induction g generalizing κ p with
  | nil =>
    rw [shape, evalRat_nil, check_nil, verifierMoves_nil, countFrom_nil]
    cases hb : decide (κ = 0) && V p
    · positivity
    · simp_all
  | cons x g ih =>
    obtain ⟨_ | _, n⟩ := x
    · have hP : (0 : ℚ) < 2 ^ (B * (n + Z) + B) := by positivity
      rw [value_verifier, verifierMoves_verifier, countFrom_verifier]
      set N := ∑ m : Fin n → Bool, countFrom g V (p ++ List.ofFn m) with hN
      let T (b : ℕ) : Finset (Fin n → Bool) :=
        {m | μ * 2 ^ b * N < 2 ^ κ * countFrom g V (p ++ List.ofFn m)}
      have hT (b : ℕ) : μ * 2 ^ b * #(T b) ≤ 2 ^ κ := by
        rcases Nat.eq_zero_or_pos N with h0 | hpos
        · simp [T, h0, sum_eq_zero_iff.1 h0]
        · have hsum : μ * 2 ^ b * #(T b) * N ≤ 2 ^ κ * N := by
            calc μ * 2 ^ b * #(T b) * N = ∑ _m ∈ T b, μ * 2 ^ b * N := by
                  rw [sum_const, smul_eq_mul]; ring
              _ ≤ ∑ m ∈ T b, 2 ^ κ * countFrom g V (p ++ List.ofFn m) :=
                  sum_le_sum fun m hm => (mem_filter.1 hm).2.le
              _ ≤ ∑ m, 2 ^ κ * countFrom g V (p ++ List.ofFn m) :=
                  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
              _ = 2 ^ κ * N := by rw [← mul_sum]
          exact Nat.le_of_mul_le_mul_right hsum hpos
      let S (b : ℕ) : Finset (Fin (n + Z) → Bool) :=
        (T b ×ˢ (univ.filter fun z : Fin Z → Bool =>
          (!((List.ofFn z).take (Z + κ - (b + K))).any fun b => b) = true)).map
            (Fin.appendEquiv n Z).toEmbedding
      have hS (b : ℕ) : #(S b) = #(T b) * 2 ^ (Z - (Z + κ - (b + K))) := by
        rw [card_map, card_product, card_padding]
      have hmemS (b : ℕ) (m : Fin n → Bool) (z : Fin Z → Bool) (hm : m ∈ T b)
          (hz : (!((List.ofFn z).take (Z + κ - (b + K))).any fun b => b) = true) :
          Fin.append m z ∈ S b :=
        mem_map.2 ⟨(m, z), mem_product.2 ⟨hm, mem_filter.2 ⟨mem_univ _, hz⟩⟩, rfl⟩
      have hh := (isPairwiseIndependentHash_affineHash B (n + Z)).comp_seedEquiv
        (affineSeedEquiv B (n + Z))
      let bad (b : ℕ) : Finset (Fin (B * (n + Z) + B) → Bool) :=
        {r | 0 ∈ (S b).image (affineHash (affineSeedEquiv B (n + Z) r))}
      have hbad (b : ℕ) : μ * #(bad b) * 2 ^ B ≤ 2 ^ K * 2 ^ (B * (n + Z) + B) := by
        have h1 : #(bad b) * 2 ^ B ≤ #(S b) * 2 ^ (B * (n + Z) + B) := by
          simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            hh.card_filter_mem_image_mul_le (S b) 0
        have h2 : μ * #(S b) ≤ 2 ^ K := by
          rw [hS]
          calc μ * (#(T b) * 2 ^ (Z - (Z + κ - (b + K))))
              ≤ μ * (#(T b) * 2 ^ (b + (K - κ))) := by
                gcongr
                omega
            _ = μ * 2 ^ b * #(T b) * 2 ^ (K - κ) := by rw [pow_add]; ring
            _ ≤ 2 ^ κ * 2 ^ (K - κ) := Nat.mul_le_mul_right _ (hT b)
            _ = 2 ^ K := by rw [← pow_add]; congr 1; omega
        exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left μ h1).trans
          ((mul_assoc _ _ _).symm.trans_le (Nat.mul_le_mul_right _ h2)))
      have hpt (r : Fin (B * (n + Z) + B) → Bool) :
          (univ.sup' univ_nonempty fun y : Fin (B + (n + Z)) → Bool =>
            evalRat true (shape B Z g) fun t => ((check B Z K V ((.verifier, n) :: g) κ p
              (List.ofFn r ++ (List.ofFn y ++ t))).toNat : ℚ)) ≤
          (∑ b ∈ range (B + 1), if r ∈ bad b then (1 : ℚ) else 0) +
            (verifierMoves g * ((B + 1) * 2 ^ K / (μ * 2 ^ B)) +
              μ ^ (verifierMoves g + 1) * N / 2 ^ κ) := by
        refine sup'_le _ _ fun y _ => ?_
        obtain ⟨c, m, z, rfl⟩ := exists_eq_append B n Z y
        rw [value_verifier_inner]
        have hbB : (List.ofFn c).count true ≤ B := by
          simpa using List.count_le_length (a := true) (l := List.ofFn c)
        have hsum_nonneg : (0 : ℚ) ≤ ∑ b ∈ range (B + 1), if r ∈ bad b then (1 : ℚ) else 0 :=
          sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
        by_cases hloc : affineHash (affineSeedEquiv B (n + Z) r) (Fin.append m z) = 0 ∧
            (!((List.ofFn z).take (Z + κ - ((List.ofFn c).count true + K))).any fun b => b) = true
        · rw [decide_eq_true hloc, Bool.toNat_true, Nat.cast_one, one_mul]
          by_cases hm : m ∈ T ((List.ofFn c).count true)
          · have hr : r ∈ bad ((List.ofFn c).count true) :=
              mem_filter.2 ⟨mem_univ _, mem_image.2 ⟨_, hmemS _ m z hm hloc.2, hloc.1⟩⟩
            have h1 : (1 : ℚ) ≤ ∑ b ∈ range (B + 1), if r ∈ bad b then (1 : ℚ) else 0 := by
              simpa only [hr, ite_true] using single_le_sum
                (f := fun b => if r ∈ bad b then (1 : ℚ) else 0)
                (fun _ _ => ite_nonneg zero_le_one le_rfl) (mem_range.2 (Nat.lt_succ_of_le hbB))
            exact (evalRat_le_one true (shape B Z g)
              fun _ => Nat.cast_le.2 (Bool.toNat_le _)).trans
              (le_add_of_le_of_nonneg h1 (by positivity))
          · have hle : (2 : ℚ) ^ κ * countFrom g V (p ++ List.ofFn m) ≤
                μ * 2 ^ ((List.ofFn c).count true) * N := by
              exact_mod_cast not_lt.1 fun h => hm (mem_filter.2 ⟨mem_univ m, h⟩)
            have hle' : (μ : ℚ) ^ verifierMoves g * countFrom g V (p ++ List.ofFn m) /
                2 ^ ((List.ofFn c).count true) ≤ μ ^ (verifierMoves g + 1) * N / 2 ^ κ := by
              rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
              linarith [mul_le_mul_of_nonneg_left hle
                (pow_nonneg (Nat.cast_nonneg (α := ℚ) μ) (verifierMoves g))]
            linarith [ih _ (hbB.trans hBK) (p ++ List.ofFn m)]
        · rw [decide_eq_false hloc, Bool.toNat_false, Nat.cast_zero, zero_mul]
          exact add_nonneg hsum_nonneg (by positivity)
      rw [div_le_iff₀ hP]
      refine (sum_le_sum fun r _ => hpt r).trans ?_
      rw [sum_add_distrib, sum_comm, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      have hb' : ∀ b ∈ range (B + 1), (∑ r : Fin (B * (n + Z) + B) → Bool,
          if r ∈ bad b then (1 : ℚ) else 0) ≤ 2 ^ K * 2 ^ (B * (n + Z) + B) / (μ * 2 ^ B) := by
        intro b _
        rw [sum_boole, filter_mem_eq_inter, univ_inter, le_div_iff₀ (by positivity)]
        calc (#(bad b) : ℚ) * (μ * 2 ^ B) = ((μ * #(bad b) * 2 ^ B : ℕ) : ℚ) := by
              push_cast; ring
          _ ≤ ((2 ^ K * 2 ^ (B * (n + Z) + B) : ℕ) : ℚ) := by exact_mod_cast hbad b
          _ = _ := by push_cast; ring
      have hsum := sum_le_sum hb'
      rw [sum_const, card_range, nsmul_eq_mul] at hsum
      push_cast at hsum ⊢
      exact (add_le_add hsum le_rfl).trans_eq (by ring)
    · rw [shape, evalRat_prover_true, verifierMoves_prover, countFrom_prover]
      refine sup'_le _ _ fun y _ => ?_
      simp only [check_prover_ofFn]
      refine (ih κ hκ _).trans ?_
      gcongr
      exact_mod_cast Finset.le_sup (f := fun y : Fin n → Bool => countFrom g V (p ++ List.ofFn y))
        (mem_univ y)

/-! ### Completeness -/

private theorem count_ofFn_lt (B β : ℕ) (hβ : β ≤ B) :
    (List.ofFn fun i : Fin B => decide (i.val < β)).count true = β := by
  have h : (List.ofFn fun i : Fin B => decide (i.val < β)) =
      List.replicate β true ++ List.replicate (B - β) false := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, List.getElem_append, List.length_replicate,
      List.getElem_replicate]
    split_ifs with h3 <;> simp [h3]
  simp [h, List.count_replicate]

private theorem le_sum_two_pow (B x : ℕ) (hx : x < 2 ^ (B + 1)) :
    x ≤ ∑ β ∈ range (B + 1), if 2 ^ β ≤ x then 2 ^ β else 0 := by
  rcases Nat.eq_zero_or_pos x with rfl | hpos
  · exact Nat.zero_le _
  have hlog : Nat.log 2 x ≤ B := Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hpos.ne' hx)
  have hiff (β : ℕ) : 2 ^ β ≤ x ↔ β < Nat.log 2 x + 1 := by
    rw [Nat.lt_succ_iff, Nat.le_log_iff_pow_le (by norm_num) hpos.ne']
  have hsplit : (∑ β ∈ range (B + 1), if 2 ^ β ≤ x then 2 ^ β else 0) =
      ∑ β ∈ range (Nat.log 2 x + 1), 2 ^ β := by
    rw [← sum_filter]
    refine sum_congr (Finset.ext fun β => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_range, hiff]; omega
  rw [hsplit, Nat.geomSum_eq le_rfl]
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
  omega

/-- **Completeness of the emulation.** With `c` verifier moves of at most `B` bits in total, a
count at least `2 ^ κ` after the prefix `p` and the claim `κ ≤ B`, the prover wins the public-coin
game with probability at least `1 - c (B + 1) 2 ^ B / 2 ^ K`, when `B ≤ K` and `B + K ≤ Z`. -/
theorem one_sub_le_value (B Z K : ℕ) (hBK : B ≤ K) (hZ : B + K ≤ Z) (V : List Bool → Bool)
    (g : GameShape) (hg : verifierBits g ≤ B) (κ : ℕ) (hκ : κ ≤ B)
    (p : List Bool) (hN : 2 ^ κ ≤ countFrom g V p) :
    1 - verifierMoves g * ((B + 1) * 2 ^ B / 2 ^ K) ≤
      evalRat true (shape B Z g) (fun t => ((check B Z K V g κ p t).toNat : ℚ)) := by
  induction g generalizing κ p with
  | nil =>
    rw [countFrom_nil] at hN
    have hV : V p = true := by grind
    have hκ0 : κ = 0 := by_contra fun h => (Nat.one_lt_two_pow h).not_ge (by simpa [hV] using hN)
    simp [shape, check_nil, verifierMoves_nil, hκ0, hV]
  | cons x g ih =>
    obtain ⟨_ | _, n⟩ := x
    · have hP : (0 : ℚ) < 2 ^ (B * (n + Z) + B) := by positivity
      have hg' : verifierBits g ≤ B := le_trans (Nat.le_add_left _ _) hg
      rw [countFrom_verifier] at hN
      let U (β : ℕ) : Finset (Fin n → Bool) :=
        univ.filter fun m => 2 ^ β ≤ countFrom g V (p ++ List.ofFn m)
      have hlt (m : Fin n → Bool) : countFrom g V (p ++ List.ofFn m) < 2 ^ (B + 1) :=
        lt_of_le_of_lt ((countFrom_le_two_pow g V _).trans
          (Nat.pow_le_pow_right (by norm_num) hg'))
          (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self B))
      have hsumU : 2 ^ κ ≤ ∑ β ∈ range (B + 1), 2 ^ β * #(U β) := by
        refine hN.trans ?_
        calc ∑ m : Fin n → Bool, countFrom g V (p ++ List.ofFn m)
            ≤ ∑ m : Fin n → Bool, ∑ β ∈ range (B + 1),
                if 2 ^ β ≤ countFrom g V (p ++ List.ofFn m) then 2 ^ β else 0 :=
              sum_le_sum fun m _ => le_sum_two_pow B _ (hlt m)
          _ = ∑ β ∈ range (B + 1), 2 ^ β * #(U β) := by
              rw [sum_comm]
              refine sum_congr rfl fun β _ => ?_
              rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      obtain ⟨β, hβ, hβU⟩ : ∃ β ∈ range (B + 1), 2 ^ κ ≤ (B + 1) * (2 ^ β * #(U β)) := by
        by_contra! hcon
        have h1 := sum_lt_sum_of_nonempty nonempty_range_add_one hcon
        rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h1
        exact h1.not_ge (Nat.mul_le_mul_left (B + 1) hsumU)
      have hβB : β ≤ B := Nat.lt_succ_iff.1 (mem_range.1 hβ)
      let S : Finset (Fin (n + Z) → Bool) :=
        (U β ×ˢ (univ.filter fun z : Fin Z → Bool =>
          (!((List.ofFn z).take (Z + κ - (β + K))).any fun b => b) = true)).map
            (Fin.appendEquiv n Z).toEmbedding
      have hS : 2 ^ K ≤ (B + 1) * #S := by
        have he : Z - (Z + κ - (β + K)) = β + K - κ := by omega
        rw [card_map, card_product, card_padding, he]
        calc 2 ^ K = 2 ^ κ * 2 ^ (K - κ) := by rw [← pow_add]; congr 1; omega
          _ ≤ (B + 1) * (2 ^ β * #(U β)) * 2 ^ (K - κ) := Nat.mul_le_mul_right _ hβU
          _ = (B + 1) * (#(U β) * 2 ^ (β + (K - κ))) := by rw [pow_add]; ring
          _ = (B + 1) * (#(U β) * 2 ^ (β + K - κ)) := by congr 3; omega
      have hSne : S.Nonempty := card_pos.1 (Nat.pos_of_ne_zero fun h => by simp [h] at hS)
      have hh := (isPairwiseIndependentHash_affineHash B (n + Z)).comp_seedEquiv
        (affineSeedEquiv B (n + Z))
      let miss : Finset (Fin (B * (n + Z) + B) → Bool) :=
        univ.filter fun r => 0 ∉ S.image (affineHash (affineSeedEquiv B (n + Z) r))
      have hmiss : (#miss : ℚ) ≤ (B + 1) * 2 ^ B / 2 ^ K * 2 ^ (B * (n + Z) + B) := by
        have h1 : #miss * #S ≤ 2 ^ B * 2 ^ (B * (n + Z) + B) := by
          simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
            hh.card_filter_notMem_image_mul_le hSne 0
        have h2 : #miss * 2 ^ K ≤ (B + 1) * 2 ^ B * 2 ^ (B * (n + Z) + B) :=
          (Nat.mul_le_mul_left _ hS).trans ((mul_left_comm _ _ _).trans_le
            ((Nat.mul_le_mul_left (B + 1) h1).trans_eq (mul_assoc _ _ _).symm))
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact_mod_cast h2
      have hδ : (0 : ℚ) ≤ verifierMoves g * ((B + 1) * 2 ^ B / 2 ^ K) := by positivity
      have hpt (r : Fin (B * (n + Z) + B) → Bool) :
          1 - verifierMoves g * ((B + 1) * 2 ^ B / 2 ^ K) - (if r ∈ miss then (1 : ℚ) else 0) ≤
            univ.sup' univ_nonempty fun y : Fin (B + (n + Z)) → Bool =>
              evalRat true (shape B Z g) fun t => ((check B Z K V ((.verifier, n) :: g) κ p
                (List.ofFn r ++ (List.ofFn y ++ t))).toNat : ℚ) := by
        split_ifs with hr
        · refine le_trans ?_ (le_sup' _ (mem_univ fun _ => false))
          exact le_trans (b := 0) (by linarith) (evalRat_nonneg _ _ fun _ => Nat.cast_nonneg _)
        · rw [sub_zero]
          have h0 : 0 ∈ S.image (affineHash (affineSeedEquiv B (n + Z) r)) :=
            by_contra fun h => hr (mem_filter.2 ⟨mem_univ _, h⟩)
          obtain ⟨x, hxS, hx0⟩ := mem_image.1 h0
          obtain ⟨⟨m, z⟩, hmz, rfl⟩ := mem_map.1 hxS
          obtain ⟨hm, hz⟩ := mem_product.1 hmz
          let c : Fin B → Bool := fun i => decide (i.val < β)
          refine le_trans ?_ (le_sup' _ (mem_univ (Fin.append c (Fin.append m z))))
          rw [value_verifier_inner, count_ofFn_lt B β hβB,
            decide_eq_true ⟨hx0, (mem_filter.1 hz).2⟩, Bool.toNat_true, Nat.cast_one, one_mul]
          exact ih hg' β hβB _ (mem_filter.1 hm).2
      rw [value_verifier, verifierMoves_verifier, le_div_iff₀ hP]
      refine le_trans ?_ (sum_le_sum fun r _ => hpt r)
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter]
      push_cast
      nlinarith
    · rw [countFrom_prover] at hN
      obtain ⟨y, -, hy⟩ := exists_mem_eq_sup univ univ_nonempty
        fun y : Fin n → Bool => countFrom g V (p ++ List.ofFn y)
      rw [shape, evalRat_prover_true, verifierMoves_prover]
      refine le_trans ?_ (le_sup' _ (mem_univ y))
      simpa only [check_prover_ofFn] using ih (by rwa [verifierBits_prover] at hg) κ hκ _ (hy ▸ hN)

/-! ### Dynamic polynomial time -/

/-- `Emulation.shape B Z` for dynamic `B`, `Z`, and `g` is polynomial-time. -/
theorem computableInPolyTime_shape {γ : Type} {encIn : γ ↪ List Bool}
    {B Z : γ → ℕ} {g : γ → GameShape}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hZ : ComputableInPolyTime Z encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGameShape) :
    ComputableInPolyTime (fun x => shape (B x) (Z x) (g x)) encIn encGameShape := by
  let stepFn : γ → GamePlayer × ℕ → GameShape := fun x y => match y.1 with
    | .verifier => [(.verifier, B x * (y.2 + Z x) + B x), (.prover, B x + (y.2 + Z x))]
    | .prover => [(.prover, y.2)]
  have hf : ComputableInPolyTime (fun p : γ × (GamePlayer × ℕ) => stepFn p.1 p.2)
      (encPair encIn (encPair encGamePlayer encUnary)) encGameShape :=
    GamePlayer.computableInPolyTime_cases (encOut := encGameShape)
      (f := fun (p : γ × (GamePlayer × ℕ)) (m : GamePlayer) => stepFn p.1 (m, p.2.2))
      (by fun_prop) (by dsimp only [stepFn]; fun_prop) (by dsimp only [stepFn]; fun_prop)
  refine (ComputableInPolyTime.flatMapWithInput (f := stepFn) hg hf).of_enc_eq
    fun x => congrArg encGameShape ?_
  induction g x with
  | nil => rfl
  | cons y ys ih => obtain ⟨_ | _, n⟩ := y <;> simp [shape, stepFn, ih]

private structure CheckState where
  κ : ℕ
  p : List Bool
  w : List Bool
  ok : Bool
  deriving Repr, DecidableEq

private enc_structure encCheckState : CheckState where
  κ : encUnary, p : encBits, w : encBits, ok : encBool

private def checkStep (B Z K : ℕ) (st : CheckState) (move : GamePlayer × ℕ) : CheckState :=
  let {κ, p, w, ok} := st
  match move with
  | (.verifier, n) =>
    let r := w.take (B * (n + Z) + B)
    let y := w.drop (B * (n + Z) + B)
    let b := (y.take B).count true
    let x := (y.drop B).take (n + Z)
    let ok' := ok && hashZero B (n + Z) r x &&
      (!((x.drop n).take (Z + κ - (b + K))).any fun b => b)
    { κ := b, p := p ++ x.take n, w := (y.drop B).drop (n + Z), ok := ok' }
  | (.prover, n) =>
    { κ := κ, p := p ++ w.take n, w := w.drop n, ok := ok }

private theorem foldl_checkStep (B Z K : ℕ) (V : List Bool → Bool)
    (g : GameShape) (κ : ℕ) (p w : List Bool) (ok : Bool) :
    (let st := g.foldl (checkStep B Z K) { κ := κ, p := p, w := w, ok := ok };
      st.ok && decide (st.κ = 0) && V st.p) =
      (ok && check B Z K V g κ p w) := by
  induction g generalizing κ p w ok with
  | nil => exact Bool.and_assoc _ _ _
  | cons a g ih =>
    rcases a with ⟨_ | _, n⟩ <;> dsimp only
    · rw [List.foldl_cons, checkStep, ih, check]
      simp only [Bool.and_assoc]
    · rw [List.foldl_cons, checkStep, ih, check]

private theorem computableInPolyTime_checkStep :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        checkStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encCheckState)
        (encPair encGamePlayer encUnary))
      encCheckState := by
  let encCh := encPair (encPair (encPair encUnary (encPair encUnary encUnary)) encCheckState)
    (encPair encGamePlayer encUnary)
  have hstq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) => q.1.2) encCh encCheckState :=
    (ComputableInPolyTime.fst _ _).snd'
  have hnq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) => q.2.2) encCh encUnary :=
    (ComputableInPolyTime.snd _ _).snd'
  have hwq := encCheckState_w_polyTime hstq
  have hpq := encCheckState_p_polyTime hstq
  have hκq := encCheckState_κ_polyTime hstq
  have hokq := encCheckState_ok_polyTime hstq
  have hvBranch : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        checkStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 (.verifier, q.2.2))
      encCh encCheckState := by
    have hBq : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        q.1.1.1) encCh encUnary := (ComputableInPolyTime.fst _ _).fst'.fst'
    have hZq : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        q.1.1.2.1) encCh encUnary := (ComputableInPolyTime.fst _ _).fst'.snd'.fst'
    have hKq : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        q.1.1.2.2) encCh encUnary := (ComputableInPolyTime.fst _ _).fst'.snd'.snd'
    have hnZ := hnq.unary_add' hZq
    have hP := (hBq.unary_mul' hnZ).unary_add' hBq
    have hy := hwq.bitsDropWithInput hP
    have hb := (hy.bitsTakeWithInput hBq).bitsCountWithInput (ComputableInPolyTime.const true)
    have hyB := hy.bitsDropWithInput hBq
    have hx := hyB.bitsTakeWithInput hnZ
    have hhash := computableInPolyTime_hashZero hBq hnZ (hwq.bitsTakeWithInput hP) hx
    have hpad := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bitsAnyWithInput
      (test := fun _ b => b)
      ((hx.bitsDropWithInput hnq).bitsTakeWithInput ((hZq.unary_add' hκq).unary_sub'
        (hb.unary_add' hKq))) (ComputableInPolyTime.snd _ _))
    exact (encCheckState_mk_polyTime hb (hpq.bitsAppend (hx.bitsTakeWithInput hnq))
      (hyB.bitsDropWithInput hnZ) ((hokq.bool_and' hhash).bool_and' hpad)).of_enc_eq fun _ => rfl
  have hpBranch : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) =>
        checkStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 (.prover, q.2.2))
      encCh encCheckState :=
    (encCheckState_mk_polyTime hκq (hpq.bitsAppend (hwq.bitsTakeWithInput hnq))
      (hwq.bitsDropWithInput hnq) hokq).of_enc_eq fun _ => rfl
  exact GamePlayer.computableInPolyTime_cases
    (m := fun q : ((ℕ × ℕ × ℕ) × CheckState) × (GamePlayer × ℕ) => q.2.1)
    (f := fun q m => checkStep q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2 (m, q.2.2))
    (by fun_prop) hvBranch hpBranch

/-- **`Emulation.check` on a dynamic shape `g` is polynomial-time.** -/
theorem computableInPolyTime_check {γ : Type} {encIn : γ ↪ List Bool}
    {B Z K : γ → ℕ} {g : γ → GameShape} {V : γ → List Bool → Bool}
    {κ : γ → ℕ} {p w : γ → List Bool}
    (hB : ComputableInPolyTime B encIn encUnary)
    (hZ : ComputableInPolyTime Z encIn encUnary)
    (hK : ComputableInPolyTime K encIn encUnary)
    (hg : ComputableInPolyTime g encIn encGameShape)
    (hV : ∀ {q : γ → List Bool}, ComputableInPolyTime q encIn encBits →
      ComputableInPolyTime (fun x => V x (q x)) encIn encBool)
    (hκ : ComputableInPolyTime κ encIn encUnary)
    (hp : ComputableInPolyTime p encIn encBits)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime
      (fun x => check (B x) (Z x) (K x) (V x) (g x) (κ x) (p x) (w x)) encIn encBool := by
  have hbound : PolyBounded (fun x => (encIn x).length)
      (fun x => 2 * ((encUnary (B x)).length + (encUnary (κ x)).length) +
        4 * ((encBits (p x)).length + (encGameShape (g x)).length + (encBits (w x)).length) + 8) :=
    (((PolyBounded.const 2).mul (hB.polyBounded_length.add hκ.polyBounded_length)).add
      ((PolyBounded.const 4).mul
        ((hp.polyBounded_length.add hg.polyBounded_length).add hw.polyBounded_length))).add
        (.const 8)
  have hspec := ComputableInPolyTime.foldlWith_spec
    (encP := encPair encUnary (encPair encUnary encUnary))
    (encB := encCheckState) (encA := encPair encGamePlayer encUnary) (encL := encGameShape)
    (par := fun x => (B x, Z x, K x)) (list := g)
    (init := fun x => { κ := κ x, p := p x, w := w x, ok := true })
    (step := fun par => checkStep par.1 par.2.1 par.2.2)
    (by fun_prop) hg (by fun_prop) computableInPolyTime_checkStep
    (fun x pre st => st.κ ≤ max (κ x) (B x) ∧
      st.p.length ≤ (p x).length + transcriptLength pre ∧ st.w.length ≤ (w x).length)
    (fun _ => ⟨le_max_left _ _, by simp, le_rfl⟩)
    (fun x pre ⟨κ', p', w', ok'⟩ ⟨m, n⟩ _ ⟨hκ', hp', hw'⟩ => by
      cases m <;>
        refine ⟨?_, ?_, by simp only [checkStep, List.length_drop] at hw' ⊢; omega⟩ <;>
        first
        | exact (List.count_le_length.trans (by simp)).trans (le_max_right _ _)
        | exact hκ'
        | (simp only [checkStep, List.length_append, List.length_take, transcriptLength,
            List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
            List.sum_nil, add_zero] at hp' ⊢; omega))
    hbound
    (fun x pre st hpre ⟨hκ', hp', hw'⟩ => by
      have htr : transcriptLength pre ≤ (encGameShape (g x)).length :=
        (transcriptLength_le_of_prefix hpre).trans (transcriptLength_le_length_encGameShape (g x))
      simp only [encCheckState_apply, length_encPair, encUnary_apply, List.length_replicate,
        encBits_apply, encBool_apply, List.length_singleton]
      omega)
  have hst := hspec.1
  exact (((encCheckState_ok_polyTime hst).bool_and'
    ((encCheckState_κ_polyTime hst).decide_eq' (.const 0))).bool_and'
    (hV (encCheckState_p_polyTime hst))).of_enc_eq fun x => by
    simpa only [Bool.true_and] using
      congrArg encBool (foldl_checkStep (B x) (Z x) (K x) (V x) (g x) (κ x) (p x) (w x) true).symm

end Emulation

end Cslib.Complexity
