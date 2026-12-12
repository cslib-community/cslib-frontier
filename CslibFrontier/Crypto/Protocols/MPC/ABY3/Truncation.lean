/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ABY3 Fixed-Point Truncation (`Trunc1` and `Trunc2`) over `ZMod (2 ^ k)`

This module formalizes the two fixed-point truncation protocols of
[Mohassel and Rindal][MohasselRindal2018] (building on [Mohassel and Zhang][MohasselZhang2017] for
local truncation `Trunc1`) over `ZMod (2 ^ k)`:

1. **Local truncation (`trunc1`, `trunc1Share`, `Trunc1NoWrap`):**
   - `reconstruct_trunc1Share`: the 3-party replicated sharing `trunc1Share k d x r` reconstructs to
     `trunc1 k d (x 0) (x 1 + x 2)` modulo `2 ^ k`.
   - `trunc1_error_le_one_of_noWrap`, `trunc1_floor_error_le_one_of_noWrap`: whenever no modular
     wrap-around occurs (`Trunc1NoWrap k x u`), the integer truncation output differs from both
     `x / 2 ^ d` and `⌊(x : ℝ) / 2 ^ d⌋` by at most `1`.
   - `trunc1WrapProb_eq`: over uniform `u : ZMod (2 ^ k)` and every integer `x` with
     `|x| ≤ 2 ^ k`, the wrap-around probability equals `(|x| : ℝ) / 2 ^ k` exactly.
2. **Precomputed-mask truncation (`trunc2`, `trunc2Share`, `Trunc2NoWrap`):**
   - `reconstruct_trunc2Share`: given opened `y = x + r` and an `RSS3Share` of `r.val / 2 ^ d`,
     `trunc2Share` reconstructs to `trunc2 k d y r` modulo `2 ^ k`.
   - `trunc2_error_le_one_of_noWrap`: whenever `0 ≤ x + r.val < 2 ^ k` (`Trunc2NoWrap k x r`),
     `trunc2 k d ((x : ZMod (2 ^ k)) + r) r` differs from `x / 2 ^ d` by at most `1`.
   - `trunc2WrapProb_eq`: over uniform `r : ZMod (2 ^ k)` and every `|x| ≤ 2 ^ k`, the wrap-around
     probability equals `(|x| : ℝ) / 2 ^ k` exactly.
   - `eval_trunc2View_uniform`: over any finite additive commutative group `R`, for any
     replicated secret sharing `x` and uniform mask sharing `rShare : RSS3Share R`, every single
     party `i`'s joint view `(partyHold rShare i, reconstruct x + reconstruct rShare)` is exact
     `PMF.uniformOfFintype ((R × R) × R)`, independent of `x`.

## Scope

* Standalone formalization motivated by [MohasselRindal2018] and [MohasselZhang2017] rather than
  tied to numbered theorem statements in those papers.
* `trunc1_error_le_one_of_noWrap`, `trunc1_floor_error_le_one_of_noWrap`, and
  `trunc2_error_le_one_of_noWrap` hold unconditionally for all `k d : ℕ` under their explicit
  no-wrap predicate; `trunc1WrapProb_eq` and `trunc2WrapProb_eq` hold for the sharp range
  `|x| ≤ (2 ^ k : ℤ)`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ABY3.trunc1`, `Cslib.Crypto.Protocols.MPC.ABY3.trunc1Share`,
  `Cslib.Crypto.Protocols.MPC.ABY3.Trunc1NoWrap`, `Cslib.Crypto.Protocols.MPC.ABY3.trunc1WrapProb`:
  local fixed-point truncation (`Trunc1`) and its wrap-around event.
* `Cslib.Crypto.Protocols.MPC.ABY3.trunc2`, `Cslib.Crypto.Protocols.MPC.ABY3.trunc2Share`,
  `Cslib.Crypto.Protocols.MPC.ABY3.Trunc2NoWrap`, `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapProb`:
  masked fixed-point truncation (`Trunc2`) and its wrap-around event.

## Main results

* `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_trunc1Share`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1_error_le_one_of_noWrap`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1_floor_error_le_one_of_noWrap`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc1WrapProb_eq`: `Trunc1` reconstruction, 1-bit precision
  bound, and exact wrap-around probability `|x| / 2 ^ k`.
* `Cslib.Crypto.Protocols.MPC.ABY3.reconstruct_trunc2Share`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2_error_le_one_of_noWrap`,
  `Cslib.Crypto.Protocols.MPC.ABY3.trunc2WrapProb_eq`,
  `Cslib.Crypto.Protocols.MPC.ABY3.eval_trunc2View_uniform`: `Trunc2` reconstruction, 1-bit
  precision bound, exact wrap-around probability, and 1-party view uniformity.

## References

* [P. Mohassel, P. Rindal, *ABY3: A Mixed Protocol Framework for Machine
  Learning*][MohasselRindal2018].
* [P. Mohassel, Y. Zhang, *SecureML: A System for Scalable Privacy-Preserving Machine
  Learning*][MohasselZhang2017].
-/

public section

namespace Cslib.Crypto.Protocols.MPC.ABY3

open Cslib.Probability Cslib.Crypto.Protocols.MPC.Replicated3PC

private theorem div_sub_div_error_le_one {x : ℤ} {a b D : ℕ} (hD : 0 < D)
    (hab : (b : ℤ) = x + (a : ℤ)) :
    |((b / D : ℕ) : ℤ) - ((a / D : ℕ) : ℤ) - x / (D : ℤ)| ≤ 1 := by
  have hDp : (0 : ℤ) < (D : ℤ) := Int.natCast_pos.mpr hD
  have hxb : (b : ℤ) / (D : ℤ) = ((b / D : ℕ) : ℤ) := by norm_cast
  have hxa : (a : ℤ) / (D : ℤ) = ((a / D : ℕ) : ℤ) := by norm_cast
  have hq : (b : ℤ) = (x / (D : ℤ) + (a : ℤ) / (D : ℤ)) * (D : ℤ) +
      (x % (D : ℤ) + (a : ℤ) % (D : ℤ)) := by
    have h1 := Int.emod_add_mul_ediv x (D : ℤ)
    have h2 := Int.emod_add_mul_ediv (a : ℤ) (D : ℤ)
    linarith
  have hm1 := Int.emod_nonneg x (ne_of_gt hDp)
  have hm2 := Int.emod_lt_of_pos x hDp
  have hm3 := Int.emod_nonneg (a : ℤ) (ne_of_gt hDp)
  have hm4 := Int.emod_lt_of_pos (a : ℤ) hDp
  have hdiv : (b : ℤ) / (D : ℤ) = x / (D : ℤ) + (a : ℤ) / (D : ℤ) +
      (x % (D : ℤ) + (a : ℤ) % (D : ℤ)) / (D : ℤ) := by
    rw [hq, add_comm, Int.add_mul_ediv_right _ _ (ne_of_gt hDp), add_comm]
  have hq0 := Int.ediv_nonneg (by linarith : 0 ≤ x % (D : ℤ) + (a : ℤ) % (D : ℤ)) (le_of_lt hDp)
  have hq1 := (Int.ediv_lt_iff_lt_mul hDp).mpr
    (by linarith : x % (D : ℤ) + (a : ℤ) % (D : ℤ) < 2 * (D : ℤ))
  rw [← hxb, ← hxa, hdiv, abs_le]
  constructor <;> omega

private theorem card_filter_zmod_val {N : ℕ} [NeZero N] (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun u : ZMod N => p u.val).card =
      (Finset.univ.filter fun i : Fin N => p i.val).card := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rfl

private theorem card_filter_val_lt {N a : ℕ} [NeZero N] (ha : a ≤ N) :
    (Finset.univ.filter fun u : ZMod N => u.val < a).card = a :=
  (card_filter_zmod_val (· < a)).trans (Fin.card_filter_val_lt_of_le ha)

private theorem card_filter_val_ge {N a : ℕ} [NeZero N] (ha : a ≤ N) :
    (Finset.univ.filter fun u : ZMod N => N - a ≤ u.val).card = a := by
  rw [card_filter_zmod_val (N - a ≤ ·), Cslib.ForMathlib.Fin.card_filter_le_val,
    Nat.sub_sub_self ha]

private theorem wrapProb_of_card {k : ℕ} {x : ℤ} (hx : |x| ≤ (2 ^ k : ℤ))
    (p : ZMod (2 ^ k) → Prop) [DecidablePred p]
    (hcard : x.natAbs ≤ 2 ^ k → ((2 ^ k - x.natAbs : ℕ) : ℤ) = (2 ^ k : ℤ) - |x| →
      (Finset.univ.filter p).card = x.natAbs) :
    (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun u => decide (p u)) true).toReal =
      (|x| : ℝ) / (2 ^ k : ℝ) := by
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have habs_le : x.natAbs ≤ 2 ^ k := by omega
  have hsub : ((2 ^ k - x.natAbs : ℕ) : ℤ) = (2 ^ k : ℤ) - |x| := by
    rw [Nat.cast_sub habs_le, h2k_eq, hax]
  rw [PMF.map_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilt : (Finset.univ.filter fun u : ZMod (2 ^ k) => u ∈ {a | p a}) =
      Finset.univ.filter p := rfl
  rw [hfilt, hcard habs_le hsub, ZMod.card,
    show ((x.natAbs : ℕ) : ℝ) = ((|x| : ℤ) : ℝ) by rw [← Int.cast_natCast, Int.natCast_natAbs]]
  norm_cast

/-! ### 1. Local Truncation (`Trunc1`) -/

/-- ABY3 Protocol `Trunc1` integer output:
`(u.val / 2 ^ d : ℤ) - (((2 ^ k - v.val) % 2 ^ k) / 2 ^ d : ℤ)`. -/
@[expose] def trunc1 (k d : ℕ) (u v : ZMod (2 ^ k)) : ℤ :=
  ((u.val / 2 ^ d : ℕ) : ℤ) - ((((2 ^ k - v.val) % 2 ^ k) / 2 ^ d : ℕ) : ℤ)

/-- 3-party replicated output sharing of `trunc1` with fresh mask `r`. -/
@[expose] def trunc1Share (k d : ℕ) (x : RSS3Share (ZMod (2 ^ k))) (r : ZMod (2 ^ k)) :
    RSS3Share (ZMod (2 ^ k)) :=
  ![((x 0).val / 2 ^ d : ℕ),
    -((((2 ^ k - (x 1 + x 2).val) % 2 ^ k) / 2 ^ d : ℕ) : ZMod (2 ^ k)) - r, r]

/-- `trunc1Share` reconstructs to `trunc1 k d (x 0) (x 1 + x 2)` modulo `2 ^ k`. -/
theorem reconstruct_trunc1Share (k d : ℕ) (x : RSS3Share (ZMod (2 ^ k))) (r : ZMod (2 ^ k)) :
    reconstruct (trunc1Share k d x r) = (trunc1 k d (x 0) (x 1 + x 2) : ZMod (2 ^ k)) := by
  simp only [reconstruct, trunc1Share, trunc1, Int.cast_sub, Int.cast_natCast,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- No-wrap-around predicate for `trunc1`: `0 ≤ x ≤ u.val`, or `x < 0` and `u.val < 2 ^ k - |x|`. -/
@[expose] def Trunc1NoWrap (k : ℕ) (x : ℤ) (u : ZMod (2 ^ k)) : Prop :=
  (0 ≤ x ∧ x ≤ (u.val : ℤ)) ∨ (x < 0 ∧ (u.val : ℤ) < (2 ^ k : ℤ) - |x|)

instance (k : ℕ) (x : ℤ) (u : ZMod (2 ^ k)) : Decidable (Trunc1NoWrap k x u) :=
  inferInstanceAs
    (Decidable ((0 ≤ x ∧ x ≤ (u.val : ℤ)) ∨ (x < 0 ∧ (u.val : ℤ) < (2 ^ k : ℤ) - |x|)))

/-- **ABY3 `Trunc1` Precision Bound (1-bit error):** under no wrap-around, `trunc1 k d u v`
differs from integer floor division `x / 2 ^ d` by at most `1`. -/
theorem trunc1_error_le_one_of_noWrap {k d : ℕ} {x : ℤ} {u v : ZMod (2 ^ k)}
    (hsum : u + v = (x : ZMod (2 ^ k))) (hno : Trunc1NoWrap k x u) :
    |trunc1 k d u v - x / (2 ^ d : ℤ)| ≤ 1 := by
  refine div_sub_div_error_le_one (by positivity : 0 < 2 ^ d) ?_
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  rw [← ZMod.neg_val' v, show -v = u - (x : ZMod (2 ^ k)) by rw [← hsum]; ring]
  rcases hno with ⟨hx0, hxu⟩ | ⟨hx0, hxu⟩
  · have hle : x.toNat ≤ u.val := by omega
    rw [show u - (x : ZMod (2 ^ k)) = ((u.val - x.toNat : ℕ) : ZMod (2 ^ k)) by
        rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ← Int.cast_natCast, Int.toNat_of_nonneg hx0],
      ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) u.val_lt)]
    omega
  · have hax : |x| = -x := abs_of_neg hx0
    have hlt : u.val + (-x).toNat < 2 ^ k := by omega
    rw [show u - (x : ZMod (2 ^ k)) = ((u.val + (-x).toNat : ℕ) : ZMod (2 ^ k)) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ← Int.cast_natCast,
          Int.toNat_of_nonneg (by omega), Int.cast_neg, sub_eq_add_neg],
      ZMod.val_natCast_of_lt hlt]
    omega

/-- Real floor-division form of `trunc1_error_le_one_of_noWrap`. -/
theorem trunc1_floor_error_le_one_of_noWrap {k d : ℕ} {x : ℤ} {u v : ZMod (2 ^ k)}
    (hsum : u + v = (x : ZMod (2 ^ k))) (hno : Trunc1NoWrap k x u) :
    |trunc1 k d u v - ⌊(x : ℝ) / (2 ^ d : ℝ)⌋| ≤ 1 := by
  have hfl : ⌊(x : ℝ) / (2 ^ d : ℝ)⌋ = x / (2 ^ d : ℤ) := by
    have hD : (0 : ℝ) < (2 ^ d : ℝ) := by positivity
    have hDZ : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
    rw [Int.floor_eq_iff, le_div_iff₀ hD, div_lt_iff₀ hD]
    have hdm := Int.emod_add_mul_ediv x (2 ^ d : ℤ)
    have hm0 := Int.emod_nonneg x (ne_of_gt hDZ)
    have hm1 := Int.emod_lt_of_pos x hDZ
    exact ⟨by exact_mod_cast (by nlinarith : (x / (2 ^ d : ℤ)) * (2 ^ d : ℤ) ≤ x),
      by exact_mod_cast (by nlinarith : x < (x / (2 ^ d : ℤ) + 1) * (2 ^ d : ℤ))⟩
  rw [hfl]
  exact trunc1_error_le_one_of_noWrap hsum hno

/-- Exact wrap-around probability of `trunc1` over uniform `u : ZMod (2 ^ k)`. -/
@[expose] noncomputable def trunc1WrapProb (k : ℕ) (x : ℤ) : ℝ :=
  (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun u =>
    decide (¬ Trunc1NoWrap k x u)) true).toReal

/-- **Exact `Trunc1` Wrap-Around Probability:** equals `(|x| : ℝ) / 2 ^ k` for all `|x| ≤ 2 ^ k`. -/
theorem trunc1WrapProb_eq {k : ℕ} {x : ℤ} (hx : |x| ≤ (2 ^ k : ℤ)) :
    trunc1WrapProb k x = (|x| : ℝ) / (2 ^ k : ℝ) := by
  refine wrapProb_of_card hx (fun u => ¬ Trunc1NoWrap k x u) fun habs_le hsub => ?_
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  by_cases hx0 : 0 ≤ x
  · have hfilt : (Finset.univ.filter fun u : ZMod (2 ^ k) => ¬ Trunc1NoWrap k x u) =
        Finset.univ.filter fun u : ZMod (2 ^ k) => u.val < x.natAbs := by
      ext u
      have hxnat : (x.natAbs : ℤ) = x := by rw [hax, abs_of_nonneg hx0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Trunc1NoWrap, not_or, not_and,
        not_le, not_lt]
      constructor <;> intro h <;> omega
    rw [hfilt, card_filter_val_lt habs_le]
  · have hfilt : (Finset.univ.filter fun u : ZMod (2 ^ k) => ¬ Trunc1NoWrap k x u) =
        Finset.univ.filter fun u : ZMod (2 ^ k) => 2 ^ k - x.natAbs ≤ u.val := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Trunc1NoWrap, not_or, not_and,
        not_le, not_lt]
      constructor <;> intro h <;> omega
    rw [hfilt, card_filter_val_ge habs_le]

/-! ### 2. Precomputed-Mask Truncation (`Trunc2`) -/

/-- ABY3 Protocol `Trunc2` integer output: `(y.val / 2 ^ d : ℤ) - (r.val / 2 ^ d : ℤ)`. -/
@[expose] def trunc2 (k d : ℕ) (y r : ZMod (2 ^ k)) : ℤ :=
  ((y.val / 2 ^ d : ℕ) : ℤ) - ((r.val / 2 ^ d : ℕ) : ℤ)

/-- 3-party replicated output sharing of `trunc2` from opened `y = x + r` and precomputed
`rTrunc`. -/
@[expose] def trunc2Share (k d : ℕ) (y : ZMod (2 ^ k)) (rTrunc : RSS3Share (ZMod (2 ^ k))) :
    RSS3Share (ZMod (2 ^ k)) :=
  ![((y.val / 2 ^ d : ℕ) : ZMod (2 ^ k)) - rTrunc 0, -rTrunc 1, -rTrunc 2]

/-- `trunc2Share` reconstructs to `trunc2 k d y r` modulo `2 ^ k` whenever `rTrunc` shares
`r.val / 2 ^ d`. -/
theorem reconstruct_trunc2Share (k d : ℕ) (y r : ZMod (2 ^ k))
    (rTrunc : RSS3Share (ZMod (2 ^ k)))
    (hr : reconstruct rTrunc = ((r.val / 2 ^ d : ℕ) : ZMod (2 ^ k))) :
    reconstruct (trunc2Share k d y rTrunc) = (trunc2 k d y r : ZMod (2 ^ k)) := by
  rw [show reconstruct (trunc2Share k d y rTrunc) =
      ((y.val / 2 ^ d : ℕ) : ZMod (2 ^ k)) - reconstruct rTrunc by
    simp only [reconstruct, trunc2Share, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring, hr]
  simp only [trunc2, Int.cast_sub, Int.cast_natCast]

/-- No-wrap-around predicate for `trunc2`: `0 ≤ x + r.val < 2 ^ k`. -/
@[expose] def Trunc2NoWrap (k : ℕ) (x : ℤ) (r : ZMod (2 ^ k)) : Prop :=
  0 ≤ x + (r.val : ℤ) ∧ x + (r.val : ℤ) < (2 ^ k : ℤ)

instance (k : ℕ) (x : ℤ) (r : ZMod (2 ^ k)) : Decidable (Trunc2NoWrap k x r) :=
  inferInstanceAs (Decidable (0 ≤ x + (r.val : ℤ) ∧ x + (r.val : ℤ) < (2 ^ k : ℤ)))

/-- **ABY3 `Trunc2` Precision Bound (1-bit error):** when `0 ≤ x + r.val < 2 ^ k`, opening
`y = (x : ZMod (2 ^ k)) + r` and subtracting `r.val / 2 ^ d` yields error at most `1` from
`x / 2 ^ d`. -/
theorem trunc2_error_le_one_of_noWrap {k d : ℕ} {x : ℤ} {r : ZMod (2 ^ k)}
    (hno : Trunc2NoWrap k x r) :
    |trunc2 k d ((x : ZMod (2 ^ k)) + r) r - x / (2 ^ d : ℤ)| ≤ 1 := by
  rcases hno with ⟨hno1, hno2⟩
  have h2k_eq : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
  have hsum : ((x + (r.val : ℤ)).toNat : ℤ) = x + (r.val : ℤ) := Int.toNat_of_nonneg hno1
  have hlt : (x + (r.val : ℤ)).toNat < 2 ^ k := by omega
  have hcast : ((x + (r.val : ℤ)).toNat : ZMod (2 ^ k)) = (x : ZMod (2 ^ k)) + r := by
    rw [← Int.cast_natCast, hsum, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact div_sub_div_error_le_one (by positivity : 0 < 2 ^ d)
    (by rw [← hcast, ZMod.val_natCast_of_lt hlt, hsum])

/-- Exact wrap-around probability of `trunc2` over uniform `r : ZMod (2 ^ k)`. -/
@[expose] noncomputable def trunc2WrapProb (k : ℕ) (x : ℤ) : ℝ :=
  (((PMF.uniformOfFintype (ZMod (2 ^ k))).map fun r =>
    decide (¬ Trunc2NoWrap k x r)) true).toReal

/-- **Exact `Trunc2` Wrap-Around Probability:** equals `(|x| : ℝ) / 2 ^ k` for all `|x| ≤ 2 ^ k`. -/
theorem trunc2WrapProb_eq {k : ℕ} {x : ℤ} (hx : |x| ≤ (2 ^ k : ℤ)) :
    trunc2WrapProb k x = (|x| : ℝ) / (2 ^ k : ℝ) := by
  refine wrapProb_of_card hx (fun r => ¬ Trunc2NoWrap k x r) fun habs_le hsub => ?_
  have hax : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  by_cases hx0 : 0 ≤ x
  · have hfilt : (Finset.univ.filter fun r : ZMod (2 ^ k) => ¬ Trunc2NoWrap k x r) =
        Finset.univ.filter fun r : ZMod (2 ^ k) => 2 ^ k - x.natAbs ≤ r.val := by
      ext r
      have hxnat : (x.natAbs : ℤ) = x := by rw [hax, abs_of_nonneg hx0]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Trunc2NoWrap, not_and, not_lt]
      constructor <;> intro h <;> omega
    rw [hfilt, card_filter_val_ge habs_le]
  · have hfilt : (Finset.univ.filter fun r : ZMod (2 ^ k) => ¬ Trunc2NoWrap k x r) =
        Finset.univ.filter fun r : ZMod (2 ^ k) => r.val < x.natAbs := by
      ext r
      have hrlt : (r.val : ℤ) < (2 ^ k : ℤ) := by exact_mod_cast r.val_lt
      have hxnat : (x.natAbs : ℤ) = -x := by rw [hax, abs_of_neg (by omega)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Trunc2NoWrap, not_and, not_lt]
      constructor <;> intro h <;> omega
    rw [hfilt, card_filter_val_lt habs_le]

private def trunc2ViewEquiv {R : Type*} [AddCommGroup R] (s : R) (i : Fin 3) :
    RSS3Share R ≃ (R × R) × R where
  toFun r := (partyHold r i, s + reconstruct r)
  invFun p := match i with
    | 0 => ![p.fst.fst, p.fst.snd, p.snd - s - p.fst.fst - p.fst.snd]
    | 1 => ![p.snd - s - p.fst.fst - p.fst.snd, p.fst.fst, p.fst.snd]
    | 2 => ![p.fst.snd, p.snd - s - p.fst.fst - p.fst.snd, p.fst.fst]
  left_inv r := by
    fin_cases i <;> ext j <;> fin_cases j <;> simp [partyHold, reconstruct]
    all_goals abel
  right_inv := fun ⟨⟨_, _⟩, _⟩ => by
    fin_cases i <;> refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [partyHold, reconstruct]
    abel

/-- **1-Privacy of `Trunc2` Opening:** over a uniform mask sharing `rShare : RSS3Share R` of any
finite additive commutative group `R` (in `Trunc2`, `R = ZMod (2 ^ k)`), every single party `i`'s
joint view of its replicated mask pair `partyHold rShare i` and the opened masked value
`reconstruct x + reconstruct rShare` is exact uniform, independent of `x`. -/
theorem eval_trunc2View_uniform {R : Type} [AddCommGroup R] [Fintype R] (x : RSS3Share R)
    (i : Fin 3) :
    (PMF.uniformOfFintype (RSS3Share R)).map
        (fun rShare => (partyHold rShare i, reconstruct x + reconstruct rShare)) =
      PMF.uniformOfFintype ((R × R) × R) :=
  PMF.uniformOfFintype_map_equiv (trunc2ViewEquiv (reconstruct x) i)

end Cslib.Crypto.Protocols.MPC.ABY3
