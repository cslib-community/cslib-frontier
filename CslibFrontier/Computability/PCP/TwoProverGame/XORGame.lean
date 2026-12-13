/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGame.Core
import CslibFrontier.Computability.PCP.TwoProverGame.RotationStrategy
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# General XOR games, Tsirelson's vector characterization, and the Odd-Cycle game

In a binary nonlocal game (`TwoProverGame X Y Bool Bool`), Alice and Bob each answer one bit; it is
an **XOR game** (`Cslib.PCP.TwoProverGame.IsXORGame`, `Cslib.PCP.TwoProverGame.xorGame`) when the
referee's verdict depends only on `a ^^ b`
([Cleve, Høyer, Toner, Watrous, §5][CleveHoyerTonerWatrous2004], `arXiv:quant-ph/0404076v2`).

This umbrella module re-exports `XORGame.TsirelsonVectors` and `XORGame.Core` and formalizes:

1. **Tsirelson's vector correspondence** (`XORGame.TsirelsonVectors`):
   `Cslib.PCP.tsirelson_vectors_of_observables`, `Cslib.PCP.tsirelson_observables_of_vectors`,
   `Cslib.PCP.tsirelson_iff`, and `Cslib.PCP.QuantumStrategy.exists_unit_vectors_correlation`.
2. **Exact vector characterization and entanglement bound for XOR games** (`XORGame.Core`):
   `Cslib.PCP.TwoProverGame.value_sub_trivialWinProb`,
   `Cslib.PCP.TwoProverGame.exists_max_unit_vectors_xorGame`,
   `Cslib.PCP.TwoProverGame.quantumValue_sub_trivialWinProb`, and
   `Cslib.PCP.TwoProverGame.exists_maxEntangled_optimal_strategy`.
3. **The Odd-Cycle XOR game** (below: `Cslib.PCP.TwoProverGame.oddCycleGame`,
   `Cslib.PCP.TwoProverGame.value_oddCycleGame`,
   `Cslib.PCP.TwoProverGame.quantumWinProb_oddCycleGame_oddCycleStrategy`,
   `Cslib.PCP.TwoProverGame.value_oddCycleGame_lt_quantumValue`,
   [Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): on an odd cycle of length
   `n ≥ 3`, the classical value is `1 - 1 / (2n)`, whereas the Braunstein–Caves EPR rotation
   strategy wins with probability `cos²(π / (4n)) > 1 - 1 / (2n)`.

## References

* [B. S. Cirel'son, *Quantum generalizations of Bell's inequality*][Cirelson1980]
* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Quantum Finset Real
open Cslib.BitString (signVal)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)

/-! ### The Odd-Cycle XOR game (CHTW §3.2) -/

section OddCycle

/-- Question distribution of the `n`-vertex Odd-Cycle game: uniform over
`{(s, t) | s = t ∨ s + 1 = t}` in `ZMod n × ZMod n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
noncomputable def oddCycleQuestions (n : ℕ) [NeZero n] : PMF (ZMod n × ZMod n) :=
  (uniformOfFintype (ZMod n × Bool)).map fun sb => bif sb.2 then (sb.1, sb.1 + 1) else (sb.1, sb.1)

theorem oddCycleQuestions_eq (n : ℕ) [NeZero n] :
    oddCycleQuestions n =
      (uniformOfFintype (ZMod n × Bool)).map
        fun sb => bif sb.2 then (sb.1, sb.1 + 1) else (sb.1, sb.1) := by
  rfl

theorem oddCycleQuestions_one_apply_toReal (s t : ZMod 1) :
    (oddCycleQuestions 1 (s, t)).toReal = 1 := by
  have hsum := (oddCycleQuestions 1).tsum_coe
  rw [tsum_fintype, Finset.sum_eq_single (s, t)
    (fun q _ hq => (hq (Subsingleton.elim q (s, t))).elim)
    (fun h => absurd (Finset.mem_univ (s, t)) h)] at hsum
  simp [hsum]

/-- The **Odd-Cycle XOR game** on `ZMod n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): answers must agree when `s = t`
and differ when `s + 1 = t`. -/
@[expose] noncomputable def oddCycleGame (n : ℕ) [NeZero n] :
    TwoProverGame (ZMod n) (ZMod n) Bool Bool :=
  xorGame (oddCycleQuestions n) (fun s t => decide (s + 1 = t))

instance (n : ℕ) [NeZero n] (x y : ZMod n) (a b : Bool) :
    Decidable ((oddCycleGame n).accepts x y a b) :=
  inferInstanceAs (Decidable ((a ^^ b) = decide (x + 1 = y)))

@[simp] theorem oddCycleGame_questions (n : ℕ) [NeZero n] :
    (oddCycleGame n).questions = oddCycleQuestions n := by rfl

theorem isXORGame_oddCycleGame (n : ℕ) [NeZero n] : (oddCycleGame n).IsXORGame :=
  isXORGame_xorGame _ _

@[simp] theorem xorCoeff_oddCycleGame (n : ℕ) [NeZero n] (s t : ZMod n) :
    (oddCycleGame n).xorCoeff s t = signVal (decide (s + 1 = t)) := by
  by_cases h : s + 1 = t <;> simp [xorCoeff, oddCycleGame, xorGame, signVal, h]

private theorem zmod_add_one_ne_self {n : ℕ} (hn2 : 2 ≤ n) (s : ZMod n) :
    s + 1 ≠ s := by
  intro h
  have h10 : (1 : ZMod n) = 0 := by linear_combination h
  have hval := congrArg ZMod.val h10
  have : Fact (1 < n) := ⟨by omega⟩
  simp only [ZMod.val_one, ZMod.val_zero] at hval
  omega

theorem oddCycleQuestions_apply_toReal {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (s t : ZMod n) :
    (oddCycleQuestions n (s, t)).toReal =
      if s = t ∨ s + 1 = t then (2 * (n : ℝ))⁻¹ else 0 := by
  rw [oddCycleQuestions, _root_.PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, Prod.mk.injEq, uniformOfFintype_apply,
    Fintype.card_prod, ZMod.card, Fintype.card_bool]
  rw [Finset.sum_eq_single s (fun x _ hxs => by simp [hxs.symm])
    (fun h => absurd (Finset.mem_univ s) h)]
  have hne := zmod_add_one_ne_self hn2 s
  by_cases hst : s = t
  · subst t
    simp [hne.symm, ENNReal.toReal_inv, mul_comm]
  · by_cases hsucc : s + 1 = t
    · subst t
      simp [hne, ENNReal.toReal_inv, mul_comm]
    · simp [hst, hsucc, Ne.symm hst, Ne.symm hsucc]

/-- Explicit winning probability of a deterministic strategy `(ha, hb)` on `oddCycleGame n`. -/
theorem winProb_oddCycleGame {n : ℕ} [NeZero n] (ha hb : ZMod n → Bool) :
    (oddCycleGame n).winProb ha hb =
      ∑ sb : ZMod n × Bool,
        if (ha sb.1 ^^ hb (bif sb.2 then sb.1 + 1 else sb.1)) =
            decide (sb.1 + 1 = bif sb.2 then sb.1 + 1 else sb.1)
        then (2 * (n : ℝ))⁻¹ else 0 := by
  rw [TwoProverGame.winProb, oddCycleGame, xorGame, oddCycleQuestions,
    _root_.PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun sb _ => ?_
  rw [uniformOfFintype_apply, Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm (n : ENNReal)]
  ennreal_to_real
  rcases sb with ⟨s, b⟩
  cases b
  · dsimp only [Bool.cond_false]
    by_cases h : (ha s ^^ hb s) = decide (s + 1 = s) <;> simp [h]
  · dsimp only [Bool.cond_true]
    by_cases h : (ha s ^^ hb (s + 1)) = decide (s + 1 = s + 1) <;> simp [h]

/-- The alternating parity coloring `s.val % 2 == 1` wins `oddCycleGame n` with probability
`1 - 1 / (2n)` for odd `n ≥ 3`. -/
theorem winProb_oddCycleGame_parity {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    let color (s : ZMod n) : Bool := decide (s.val % 2 = 1)
    (oddCycleGame n).winProb color color = 1 - 1 / (2 * (n : ℝ)) := by
  intro color
  rw [winProb_oddCycleGame, Fintype.sum_prod_type]
  have hfalse (s : ZMod n) : decide (s + 1 = s) = false :=
    decide_eq_false (zmod_add_one_ne_self (by omega) s)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, decide_true, hfalse, Bool.xor_self,
    ↓reduceIte]
  let last : ZMod n := ((n - 1 : ℕ) : ZMod n)
  have hlast_val : last.val = n - 1 := ZMod.val_natCast_of_lt (by omega)
  have hlast_succ : last + 1 = 0 := by
    have h1 : (1 : ZMod n) = ((1 : ℕ) : ZMod n) := Nat.cast_one.symm
    dsimp only [last]
    rw [h1, ← Nat.cast_add, show n - 1 + 1 = n by omega, ZMod.natCast_self]
  obtain ⟨k, hk⟩ := hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have : Fact (1 < n) := ⟨by omega⟩
  have hedge (s : ZMod n) :
      ((color s ^^ color (s + 1)) = true) ↔ s ≠ last := by
    by_cases hs : s = last
    · subst hs
      rw [hlast_succ]
      simp [color, hlast_val, show n - 1 = 2 * k by omega]
    · simp only [ne_eq, hs, not_false_eq_true, iff_true]
      have hne_val : s.val ≠ n - 1 := fun h => hs (ZMod.val_injective n (h.trans hlast_val.symm))
      have hsucc_val : (s + 1).val = s.val + 1 := by
        have := s.val_lt
        rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
      simp only [color, hsucc_val]
      rcases Nat.mod_two_eq_zero_or_one s.val with h0 | h1
      · simp [h0, show (s.val + 1) % 2 = 1 by omega]
      · simp [h1, show (s.val + 1) % 2 = 0 by omega]
  simp_rw [hedge, Finset.sum_add_distrib]
  have h1 : (∑ s : ZMod n, if s ≠ last then (2 * (n : ℝ))⁻¹ else 0) =
      ((n - 1 : ℕ) : ℝ) * (2 * (n : ℝ))⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last),
      ite_eq_right_iff.mpr (fun h => absurd rfl h), zero_add,
      Finset.sum_congr rfl (fun s hs =>
        ite_eq_left_iff.mpr (fun h => absurd (Finset.ne_of_mem_erase hs) h)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  rw [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub (by omega)]
  push_cast
  field_simp
  ring

/-- **Classical value of the Odd-Cycle game**
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]):
`ω_c(oddCycleGame n) = 1 - 1 / (2n)` for odd `n ≥ 3`. -/
theorem value_oddCycleGame {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).value = 1 - 1 / (2 * (n : ℝ)) := by
  apply le_antisymm
  · refine ciSup_le fun ha => ciSup_le fun hb => ?_
    -- Not every pair in `ZMod n × Bool` can be won, since an odd cycle is not 2-colorable.
    have hnot_all : ¬ ∀ sb : ZMod n × Bool,
        (ha sb.1 ^^ hb (bif sb.2 then sb.1 + 1 else sb.1)) =
          decide (sb.1 + 1 = bif sb.2 then sb.1 + 1 else sb.1) := by
      intro hall
      have hsame (s : ZMod n) : ha s = hb s := by
        have h0 := hall (s, false)
        simp only [Bool.cond_false, decide_eq_false (zmod_add_one_ne_self (by omega) s)] at h0
        simpa using h0
      have hflip (s : ZMod n) : ha (s + 1) = !(ha s) := by
        have h1 := hall (s, true)
        simp only [Bool.cond_true, decide_true, ← hsame (s + 1)] at h1
        cases h_a : ha s <;> cases h_a1 : ha (s + 1) <;> simp [h_a, h_a1] at h1 ⊢
      have hind : ∀ j : ℕ, ha (j : ZMod n) = if j % 2 = 1 then !(ha 0) else ha 0 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.cast_add, Nat.cast_one, hflip, ih]
          rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
          · simp [h0, show (j + 1) % 2 = 1 by omega]
          · simp [h1, show (j + 1) % 2 = 0 by omega]
      obtain ⟨k, hk⟩ := hn
      have hn_cast := hind n
      simp only [ZMod.natCast_self, show n % 2 = 1 by omega, ↓reduceIte] at hn_cast
      exact Bool.not_ne_self (ha 0) hn_cast.symm
    obtain ⟨sb₀, hsb₀⟩ := not_forall.mp hnot_all
    rw [winProb_oddCycleGame, ← Finset.add_sum_erase _ _ (Finset.mem_univ sb₀),
      ite_eq_right_iff.mpr (fun h => absurd h hsb₀), zero_add]
    have hn_pos : (0 : ℝ) < n := by positivity
    calc
      (∑ x ∈ Finset.univ.erase sb₀,
          if (ha x.1 ^^ hb (bif x.2 then x.1 + 1 else x.1)) =
              decide (x.1 + 1 = bif x.2 then x.1 + 1 else x.1)
          then (2 * (n : ℝ))⁻¹ else 0)
          ≤ ((2 * n - 1 : ℕ) : ℝ) * (2 * (n : ℝ))⁻¹ := by
        refine (Finset.sum_le_sum fun x _ => by
          split_ifs
          · exact le_rfl
          · positivity).trans_eq ?_
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm, nsmul_eq_mul]
      _ = 1 - 1 / (2 * (n : ℝ)) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        field_simp
  · rw [← winProb_oddCycleGame_parity hn hn3]
    exact (oddCycleGame n).winProb_le_value _ _

/-- Alice's measurement angle `(π/2 - π/(2n)) s - π/(4n)` in the Braunstein–Caves strategy for
`oddCycleGame n`. (Note: [Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004] print
`+ π/(4n)`, which corresponds to the reversed edge orientation `t + 1 ≡ s`; for `s + 1 ≡ t`,
`- π/(4n)` gives `α_s - β_{s+1} = -π/2 + π/(4n)` and `sin²(α_s - β_{s+1}) = cos²(π/(4n))`.) -/
@[expose] noncomputable def oddCycleAliceAngle (n : ℕ) (s : ZMod n) : ℝ :=
  (π / 2 - π / (2 * (n : ℝ))) * (s.val : ℝ) - π / (4 * (n : ℝ))

/-- Bob's measurement angle `(π/2 - π/(2n)) t` in the Braunstein–Caves strategy for
`oddCycleGame n`. -/
@[expose] noncomputable def oddCycleBobAngle (n : ℕ) (t : ZMod n) : ℝ :=
  (π / 2 - π / (2 * (n : ℝ))) * (t.val : ℝ)

/-- The **Braunstein–Caves EPR rotation strategy** for `oddCycleGame n`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
noncomputable def oddCycleStrategy (n : ℕ) :
    QuantumStrategy (ZMod n) (ZMod n) Bool Bool Bool Bool where
  state := bell
  norm_state := norm_bell
  alice s := chshRotatedMeasurement (oddCycleAliceAngle n s)
  bob t := chshRotatedMeasurement (oddCycleBobAngle n t)

@[simp] theorem oddCycleStrategy_state (n : ℕ) : (oddCycleStrategy n).state = bell := by
  rfl

theorem oddCycle_angle_diff_self (n : ℕ) (s : ZMod n) :
    2 * (oddCycleAliceAngle n s - oddCycleBobAngle n s) = -(π / (2 * (n : ℝ))) := by
  unfold oddCycleAliceAngle oddCycleBobAngle
  ring

theorem cos_two_mul_oddCycle_succ {n : ℕ} (hn : Odd n) (s : ZMod n) :
    cos (2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1))) =
      -cos (π / (2 * (n : ℝ))) := by
  obtain ⟨k, hk⟩ := hn
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hlt : s.val + 1 < n
  · have : Fact (1 < n) := ⟨by omega⟩
    have hval : ((s + 1).val : ℝ) = s.val + 1 := by
      exact_mod_cast (by rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt hlt] :
        (s + 1).val = s.val + 1)
    have hang : 2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1)) =
        -(π - π / (2 * (n : ℝ))) := by
      unfold oddCycleAliceAngle oddCycleBobAngle
      rw [hval]
      field_simp
      ring
    rw [hang, cos_neg, cos_pi_sub]
  · have hsv : s.val = n - 1 := by
      have := s.val_lt
      omega
    have hval0 : (s + 1).val = 0 := by
      rcases eq_or_ne n 1 with rfl | hne1
      · exact Nat.lt_one_iff.mp (s + 1).val_lt
      · have : Fact (1 < n) := ⟨by omega⟩
        rw [ZMod.val_add, ZMod.val_one, hsv, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hn_eq : (n : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
    have hn_sub : ((n - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      exact_mod_cast (by omega : n - 1 = 2 * k)
    have hang : 2 * (oddCycleAliceAngle n s - oddCycleBobAngle n (s + 1)) =
        -(π - π / (2 * (n : ℝ))) + (k : ℝ) * (2 * π) := by
      unfold oddCycleAliceAngle oddCycleBobAngle
      rw [hsv, hval0, Nat.cast_zero, mul_zero, sub_zero, hn_sub]
      field_simp
      rw [hn_eq]
      ring
    rw [hang, cos_add_nat_mul_two_pi _ k, cos_neg, cos_pi_sub]

/-- Correlation of the Braunstein–Caves strategy on `oddCycleGame n`. -/
theorem correlation_oddCycleStrategy (n : ℕ) (s t : ZMod n) :
    (oddCycleStrategy n).correlation s t =
      cos (2 * (oddCycleAliceAngle n s - oddCycleBobAngle n t)) := by
  have hS : (oddCycleStrategy n).state = maxEntangled Bool := bell_eq_maxEntangled
  have hA : (oddCycleStrategy n).alice s = chshRotatedMeasurement (oddCycleAliceAngle n s) := rfl
  have hB : (oddCycleStrategy n).bob t = chshRotatedMeasurement (oddCycleBobAngle n t) := rfl
  rw [QuantumStrategy.correlation, hS, hA, hB, observable_chshRotatedMeasurement,
    observable_chshRotatedMeasurement, star_maxEntangled_dotProduct_kronecker_mulVec, mul_sub,
    cos_sub]
  simp only [Fintype.sum_bool, Fintype.card_bool, Matrix.of_apply, ite_true, Bool.true_eq_false,
    Bool.false_eq_true, ite_false]
  generalize cos (2 * oddCycleAliceAngle n s) = a
  generalize sin (2 * oddCycleAliceAngle n s) = b
  generalize cos (2 * oddCycleBobAngle n t) = c
  generalize sin (2 * oddCycleBobAngle n t) = d
  rw [← Complex.ofReal_re (a * c + b * d)]
  congr 1
  push_cast
  ring

/-- **Braunstein–Caves quantum value lower bound for the Odd-Cycle game**
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]): for odd `n ≥ 3`,
`oddCycleStrategy n` wins `oddCycleGame n` with probability `cos²(π / (4n))`. -/
theorem quantumWinProb_oddCycleGame_oddCycleStrategy {n : ℕ} [NeZero n]
    (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).quantumWinProb (oddCycleStrategy n) = cos (π / (4 * (n : ℝ))) ^ 2 := by
  have hsub := quantumWinProb_sub_trivialWinProb (isXORGame_oddCycleGame n) (oddCycleStrategy n)
  rw [show (oddCycleGame n).trivialWinProb = 1 / 2 from trivialWinProb_xorGame _ _] at hsub
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn2 : 2 ≤ n := by omega
  have hrow (s : ZMod n) :
      (∑ t : ZMod n, ((oddCycleGame n).questions (s, t)).toReal *
          (oddCycleGame n).xorCoeff s t * (oddCycleStrategy n).correlation s t) =
        (n : ℝ)⁻¹ * cos (π / (2 * (n : ℝ))) := by
    have hne : s + 1 ≠ s := zmod_add_one_ne_self hn2 s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hrest : (∑ t ∈ (Finset.univ.erase s).erase (s + 1),
        ((oddCycleGame n).questions (s, t)).toReal * (oddCycleGame n).xorCoeff s t *
          (oddCycleStrategy n).correlation s t) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have ht1 : s + 1 ≠ t := (Finset.mem_erase.mp ht).1.symm
      have ht0 : s ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1.symm
      simp [oddCycleGame_questions, oddCycleQuestions_apply_toReal hn2, ht0, ht1]
    rw [hrest, add_zero, oddCycleGame_questions, oddCycleQuestions_apply_toReal hn2,
      oddCycleQuestions_apply_toReal hn2, xorCoeff_oddCycleGame, xorCoeff_oddCycleGame,
      correlation_oddCycleStrategy, correlation_oddCycleStrategy]
    simp only [true_or, or_true, ↓reduceIte, decide_eq_false hne, decide_true, signVal,
      Bool.false_eq_true]
    rw [oddCycle_angle_diff_self, cos_neg, cos_two_mul_oddCycle_succ hn]
    ring
  simp_rw [hrow] at hsub
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_inv_cancel_left₀ hn_ne] at hsub
  have hhalf : 1 / 2 + (1 / 2 : ℝ) * cos (π / (2 * (n : ℝ))) = cos (π / (4 * (n : ℝ))) ^ 2 := by
    rw [show π / (2 * (n : ℝ)) = 2 * (π / (4 * (n : ℝ))) by ring, cos_two_mul]
    ring
  linarith

/-- Entanglement strictly helps in every Odd-Cycle game (`n ≥ 3` odd):
`ω_c(oddCycleGame n) = 1 - 1 / (2n) < cos²(π / (4n)) ≤ ω_q(oddCycleGame n)`
([Cleve, Høyer, Toner, Watrous, §3.2][CleveHoyerTonerWatrous2004]). -/
theorem value_oddCycleGame_lt_quantumValue {n : ℕ} [NeZero n] (hn : Odd n) (hn3 : 3 ≤ n) :
    (oddCycleGame n).value < (oddCycleGame n).quantumValue := by
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hsin_sq : sin (π / (4 * (n : ℝ))) ^ 2 ≤ (π / (4 * (n : ℝ))) ^ 2 := sin_sq_le_sq
  have hpi_sq : (π / (4 * (n : ℝ))) ^ 2 < 1 / (2 * (n : ℝ)) := by
    have h16 : π ^ 2 ≤ 16 := by nlinarith [pi_pos, pi_le_four]
    rw [div_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h16, hn_real]
  have hcos_gt : 1 - 1 / (2 * (n : ℝ)) < cos (π / (4 * (n : ℝ))) ^ 2 := by
    have hsc := sin_sq_add_cos_sq (π / (4 * (n : ℝ)))
    linarith
  calc
    (oddCycleGame n).value = 1 - 1 / (2 * (n : ℝ)) := value_oddCycleGame hn hn3
    _ < cos (π / (4 * (n : ℝ))) ^ 2 := hcos_gt
    _ = (oddCycleGame n).quantumWinProb (oddCycleStrategy n) :=
      (quantumWinProb_oddCycleGame_oddCycleStrategy hn hn3).symm
    _ ≤ (oddCycleGame n).quantumValue :=
      (oddCycleGame n).quantumWinProb_le_quantumValue (oddCycleStrategy n)

end OddCycle

end Cslib.PCP.TwoProverGame
