/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.CheckedDecoders
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.WitnessVerifier
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.ClauseBits
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.WitnessLanguage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential size-depth tradeoff for `E ^ NP` against `AC⁰[m]`

Williams's exponential size-depth lower bound for `E ^ NP` ([Williams2014], Theorem 1.2): for
every constant depth `d` and modulus `m`, there exist `ε > 0` and a single language `L ∈ E ^ NP`
that fails to have depth-`d`, size-`2 ^ (n ^ ε)` circuits over negation, unbounded fan-in
conjunction and disjunction, and `MOD_m` gates—indeed, infinitely often in `n`, every depth-`≤ d`
`AC⁰[m]` circuit computing `L.slice n` has size strictly greater than `2 ^ (n ^ ε)`.

Unlike the polynomial-size separation `E ^ NP ⊄ ACC⁰` (`not_forall_ENP_mem_ACC0`), the order of
quantifiers fixes `d` and `m` first, constructs a single language `L ∈ E ^ NP` and exponent
`ε > 0` depending only on `d` and `m`, and rules out circuits of subexponential size `2 ^ (n ^ ε)`
for `L`:

1. From `exists_hard_checkedACC0Witness_subexp` at depths `(d + 5, d + 2, d + 1)`, obtain `r_w > 0`
   and a hard language `H ∈ NTIME (2 ^ n)` with quasilinear succinct 3-CNF reduction `R`
   (`CookLevin.Quasilinear.exists_polySuccinctReduction`).
2. From `exists_checkedDecoderFamily`, obtain the polynomial-time run-bit predicate `g` and
   checked decoder family `(C₁, D)` for the clause bits of `R`. Define `L ∈ E ^ NP` as
   `R.taggedWitnessLanguage g` (`taggedWitnessLanguage_mem_ENP`), combining `R`'s canonical SAT
   witness language (tag `false`) and `g` (tag `true`).
3. Choose `ε = 1 / (2 * r_w * (K_N + 1)) > 0`, where `K_N` bounds the polynomial degree of the
   combined input lengths for both tags.
4. If `L` had depth-`≤ d`, size-`≤ 2 ^ (n ^ ε)` `AC⁰[m]` circuits for all sufficiently large `n`,
   then at every sufficiently large `x ∈ H`, hardwiring `true :: delimit x` yields a
   depth-`≤ d + 1` circuit `G` for `g` whose normalized code length is at most
   `2 ^ Nat.nthRoot r_w |x|` (certifying `C₁`), while hardwiring `false :: delimit x` yields a
   depth-`≤ d + 1` witness circuit `W` of code length at most `2 ^ Nat.nthRoot r_w |x|`
   satisfying `R.formula x`, contradicting `exists_hard_checkedACC0Witness_subexp`.

For `m = 0`, `modGate 0` is unbounded disjunction (`modGate_zero`), so the `m = 2` lower bound
transfers directly without increasing depth or size.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.exists_mem_ENP_exp_size_depth_lower_bound`: [Williams2014],
  Theorem 1.2 — for every `d` and `m`, there exist `ε > 0` and `L ∈ E ^ NP` such that infinitely
  often, every depth-`≤ d` `AC⁰[m]` circuit computing `L.slice n` has size `> 2 ^ (n ^ ε)`.

## References

* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Theorem 1.2, Section 5][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-! ### Subexponential code-length and witness-satisfaction helpers -/

/-- The subexponential certificate length `2 * 2 ^ Nat.nthRoot r_w |x| + 1` is computable in
binary in polynomial time. -/
private theorem computableInPolyTime_subexpCertLen (r_w : ℕ) :
    ComputableInPolyTime (fun x : List Bool => 2 * 2 ^ Nat.nthRoot r_w x.length + 1)
      encBits encNat := by
  have := computableInPolyTime_nthRoot_length r_w
  have := ComputableInPolyTime.binary_two_pow
  polytime

/-- For `R = 2 * r_w * (K_N + 1)` and `ε = 1 / R`, any hardwired circuit of size at most
`2 ^ (N ^ ε)` on polynomially many inputs `N ≤ C_N * (n + 1) ^ K_N` eventually has normalized code
length at most `2 ^ Nat.nthRoot r_w n`. -/
private theorem eventually_hardwired_code_le_two_pow_nthRoot {r_w : ℕ} (hrw : 0 < r_w)
    (cCode C_N K_N : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ N S : ℕ,
      N ≤ C_N * (n + 1) ^ K_N →
      (S : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) ^ (((2 * r_w * (K_N + 1) : ℕ) : ℝ)⁻¹)) →
      cCode * (N + S + 1) ^ 3 ≤ 2 ^ Nat.nthRoot r_w n := by
  have h2rw : 2 * r_w ≠ 0 := by omega
  set R : ℕ := 2 * r_w * (K_N + 1)
  filter_upwards [eventually_ge_atTop ((C_N + 2) ^ (2 * r_w)),
    Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot hrw
      (cCode * (C_N + 2) ^ 3) (3 * K_N) 6] with n hn hgrowth N S hN hS
  set t := Nat.nthRoot (2 * r_w) n
  have ht : C_N + 2 ≤ t := (Nat.le_nthRoot_iff h2rw).2 hn
  have hN_pow : N ≤ (2 * t) ^ R := calc
    N ≤ C_N * (n + 1) ^ K_N := hN
    _ ≤ (2 * t) ^ (2 * r_w) * ((2 * t) ^ (2 * r_w)) ^ K_N := Nat.mul_le_mul
        ((by omega : C_N ≤ 2 * t).trans (Nat.le_self_pow h2rw _))
        (Nat.pow_le_pow_left
          ((Nat.succ_le_of_lt (Nat.lt_pow_nthRoot_add_one h2rw n)).trans
            (Nat.pow_le_pow_left (by omega) _)) K_N)
    _ = (2 * t) ^ R := by
        rw [← pow_mul, ← pow_add, show 2 * r_w + 2 * r_w * K_N = 2 * r_w * (K_N + 1) by ring]
  have hS_nat : S ≤ 2 ^ (2 * t) := by
    have hR0 : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) (Nat.succ_pos K_N)).ne'
    have hNR : (N : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (R : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hN_pow
    have hexp : (N : ℝ) ^ ((R : ℝ)⁻¹) ≤ ((2 * t : ℕ) : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hNR (by positivity)).trans_eq (by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hR0, Real.rpow_one])
    exact_mod_cast (Real.rpow_natCast (2 : ℝ) (2 * t) ▸
      hS.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp) :
      (S : ℝ) ≤ (2 : ℝ) ^ (2 * t))
  have hsum : N + S + 1 ≤ (C_N + 2) * (n + 1) ^ K_N * 2 ^ (2 * t) := by
    have hp : 1 ≤ (n + 1) ^ K_N := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h1 : N + 1 ≤ (C_N + 1) * (n + 1) ^ K_N * 2 ^ (2 * t) :=
      ((Nat.add_le_add hN hp).trans_eq (by ring)).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have h2 : S ≤ (n + 1) ^ K_N * 2 ^ (2 * t) := hS_nat.trans (Nat.le_mul_of_pos_left _ hp)
    exact (Nat.add_right_comm N 1 S ▸ Nat.add_le_add h1 h2).trans_eq (by ring)
  calc cCode * (N + S + 1) ^ 3
      ≤ cCode * ((C_N + 2) * (n + 1) ^ K_N * 2 ^ (2 * t)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsum 3)
    _ = (cCode * (C_N + 2) ^ 3) * (n + 1) ^ (3 * K_N) * 2 ^ (6 * t) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm K_N 3,
          show 2 * t * 3 = 6 * t by ring]
        ring
    _ ≤ 2 ^ Nat.nthRoot r_w n := hgrowth

/-- A circuit agreeing with `SAT.witnessBit (R.formula x, ·)` on every `R.variableBits x`-bit
variable address satisfies `R.formula x` whenever `x ∈ H`. -/
private theorem eval_formula_eq_true_of_witnessCircuit {m : ℕ} {H : Set (List Bool)}
    (R : CookLevin.Quasilinear.PolySuccinctReduction H) {x : List Bool} (hxH : x ∈ H)
    (W : Circuit Unbounded.extSignature (R.variableBits x) 1)
    (hW : ∀ v : BitString (R.variableBits x),
      W.eval (Unbounded.extInterpretation (modGate m)) v 0 = true ↔
        SAT.witnessBit (R.formula x, Cslib.BitString.binaryValue (List.ofFn v)) = true) :
    (R.formula x).eval (fun v => W.eval (Unbounded.extInterpretation (modGate m))
      (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true := by
  have hsat := SAT.eval_witnessBit (show R.formula x ∈ SAT from (R.mem_iff x).1 hxH)
  rw [← hsat]
  refine CNF.eval_congr fun v hv => ?_
  obtain ⟨c, hc, b, hvb⟩ := CNF.mem_vars.1 hv
  rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, List.mem_map] at hc
  obtain ⟨i, -, rfl⟩ := hc
  have hlt := R.clause_lt x i _ hvb
  refine Bool.eq_iff_iff.2 ((hW _).trans ?_)
  rw [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
    Cslib.BitString.binaryValue_binaryWord]

/-! ### Exponential size-depth tradeoff for positive modulus -/

/-- Positive-modulus core of [Williams2014], Theorem 1.2. -/
private theorem exists_mem_ENP_exp_size_depth_lower_bound_of_pos (d : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ (ε : ℝ) (L : Language Bool), 0 < ε ∧ (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ n : ℕ in atTop, ∀ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) →
        C.depth ≤ d → (2 : ℝ) ^ ((n : ℝ) ^ ε) < (C.size : ℝ) := by
  obtain ⟨r_w, H, hrw, hH, hhard⟩ :=
    exists_hard_checkedACC0Witness_subexp (d + 5) (d + 2) (d + 1) hm
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH
  obtain ⟨nG, g, C₁, D, hnG, hg, hC₁, hD, hdC, hdD, hsound, hcomp⟩ :=
    exists_checkedDecoderFamily m d R.addressBits_polyTime
      R.clauseBitsWidth_polyTime R.clauseOutputBits_polyTime
  obtain ⟨cM, kM, hM_le⟩ := (hnG.unary_add' R.variableBits_polyTime).polyBounded_length.exists_le
  set K_N := max kM 1
  refine ⟨(((2 * r_w * (K_N + 1) : ℕ) : ℝ)⁻¹), R.taggedWitnessLanguage g, by positivity,
    R.taggedWitnessLanguage_mem_ENP hg, ?_⟩
  by_contra hnot
  simp only [Filter.not_frequently, eventually_atTop, not_forall, not_lt] at hnot
  obtain ⟨N_c, hN_c⟩ := hnot
  obtain ⟨N_a, hN_a⟩ := eventually_atTop.1
    (eventually_hardwired_code_le_two_pow_nthRoot hrw (512 * (3 * m + 1)) (cM + 2) K_N)
  have hiff (x e : List Bool) (h : ⟨R.addressBits x, C₁ (x, e)⟩ ∉
      SignatureCircuitSAT (Unbounded.extInterpretation (modGate m))) (τ) :=
    (eval_toCNFExt_eq_true_iff m (D (x, e)) τ).trans
      (CookLevin.Quasilinear.forall_eval_decodeClause_iff R _ (hsound x e h) τ)
  obtain ⟨x, hxH, hx, hno⟩ := hhard (ℓ := fun x => 2 * 2 ^ Nat.nthRoot r_w x.length + 1) C₁ D
    (5 + R.slack) R.addressBits_polyTime R.addressBits_polyTime R.variableBits_polyTime
    (computableInPolyTime_subexpCertLen r_w) hC₁ hD hdC hdD R.addressBits_le_mul
    R.addressBits_le_mul (fun x => by
      nlinarith [Nat.one_le_two_pow (n := Nat.nthRoot r_w x.length)])
    (fun x e _ hunsat ⟨τ, hτ⟩ => (R.mem_iff x).2 ⟨_, (hiff x e hunsat τ).1 hτ⟩) (max N_c N_a)
  have hwire (b : Bool) {r : ℕ} (hr : r ≤ nG x + R.variableBits x) :
      ∃ W : Circuit Unbounded.extSignature r 1,
        (∀ v : BitString r,
          W.eval (Unbounded.extInterpretation (modGate m)) v 0 = true ↔
            (b :: delimit x) ++ List.ofFn v ∈ R.taggedWitnessLanguage g) ∧
        W.depth ≤ d + 1 ∧
        (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length := by
    have hpre : (b :: delimit x).length = 2 * x.length + 2 := by simp [length_delimit]
    have hlen_le : (b :: delimit x).length + r ≤ (cM + 2) * (x.length + 1) ^ K_N := by
      have h1 : nG x + R.variableBits x ≤ cM * (x.length + 1) ^ kM := by
        simpa [encUnary_apply] using hM_le x
      have h2 := Nat.mul_le_mul_left cM
        (Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left kM 1))
      nlinarith [Nat.le_self_pow (show K_N ≠ 0 by omega) (x.length + 1)]
    obtain ⟨C, hCc, hCd, hCs⟩ := hN_c ((b :: delimit x).length + r)
      ((le_max_left _ _).trans (hx.trans (by omega)))
    obtain ⟨W, hWe, hWd, hWc⟩ :=
      Unbounded.exists_hardwirePrefix_code_le_of_circuit hm (b :: delimit x) r C hCc hCd
    exact ⟨W, hWe, hWd, hWc.trans
      (hN_a x.length ((le_max_right _ _).trans hx) _ _ hlen_le hCs)⟩
  obtain ⟨G, hGe, hGd, hGlen⟩ := hwire true (Nat.le_add_right _ _)
  obtain ⟨e, he_len, hunsat⟩ := hcomp x (2 * 2 ^ Nat.nthRoot r_w x.length + 1) G hGd
    ((length_delimit _).trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hGlen) 1)) fun z =>
    Bool.eq_iff_iff.2 ((hGe z).trans (R.true_cons_mem_taggedWitnessLanguage_iff g _))
  obtain ⟨W', hW'e, hW'd, hW'len⟩ := hwire false (Nat.le_add_left _ _)
  exact hno ⟨e, he_len, hunsat, W', hW'd, hW'len, (hiff x e hunsat _).2
    (eval_formula_eq_true_of_witnessCircuit R hxH W' fun v =>
      (hW'e v).trans (R.false_cons_mem_taggedWitnessLanguage_iff g x (List.ofFn v)))⟩

/-! ### Degenerate modulus `m = 0` and full Theorem 1.2 -/

/-- Translating `MOD_0` gates to unbounded `OR` gates embeds `AC⁰[0]` into `AC⁰[2]` without
changing circuit size or depth. -/
private def modZeroToExt : Unbounded.extSignature.Hom Unbounded.extSignature where
  toFun
    | .ac op => .ac op
    | .gate k => .ac (.or k)
  arity_eq
    | .ac _ => rfl
    | .gate _ => rfl

private instance preserves_modZeroToExt :
    modZeroToExt.Preserves (Unbounded.extInterpretation (modGate 0))
      (Unbounded.extInterpretation (modGate 2)) where
  interpret_eq
    | .ac _, _ => rfl
    | .gate k, x => (modGate_zero k x).symm

/-- **Exponential size-depth tradeoff for `E ^ NP` against `AC⁰[m]`** ([Williams2014],
Theorem 1.2, Section 5): for every constant depth `d` and modulus `m`, there exist `ε > 0` and a
language `L ∈ E ^ NP` such that infinitely often in `n`, every depth-`≤ d` `AC⁰[m]` circuit
computing `L.slice n` has size strictly greater than `2 ^ (n ^ ε)`.

The modulus `m` is unrestricted: `m ≥ 2` is [Williams2014], Theorem 1.2, while `m = 0`
(`MOD_0 = OR`) and `m = 1` (`MOD_1 = false`) give the same tradeoff for `AC⁰`. -/
theorem exists_mem_ENP_exp_size_depth_lower_bound (d m : ℕ) :
    ∃ (ε : ℝ) (L : Language Bool), 0 < ε ∧ (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ n : ℕ in atTop, ∀ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) →
        C.depth ≤ d → (2 : ℝ) ^ ((n : ℝ) ^ ε) < (C.size : ℝ) := by
  rcases m with _ | m
  · obtain ⟨ε, L, hε, hL, hfreq⟩ :=
      exists_mem_ENP_exp_size_depth_lower_bound_of_pos d (m := 2) (by decide)
    refine ⟨ε, L, hε, hL, hfreq.mono fun n hn C hCc hCd => ?_⟩
    have h := hn (C.mapOp modZeroToExt) hCc.mapOp (by simpa using hCd)
    simpa using h
  · exact exists_mem_ENP_exp_size_depth_lower_bound_of_pos d (Nat.succ_pos m)

/-! ### Non-vacuity check in the intended regime (`d = 3`, `m = 6`) -/

private example :
    ∃ (ε : ℝ) (L : Language Bool), 0 < ε ∧ (L : Set (List Bool)) ∈ ENP encBits ∧
      ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ ∀ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate 6)) (single (L.slice n)) →
        C.depth ≤ 3 → (2 : ℝ) < (C.size : ℝ) := by
  obtain ⟨ε, L, hε, hL, hfreq⟩ := exists_mem_ENP_exp_size_depth_lower_bound 3 6
  refine ⟨ε, L, hε, hL, (hfreq.and_eventually (eventually_ge_atTop 2)).mono fun n ⟨hn, hn2⟩ =>
    ⟨by omega, fun C hCc hCd => ?_⟩⟩
  have h1 : (1 : ℝ) < (n : ℝ) ^ ε :=
    Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n) hε
  have h2 : (2 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
  exact h2.trans (hn C hCc hCd)

end Cslib.Circuits.Boolean.SymAnd
