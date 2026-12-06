/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.Braverman.Fooling
public import CslibFrontier.Computability.MCSP.Basic
import CslibFrontier.Computability.Circuit.Boolean.BinaryField
import CslibFrontier.Computability.Circuit.Boolean.FanInTwo
import CslibFrontier.Computability.MCSP.Shannon
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional `AC⁰` lower bounds for `GapMCSP` and `MCSP`

This module proves that the Minimum Circuit Size Problem (`Cslib.MCSP`) and its promise gap version
`Cslib.GapMCSP` cannot be decided—or even separated from the Shannon random-function threshold
`2 ^ n / (5 * n)`—by constant-depth polynomial-size (`AC⁰`) or constant-depth quasipolynomial-size
circuits, for any superpolynomial yes-threshold `s₁(n) = n ^ ω(1)`.

The lower bound `MCSP ∉ AC⁰` was first established by Allender, Buhrman, Koucký, van Melkebeek,
and Ronneburger [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (in the context of
resource-bounded Kolmogorov complexity and circuit minimization). Here we formalize the direct
pseudorandomness proof via Braverman's theorem [Braverman2010]:

1. **Fan-in deduplication for Braverman's theorem**
   (`Cslib.Circuits.Boolean.Braverman.fools_unbounded_of_isKWiseIndependent`): applying
   `Cslib.Circuits.Boolean.Unbounded.dedup` bounds every gate's fan-in by `N + C.size` without
   changing the function computed or increasing size or depth, removing the explicit `FanInAtMost`
   premise from `Cslib.Circuits.Boolean.Braverman.fools_of_isKWiseIndependent`.
2. **`k`-wise independent low-complexity truth tables**
   (`Cslib.MCSP.exists_isKWiseIndependent_lowComplexity`): evaluating degree-`< k` polynomials
   over `Cslib.BinaryField n` (`Cslib.Probability.polynomialHash`) and projecting bit `0` yields a
   `k`-wise independent distribution on `BitString (2 ^ n)` every truth table in whose support has
   De Morgan circuit complexity at most `n + k * (13 * n ^ 2 + 8 * n)`
   (`Cslib.Circuits.Boolean.exists_binaryFieldPolynomial_circuit`).
3. **Finite threshold bound and asymptotic `AC⁰` / quasipolynomial-size impossibility**
   (`Cslib.MCSP.yesThreshold_lt_of_separates_gapMCSP`,
   `Cslib.MCSP.not_exists_quasipoly_constDepth_separates_gapMCSP`,
   `Cslib.MCSP.gapMCSP_yesSet_notMem_AC0`,
   `Cslib.MCSP.mcsp_shannonThreshold_notMem_AC0`): any depth-`d`, size-`≤ 2 ^ q` circuit separating
   `GapMCSP.yesSet s₁` from `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))` accepts with probability `1`
   on the `k`-wise independent distribution whenever `n + k * (13 * n ^ 2 + 8 * n) ≤ s₁ n`, yet
   accepts at most a `2 ^ (2 ^ n / 4) / 2 ^ (2 ^ n) ≤ 1 / 4` fraction of uniform truth tables
   (`Cslib.MCSP.ncard_setOf_mem_le`), contradicting Braverman's `2 ^ (-(q + n + 2)) ≤ 1 / 4`
   fooling error.

## Main results

* `Cslib.Circuits.Boolean.Braverman.fools_unbounded_of_isKWiseIndependent`: Braverman's theorem for
  arbitrary `Unbounded.signature` circuits without an explicit `FanInAtMost` hypothesis.
* `Cslib.MCSP.exists_isKWiseIndependent_lowComplexity`: `k`-wise independent truth-table
  distribution supported on functions of De Morgan circuit size `≤ n + k * (13 * n ^ 2 + 8 * n)`.
* `Cslib.MCSP.yesThreshold_lt_of_separates_gapMCSP`: quantitative finite lower bound on any
  constant-depth circuit separating `GapMCSP[s₁, 2 ^ n / (5 * n)]`.
* `Cslib.MCSP.not_exists_quasipoly_constDepth_separates_gapMCSP`: no constant-depth eventually
  quasipolynomial-size circuit family eventually separates `GapMCSP[s₁, 2 ^ n / (5 * n)]` for
  superpolynomial `s₁` eventually bounded by `2 ^ n / (5 * n)`.
* `Cslib.MCSP.gapMCSP_yesSet_notMem_AC0`: `GapMCSP.yesSet s ∉ AC⁰` for any superpolynomial `s`
  eventually bounded by `2 ^ n / (5 * n)`.
* `Cslib.MCSP.mcsp_shannonThreshold_notMem_AC0`: `GapMCSP.yesSet (fun n => 2 ^ n / (5 * n)) ∉ AC⁰`.

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from Random
  Strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
* [M. Braverman, *Polylogarithmic independence fools `AC⁰` circuits*][Braverman2010]
-/

public section

namespace Cslib.Circuits.Boolean.Braverman

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

/-- **Braverman's theorem without an explicit fan-in bound**
[Braverman, Main Theorem][Braverman2010]: deduplicating repeated input wires (`Unbounded.dedup`)
bounds every gate's fan-in by `N + C.size < 2 ^ q` while preserving semantics, size, and depth. -/
theorem fools_unbounded_of_isKWiseIndependent {N d q k : ℕ} {X : PMF (BitString N)}
    (hq : 1 ≤ q) (C : Circuit Unbounded.signature N 1)
    (hN : N + C.size < 2 ^ q) (hd : C.depth ≤ d)
    (hk : (64 * q) ^ ((2 * d + 3) * (d + 7) + 1) ≤ k)
    (hX : BitString.IsKWiseIndependent k X) :
    BitString.Fools X (1 / 2 ^ q) fun x => bitVal ℝ (C.eval Unbounded.interpretation x 0) := by
  have hfan : (Unbounded.dedup C).FanInAtMost (2 ^ q - 1) :=
    Program.fanInAtMost_iff.2 fun i =>
      (Unbounded.arity_lines_dedup_le C i).trans (by omega)
  have hsize : (Unbounded.dedup C).size ≤ 2 ^ q := by
    rw [Unbounded.size_dedup]
    omega
  have hfools := fools_of_isKWiseIndependent hq (Unbounded.dedup C) hfan hsize
    ((Unbounded.depth_dedup_le C).trans hd) hk hX
  simpa only [Unbounded.eval_dedup] using hfools

end Cslib.Circuits.Boolean.Braverman

namespace Cslib.MCSP

open Finset Filter
open Cslib Cslib.BitString Cslib.Probability Cslib.Circuits Cslib.Circuits.Boolean
open scoped BigOperators

/-! ### `k`-wise independent low-complexity truth-table distributions -/

/-- Additive projection reading coordinate `0` of `BinaryField.equivBits hn`. -/
private noncomputable def bitZeroHom {n : ℕ} (hn : n ≠ 0) : BinaryField n →+ Bool :=
  (Pi.evalAddMonoidHom (fun _ : Fin n => Bool) ⟨0, Nat.pos_of_ne_zero hn⟩).comp
    (BinaryField.equivBits hn).toAddMonoidHom

private theorem bitZeroHom_surjective {n : ℕ} (hn : n ≠ 0) :
    Function.Surjective (bitZeroHom hn) := fun b =>
  ⟨(BinaryField.equivBits hn).symm fun _ => b, by
    simp only [bitZeroHom, AddMonoidHom.coe_comp, Function.comp_apply,
      AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, Pi.evalAddMonoidHom_apply]⟩

/-- Truth-table hash family mapping a degree-`< k` polynomial over `BinaryField n` to bit `0` of
its evaluations indexed by `Fin (2 ^ n)`. -/
private noncomputable def polyHashBit {n : ℕ} (hn : n ≠ 0) (k : ℕ)
    (coeff : Fin k → BinaryField n) (i : Fin (2 ^ n)) : Bool :=
  bitZeroHom hn (Probability.polynomialHash coeff ((BinaryField.equivFin hn).symm i))

/-- **`k`-wise independent distribution supported on low-complexity truth tables**: evaluating
uniformly random degree-`< k` polynomials over `BinaryField n` and taking bit `0` yields a
`k`-wise independent distribution on `BitString (2 ^ n)` whose every outcome is the truth table of
a Boolean function of De Morgan circuit size at most `n + k * (13 * n ^ 2 + 8 * n)`. -/
theorem exists_isKWiseIndependent_lowComplexity {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    ∃ X : PMF (BitString (2 ^ n)),
      BitString.IsKWiseIndependent k X ∧
      ∀ T ∈ X.support,
        complexity Boolean.interpretation (single ((truthTable n).symm T)) ≤
          n + k * (13 * n ^ 2 + 8 * n) := by
  have hhash : IsKWiseIndependentHash k (polyHashBit hn k) :=
    ((isKWiseIndependentHash_polynomialHash (F := BinaryField n) k).comp
      (BinaryField.equivFin hn).symm.injective).comp_surjective_addMonoidHom
      (bitZeroHom hn) (bitZeroHom_surjective hn)
  refine ⟨(PMF.uniformOfFintype (Fin k → BinaryField n)).map (polyHashBit hn k),
    hhash.isKWiseIndependent_map, ?_⟩
  intro T hT
  obtain ⟨coeff, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hT
  obtain ⟨q, hq_comp, hq_size⟩ := exists_binaryFieldPolynomial_circuit hn coeff
  refine (complexity_le_of_computes
    (q.comapOutputs fun _ => ⟨0, Nat.pos_of_ne_zero hn⟩) ?_).trans hq_size
  rw [Circuit.computes_single_iff]
  intro x
  rw [Circuit.eval_comapOutputs, Function.comp_apply, hq_comp x, truthTable_symm_apply]
  change BinaryField.equivBits hn
      (Probability.polynomialHash coeff ((BinaryField.equivBits hn).symm x))
      ⟨0, Nat.pos_of_ne_zero hn⟩ =
    BinaryField.equivBits hn
      (Probability.polynomialHash coeff
        ((BinaryField.equivFin hn).symm (BitString.equivFin n x)))
      ⟨0, Nat.pos_of_ne_zero hn⟩
  have hsymm : (BinaryField.equivFin hn).symm (BitString.equivFin n x) =
      (BinaryField.equivBits hn).symm x := by
    simp [BinaryField.equivFin]
  rw [hsymm]

/-! ### Finite Braverman separation lower bound for `GapMCSP` -/

/-- **Finite `AC⁰` separation bound for `GapMCSP`**: any depth-`d`, size-`≤ 2 ^ q` unbounded fan-in
circuit on `2 ^ n` inputs (`n ≥ 16`) that accepts all truth tables of circuit size `≤ s₁ n` and
rejects all truth tables of circuit size `> 2 ^ n / (5 * n)` forces `s₁ n` strictly below
`n + (64 * (q + n + 2)) ^ ((2 * d + 3) * (d + 7) + 1) * (13 * n ^ 2 + 8 * n)`. -/
theorem yesThreshold_lt_of_separates_gapMCSP {n d q : ℕ} {s₁ : ℕ → ℕ}
    (hn : 16 ≤ n) {C : Circuit Unbounded.signature (2 ^ n) 1}
    (hsize : C.size ≤ 2 ^ q) (hd : C.depth ≤ d)
    (hyes : ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ GapMCSP.yesSet s₁ → C.eval Unbounded.interpretation T 0 = true)
    (hno : ∀ T : BitString (2 ^ n),
      List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
        C.eval Unbounded.interpretation T 0 = false) :
    s₁ n < n + (64 * (q + n + 2)) ^ ((2 * d + 3) * (d + 7) + 1) * (13 * n ^ 2 + 8 * n) := by
  by_contra hge
  push Not at hge
  set q' : ℕ := q + n + 2
  set k : ℕ := (64 * q') ^ ((2 * d + 3) * (d + 7) + 1)
  have hq'1 : 1 ≤ q' := by dsimp only [q']; omega
  have hN : 2 ^ n + C.size < 2 ^ q' := by
    have h1 : 2 ^ n ≤ 2 ^ (q + n) := Nat.pow_le_pow_right two_pos (by omega)
    have h2 : 2 ^ q ≤ 2 ^ (q + n) := Nat.pow_le_pow_right two_pos (by omega)
    have h3 : 2 ^ (q + n) + 2 ^ (q + n) < 2 ^ q' := by
      have hpos : 0 < 2 ^ (q + n) := Nat.two_pow_pos (q + n)
      have hmul : 2 ^ q' = 4 * 2 ^ (q + n) := by
        dsimp only [q']
        rw [pow_add]
        ring
      omega
    omega
  obtain ⟨X, hX_ind, hX_supp⟩ := exists_isKWiseIndependent_lowComplexity (by omega : n ≠ 0) k
  -- Every truth table in the support of `X` lies in `yesSet s₁`, so `C` accepts with prob. `1`.
  have hsumX : ∑ T : BitString (2 ^ n),
      (X T).toReal * bitVal ℝ (C.eval Unbounded.interpretation T 0) = 1 := by
    have hpt (T : BitString (2 ^ n)) :
        (X T).toReal * bitVal ℝ (C.eval Unbounded.interpretation T 0) = (X T).toReal := by
      by_cases hT : T ∈ X.support
      · have hcomp : complexity Boolean.interpretation (single ((truthTable n).symm T)) ≤ s₁ n :=
          (hX_supp T hT).trans hge
        have hmem : List.ofFn T ∈ GapMCSP.yesSet s₁ := GapMCSP.ofFn_mem_yesSet_iff.2 hcomp
        rw [hyes T hmem, bitVal_true, mul_one]
      · have h0 : X T = 0 := by simpa only [PMF.mem_support_iff, not_not] using hT
        rw [h0, ENNReal.toReal_zero, zero_mul]
    simp_rw [hpt]
    exact Probability.PMF.sum_toReal X
  -- By Shannon counting (`MCSP.ncard_setOf_mem_le`), `C` accepts at most `1 / 4` of uniform inputs.
  have hexpU : 𝔼 T : BitString (2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation T 0) ≤ 1 / 4 := by
    set S : Finset (BitString (2 ^ n)) :=
      univ.filter fun T => C.eval Unbounded.interpretation T 0 = true
    have hsub : (S : Set (BitString (2 ^ n))) ⊆
        {T : BitString (2 ^ n) | ⟨n, T, 2 ^ n / (5 * n)⟩ ∈ MCSP} := by
      intro T hT
      have hCT : C.eval Unbounded.interpretation T 0 = true := (Finset.mem_filter.1 hT).2
      by_contra hnot
      have hnoT : List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) :=
        GapMCSP.ofFn_mem_noSet_iff_notMem_MCSP.2 hnot
      exact Bool.false_ne_true ((hno T hnoT).symm.trans hCT)
    have hcard : S.card ≤ 2 ^ (2 ^ n / 4) := by
      calc S.card = (S : Set (BitString (2 ^ n))).ncard := (Set.ncard_coe_finset S).symm
        _ ≤ {T : BitString (2 ^ n) | ⟨n, T, 2 ^ n / (5 * n)⟩ ∈ MCSP}.ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ 2 ^ (2 ^ n / 4) := ncard_setOf_mem_le hn
    have h4card : 4 * S.card ≤ 2 ^ (2 ^ n) := by
      have h2n : 4 ≤ 2 ^ n :=
        (show 4 ≤ 2 ^ 16 by norm_num).trans (Nat.pow_le_pow_right two_pos hn)
      calc 4 * S.card ≤ 4 * 2 ^ (2 ^ n / 4) := Nat.mul_le_mul_left 4 hcard
        _ = 2 ^ (2 ^ n / 4 + 2) := by rw [pow_add]; ring
        _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right two_pos (by omega)
    have hsum_eq : ∑ T : BitString (2 ^ n), bitVal ℝ (C.eval Unbounded.interpretation T 0) =
        (S.card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      cases C.eval Unbounded.interpretation T 0 <;> simp [bitVal]
    rw [Fintype.expect_eq_sum_div_card, hsum_eq, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    rw [div_le_iff₀ hpos]
    cast_linarith only [h4card]
  -- Braverman's theorem bounds the gap between `1` and `≤ 1 / 4` by `1 / 2 ^ q' ≤ 1 / 4`.
  have hfools :=
    Braverman.fools_unbounded_of_isKWiseIndependent hq'1 C hN hd le_rfl hX_ind
  rw [BitString.Fools, hsumX] at hfools
  have h14 : (1 : ℝ) / (2 : ℝ) ^ q' ≤ 1 / 4 := by
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ q' := by
      have hN4 : 4 ≤ 2 ^ q' :=
        (show 4 ≤ 2 ^ 2 by norm_num).trans
          (Nat.pow_le_pow_right two_pos (by dsimp only [q']; omega))
      exact_mod_cast hN4
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have habs := (abs_le.1 hfools).2
  linarith

/-! ### Asymptotic `AC⁰` and quasipolynomial-size lower bounds -/

/-- Shared asymptotic contradiction: no eventually-valid family of depth-`d`, size-`≤ 2 ^ ((n+1)^c)`
circuits separates `GapMCSP[s₁, 2 ^ n / (5 * n)]` when `s₁` is superpolynomial. -/
private theorem not_forall_ge_separates_gapMCSP {s₁ : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s₁ n)
    {d c n₁ : ℕ}
    (hsep : ∀ n ≥ n₁, ∃ C : Circuit Unbounded.signature (2 ^ n) 1,
      C.depth ≤ d ∧ C.size ≤ 2 ^ ((n + 1) ^ c) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.yesSet s₁ → C.eval Unbounded.interpretation T 0 = true) ∧
      (∀ T : BitString (2 ^ n),
        List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
          C.eval Unbounded.interpretation T 0 = false)) :
    False := by
  let E : ℕ := (2 * d + 3) * (d + 7) + 1
  let c' : ℕ := max c 1
  let K : ℕ := 64 * (2 ^ c + 2)
  let M : ℕ := 1 + K ^ E * 21
  obtain ⟨n₀, hn₀⟩ := hsuper (c' * E + 3)
  let n : ℕ := max (max n₀ n₁) (max 16 M)
  have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
  have hn_n₁ : n₁ ≤ n := (le_max_right _ _).trans (le_max_left _ _)
  have hn_16 : 16 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn_M : M ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hCd, hCs, hyes, hno⟩ := hsep n hn_n₁
  have hlt := yesThreshold_lt_of_separates_gapMCSP hn_16 hCs hCd hyes hno
  have hge := hn₀ n hn_n₀
  have hq'_le : 64 * ((n + 1) ^ c + n + 2) ≤ K * n ^ c' := by
    have hpow1 : (n + 1) ^ c ≤ 2 ^ c * n ^ c' := by
      calc (n + 1) ^ c ≤ (2 * n) ^ c := Nat.pow_le_pow_left (by omega) c
        _ = 2 ^ c * n ^ c := Nat.mul_pow 2 n c
        _ ≤ 2 ^ c * n ^ c' :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left c 1))
    have hpow2 : n + 2 ≤ 2 * n ^ c' := by
      have hn_le : n ≤ n ^ c' := by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (le_max_right c 1)
      omega
    dsimp only [K]
    nlinarith
  have hpowE : (64 * ((n + 1) ^ c + n + 2)) ^ E ≤ K ^ E * n ^ (c' * E) := by
    calc (64 * ((n + 1) ^ c + n + 2)) ^ E
        ≤ (K * n ^ c') ^ E := Nat.pow_le_pow_left hq'_le E
      _ = K ^ E * (n ^ c') ^ E := Nat.mul_pow K (n ^ c') E
      _ = K ^ E * n ^ (c' * E) := by rw [← pow_mul]
  have hquad : 13 * n ^ 2 + 8 * n ≤ 21 * n ^ 2 := by nlinarith
  have hprod : (64 * ((n + 1) ^ c + n + 2)) ^ E * (13 * n ^ 2 + 8 * n) ≤
      K ^ E * 21 * n ^ (c' * E + 2) := by
    calc (64 * ((n + 1) ^ c + n + 2)) ^ E * (13 * n ^ 2 + 8 * n)
        ≤ (K ^ E * n ^ (c' * E)) * (21 * n ^ 2) := Nat.mul_le_mul hpowE hquad
      _ = K ^ E * 21 * (n ^ (c' * E) * n ^ 2) := by ring
      _ = K ^ E * 21 * n ^ (c' * E + 2) := by rw [← pow_add]
  have hn_le_pow : n ≤ n ^ (c' * E + 2) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) (by omega : 1 ≤ c' * E + 2)
  have hrhs_le : n + (64 * ((n + 1) ^ c + n + 2)) ^ E * (13 * n ^ 2 + 8 * n) ≤
      n ^ (c' * E + 3) := by
    calc n + (64 * ((n + 1) ^ c + n + 2)) ^ E * (13 * n ^ 2 + 8 * n)
        ≤ n ^ (c' * E + 2) + K ^ E * 21 * n ^ (c' * E + 2) := Nat.add_le_add hn_le_pow hprod
      _ = M * n ^ (c' * E + 2) := by dsimp only [M]; ring
      _ ≤ n * n ^ (c' * E + 2) := Nat.mul_le_mul_right _ hn_M
      _ = n ^ (c' * E + 3) := by rw [← pow_succ']
  exact not_lt_of_ge (hrhs_le.trans hge) hlt

/-- **Unconditional constant-depth quasipolynomial-size lower bound for `GapMCSP`**
(after [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006], via [Braverman2010]):
for every superpolynomial threshold `s₁` eventually at most `2 ^ n / (5 * n)`, no constant-depth
circuit family of eventually quasipolynomial size `2 ^ ((Nat.log2 (N + 1) + 1) ^ c)` eventually
separates `GapMCSP.yesSet s₁` from `GapMCSP.noSet (fun m => 2 ^ m / (5 * m))`. -/
theorem not_exists_quasipoly_constDepth_separates_gapMCSP {s₁ : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s₁ n)
    (hle : ∀ᶠ n in Filter.atTop, s₁ n ≤ 2 ^ n / (5 * n)) :
    ¬ ∃ (d c : ℕ) (C : ∀ N, Circuit Unbounded.signature N 1),
        (∀ᶠ N in Filter.atTop,
          (C N).depth ≤ d ∧ (C N).size ≤ 2 ^ ((Nat.log2 (N + 1) + 1) ^ c)) ∧
        (∀ᶠ n in Filter.atTop,
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.yesSet s₁ →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = true) ∧
          (∀ T : BitString (2 ^ n),
            List.ofFn T ∈ GapMCSP.noSet (fun m => 2 ^ m / (5 * m)) →
              (C (2 ^ n)).eval Unbounded.interpretation T 0 = false)) := by
  rintro ⟨d, c, C, hbound, hsep⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hbound
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hsep
  obtain ⟨n₂, _⟩ := eventually_atTop.1 hle
  refine not_forall_ge_separates_gapMCSP hsuper (d := d) (c := c)
    (n₁ := max (max n₁ n₂) (max N₀ 1)) fun n hn => ?_
  have hn₁' : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hN₀' : N₀ ≤ 2 ^ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans hn).trans Nat.lt_two_pow_self.le
  have hn1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hlog : Nat.log2 (2 ^ n + 1) ≤ n := by
    have hlt : 2 ^ n + 1 < 2 ^ (n + 1) := by
      have h2 : 2 ≤ 2 ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right two_pos hn1
      rw [pow_succ]
      omega
    have := (Nat.log2_lt (by omega : 2 ^ n + 1 ≠ 0)).2 hlt
    omega
  have hC := hN₀ (2 ^ n) hN₀'
  have hsize : (C (2 ^ n)).size ≤ 2 ^ ((n + 1) ^ c) :=
    hC.2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (by omega) c))
  exact ⟨C (2 ^ n), hC.1, hsize, (hn₁ n hn₁').1, (hn₁ n hn₁').2⟩

/-- **Unconditional `GapMCSP ∉ AC⁰`**
(after [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006], via [Braverman2010]):
for every superpolynomial threshold `s` eventually at most `2 ^ n / (5 * n)`, the truth-table
language `GapMCSP.yesSet s` is not in `AC⁰`. -/
theorem gapMCSP_yesSet_notMem_AC0 {s : ℕ → ℕ}
    (hsuper : ∀ a : ℕ, ∃ n₀, ∀ n ≥ n₀, n ^ a ≤ s n)
    (hle : ∀ᶠ n in Filter.atTop, s n ≤ 2 ^ n / (5 * n)) :
    GapMCSP.yesSet s ∉ Circuits.Boolean.AC0 := by
  intro hAC0
  obtain ⟨d, size, hsize, hC⟩ := ConstDepth.mem_iff.1 hAC0
  obtain ⟨C₀, d₀, hsz⟩ := polynomiallyBounded_iff_le.1 hsize
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hle
  refine not_forall_ge_separates_gapMCSP hsuper (d := d) (c := C₀ + d₀ + 1) (n₁ := max n₁ 1)
    fun n hn => ?_
  have hn_n₁ : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn_1 : 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨C, hCcomp, hCd, hCs⟩ := hC (2 ^ n)
  have hC_size : C.size ≤ 2 ^ ((n + 1) ^ (C₀ + d₀ + 1)) := by
    have h2n1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hstep1 : C.size ≤ 2 ^ (C₀ + d₀ * (n + 1)) := by
      calc C.size ≤ size (2 ^ n) := hCs
        _ ≤ C₀ * (2 ^ n + 1) ^ d₀ := hsz (2 ^ n)
        _ ≤ 2 ^ C₀ * (2 ^ (n + 1)) ^ d₀ :=
            Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left h2n1 d₀)
        _ = 2 ^ (C₀ + d₀ * (n + 1)) := by rw [← pow_mul, ← pow_add, mul_comm (n + 1) d₀]
    have hexp : C₀ + d₀ * (n + 1) ≤ (n + 1) ^ (C₀ + d₀ + 1) := by
      have h1 : C₀ + d₀ * (n + 1) ≤ (C₀ + d₀) * (n + 1) := by nlinarith
      have h2 : C₀ + d₀ ≤ (n + 1) ^ (C₀ + d₀) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n + 1) _)
      calc C₀ + d₀ * (n + 1) ≤ (C₀ + d₀) * (n + 1) := h1
        _ ≤ (n + 1) ^ (C₀ + d₀) * (n + 1) := Nat.mul_le_mul_right _ h2
        _ = (n + 1) ^ (C₀ + d₀ + 1) := (pow_succ (n + 1) (C₀ + d₀)).symm
    exact hstep1.trans (Nat.pow_le_pow_right two_pos hexp)
  have hCe (T : BitString (2 ^ n)) :
      C.eval Unbounded.interpretation T 0 = (GapMCSP.yesSet s).slice (2 ^ n) T :=
    (Circuit.computes_single_iff.1 hCcomp) T
  refine ⟨C, hCd, hC_size, fun T hT => ?_, fun T hT => ?_⟩
  · rw [hCe T, Language.slice_eq_true_iff]
    exact hT
  · rw [hCe T, Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff, GapMCSP.ofFn_mem_yesSet_iff]
    have hgt := GapMCSP.ofFn_mem_noSet_iff.1 hT
    have hsle := hn₁ n hn_n₁
    omega

/-- **Unconditional `MCSP[2 ^ n / (5 * n)] ∉ AC⁰`**
[AllenderBuhrmanKouckyVanMelkebeekRonneburger2006] (proved via [Braverman2010]):
the truth-table language of Boolean functions computable by De Morgan circuits of size at most
`2 ^ n / (5 * n)` does not belong to `AC⁰`. -/
theorem mcsp_shannonThreshold_notMem_AC0 :
    GapMCSP.yesSet (fun n => 2 ^ n / (5 * n)) ∉ Circuits.Boolean.AC0 := by
  refine gapMCSP_yesSet_notMem_AC0 ?_ (Eventually.of_forall fun _ => le_rfl)
  intro a
  have hpoly : PolynomiallyBounded (fun n => 5 * n ^ (a + 1)) := by fun_prop
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hpoly.eventually_lt_two_pow.and (eventually_ge_atTop 1))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨hlt, hn1⟩ := hn₀ n hn
  refine (Nat.le_div_iff_mul_le (by omega : 0 < 5 * n)).2 ?_
  have hmul : n ^ a * (5 * n) = 5 * n ^ (a + 1) := by rw [pow_succ]; ring
  omega

end Cslib.MCSP
