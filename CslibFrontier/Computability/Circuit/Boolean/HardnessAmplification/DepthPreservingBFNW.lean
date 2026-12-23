/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Predicates
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Complexity.Classes.EXP
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DepthPreservingBFNW.Internal.Reconstruction
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Depth-preserving BFNW hardness-to-`CAPP` transfers and deterministic `CAPP` predicates

This module re-exports the canonical zero-advice infinitely-often subexponential deterministic
Circuit Acceptance Probability Problem (`CAPP`) predicates on native multi-tape Turing machines
(`Cslib.Complexity.HasIOSubexpDetCAPPAt`, `HasIOSubexpDetCAPPForPPoly`,
`HasIOSubexpDetCAPPForNC`, `HasIOSubexpDetCAPPForTC0`) and proves **depth-preserving zero-advice
Babai–Fortnow–Nisan–Wigderson (BFNW) hardness-to-`CAPP` transfers** for `P/poly`, `TC⁰`, and `NCᵏ`
(`k ≥ 1`):

* `Cslib.Complexity.hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`:
  `EXP ⊄ P/poly → HasIOSubexpDetCAPPForPPoly`.
* `Cslib.Complexity.hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0`:
  `EXP ⊄ TC⁰ → HasIOSubexpDetCAPPForTC0`.
* `Cslib.Complexity.hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC`:
  `EXP ⊄ NCᵏ → HasIOSubexpDetCAPPForNC k` (`k ≥ 1`).

## Depth-preserving worst-case-to-average-case reconstruction

Given a hard slice `f : BooleanFunction K` of a language `L ∈ EXP \ 𝒞` (`𝒞 ∈ {PPoly, TC0, NC k}`),
we form the low-degree extension `Q = truthTableExtension h f_pad` of total degree `D = O(K²)` over
`BinaryField w` (`w = ⌈log₂(D + 2)⌉`), the Hadamard inner product `g₀(x, s) = equivBits (Q x) ⬝ s`,
and the `t`-fold XOR `g = xorPower g₀ t` (`t = 12 w (D + 1) (⌊log₂(24 m)⌋ + 2)`). If a circuit `C`
on `m` inputs distinguishes `NisanWigderson.generator (Design.greedy ℓ n_g a m _) g` from uniform
by more than `1 / 12`, four depth-preserving stages reconstruct `f` exactly:

1. **Nisan–Wigderson hybrid (`C ↦ C₃`)**: each of the `< m` overlap functions on `≤ a = O(log m)`
   bits is synthesized as a depth-3 DNF in `TC⁰`, or simulated in De Morgan depth `O(log m)` via
   `ThresholdNC1`.
2. **Abstract hard-core boosting & Yao XOR (`C₃ ↦ C₂`)**: an abstract predicate-parametric form of
   Impagliazzo's hard-core lemma yields a majority of `< T = poly(m, K)` single-block-restricted,
   optionally negated copies of `C₃` agreeing with `g₀` on `> 1 - 1 / (12 w (D + 1))` of inputs
   (adding depth `+ 4` in `TC⁰`, `O(log(m K))` in De Morgan via `thresholdDeMorganCircuit`).
3. **Hadamard self-correction (`C₂ ↦ C₁`)**: averaging over masks `s₀ : BitString w` yields a single
   mask with `C₁(x)_j = C₂(x, s₀) ⊕ C₂(x, s₀ ⊕ e_j)` agreeing with `Q` on `≥ 1 - 1 / (6 (D + 1))`
   of `F^u` (adding depth `+ 4` in both bases).
4. **Characteristic-2 Lagrange interpolation & Adleman majority (`C₁ ↦ C_f`)**: over `BinaryField w`
   (`CharP = 2`), shifting by `ν_j • v_i` is constant bitwise XOR (`depth ≤ 1`), and bit `0` of
   `∑_j λ_j * C₁(x + ν_j • v_i)` is a fixed `𝔽₂`-parity of `≤ (D + 1) w` output bits (`TC⁰` depth
   `≤ 6` via `Threshold.parityCircuit`; De Morgan depth `O(log(D w))` via De Morgan simulation of
   `Threshold.parityCircuit`). A single `strictMajority` over `4 K + 3` directions fixes every input
   in `BitString K`.

Setting `m(K) = (K + 2) ^ (r * (max c_E 13 + 1))` evaluates the seed average deterministically with
zero advice in time `O(2 ^ Nat.nthRoot r m)` on native `MultiTapeTM` for all sufficiently large
arities (`∀ᶠ m in atTop`), while achieving `±1/12` accuracy at infinitely many arities
(`∃ᶠ m in atTop`). In the class predicates `HasIOSubexpDetCAPPForPPoly`, `HasIOSubexpDetCAPPForNC`,
and `HasIOSubexpDetCAPPForTC0`, both the estimator and the infinite set of accurate arities may
depend on the class parameters (`d`, and `c_d` or `Δ`) and root `r`.

## Main definitions

* `Cslib.Complexity.HasIOSubexpDetCAPPAt`: general basis-parametric zero-advice infinitely-often
  subexponential deterministic `±1/12`-`CAPP` predicate.
* `Cslib.Complexity.HasIOSubexpDetCAPPForPPoly`, `Cslib.Complexity.HasIOSubexpDetCAPPForNC`,
  `Cslib.Complexity.HasIOSubexpDetCAPPForTC0`: specializations to `P/poly`, `NCᵏ`, and
  polynomial-fan-in `TC⁰`.

## Main results

* `Cslib.Complexity.hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly`,
  `Cslib.Complexity.hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0`,
  `Cslib.Complexity.hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC`: depth-preserving BFNW transfers.

## References

* [L. Babai, L. Fortnow, N. Nisan, A. Wigderson, *BPP has subexponential time simulations unless
  EXPTIME has publishable proofs*][BabaiFortnowNisanWigderson1993]
* [R. Impagliazzo, *Hard-core distributions for somewhat hard problems*][Impagliazzo1995]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [N. Nisan, A. Wigderson, *Hardness vs randomness*][NisanWigderson1994]
* [R. R. Williams, *Natural proofs versus derandomization*][Williams2016]
* [A. C. Yao, *Theory and applications of trapdoor functions*][Yao1982]
-/

public section

open Turing Turing.MultiTapeTM

namespace Cslib.Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Complexity.DepthPreservingBFNW.Internal

/-- **Depth-preserving BFNW for `TC⁰`**: if `EXP ⊄ TC⁰`, then polynomial-fan-in `TC⁰` circuits
admit zero-advice deterministic `±1/12`-`CAPP` running in time `O(2 ^ Nat.nthRoot r m)` on all
sufficiently large arities (`∀ᶠ m in atTop`) and succeeding at infinitely many arities
(`∃ᶠ m in atTop`), with estimator and accurate-arity set allowed to depend on `d`, `Δ`, and `r`. -/
theorem hasIOSubexpDetCAPP_TC0_of_not_EXP_subset_TC0
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ TC0)) :
    HasIOSubexpDetCAPPForTC0 := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notTC0⟩ := h
  intro d Δ
  refine exists_tc0_det_capp_at_of_not_recon (fun _ _ hc => hc.1) (fun _ _ hc => hc.2.2) hL_EXP
    fun E K₀ S_tc0 _ hS_poly hrecon => hL_notTC0 (ConstDepth.mem_iff.2
      ⟨max (Δ + 21) 3, S_tc0, hS_poly, fun K => ?_⟩)
  by_cases hK : K₀ ≤ K
  · obtain ⟨c, Cf, ⟨_, hc_dep, _⟩, hCf_c, hCf_d, hCf_s⟩ := (hrecon K).1 hK
    exact ⟨Cf, hCf_c, (by omega : Cf.depth ≤ Δ + 21).trans (le_max_left _ _), hCf_s⟩
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ := (hrecon K).2 (by omega)
    exact ⟨Cf, hCf_c, hCf_d.trans (le_max_right _ _), hCf_s⟩

/-- **Depth-preserving BFNW for `NCᵏ` (`k ≥ 1`)**: if `EXP ⊄ NCᵏ`, then `NCᵏ` circuits admit
zero-advice deterministic `±1/12`-`CAPP` running in time `O(2 ^ Nat.nthRoot r m)` on all
sufficiently large arities (`∀ᶠ m in atTop`) and succeeding at infinitely many arities
(`∃ᶠ m in atTop`), with estimator and accurate-arity set allowed to depend on `d`, `c_d`, and
`r`. -/
theorem hasIOSubexpDetCAPP_NC_of_not_EXP_subset_NC {k : ℕ} (hk : 1 ≤ k)
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k)) :
    HasIOSubexpDetCAPPForNC k := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notNC⟩ := h
  intro d c_d
  refine exists_dm_det_capp_at_of_not_recon (fun _ _ hc => hc.1) hL_EXP
    fun E K₀ c_add e_m S_dm _ hS_poly hlm hrecon => ?_
  let c_tot := c_d * (e_m + 1) ^ k + c_add + (69 * K₀ + 75)
  refine hL_notNC ⟨c_tot, S_dm, hS_poly, fun K => ?_⟩
  have hlogK_pow : Nat.log 2 K + 1 ≤ (Nat.log 2 K + 1) ^ k :=
    Nat.le_self_pow (by omega : k ≠ 0) _
  by_cases hK : K₀ ≤ K
  · obtain ⟨c, Cf, ⟨_, hc_dep⟩, hCf_c, hCf_d, hCf_s⟩ := (hrecon K).1 hK
    have hlm_pow : (Nat.log 2 ((K + 2) ^ E) + 1) ^ k ≤ (e_m + 1) ^ k * (Nat.log 2 K + 1) ^ k :=
      (Nat.pow_le_pow_left (hlm K) k).trans_eq (Nat.mul_pow _ _ k)
    have hc_d_le : c.depth ≤ c_d * (e_m + 1) ^ k * (Nat.log 2 K + 1) ^ k :=
      hc_dep.trans ((Nat.mul_le_mul_left c_d hlm_pow).trans_eq (Nat.mul_assoc _ _ _).symm)
    have hadd_le : c_add * (Nat.log 2 K + 1) ≤ c_add * (Nat.log 2 K + 1) ^ k :=
      Nat.mul_le_mul_left c_add hlogK_pow
    have hct : c_d * (e_m + 1) ^ k * (Nat.log 2 K + 1) ^ k + c_add * (Nat.log 2 K + 1) ^ k ≤
        c_tot * (Nat.log 2 K + 1) ^ k :=
      (Nat.add_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    exact ⟨Cf, hCf_c, ((hCf_d.trans (Nat.add_le_add hc_d_le hadd_le)).trans hct).trans
      (Nat.le_add_right _ _), hCf_s⟩
  · obtain ⟨Cf, hCf_c, hCf_d, hCf_s⟩ := (hrecon K).2 (by omega)
    exact ⟨Cf, hCf_c, (hCf_d.trans (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _), hCf_s⟩

/-- **Zero-advice BFNW for `P/poly`**: if `EXP ⊄ P/poly`, then polynomial-size De Morgan circuits
admit zero-advice deterministic `±1/12`-`CAPP` running in time `O(2 ^ Nat.nthRoot r m)` on all
sufficiently large arities (`∀ᶠ m in atTop`) and succeeding at infinitely many arities
(`∃ᶠ m in atTop`), with estimator and accurate-arity set allowed to depend on `d` and `r`. -/
theorem hasIOSubexpDetCAPP_PPoly_of_not_EXP_subset_PPoly
    (h : ¬ (∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ PPoly)) :
    HasIOSubexpDetCAPPForPPoly := by
  push Not at h
  obtain ⟨L, hL_EXP, hL_notP⟩ := h
  intro d
  refine exists_dm_det_capp_at_of_not_recon (fun _ _ hc => hc) hL_EXP
    fun E K₀ _ _ S_dm _ hS_poly _ hrecon => hL_notP (mem_PPoly.2 (hS_poly.mono_of_le fun K => ?_))
  by_cases hK : K₀ ≤ K
  · obtain ⟨_, Cf, _, hCf_c, _, hCf_s⟩ := (hrecon K).1 hK
    exact (complexity_le_of_computes Cf hCf_c).trans hCf_s
  · obtain ⟨Cf, hCf_c, _, hCf_s⟩ := (hrecon K).2 (by omega)
    exact (complexity_le_of_computes Cf hCf_c).trans hCf_s

/-! ### Positive and negative runtime-scoping witnesses -/

/-- Positive and negative witnesses for the lifted almost-everywhere runtime bound in
`HasIOSubexpDetCAPPAt`: (1) the constant-`0` estimator satisfies `HasIOSubexpDetCAPPAt` globally
with `T := 0` on the non-vacuous class of unsatisfiable De Morgan circuits (witnessed at every
arity `m` by `Circuit.oneGate (.const false) Fin.elim0`); (2) a time function exceeding
`2 ^ Nat.nthRoot 2 m` on all odd arities (`2 ^ (m + 1)` on odd `m`, `0` on even `m`) fails the
lifted `∀ᶠ m in atTop` runtime bound on `c.size ≤ 1` for every constant `C₀`. -/
private example :
    (∀ m, ∃ c : Circuit Boolean.signature m 1, c.satCount Boolean.interpretation = 0) ∧
    HasIOSubexpDetCAPPAt Boolean.interpretation Boolean.encOp
      (fun _ c => c.satCount Boolean.interpretation = 0) ∧
    ∀ C₀ : ℕ, ¬ (∀ᶠ m : ℕ in Filter.atTop, ∀ c : Circuit Boolean.signature m 1, c.size ≤ 1 →
      (if m % 2 = 1 then 2 ^ (m + 1) else 0) ≤ C₀ * 2 ^ Nat.nthRoot 2 m + C₀) := by
  have hfalse (m : ℕ) :
      let c : Circuit Boolean.signature m 1 :=
        Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0
      c.size ≤ 1 ∧ c.satCount Boolean.interpretation = 0 := by
    refine ⟨le_rfl, ?_⟩
    rw [Circuit.satCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    simp [Circuit.eval_oneGate, Boolean.interpretation]
  refine ⟨fun m => ⟨_, (hfalse m).2⟩, fun r _ => ?_, fun C₀ h => ?_⟩
  · obtain ⟨c, hc⟩ := computableInTimeAndSpace_of_const
      (encIn := Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1)
      (encOut := encRat) (0 : ℚ)
    let K := max c (encRat (0 : ℚ)).length
    have hO : ComputableInOWithOutput (fun _ : Σ n, Circuit Boolean.signature n 1 => (0 : ℚ))
        (Circuit.encCircuit (σ := Boolean.signature) Boolean.encOp 1) encRat
        (fun _ => 0) (fun _ => 0) :=
      ⟨K, hc.mono (fun _ => by dsimp only [K]; omega) (fun _ => Nat.zero_le _),
        fun _ => by dsimp only [K]; omega⟩
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, 0, hO,
      Filter.Eventually.of_forall fun _ _ _ => Nat.zero_le _,
      (Filter.eventually_ge_atTop 0).frequently.mono fun m _ c hsat => ?_⟩
    rw [hsat, Nat.cast_zero, zero_div, sub_zero, abs_zero]
    norm_num
  · rw [Filter.eventually_atTop] at h
    obtain ⟨M₀, hM₀⟩ := h
    set k := max (C₀ + 4) M₀
    set m := 2 * k ^ 2 + 1
    have hk4 : 4 ≤ k := by omega
    have hm_ge : M₀ ≤ m := by
      have hM0k : M₀ ≤ k := le_max_right _ _
      dsimp only [m]
      nlinarith
    have hm_odd : m % 2 = 1 := by omega
    have hbd := hM₀ m hm_ge (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0)
      (hfalse m).1
    simp only [hm_odd, ↓reduceIte] at hbd
    have hnr_le : Nat.nthRoot 2 m ≤ 2 * k := by
      by_contra! hgt
      have hsq : (2 * k + 1) ^ 2 ≤ m := (Nat.le_nthRoot_iff (by decide)).1 hgt
      dsimp only [m] at hsq
      nlinarith
    have hpow_le : 2 ^ Nat.nthRoot 2 m ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right Nat.two_pos hnr_le
    have hC0_le : C₀ + 1 ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      omega
    have hupper : C₀ * 2 ^ Nat.nthRoot 2 m + C₀ ≤ 2 ^ (3 * k) := by
      have hC0_le2 : C₀ ≤ 2 ^ (2 * k) :=
        le_trans (by omega) (hC0_le.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      have h1 : C₀ * 2 ^ Nat.nthRoot 2 m + C₀ ≤ (C₀ + 1) * 2 ^ (2 * k) := by
        have hmul := Nat.mul_le_mul_left C₀ hpow_le
        linarith
      have h2 : (C₀ + 1) * 2 ^ (2 * k) ≤ 2 ^ k * 2 ^ (2 * k) :=
        Nat.mul_le_mul_right _ hC0_le
      have h3 : 2 ^ k * 2 ^ (2 * k) = 2 ^ (3 * k) := by
        rw [← pow_add, show k + 2 * k = 3 * k by omega]
      omega
    have hlt : 2 ^ (3 * k) < 2 ^ (m + 1) :=
      Nat.pow_lt_pow_right Nat.one_lt_two (by dsimp only [m]; nlinarith)
    omega

end Cslib.Complexity
