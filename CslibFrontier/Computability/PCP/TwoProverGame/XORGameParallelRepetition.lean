/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.SDPBasic
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.SDPDuality
public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.XORComposition
import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.SumRing

/-!
# Perfect parallel repetition for entangled XOR games (CSUU)

This module and its submodules (`SDPBasic`, `SDPDuality`, `XORComposition`) formalize both
Theorem 1 and Theorem 2 of [Cleve, Slofstra, Unger, Upadhyay][CleveSlofstraUngerUpadhyay2008]; this
umbrella re-exports the submodules and provides CSUU Theorem 2 together with the `CHSH`
classical-vs.-entangled parallel-repetition separation:

* **CSUU Theorem 1 (XOR composition):** the entangled bias `β*(G) := 2 · (ω*(G) - τ(G))`
  multiplies **exactly** under binary XOR composition (`G₁ ⊕ G₂`) and `k`-fold XOR composition
  (`G^{⊕k}`), in contrast to classical XOR composition.
* **CSUU Theorem 2 (conjunctive parallel repetition):** for every finite strict XOR game `G` and
  `k : ℕ`, the entangled value of the canonical conjunctive `k`-fold parallel repetition `G.pow k`
  multiplies **exactly**, `(G.pow k).quantumValue = G.quantumValue ^ k`.

## Proof structure (SDP duality + Kronecker dual composition + Fourier AND expansion)

1. **SDP primal and dual for bipartite correlation optimization (`bilinearOpt`, `sdpPrimalObj`,
   `sdpDualFeasible`):**
   For any real matrix `W : Matrix X Y ℝ` on nonempty finite `X, Y`, the maximum
   `β*(W) := sup_{‖u_x‖ = 1, ‖v_y‖ = 1} ∑_{x,y} W(x, y) ⟪u_x, v_y⟫` is bounded above by every
   dual certificate `(a : X → ℝ, b : Y → ℝ)` satisfying
   `[[Diag(a), -W], [-Wᵀ, Diag(b)]] ≽ 0`, via `(∑ a + ∑ b) / 2` (`sdpPrimalObj_le_sdpDual`).
2. **SDP strong duality via Hahn–Banach separation (`exists_sdpDual_lt_of_gt`,
   `exists_sdpDual_eq_bilinearOpt`):**
   Separating the compact convex image of the trace-1 positive semidefinite cone under
   `Z ↦ (diag Z, ∑ W_{xy} Z_{xy})` from `(n⁻¹ 1, t / n)` (`t > β*(W)`) via
   `geometric_hahn_banach_closed_point` gives dual variables achieving `< t` and attains the dual
   infimum `β*(W)`.
3. **AM–GM dual balancing and Kronecker dual composition (`exists_balanced_sdpDual`,
   `sdpDualFeasible.kronecker`, `bilinearOpt_kronecker`):**
   Rescaling `(a, b) ↦ (c a, c⁻¹ b)` balances `∑ a = ∑ b ≤ √((∑ a)(∑ b)) ≤ t`, and the
   antidiagonal-cancelling PSD matrix `(1/2) (P₁⁺ ⊗ₖ P₂⁻ + P₁⁻ ⊗ₖ P₂⁺)` submatrix proves
   `β*(W₁ ⊗ₖ W₂) = β*(W₁) · β*(W₂)`.
4. **CSUU Theorem 1 (`xorProd`, `xorPow`, `xorParityPow`):**
   Since `(G₁.xorProd G₂).xorWeightMatrix = G₁.xorWeightMatrix ⊗ₖ G₂.xorWeightMatrix`, we deduce
   `xorBias (G₁.xorProd G₂) = xorBias G₁ * xorBias G₂`,
   `xorBias (G.xorPow k) = xorBias G ^ k`, explicit `quantumValue` formulas, and equality of the
   entangled value with the `k`-bit answer parity game `xorParityPow G k`.
5. **CSUU Theorem 2 (`quantumValue_pow_of_isStrictXORGame`):**
   Expanding the `k`-fold conjunctive acceptance indicator of `G.pow k` over subsets
   `M ⊆ Fin k`, fixing questions outside `M`, and mapping answers by `Cslib.parityOn M` reduces
   each `M`-term to an instance of `G.xorPow M.card` bounded by `G.xorBias ^ M.card` via Theorem 1.
   Summing over all `M` gives `(G.pow k).quantumValue ≤ ((1 + G.xorBias) / 2)^k = ω*(G)^k`,
   matching the independent-play lower bound `pow_quantumValue_le_quantumValue_pow`.

## Main results

* `Cslib.PCP.TwoProverGame.bilinearOpt_kronecker`: exact multiplicativity of the XOR SDP value
  under Kronecker product.
* `Cslib.PCP.TwoProverGame.xorBias_xorProd`: CSUU Theorem 1 for two games,
  `xorBias (G₁.xorProd G₂) = xorBias G₁ * xorBias G₂`.
* `Cslib.PCP.TwoProverGame.xorBias_xorPow`: CSUU Theorem 1 for `k`-fold XOR composition,
  `xorBias (G.xorPow k) = xorBias G ^ k`.
* `Cslib.PCP.TwoProverGame.quantumValue_xorPow`:
  `ω*(G^{⊕k}) = (1 + (2 · ω*(G) - 1)^k) / 2`.
* `Cslib.PCP.TwoProverGame.quantumValue_xorParityPow`: the `(Fin k → Bool)`-answer XOR
  composition has the same entangled value as `G.xorPow k`.
* `Cslib.PCP.TwoProverGame.quantumValue_pow_of_isStrictXORGame`: CSUU Theorem 2 (perfect
  conjunctive parallel repetition), `(G.pow k).quantumValue = G.quantumValue ^ k`.

## References

* [R. Cleve, P. Høyer, B. Toner, J. Watrous, *Consequences and limits of nonlocal
  strategies*][CleveHoyerTonerWatrous2004]
* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open Finset Real
open Cslib.BitString (signVal)
open scoped Kronecker

namespace TwoProverGame

/-! ### CSUU Theorem 2: conjunctive perfect parallel repetition for entangled XOR games -/

private theorem IsStrictXORGame.accepts_iff_xor_eq {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (x : X) (y : Y) (a b : Bool) :
    G.accepts x y a b ↔ (a ^^ b) = decide (G.accepts x y true false) := by
  rw [hG.1 x y a b]
  cases h : a ^^ b
  · simp [hG.2 x y]
  · simp

private theorem indicator_eq_half_one_add_sign {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (x : X) (y : Y) (a b : Bool) :
    (if G.accepts x y a b then (1 : ℝ) else 0) =
      (1 + signVal (decide (G.accepts x y true false)) * signVal a * signVal b) / 2 := by
  rw [if_congr (hG.accepts_iff_xor_eq x y a b) rfl rfl]
  cases decide (G.accepts x y true false) <;> cases a <;> cases b <;> simp [signVal]

private theorem indicator_pow_eq_sum_subsets {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) := by
  let t (i : Fin k) : ℝ :=
    signVal (decide (G.accepts (x i) (y i) true false)) * signVal (a i) * signVal (b i)
  have hprod_ind :
      (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
        ∏ i : Fin k, if G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0 := by
    by_cases h : ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i)
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hprod_ind]
  have hfac (i : Fin k) :
      (if G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) = (t i + 1) / 2 := by
    rw [indicator_eq_half_one_add_sign hG (x i) (y i) (a i) (b i)]
    dsimp only [t]
    ring
  simp_rw [hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
  congr 1
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [Finset.prod_const_one, mul_one, t, Finset.prod_mul_distrib,
    Cslib.BitString.signVal_parityOn]

private def subsetSplit {k : ℕ} (M : Finset (Fin k)) (eM : Fin M.card ≃ {i : Fin k // i ∈ M})
    (α : Type*) : ((Fin M.card → α) × ({i : Fin k // i ∉ M} → α)) ≃ (Fin k → α) where
  toFun p i := if h : i ∈ M then p.1 (eM.symm ⟨i, h⟩) else p.2 ⟨i, h⟩
  invFun f := (fun j => f (eM j).val, fun c => f c.val)
  left_inv := fun ⟨u, v⟩ => Prod.ext
    (funext fun j => by
      simp only [(eM j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply])
    (funext fun c => by simp only [c.property, ↓reduceDIte, Subtype.coe_eta])
  right_inv f := funext fun i => by
    by_cases h : i ∈ M
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private theorem subset_term_le_xorBias_pow {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ) (M : Finset (Fin k))
    (S : QuantumStrategy (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) ι κ) :
    (∑ x : Fin k → X, ∑ y : Fin k → Y,
      ((G.pow k).questions (x, y)).toReal *
        (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
        ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
          signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) ≤
      G.xorBias ^ M.card := by
  classical
  let m := M.card
  let C := {i : Fin k // i ∉ M}
  let eM : Fin m ≃ {i : Fin k // i ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let splitX : ((Fin m → X) × (C → X)) ≃ (Fin k → X) := subsetSplit M eM X
  let splitY : ((Fin m → Y) × (C → Y)) ≃ (Fin k → Y) := subsetSplit M eM Y
  let wC (xC : C → X) (yC : C → Y) : ℝ := ∏ c : C, (G.questions (xC c, yC c)).toReal
  let Sres (xC : C → X) (yC : C → Y) :
      QuantumStrategy (Fin m → X) (Fin m → Y) (Fin k → Bool) (Fin k → Bool) ι κ :=
    { state := S.state
      norm_state := S.norm_state
      alice := fun xM => S.alice (splitX (xM, xC))
      bob := fun yM => S.bob (splitY (yM, yC)) }
  let T (xC : C → X) (yC : C → Y) : QuantumStrategy (Fin m → X) (Fin m → Y) Bool Bool ι κ :=
    (Sres xC yC).mapAnswers (Cslib.parityOn M) (Cslib.parityOn M)
  have hq (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      ((G.pow k).questions (splitX (xM, xC), splitY (yM, yC))).toReal =
        wC xC yC * ((G.pow m).questions (xM, yM)).toReal := by
    rw [questions_pow_apply, questions_pow_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      ← Finset.prod_mul_prod_compl M, mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort Mᶜ]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun c => ?_
      have hc : c.val ∉ M := Finset.mem_compl.mp c.property
      simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, hc, ↓reduceDIte]
      rfl
    · rw [← Finset.prod_coe_sort M]
      refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
      simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte,
        Subtype.coe_eta, Equiv.symm_apply_apply]
  have hsgn (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      (∏ i ∈ M,
        signVal (decide (G.accepts (splitX (xM, xC) i) (splitY (yM, yC) i) true false))) =
        (G.xorPow m).xorCoeff xM yM := by
    rw [(isStrictXORGame_xorPow G m).xorCoeff_eq_signVal xM yM,
      decide_xorPow_accepts_true_false G m xM yM, Cslib.parity,
      Cslib.BitString.signVal_parityOn, ← Finset.prod_coe_sort M]
    refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
    simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte,
      Subtype.coe_eta, Equiv.symm_apply_apply]
  have hcorr (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
        signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) *
          S.prob (splitX (xM, xC)) (splitY (yM, yC)) a b) =
        (T xC yC).correlation xM yM := by
    dsimp only [T]
    rw [QuantumStrategy.correlation_mapAnswers (Sres xC yC)]
    rfl
  have hinner (xC : C → X) (yC : C → Y) :
      (∑ xM : Fin m → X, ∑ yM : Fin m → Y,
        ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
          (T xC yC).correlation xM yM) ≤ G.xorBias ^ m := by
    have hsub : (G.xorPow m).quantumWinProb (T xC yC) - (G.xorPow m).trivialWinProb =
        (1 / 2 : ℝ) * ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
          ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
            (T xC yC).correlation xM yM := by
      simpa only [xorPow_questions] using
        quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorPow G m).1 (T xC yC)
    have hle := (G.xorPow m).quantumWinProb_le_quantumValue (T xC yC)
    have hbias : (G.xorPow m).xorBias = G.xorBias ^ m := xorBias_xorPow hG m
    rw [xorBias_eq] at hbias
    linarith
  have hwC_nonneg (xC : C → X) (yC : C → Y) : 0 ≤ wC xC yC :=
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hwC_sum : (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) = 1 := by
    let ePair : ((C → X) × (C → Y)) ≃ (C → X × Y) :=
      { toFun := fun p c => (p.1 c, p.2 c)
        invFun := fun q => (fun c => (q c).1, fun c => (q c).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type (f := fun p : (C → X) × (C → Y) => wC p.1 p.2)]
    rw [Fintype.sum_equiv ePair (fun p => wC p.1 p.2)
      (fun q : C → X × Y => ∏ c : C, (G.questions (q c)).toReal) (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun (_ : C) (q : X × Y) => (G.questions q).toReal)]
    simp [Cslib.Probability.PMF.sum_toReal]
  have hrew :
      (∑ x : Fin k → X, ∑ y : Fin k → Y,
        ((G.pow k).questions (x, y)).toReal *
          (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
            signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) =
        ∑ xC : C → X, ∑ yC : C → Y, wC xC yC *
          ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
            ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
              (T xC yC).correlation xM yM := by
    rw [← Fintype.sum_equiv splitX _ _ (fun _ => rfl)]
    simp_rw [← Fintype.sum_equiv splitY _ _ (fun _ => rfl), Fintype.sum_prod_type]
    sum_ring [hq, hsgn, hcorr]
  rw [hrew]
  calc ∑ xC : C → X, ∑ yC : C → Y, wC xC yC *
        ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
          ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
            (T xC yC).correlation xM yM
      ≤ ∑ xC : C → X, ∑ yC : C → Y, wC xC yC * G.xorBias ^ m :=
        Finset.sum_le_sum fun xC _ => Finset.sum_le_sum fun yC _ =>
          mul_le_mul_of_nonneg_left (hinner xC yC) (hwC_nonneg xC yC)
    _ = (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) * G.xorBias ^ m := by
        simp_rw [← Finset.sum_mul]
    _ = G.xorBias ^ m := by rw [hwC_sum, one_mul]

/-- **CSUU Theorem 2 (perfect parallel repetition for entangled XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 2][CleveSlofstraUngerUpadhyay2008]):
for every finite strict XOR game `G` and `k : ℕ`, the entangled value of the canonical conjunctive
`k`-fold parallel repetition `G.pow k` satisfies `(G.pow k).quantumValue = G.quantumValue ^ k`. -/
theorem quantumValue_pow_of_isStrictXORGame {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.pow k).quantumValue = G.quantumValue ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  obtain ⟨⟨x₀, y₀⟩, _⟩ := G.questions.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨y₀⟩
  refine le_antisymm ?_ (G.pow_quantumValue_le_quantumValue_pow k)
  refine (G.pow k).quantumValue_le (pow_nonneg G.quantumValue_nonneg k) fun {ι κ _ _ _ _} S => ?_
  let fS (M : Finset (Fin k)) (x : Fin k → X) (y : Fin k → Y) : ℝ :=
    (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
      ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
        signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b
  have hexpand : (G.pow k).quantumWinProb S =
      (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        ∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y := by
    rw [quantumWinProb_eq_sum]
    have hinner (x : Fin k → X) (y : Fin k → Y) :
        (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
          if (G.pow k).accepts x y a b then
            (star S.state.ofLp ⬝ᵥ
              (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re
          else 0) =
        (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k), fS M x y := by
      have hterm (a b : Fin k → Bool) :
          (if (G.pow k).accepts x y a b then
            (star S.state.ofLp ⬝ᵥ
              (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re
          else 0) =
          (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
            (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
              (signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) := by
        rw [← QuantumStrategy.prob_eq]
        have hmul : (if (G.pow k).accepts x y a b then S.prob x y a b else 0) =
            (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) *
              S.prob x y a b := by
          by_cases h : ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) <;>
            simp [TwoProverGame.pow, h]
        rw [hmul, indicator_pow_eq_sum_subsets hG k x y a b, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun M _ => by ring
      simp_rw [hterm]
      sum_ring [fS]
    simp_rw [hinner]
    sum_ring
  rw [hexpand]
  have hsum_bias : (∑ M : Finset (Fin k), G.xorBias ^ M.card) = (1 + G.xorBias) ^ k := by
    have h := Finset.prod_add (fun _ : Fin k => G.xorBias) (fun _ : Fin k => (1 : ℝ)) Finset.univ
    rw [Finset.powerset_univ] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
      add_comm G.xorBias 1] at h
    exact h.symm
  have hbound (M : Finset (Fin k)) :
      (∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y) ≤
        G.xorBias ^ M.card := by
    have hrew : (∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y) =
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          ((G.pow k).questions (x, y)).toReal *
            (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
            ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
              signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    exact hrew ▸ subset_term_le_xorBias_pow hG k M S
  calc (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        ∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y
      ≤ (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k), G.xorBias ^ M.card :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun M _ => hbound M) (by positivity)
    _ = (1 / 2 : ℝ) ^ k * (1 + G.xorBias) ^ k := by rw [hsum_bias]
    _ = ((1 + G.xorBias) / 2) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
    _ = G.quantumValue ^ k := by rw [← hG.quantumValue_eq_half_add_half_bias]

/-! ### Classical vs. entangled parallel repetition on `CHSH` -/

private theorem chsh_xorProd_questions_toReal (x y : Bool × Bool) :
    ((chsh.xorProd chsh).questions (x, y)).toReal = 1 / 16 := by
  rw [xorProd_questions_toReal, chsh_questions_apply, chsh_questions_apply]
  norm_num

private theorem sum_bool_swap_mid
    (f : Bool → Bool → Bool → Bool → Prop) [∀ a b c d, Decidable (f a b c d)] :
    (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool,
      if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, ∑ x₁ : Bool, ∑ y₁ : Bool,
        (1 / 4 : ℝ) * (if f x₁ x₂ y₁ y₂ then (1 / 4 : ℝ) else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  calc ∑ x₁ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0)
      = ∑ x₁ : Bool, ∑ y₂ : Bool, ∑ y₁ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ y₂ : Bool, ∑ x₁ : Bool, ∑ y₁ : Bool, (if f x₁ x₂ y₁ y₂ then (1 / 16 : ℝ) else 0) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        split_ifs <;> norm_num

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] private theorem fin2BoolEquiv_symm_zero (p : Bool × Bool) :
    fin2BoolEquiv.symm p 0 = p.1 := rfl

@[simp] private theorem fin2BoolEquiv_symm_one (p : Bool × Bool) :
    fin2BoolEquiv.symm p 1 = p.2 := rfl

private theorem sum_fin2Bool (f : (Fin 2 → Bool) → ℝ) :
    (∑ x : Fin 2 → Bool, f x) = ∑ x : Bool × Bool, f (fin2BoolEquiv.symm x) :=
  (Fintype.sum_equiv fin2BoolEquiv.symm (fun p => f (fin2BoolEquiv.symm p)) f
    fun _ => rfl).symm

private theorem avg_chsh_winProb_le (ha : Bool → Bool → Bool) (hb : Bool → Bool → Bool → Bool) :
    (∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * chsh.winProb (ha x) (hb x y)) ≤ 3 / 4 := by
  calc ∑ x : Bool, ∑ y : Bool, (1 / 4 : ℝ) * chsh.winProb (ha x) (hb x y)
      ≤ ∑ _x : Bool, ∑ _y : Bool, (1 / 4 : ℝ) * (3 / 4 : ℝ) :=
        Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (winProb_chsh_le _ _) (by norm_num)
    _ = 3 / 4 := by simp; norm_num

private theorem sum_accepts_fst_le (ha hb : Bool × Bool → Bool) :
    (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb y) then (1 / 16 : ℝ) else 0) ≤ 3 / 4 := by
  have heq : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      if chsh.accepts x.1 y.1 (ha x) (hb y) then (1 / 16 : ℝ) else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, (1 / 4 : ℝ) *
        chsh.winProb (fun x₁ => ha (x₁, x₂)) (fun y₁ => hb (y₁, y₂)) := by
    simp only [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_questions_apply, Finset.mul_sum]
    exact sum_bool_swap_mid fun x₁ x₂ y₁ y₂ => chsh.accepts x₁ y₁ (ha (x₁, x₂)) (hb (y₁, y₂))
  rw [heq]
  exact avg_chsh_winProb_le (fun x₂ x₁ => ha (x₁, x₂)) fun _ y₂ y₁ => hb (y₁, y₂)

private theorem chsh_decide_true_false (x y : Bool)
    [Decidable (chsh.accepts x y true false)] :
    decide (chsh.accepts x y true false) = (x && y) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases x <;> cases y <;> simp [chsh]

private theorem chsh_xorProd_accepts_iff (x₁ x₂ y₁ y₂ a b : Bool) :
    (chsh.xorProd chsh).accepts (x₁, x₂) (y₁, y₂) a b ↔
      chsh.accepts x₁ y₁ a (b ^^ (x₂ && y₂)) := by
  have hbool : ∀ u v p q : Bool, ((u ^^ v) = (p ^^ q)) ↔ ((u ^^ (v ^^ q)) = p) := by decide
  rw [xorProd_accepts, chsh_decide_true_false, chsh_decide_true_false]
  simpa only [chsh] using hbool a b (x₁ && y₁) (x₂ && y₂)

/-- Every deterministic strategy for `chsh.xorProd chsh` wins with probability at most `3 / 4`,
averaging `winProb_chsh_le` over the second-coordinate questions `(x₂, y₂)`. -/
theorem winProb_chsh_xorProd_le (ha hb : Bool × Bool → Bool) :
    (chsh.xorProd chsh).winProb ha hb ≤ 3 / 4 := by
  rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  classical
  simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type]
  have hsum : (∑ x₁ : Bool, ∑ x₂ : Bool, ∑ y₁ : Bool, ∑ y₂ : Bool,
      if (chsh.xorProd chsh).accepts (x₁, x₂) (y₁, y₂) (ha (x₁, x₂)) (hb (y₁, y₂)) then
        ((chsh.xorProd chsh).questions ((x₁, x₂), (y₁, y₂))).toReal else 0) =
      ∑ x₂ : Bool, ∑ y₂ : Bool, (1 / 4 : ℝ) *
        chsh.winProb (fun x₁ => ha (x₁, x₂)) (fun y₁ => hb (y₁, y₂) ^^ (x₂ && y₂)) := by
    simp only [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_questions_apply, chsh_xorProd_questions_toReal]
    simp_rw [chsh_xorProd_accepts_iff, Finset.mul_sum]
    exact sum_bool_swap_mid fun x₁ x₂ y₁ y₂ =>
      chsh.accepts x₁ y₁ (ha (x₁, x₂)) (hb (y₁, y₂) ^^ (x₂ && y₂))
  rw [hsum]
  exact avg_chsh_winProb_le (fun x₂ x₁ => ha (x₁, x₂)) fun x₂ y₂ y₁ => hb (y₁, y₂) ^^ (x₂ && y₂)

/-- The classical value of `chsh.xorProd chsh` is `3 / 4`, witnessed by `fun p => p.1 && p.2`:
classical XOR bias fails multiplicativity (`(2 * (3/4) - 1)^2 = 1/4 < 1/2`), whereas entangled XOR
bias multiplies exactly (`xorBias_xorProd`). -/
theorem value_chsh_xorProd : (chsh.xorProd chsh).value = 3 / 4 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_xorProd_le ha hb) ?_
  have hw : (chsh.xorProd chsh).winProb (fun p => p.1 && p.2) (fun p => p.1 && p.2) = 3 / 4 := by
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_xorProd_questions_toReal]
    simp [xorProd_accepts, chsh]
    norm_num
  exact hw ▸ (chsh.xorProd chsh).winProb_le_value _ _

private theorem chsh_pow_two_questions_toReal (x y : Fin 2 → Bool) :
    ((chsh.pow 2).questions (x, y)).toReal = 1 / 16 := by
  rw [questions_pow_apply, Fin.prod_univ_two, ENNReal.toReal_mul,
    chsh_questions_apply, chsh_questions_apply]
  norm_num

private theorem indicator_and_eq (P Q : Bool) :
    (if P = true ∧ Q = true then (1 : ℝ) else 0) =
      (1 + (if P = true then 1 else -1) + (if Q = true then 1 else -1) +
        (if (P == Q) = true then 1 else -1)) / 4 := by
  cases P <;> cases Q <;> norm_num

/-- Every deterministic strategy for `chsh.pow 2` (`CHSH²`) wins with probability at most
`5 / 8`, combining two marginal `winProb_chsh_le` bounds with `winProb_chsh_xorProd_le`. -/
theorem winProb_chsh_pow_two_le (ha hb : (Fin 2 → Bool) → (Fin 2 → Bool)) :
    (chsh.pow 2).winProb ha hb ≤ 5 / 8 := by
  let P : (Bool × Bool) → (Bool × Bool) → Bool := fun x y =>
    decide (chsh.accepts x.1 y.1 (ha (fin2BoolEquiv.symm x) 0) (hb (fin2BoolEquiv.symm y) 0))
  let Q : (Bool × Bool) → (Bool × Bool) → Bool := fun x y =>
    decide (chsh.accepts x.2 y.2 (ha (fin2BoolEquiv.symm x) 1) (hb (fin2BoolEquiv.symm y) 1))
  let ha₁ : Bool × Bool → Bool := fun x => ha (fin2BoolEquiv.symm x) 0
  let ha₂ : Bool × Bool → Bool := fun x => ha (fin2BoolEquiv.symm x) 1
  let hb₁ : Bool × Bool → Bool := fun y => hb (fin2BoolEquiv.symm y) 0
  let hb₂ : Bool × Bool → Bool := fun y => hb (fin2BoolEquiv.symm y) 1
  have hrew : (chsh.pow 2).winProb ha hb =
      (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) *
        (if P x y = true ∧ Q x y = true then 1 else 0)) := by
    conv_lhs =>
      rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
        Fintype.sum_prod_type]
    classical
    simp only [Set.mem_ofPred_eq, chsh_pow_two_questions_toReal]
    rw [sum_fin2Bool]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sum_fin2Bool]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hacc : (chsh.pow 2).accepts (fin2BoolEquiv.symm x) (fin2BoolEquiv.symm y)
        (ha (fin2BoolEquiv.symm x)) (hb (fin2BoolEquiv.symm y)) ↔
        P x y = true ∧ Q x y = true := by
      simp only [TwoProverGame.pow, Fin.forall_fin_two, P, Q, decide_eq_true_eq,
        fin2BoolEquiv_symm_zero, fin2BoolEquiv_symm_one]
    split_ifs <;> simp_all
  have hind : (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) *
        (if P x y = true ∧ Q x y = true then 1 else 0)) =
      (1 +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if P x y = true then (1 / 16 : ℝ) else 0)) - 1) +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if Q x y = true then (1 / 16 : ℝ) else 0)) - 1) +
        (2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool,
          (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) - 1)) / 4 := by
    have hcard : (∑ _x : Bool × Bool, ∑ _y : Bool × Bool, (1 / 16 : ℝ)) = 1 := by
      simp; norm_num
    have hsplit (R : Bool × Bool → Bool × Bool → Bool) :
        (∑ x : Bool × Bool, ∑ y : Bool × Bool, (1 / 16 : ℝ) * (if R x y = true then 1 else -1)) =
          2 * (∑ x : Bool × Bool, ∑ y : Bool × Bool, (if R x y = true then (1 / 16 : ℝ) else 0)) -
            1 := by
      have hid (x y : Bool × Bool) :
          (1 / 16 : ℝ) * (if R x y = true then 1 else -1) =
            2 * (if R x y = true then (1 / 16 : ℝ) else 0) - (1 / 16 : ℝ) := by
        cases R x y <;> norm_num
      simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard]
    simp_rw [indicator_and_eq, mul_div_assoc', ← Finset.sum_div]
    congr 1
    simp only [mul_add, mul_one, Finset.sum_add_distrib, hcard, hsplit]
  have hP_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if P x y = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    simpa only [P, decide_eq_true_eq] using sum_accepts_fst_le ha₁ hb₁
  have hQ_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if Q x y = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    have hswap (x : Bool × Bool) : (∑ y : Bool × Bool,
        if Q x y = true then (1 / 16 : ℝ) else 0) =
        ∑ y : Bool × Bool,
          if chsh.accepts x.2 y.1 (ha₂ x) (hb₂ y.swap) then (1 / 16 : ℝ) else 0 :=
      Fintype.sum_equiv (Equiv.prodComm Bool Bool) _
        (fun y => if chsh.accepts x.2 y.1 (ha₂ x) (hb₂ y.swap) then (1 / 16 : ℝ) else 0)
        fun y => by simp [Q, ha₂, hb₂]
    simp_rw [hswap]
    rw [Fintype.sum_equiv (Equiv.prodComm Bool Bool) _
      (fun x => ∑ y : Bool × Bool,
        if chsh.accepts x.1 y.1 (ha₂ x.swap) (hb₂ y.swap) then (1 / 16 : ℝ) else 0)
      fun x => by simp]
    exact sum_accepts_fst_le (fun x => ha₂ x.swap) (fun y => hb₂ y.swap)
  have hPQ_le : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
      (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) ≤ 3 / 4 := by
    have hPQ_eq : (∑ x : Bool × Bool, ∑ y : Bool × Bool,
        (if (P x y == Q x y) = true then (1 / 16 : ℝ) else 0)) =
        (chsh.xorProd chsh).winProb (fun x => ha₁ x ^^ ha₂ x) (fun y => hb₁ y ^^ hb₂ y) := by
      conv_rhs =>
        rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Fintype.sum_prod_type]
      simp only [Set.mem_ofPred_eq, chsh_xorProd_questions_toReal]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have hbool : ∀ a₁ a₂ b₁ b₂ p q : Bool,
          (((a₁ ^^ b₁) = p) ↔ ((a₂ ^^ b₂) = q)) ↔
            ((a₁ ^^ a₂) ^^ (b₁ ^^ b₂)) = (p ^^ q) := by
        decide
      have hiff : (P x y == Q x y) = true ↔
          (chsh.xorProd chsh).accepts x y (ha₁ x ^^ ha₂ x) (hb₁ y ^^ hb₂ y) := by
        rw [xorProd_accepts, chsh_decide_true_false, chsh_decide_true_false, beq_iff_eq,
          Bool.eq_iff_iff]
        dsimp only [P, Q]
        rw [decide_eq_true_eq, decide_eq_true_eq]
        simp only [ha₁, ha₂, hb₁, hb₂, chsh]
        exact hbool (ha₁ x) (ha₂ x) (hb₁ y) (hb₂ y) (x.1 && y.1) (x.2 && y.2)
      split_ifs <;> simp_all
    rw [hPQ_eq]
    exact winProb_chsh_xorProd_le _ _
  linarith [hrew, hind, hP_le, hQ_le, hPQ_le]

/-- The classical value of `CHSH²` (`chsh.pow 2`) is `5 / 8` (strictly exceeding `(3 / 4) ^ 2`). -/
theorem value_chsh_pow_two : (chsh.pow 2).value = 5 / 8 := by
  refine le_antisymm (ciSup_le fun ha => ciSup_le fun hb => winProb_chsh_pow_two_le ha hb) ?_
  let ha : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x i => if i = 0 then false else x 0 && x 1
  let hb : (Fin 2 → Bool) → (Fin 2 → Bool) := fun y i => if i = 0 then y 0 && y 1 else false
  have hw : (chsh.pow 2).winProb ha hb = 5 / 8 := by
    rw [TwoProverGame.winProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    classical
    simp only [Set.mem_ofPred_eq, Fintype.sum_prod_type, chsh_pow_two_questions_toReal]
    rw [sum_fin2Bool]
    simp_rw [sum_fin2Bool]
    simp only [TwoProverGame.pow, chsh, Fin.forall_fin_two, ha, hb, fin2BoolEquiv,
      Equiv.coe_fn_symm_mk, ↓reduceIte, Fin.one_eq_zero_iff, Bool.false_xor,
      Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
  exact hw ▸ (chsh.pow 2).winProb_le_value _ _

/-- Classical parallel repetition is not multiplicative on `CHSH`:
`chsh.value ^ 2 = 9 / 16 < 5 / 8 = (chsh.pow 2).value`, in contrast to CSUU Theorem 2
(`quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2`). -/
theorem value_chsh_sq_lt_value_pow_two : chsh.value ^ 2 < (chsh.pow 2).value := by
  rw [value_chsh, value_chsh_pow_two]
  norm_num

/-- Entanglement strictly increases the winning probability of `CHSH²` (`chsh.pow 2`):
`(chsh.pow 2).value = 5 / 8 < (2 + √2)^2 / 16 = (chsh.pow 2).quantumValue`. -/
theorem value_chsh_pow_two_lt_quantumValue :
    (chsh.pow 2).value < (chsh.pow 2).quantumValue := by
  have hq : chsh.quantumValue = (2 + √2) / 4 := by
    have h := quantumValue_sub_trivialWinProb_chsh
    rw [value_chsh, trivialWinProb_chsh] at h
    linarith
  have h1 : (5 / 8 : ℝ) < chsh.quantumValue ^ 2 := by
    rw [hq]
    have hsqrt_gt : (1 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [hsqrt_gt, hsq]
  rw [value_chsh_pow_two, quantumValue_pow_of_isStrictXORGame isStrictXORGame_chsh 2]
  exact h1

end TwoProverGame

end Cslib.PCP
