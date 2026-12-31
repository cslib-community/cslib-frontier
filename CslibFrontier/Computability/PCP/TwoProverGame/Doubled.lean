/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Computability.PCP.TwoProverGame.Schmidt
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.Algebra.CStar
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Doubled two-prover games and perfect projective commuting strategies

For any symmetric-alphabet two-prover game `G : TwoProverGame X X A A`, the *doubled game*
`Cslib.PCP.TwoProverGame.doubled G` plays on `Bool × X`: Alice receives `(false, x)`, Bob
receives `(true, y)`, and every other question pair (including the diagonal) carries probability
`0` and is rejected. Because diagonal pairs are off-support and rejected, `G.doubled` is
automatically synchronous for every verifier while preserving the entangled value identically
(`Cslib.PCP.TwoProverGame.quantumValue_doubled`).

This module also freezes the finite-dimensional maximally-entangled projective commuting
completeness certificate `Cslib.PCP.TwoProverGame.PCCStrategy` and
`Cslib.PCP.TwoProverGame.HasPerfectPCC`
([Ji, Natarajan, Vidick, Wright and Yuen, §5.1, Definition 5.11][JNVWY2020],
[arXiv:2001.04383v4](https://arxiv.org/pdf/2001.04383v4)): a positive dimension `d`, a single
family of projective POVMs `M : Bool × X → POVM A (Fin d)` played on the maximally entangled
state `|Φ_d⟩` (Alice measuring `M`, Bob measuring `Mᵀ`), commuting on pairs in the support of
`G.questions`, and winning `G.doubled` with probability `1`.

## Main definitions

* `Cslib.Quantum.POVM.ofKraus`: completes sub-normalized Kraus factors into a `POVM`.
* `Cslib.PCP.TwoProverGame.doubled`: the doubled game on `Bool × X`.
* `Cslib.PCP.TwoProverGame.PCCStrategy`: a finite-dimensional maximally-entangled projective
  commuting-on-support synchronous strategy on `G.doubled`.
* `Cslib.PCP.TwoProverGame.PCCStrategy.toQuantumStrategy`: realization of a `PCCStrategy` as a
  tensor-product `QuantumStrategy` on `G.doubled` (with field projection lemmas
  `toQuantumStrategy_state`, `toQuantumStrategy_alice`, `toQuantumStrategy_bob`).
* `Cslib.PCP.TwoProverGame.HasPerfectPCC`: existence of a `PCCStrategy` winning `G.doubled` with
  probability `1` (with external-module interface `hasPerfectPCC_iff`,
  `HasPerfectPCC.of_pccStrategy`, `HasPerfectPCC.exists_pccStrategy`).

## Main results

* `Cslib.Quantum.posSemidef_of_diagDom`: Hermitian `ℓ¹` diagonal dominance implies `PosSemidef`.
* `Cslib.PCP.TwoProverGame.quantumValue_doubled`: `G.doubled.quantumValue = G.quantumValue`.
* `Cslib.PCP.TwoProverGame.quantumWinProb_of_map_uniformFin`: finite-sum winning probability
  formula for games whose question distribution pushes forward `PMF.uniformOfFintype (Fin N)`.
* `Cslib.PCP.TwoProverGame.PCCStrategy.prob_eq_trace`: trace correlation formula
  `Tr(E_a F_b) / d` on `|Φ_d⟩`.
* `Cslib.PCP.TwoProverGame.PCCStrategy.isSynchronous`: every `PCCStrategy` is synchronous on
  `Bool × X`.
* `Cslib.PCP.TwoProverGame.PCCStrategy.winProb_eq_one_iff`: winning with probability `1` iff
  every rejected answer pair on the question support has probability `0`.
* `Cslib.PCP.TwoProverGame.HasPerfectPCC.quantumValue_eq_one`: `G.HasPerfectPCC` implies
  `G.quantumValue = 1`.
* `Cslib.PCP.TwoProverGame.HasPerfectPCC.of_deterministic`,
  `Cslib.PCP.TwoProverGame.HasPerfectPCC.mapAnswers`,
  `Cslib.PCP.TwoProverGame.HasPerfectPCC.congr`: completeness constructors and transport.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*
  (arXiv:2001.04383v4)][JNVWY2020], §5.1 (Definition 5.11 and Remark 5.13).
* Architectural design of doubled games and doubled-game `HasPerfectPCC` informed by Thomas
  Vidick, `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural reference only, no code
  copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner
  (`TwoProverGame/Schmidt`, `Foundations/Quantum/POVM/Postprocessing`,
  `Foundations/Quantum/Algebra/CStar`) and Devon Tuma, Josha Dekker, Kexing Ying, and Renfei Zhou
  (`Probability/PMF/Event`) in `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Quantum.POVM

open Matrix Finset
open scoped ComplexOrder

/-- Complete a family of sub-normalized Kraus factors `C : Fin nAns → Matrix (Fin d) (Fin d) ℂ`
with `1 - ∑_a C_aᴴ C_a ≥ 0` into a `POVM` by absorbing the positive remainder into outcome `0`. -/
noncomputable def ofKraus {d nAns : ℕ} (hn : 0 < nAns)
    (C : Fin nAns → Matrix (Fin d) (Fin d) ℂ)
    (hrem : (1 - ∑ a : Fin nAns, (C a)ᴴ * C a).PosSemidef) : POVM (Fin nAns) (Fin d) where
  effect a :=
    let E := (C a)ᴴ * C a
    if a = ⟨0, hn⟩ then E + (1 - ∑ b : Fin nAns, (C b)ᴴ * C b) else E
  posSemidef a := by
    dsimp only
    split_ifs
    · exact (Matrix.posSemidef_conjTranspose_mul_self (C a)).add hrem
    · exact Matrix.posSemidef_conjTranspose_mul_self (C a)
  sum_effect := by
    have hite (a : Fin nAns) :
        (if a = ⟨0, hn⟩ then (C a)ᴴ * C a + (1 - ∑ b : Fin nAns, (C b)ᴴ * C b)
          else (C a)ᴴ * C a) =
          (C a)ᴴ * C a + if a = ⟨0, hn⟩ then (1 - ∑ b : Fin nAns, (C b)ᴴ * C b) else 0 := by
      split_ifs <;> simp
    simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      add_sub_cancel]

/-- Every effect of `POVM.ofKraus` dominates `(C a)ᴴ * C a` in the Loewner order. -/
theorem ofKraus_effect_ge {d nAns : ℕ} (hn : 0 < nAns)
    (C : Fin nAns → Matrix (Fin d) (Fin d) ℂ)
    (hrem : (1 - ∑ a : Fin nAns, (C a)ᴴ * C a).PosSemidef) (a : Fin nAns) :
    ((ofKraus hn C hrem).effect a - (C a)ᴴ * C a).PosSemidef := by
  dsimp only [ofKraus]
  split_ifs
  · simpa only [add_sub_cancel_left] using hrem
  · simpa only [sub_self] using Matrix.PosSemidef.zero

end Cslib.Quantum.POVM

namespace Cslib.Quantum

open Matrix Finset
open scoped ComplexOrder

private theorem sum_erase_symm_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ι → ℝ) (v : ι → ℝ) (hsym : ∀ i j, w j i = w i j) :
    (∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * ((v i + v j) / 2)) =
      ∑ i : ι, (∑ j ∈ Finset.univ.erase i, w i j) * v i := by
  have hsplit (i : ι) :
      ∑ j ∈ Finset.univ.erase i, w i j * ((v i + v j) / 2) =
        (∑ j ∈ Finset.univ.erase i, w i j * (v i / 2)) +
        (∑ j ∈ Finset.univ.erase i, w i j * (v j / 2)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * (v j / 2)) =
      (∑ i : ι, ∑ j ∈ Finset.univ.erase i, w i j * (v i / 2)) := by
    have herase (i : ι) (f : ι → ℝ) :
        ∑ j ∈ Finset.univ.erase i, f j = ∑ j : ι, if j = i then 0 else f j := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.filter_ne']
    simp_rw [herase]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · simp [hji]
    · simp [hji, Ne.symm hji, hsym j i]
  rw [hswap]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Hermitian `ℓ¹` diagonal dominance implies `Matrix.PosSemidef`** via
`2 ‖u_i‖ ‖u_j‖ ≤ ‖u_i‖² + ‖u_j‖²`. -/
theorem posSemidef_of_diagDom {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian)
    (hdom : ∀ i : ι,
      ∑ j ∈ Finset.univ.erase i, (|(H i j).re| + |(H i j).im|) ≤ (H i i).re) :
    H.PosSemidef := by
  refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg hH fun u => ?_
  have hsym (i j : ι) : |(H j i).re| + |(H j i).im| = |(H i j).re| + |(H i j).im| := by
    have hij : H j i = star (H i j) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
    rw [hij, Complex.star_def, Complex.conj_re, Complex.conj_im, abs_neg]
  have hoff_le (i j : ι) :
      -(star (u i) * H i j * u j).re ≤
        (|(H i j).re| + |(H i j).im|) * ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2) := by
    have h1 : -(star (u i) * H i j * u j).re ≤ ‖star (u i) * H i j * u j‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have h2 : ‖star (u i) * H i j * u j‖ = ‖H i j‖ * (‖u i‖ * ‖u j‖) := by
      simp only [norm_mul, norm_star]
      ring
    have h3 : ‖u i‖ * ‖u j‖ ≤ (‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
    have h4 := Complex.norm_le_abs_re_add_abs_im (H i j)
    have h5 : 0 ≤ |(H i j).re| + |(H i j).im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [norm_nonneg (H i j), norm_nonneg (u i), norm_nonneg (u j)]
  have hsplit : (star u ⬝ᵥ (H *ᵥ u)).re =
      (∑ i : ι, (H i i).re * ‖u i‖ ^ 2) +
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (u i) * H i j * u j).re := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j => (star (u i) * (H i j * u j)).re)
      (Finset.mem_univ i)]
    have hdiag : (star (u i) * (H i i * u i)).re = (H i i).re * ‖u i‖ ^ 2 := by
      have him : (H i i).im = 0 := by
        have hself := congrArg Complex.im (congrFun (congrFun hH.eq i) i)
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at hself
        linarith
      have hcomm : star (u i) * (H i i * u i) = H i i * (star (u i) * u i) := by ring
      rw [hcomm, Complex.mul_re, him, zero_mul, sub_zero]
      congr 1
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hdiag]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hbound : -(∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (u i) * H i j * u j).re) ≤
      ∑ i : ι, (H i i).re * ‖u i‖ ^ 2 := by
    calc -(∑ i : ι, ∑ j ∈ Finset.univ.erase i, (star (u i) * H i j * u j).re)
        = ∑ i : ι, ∑ j ∈ Finset.univ.erase i, -(star (u i) * H i j * u j).re := by simp
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
            (|(H i j).re| + |(H i j).im|) * ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hoff_le i j
      _ = ∑ i : ι, (∑ j ∈ Finset.univ.erase i, (|(H i j).re| + |(H i j).im|)) * ‖u i‖ ^ 2 :=
          sum_erase_symm_half (fun i j => |(H i j).re| + |(H i j).im|) (fun i => ‖u i‖ ^ 2) hsym
      _ ≤ ∑ i : ι, (H i i).re * ‖u i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
  change 0 ≤ (star u ⬝ᵥ (H *ᵥ u)).re
  linarith

-- Concrete Hermitian `ℓ¹` diagonally dominant `2 × 2` matrix certified PSD.
private example : (Matrix.of ![![(2 : ℂ), (1 : ℂ)], ![(1 : ℂ), (2 : ℂ)]]).PosSemidef := by
  refine posSemidef_of_diagDom ?_ fun i => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp

end Cslib.Quantum

namespace Cslib.PCP

open Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker

namespace TwoProverGame

variable {X A : Type*} (G : TwoProverGame X X A A)

/-- **The doubled game** of `G : TwoProverGame X X A A` on `Bool × X`: Alice receives `(false, x)`,
Bob receives `(true, y)`, and every other pair (including the diagonal) carries weight `0` and is
rejected. Automatically synchronous for every verifier without requiring `G` to be synchronous. -/
noncomputable def doubled : TwoProverGame (Bool × X) (Bool × X) A A where
  questions := G.questions.map fun q => ((false, q.1), (true, q.2))
  accepts
    | (false, x), (true, y), a, b => G.accepts x y a b
    | _, _, _, _ => False

/-- The question distribution of `G.doubled` tags Alice's question `false` and Bob's `true`. -/
@[simp, scoped grind =]
theorem doubled_questions :
    G.doubled.questions = G.questions.map fun q => ((false, q.1), (true, q.2)) := by
  unfold doubled
  rfl

/-- On `(false, x)` and `(true, y)`, `G.doubled` accepts iff `G` accepts `(x, y)`. -/
@[simp, scoped grind =]
theorem doubled_accepts_false_true (x y : X) (a b : A) :
    G.doubled.accepts (false, x) (true, y) a b = G.accepts x y a b := by
  unfold doubled
  rfl

/-- `G.doubled` rejects when both questions carry tag `false`. -/
@[simp, scoped grind =]
theorem doubled_accepts_false_false (x y : X) (a b : A) :
    G.doubled.accepts (false, x) (false, y) a b = False := by
  unfold doubled
  rfl

/-- `G.doubled` rejects when Alice's question carries tag `true`. -/
@[simp, scoped grind =]
theorem doubled_accepts_true_left (x : X) (q : Bool × X) (a b : A) :
    G.doubled.accepts (true, x) q a b = False := by
  unfold doubled
  rfl

/-- `G.doubled` rejects every diagonal question pair `(q, q)`. -/
@[simp, scoped grind =]
theorem doubled_accepts_diag (q : Bool × X) (a b : A) :
    G.doubled.accepts q q a b = False := by
  unfold doubled
  cases q with | mk tag x => cases tag <;> rfl

/-- Support characterization of `G.doubled.questions`. -/
@[scoped grind =]
theorem mem_support_doubled_questions_iff (q₁ q₂ : Bool × X) :
    (q₁, q₂) ∈ G.doubled.questions.support ↔
      q₁.1 = false ∧ q₂.1 = true ∧ (q₁.2, q₂.2) ∈ G.questions.support := by
  simp only [doubled_questions, PMF.mem_support_map_iff, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨x, y, hxy, h1, h2⟩
    subst h1
    subst h2
    exact ⟨rfl, rfl, hxy⟩
  · rintro ⟨h1, h2, hxy⟩
    exact ⟨q₁.2, q₂.2, hxy, Prod.ext h1.symm rfl, Prod.ext h2.symm rfl⟩

/-- The winning probability of any answer kernel on `G.doubled` equals its restriction to
`((false, ·), (true, ·))` on `G`. -/
theorem answersWinProb_doubled (ans : Bool × X → Bool × X → PMF (A × A)) :
    G.doubled.answersWinProb ans = G.answersWinProb (fun x y => ans (false, x) (true, y)) := by
  unfold answersWinProb SeededGame.answersWinProb
  dsimp only [toSeeded, id]
  rw [doubled_questions, PMF.bind_map]
  let f : (X × X) × A × A → ((Bool × X) × (Bool × X)) × A × A :=
    fun z => (((false, z.1.1), (true, z.1.2)), z.2)
  have hmap : (G.questions.bind fun q => (ans (false, q.1) (true, q.2)).map fun ab =>
      (((false, q.1), (true, q.2)), ab)) =
      (G.questions.bind fun q => (ans (false, q.1) (true, q.2)).map fun ab => (q, ab)).map f := by
    rw [PMF.map_bind]
    refine congrArg (PMF.bind G.questions) (funext fun q => ?_)
    rw [PMF.map_comp]
    rfl
  simp only [Function.comp_def]
  rw [hmap, PMF.toOuterMeasure_map_apply]
  rfl

section Quantum

variable [Fintype A]

private def restrictDoubledStrategy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : QuantumStrategy (Bool × X) (Bool × X) A A ι κ) :
    QuantumStrategy X X A A ι κ where
  state := S.state
  norm_state := S.norm_state
  alice x := S.alice (false, x)
  bob y := S.bob (true, y)

private def liftDoubledStrategy {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : QuantumStrategy X X A A ι κ) :
    QuantumStrategy (Bool × X) (Bool × X) A A ι κ where
  state := S.state
  norm_state := S.norm_state
  alice q := S.alice q.2
  bob q := S.bob q.2

private theorem quantumWinProb_doubled {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : QuantumStrategy (Bool × X) (Bool × X) A A ι κ) :
    G.doubled.quantumWinProb S = G.quantumWinProb (restrictDoubledStrategy S) :=
  G.answersWinProb_doubled S.answers

private theorem quantumWinProb_doubled_lift {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : QuantumStrategy X X A A ι κ) :
    G.doubled.quantumWinProb (liftDoubledStrategy S) = G.quantumWinProb S :=
  G.answersWinProb_doubled (liftDoubledStrategy S).answers

/-- **Doubling a game preserves its entangled value identically.** -/
@[simp, scoped grind =]
theorem quantumValue_doubled : G.doubled.quantumValue = G.quantumValue := by
  refine le_antisymm ?_ ?_
  · refine G.doubled.quantumValue_le G.quantumValue_nonneg fun S => ?_
    rw [G.quantumWinProb_doubled S]
    exact G.quantumWinProb_le_quantumValue _
  · refine G.quantumValue_le G.doubled.quantumValue_nonneg fun S => ?_
    rw [← G.quantumWinProb_doubled_lift S]
    exact G.doubled.quantumWinProb_le_quantumValue _

/-! ## Projective commuting synchronous strategies (`PCCStrategy` and `HasPerfectPCC`) -/

/-- A finite-dimensional **projective commuting-on-support synchronous (PCC) strategy** for
`G.doubled` ([JNVWY2020, §5.1, Definition 5.11][JNVWY2020]): a positive local dimension `d`, a
family of projective POVMs `meas : Bool × X → POVM A (Fin d)` played on the maximally entangled
state `|Φ_d⟩` (Alice using `meas`, Bob using `measᵀ`), such that Alice's `(false, x)` effects
commute with `(true, y)` effects on every pair `(x, y)` in `G.questions.support`. -/
structure PCCStrategy (G : TwoProverGame X X A A) where
  /-- Local Hilbert-space dimension `d > 0`. -/
  dim : ℕ
  /-- Positivity of the local dimension. -/
  dim_pos : 0 < dim
  /-- Projective measurement family on the doubled question set `Bool × X`. -/
  meas : Bool × X → POVM A (Fin dim)
  /-- Every measurement effect is idempotent (`E * E = E`). -/
  isProjective : ∀ q a, (meas q).effect a * (meas q).effect a = (meas q).effect a
  /-- Alice's and Bob's effects commute on every question pair in `G.questions.support`. -/
  commute_on_support : ∀ x y a b, (x, y) ∈ G.questions.support →
    Commute ((meas (false, x)).effect a) ((meas (true, y)).effect b)

namespace PCCStrategy

variable {G}

/-- Realize a `PCCStrategy` as a finite-dimensional tensor-product `QuantumStrategy` on `G.doubled`
using the maximally entangled state `|Φ_d⟩`, `meas` for Alice, and `measᵀ` for Bob. -/
noncomputable def toQuantumStrategy (S : G.PCCStrategy) :
    QuantumStrategy (Bool × X) (Bool × X) A A (Fin S.dim) (Fin S.dim) where
  state := maxEntangled (Fin S.dim)
  norm_state := by
    have : Nonempty (Fin S.dim) := ⟨⟨0, S.dim_pos⟩⟩
    exact norm_maxEntangled
  alice q := S.meas q
  bob q := (S.meas q).transpose

/-- The shared state of `S.toQuantumStrategy` is `maxEntangled (Fin S.dim)`. -/
@[simp, scoped grind =]
theorem toQuantumStrategy_state (S : G.PCCStrategy) :
    S.toQuantumStrategy.state = maxEntangled (Fin S.dim) := by
  unfold toQuantumStrategy
  rfl

/-- Alice's measurement in `S.toQuantumStrategy` is `S.meas q`. -/
@[simp, scoped grind =]
theorem toQuantumStrategy_alice (S : G.PCCStrategy) (q : Bool × X) :
    S.toQuantumStrategy.alice q = S.meas q := by
  unfold toQuantumStrategy
  rfl

/-- Bob's measurement in `S.toQuantumStrategy` is `(S.meas q).transpose`. -/
@[simp, scoped grind =]
theorem toQuantumStrategy_bob (S : G.PCCStrategy) (q : Bool × X) :
    S.toQuantumStrategy.bob q = (S.meas q).transpose := by
  unfold toQuantumStrategy
  rfl

/-- Correlation trace formula: `⟨Φ_d | E_a ⊗ F_bᵀ | Φ_d⟩ = Re Tr(E_a F_b) / d`. -/
theorem prob_eq_trace (S : G.PCCStrategy) (q₁ q₂ : Bool × X) (a b : A) :
    S.toQuantumStrategy.prob q₁ q₂ a b =
      (((S.meas q₁).effect a * (S.meas q₂).effect b).trace.re) / S.dim := by
  rw [QuantumStrategy.prob_eq]
  simp only [toQuantumStrategy, POVM.transpose_effect]
  rw [star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm, Fintype.card_fin, ← Complex.ofReal_natCast,
    Complex.div_ofReal_re]

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator in
/-- Every `PCCStrategy` is synchronous on `Bool × X`: identical questions never yield distinct
answers. -/
theorem isSynchronous (S : G.PCCStrategy) (q : Bool × X) {a b : A} (hab : a ≠ b) :
    S.toQuantumStrategy.prob q q a b = 0 := by
  have hmul : (S.meas q).effect a * (S.meas q).effect b = 0 :=
    Measurement.IsProjective.mul_eq_zero (M := (S.meas q).toMeasurement)
      (fun c => by simpa only [POVM.toMeasurement_effect] using S.isProjective q c) hab
  rw [S.prob_eq_trace, hmul, Matrix.trace_zero, Complex.zero_re, zero_div]

/-- A `PCCStrategy` wins `G.doubled` with probability `1` iff every rejected answer pair on the
support of `G.questions` has zero probability. -/
theorem winProb_eq_one_iff (S : G.PCCStrategy) :
    G.doubled.quantumWinProb S.toQuantumStrategy = 1 ↔
      ∀ x y, (x, y) ∈ G.questions.support →
        ∀ a b, ¬ G.accepts x y a b → S.toQuantumStrategy.prob (false, x) (true, y) a b = 0 := by
  change ((G.doubled.questions.bind fun q =>
      (S.toQuantumStrategy.answers q.1 q.2).map fun ab => (q, ab)).toOuterMeasure
    {z | G.doubled.AcceptsRound z}).toReal = 1 ↔ _
  rw [← ENNReal.toReal_one, ENNReal.toReal_eq_toReal_iff'
    (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ENNReal.one_ne_top,
    PMF.toOuterMeasure_apply_eq_one_iff, Set.subset_def]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, Prod.exists,
    mem_support_doubled_questions_iff]
  simp only [PMF.mem_support_iff, QuantumStrategy.answers_apply, ← QuantumStrategy.prob_eq, ne_eq,
    ENNReal.ofReal_eq_zero, not_le, Set.mem_ofPred_eq]
  constructor
  · intro h x y hxy a b hr
    exact le_antisymm
      (by_contra fun hp => hr (h _ ⟨false, x, true, y, ⟨rfl, rfl, hxy⟩, a, b,
        not_le.mp hp, rfl⟩))
      (S.toQuantumStrategy.prob_nonneg _ _ _ _)
  · rintro h _ ⟨t₁, x, t₂, y, ⟨rfl, rfl, hxy⟩, a, b, hpos, rfl⟩
    exact by_contra fun hr => (not_lt_of_ge (h x y hxy a b hr).le) hpos

/-- Push a `PCCStrategy` forward along an answer map `f : A → B` to a game `G'` sharing the same
question distribution. -/
@[expose] noncomputable def mapAnswers {B : Type*} [Fintype B] [DecidableEq B]
    {G' : TwoProverGame X X B B} (S : G.PCCStrategy) (f : A → B)
    (hq : G'.questions = G.questions) : G'.PCCStrategy where
  dim := S.dim
  dim_pos := S.dim_pos
  meas q := (S.meas q).map f
  isProjective q b := by
    have h := POVM.isProjective_map (S.meas q) (fun a => by
      simpa only [POVM.toMeasurement_effect] using S.isProjective q a) f b
    simpa only [POVM.toMeasurement_effect] using h
  commute_on_support x y b₁ b₂ hxy := by
    simp only [POVM.map_effect]
    exact Commute.sum_left _ _ _ fun a₁ _ => Commute.sum_right _ _ _ fun a₂ _ =>
      S.commute_on_support x y a₁ a₂ (hq ▸ hxy)

/-- Mapping answers preserves the local Hilbert-space dimension of a `PCCStrategy`. -/
@[simp, scoped grind =]
theorem mapAnswers_dim {B : Type*} [Fintype B] [DecidableEq B]
    {G' : TwoProverGame X X B B} (S : G.PCCStrategy) (f : A → B)
    (hq : G'.questions = G.questions) : (S.mapAnswers f hq).dim = S.dim := rfl

/-- Mapping answers post-processes each POVM in `S.meas` along `f`. -/
@[simp, scoped grind =]
theorem mapAnswers_meas {B : Type*} [Fintype B] [DecidableEq B]
    {G' : TwoProverGame X X B B} (S : G.PCCStrategy) (f : A → B)
    (hq : G'.questions = G.questions) (q : Bool × X) :
    (S.mapAnswers f hq).meas q = (S.meas q).map f := rfl

/-- Mapping answers along `f : A → B` preserves perfect winning probability when accepted pairs
remain accepted on the question support. -/
theorem winProb_mapAnswers_eq_one {B : Type*} [Fintype B] [DecidableEq B]
    {G' : TwoProverGame X X B B} (S : G.PCCStrategy) (f : A → B)
    (hq : G'.questions = G.questions)
    (hacc : ∀ x y, (x, y) ∈ G.questions.support →
      ∀ a b, G.accepts x y a b → G'.accepts x y (f a) (f b))
    (hwin : G.doubled.quantumWinProb S.toQuantumStrategy = 1) :
    G'.doubled.quantumWinProb (S.mapAnswers f hq).toQuantumStrategy = 1 := by
  have hS := (S.winProb_eq_one_iff).mp hwin
  refine ((S.mapAnswers f hq).winProb_eq_one_iff).mpr fun x y hxy b₁ b₂ hrej => ?_
  have hxy' : (x, y) ∈ G.questions.support := hq ▸ hxy
  rw [PCCStrategy.prob_eq_trace]
  refine div_eq_zero_iff.mpr (Or.inl ?_)
  have htr : (((S.mapAnswers f hq).meas (false, x)).effect b₁ *
      ((S.mapAnswers f hq).meas (true, y)).effect b₂).trace.re =
      (((S.meas (false, x)).map f).effect b₁ *
        ((S.meas (true, y)).map f).effect b₂).trace.re := rfl
  rw [htr]
  simp only [POVM.map_effect]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_eq_zero fun a₁ ha₁ => Finset.sum_eq_zero fun a₂ ha₂ => ?_
  have h1 : f a₁ = b₁ := (Finset.mem_filter.mp ha₁).2
  have h2 : f a₂ = b₂ := (Finset.mem_filter.mp ha₂).2
  have hrejG : ¬ G.accepts x y a₁ a₂ := fun h => hrej (h1 ▸ h2 ▸ hacc x y hxy' a₁ a₂ h)
  have h0 := hS x y hxy' a₁ a₂ hrejG
  rw [S.prob_eq_trace, div_eq_zero_iff] at h0
  exact h0.resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt S.dim_pos))

end PCCStrategy

/-- `G` admits a **perfect projective commuting synchronous (PCC) strategy** on `G.doubled`
([JNVWY2020, §5.1, Definition 5.11][JNVWY2020]). -/
def HasPerfectPCC (G : TwoProverGame X X A A) : Prop :=
  ∃ S : G.PCCStrategy, G.doubled.quantumWinProb S.toQuantumStrategy = 1

/-- Unfolding characterization of `HasPerfectPCC` for external `module` clients. -/
theorem hasPerfectPCC_iff (G : TwoProverGame X X A A) :
    G.HasPerfectPCC ↔ ∃ S : G.PCCStrategy, G.doubled.quantumWinProb S.toQuantumStrategy = 1 :=
  Iff.rfl

namespace HasPerfectPCC

variable {G}

/-- Construct `G.HasPerfectPCC` from an explicit winning `PCCStrategy`. -/
theorem of_pccStrategy (S : G.PCCStrategy)
    (hwin : G.doubled.quantumWinProb S.toQuantumStrategy = 1) : G.HasPerfectPCC :=
  ⟨S, hwin⟩

/-- Extract a winning `PCCStrategy` witness from `G.HasPerfectPCC`. -/
theorem exists_pccStrategy (h : G.HasPerfectPCC) :
    ∃ S : G.PCCStrategy, G.doubled.quantumWinProb S.toQuantumStrategy = 1 :=
  h

/-- A perfect PCC strategy certifies that the entangled value of `G` is `1`. -/
theorem quantumValue_eq_one (h : G.HasPerfectPCC) : G.quantumValue = 1 := by
  obtain ⟨S, hS⟩ := h
  refine le_antisymm G.quantumValue_le_one ?_
  rw [← G.quantumValue_doubled, ← hS]
  exact G.doubled.quantumWinProb_le_quantumValue S.toQuantumStrategy

/-- Any deterministic strategy that wins on every question pair in `G.questions.support` yields a
`1`-dimensional perfect PCC strategy on `G.doubled` (even when `G` is not synchronous). -/
theorem of_deterministic (ha hb : X → A)
    (h : ∀ x y, (x, y) ∈ G.questions.support → G.accepts x y (ha x) (hb y)) :
    G.HasPerfectPCC := by
  classical
  let S : G.PCCStrategy :=
    { dim := 1
      dim_pos := Nat.one_pos
      meas := fun q => POVM.const (if q.1 then hb q.2 else ha q.2)
      isProjective := fun q a => by
        dsimp only [POVM.const]
        split_ifs <;> simp
      commute_on_support := fun x y a b _ => by
        dsimp only [POVM.const]
        split_ifs <;> simp [Commute, SemiconjBy] }
  refine ⟨S, (S.winProb_eq_one_iff).mpr fun x y hxy a b hrej => ?_⟩
  rw [S.prob_eq_trace]
  have hne : a ≠ ha x ∨ b ≠ hb y := by
    by_contra hEq
    push Not at hEq
    exact hrej (hEq.1 ▸ hEq.2 ▸ h x y hxy)
  have hzero : ((S.meas (false, x)).effect a * (S.meas (true, y)).effect b) = 0 := by
    dsimp only [S, POVM.const, Bool.false_eq_true, ↓reduceIte]
    rcases hne with h1 | h1 <;> simp [h1]
  simp [hzero]

/-- Transport `HasPerfectPCC` forward along an answer map `f : A → B`. -/
theorem mapAnswers {B : Type*} [Fintype B] {G' : TwoProverGame X X B B}
    (h : G.HasPerfectPCC) (f : A → B) (hq : G'.questions = G.questions)
    (hacc : ∀ x y, (x, y) ∈ G.questions.support →
      ∀ a b, G.accepts x y a b → G'.accepts x y (f a) (f b)) :
    G'.HasPerfectPCC := by
  classical
  obtain ⟨S, hS⟩ := h
  exact ⟨S.mapAnswers f hq, S.winProb_mapAnswers_eq_one f hq hacc hS⟩

/-- Congruence of `HasPerfectPCC` under equal question laws and support-equivalent acceptance. -/
theorem congr {G₁ G₂ : TwoProverGame X X A A} (hq : G₁.questions = G₂.questions)
    (hacc : ∀ x y, (x, y) ∈ G₁.questions.support →
      ∀ a b, G₁.accepts x y a b ↔ G₂.accepts x y a b) :
    G₁.HasPerfectPCC ↔ G₂.HasPerfectPCC := by
  classical
  constructor
  · intro h
    exact h.mapAnswers id hq.symm fun x y hxy a b ha => (hacc x y hxy a b).mp ha
  · intro h
    exact h.mapAnswers id hq fun x y hxy a b ha => (hacc x y (hq ▸ hxy) a b).mpr ha

end HasPerfectPCC

end Quantum

/-! ## Non-vacuity and boundary witnesses -/

-- Non-synchronous asymmetric game (`ha () = false ≠ true = hb ()`) still has `HasPerfectPCC`.
private example :
    let G : TwoProverGame Unit Unit Bool Bool :=
      { questions := PMF.pure ((), ())
        accepts := fun _ _ a b => a = false ∧ b = true }
    G.HasPerfectPCC ∧ G.doubled.quantumValue = 1 := by
  intro G
  have h : G.HasPerfectPCC :=
    HasPerfectPCC.of_deterministic (fun _ => false) (fun _ => true) fun _ _ _ => ⟨rfl, rfl⟩
  exact ⟨h, by rw [G.quantumValue_doubled, h.quantumValue_eq_one]⟩

-- Non-degenerate `d = 2` Bell-state PCC witness using rank-1 computational-basis projectors.
private example :
    let G : TwoProverGame Unit Unit (Fin 2) (Fin 2) :=
      { questions := PMF.pure ((), ())
        accepts := fun _ _ a b => a = b }
    G.HasPerfectPCC := by
  intro G
  let S : G.PCCStrategy :=
    { dim := 2
      dim_pos := by decide
      meas := fun _ => POVM.basis
      isProjective := fun _ a => by simp [POVM.basis_effect, Matrix.single_mul_single_same]
      commute_on_support := fun _ _ a b _ => by
        ext i j
        simp only [POVM.basis_effect, Matrix.mul_apply, Matrix.single_apply]
        by_cases hab : a = b
        · subst hab
          rfl
        · have h1 : ∀ k : Fin 2, (if a = i ∧ a = k then (1 : ℂ) else 0) *
              (if b = k ∧ b = j then 1 else 0) = 0 := fun k => by
            split_ifs with h1 h2
            · exact (hab (h1.2.trans h2.1.symm)).elim
            · simp
            · simp
            · simp
          have h2 : ∀ k : Fin 2, (if b = i ∧ b = k then (1 : ℂ) else 0) *
              (if a = k ∧ a = j then 1 else 0) = 0 := fun k => by
            split_ifs with h1 h2
            · exact (hab (h2.1.trans h1.2.symm)).elim
            · simp
            · simp
            · simp
          simp [h1, h2] }
  refine ⟨S, (S.winProb_eq_one_iff).mpr fun _ _ _ a b hab => S.isSynchronous (false, ()) hab⟩

-- Failing boundary witness: an always-rejecting game has neither `HasPerfectPCC` nor value `1`.
private example :
    let G : TwoProverGame Unit Unit Bool Bool :=
      { questions := PMF.pure ((), ())
        accepts := fun _ _ _ _ => False }
    ¬ G.HasPerfectPCC := by
  intro G ⟨S, hS⟩
  have hval := HasPerfectPCC.quantumValue_eq_one ⟨S, hS⟩
  have h0 : G.quantumValue = 0 := by
    refine le_antisymm (G.quantumValue_le le_rfl fun T => ?_) G.quantumValue_nonneg
    simp [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq,
      TwoProverGame.acceptsRound_eq, G]
  linarith

/-! ## Finite-sum winning probability for uniform-seed games -/

/-- Finite-sum formula for `TwoProverGame.quantumWinProb` when `G.questions` is pushed forward
from `PMF.uniformOfFintype (Fin N)` (`NeZero N`). -/
theorem quantumWinProb_of_map_uniformFin {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {N : ℕ} [NeZero N] (G : TwoProverGame X Y A B) (pairFn : Fin N → X × Y)
    (hq : G.questions = (PMF.uniformOfFintype (Fin N)).map pairFn)
    (S : QuantumStrategy X Y A B ι κ) [∀ x y a b, Decidable (G.accepts x y a b)] :
    G.quantumWinProb S =
      (∑ r : Fin N, ∑ a : A, ∑ b : B,
        if G.accepts (pairFn r).1 (pairFn r).2 a b then
          S.prob (pairFn r).1 (pairFn r).2 a b
        else 0) / N := by
  rw [TwoProverGame.quantumWinProb, TwoProverGame.answersWinProb_eq, hq, PMF.bind_map,
    PMF.toOuterMeasure_bind_apply]
  have hnonneg (r : Fin N) : 0 ≤ ∑ a : A, ∑ b : B,
      if G.accepts (pairFn r).1 (pairFn r).2 a b then
        S.prob (pairFn r).1 (pairFn r).2 a b
      else 0 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact S.prob_nonneg _ _ _ _
      · exact le_rfl
  have hinner (r : Fin N) :
      ((S.answers (pairFn r).1 (pairFn r).2).map fun ab => (pairFn r, ab)).toOuterMeasure
        {z | G.AcceptsRound z} =
      ENNReal.ofReal (∑ a : A, ∑ b : B,
        if G.accepts (pairFn r).1 (pairFn r).2 a b then
          S.prob (pairFn r).1 (pairFn r).2 a b
        else 0) := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
      Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact S.prob_nonneg _ _ _ _
      · exact le_rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => by
      split_ifs
      · exact S.prob_nonneg _ _ _ _
      · exact le_rfl]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hacc : G.accepts (pairFn r).1 (pairFn r).2 a b
    · simp [TwoProverGame.acceptsRound_eq, hacc, QuantumStrategy.answers_apply,
        QuantumStrategy.prob, POVM.prob, POVM.kronecker]
    · simp [TwoProverGame.acceptsRound_eq, hacc]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
    hinner, ← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => hnonneg r, div_eq_inv_mul]
  ennreal_to_real
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun r _ => hnonneg r)]

end TwoProverGame

end Cslib.PCP
