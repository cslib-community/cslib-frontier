/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.BitString.BinarySymmetricChannel
public import CslibFrontier.Probability.SDPI.BinaryChannel
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Vector-Channel Strong Data Processing Inequality

Proves the tensorized strong data processing inequality comparing a product of binary symmetric
channels `N_ρ(X)` with per-coordinate correlations `ρ : Fin k → [0, 1]` against a product of
binary erasure channels `E_{ρ²}(X)` with retention probabilities `(ρ i)²`:

- `I(U; N_ρ(X)) ≤ I(U; E_{ρ²}(X))` (`mutualInfo_noisyVecChannel_le_erasureVecChannel`),
- `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))` for any `[Finite γ]` codomain
  (`conditionalEntropy_erasureVecChannel_le_noisyVecChannel`),

together with the homogeneous `Cslib.BitString.bsc` corollaries obtained by setting `ρ` constant.

## Source Correspondence

* `mutualInfo_noisyVecChannel_le_erasureVecChannel`: specializes the BSC/BEC case of
  [PolyanskiyWu2017], §6.2, Theorem 20 (which applies to general memoryless channels with
  coordinate-specific KL contraction coefficients) by induction using the chain rule and the
  single-bit bounds in `CslibFrontier.Probability.SDPI.BinaryChannel`.
* `conditionalEntropy_erasureVecChannel_le_noisyVecChannel`: arbitrary-input-law conditional-entropy
  consequence of the mutual-information bound above (compare [Samorodnitsky2016], Theorem 1.7 and
  Corollary 1.10, for the noisy-function inequality and its uniform-input Boolean consequence).

## Main definitions

* `Cslib.Probability.noisyVecChannel`: heterogeneous `k`-bit BSC `N_ρ`.
* `Cslib.Probability.erasureVecChannel`: heterogeneous `k`-bit BEC `E_η`.

## Main results

* `Cslib.Probability.mutualInfo_noisyVecChannel_le_erasureVecChannel`:
  heterogeneous BSC-vs-BEC mutual-information SDPI.
* `Cslib.Probability.conditionalEntropy_erasureVecChannel_le_noisyVecChannel`:
  heterogeneous BSC-vs-BEC conditional-entropy SDPI for arbitrary finite codomain `γ`.
* `Cslib.Probability.mutualInfo_bsc_le_erasureVecChannel`:
  homogeneous `Cslib.BitString.bsc` specialization.
* `Cslib.Probability.conditionalEntropy_erasureVecChannel_le_bsc`:
  homogeneous `Cslib.BitString.bsc` conditional-entropy specialization.

## References

* [Y. Polyanskiy and Y. Wu, *Strong Data-Processing Inequalities for Channels and Bayesian
  Networks*, Convexity and Concentration, Springer, 2017, §6.2, Theorem 20][PolyanskiyWu2017]
* [A. Samorodnitsky, *On the Entropy of a Noisy Function*, IEEE Trans. Inf. Theory 62(10),
  5446–5464, 2016, Theorem 1.7 & Corollary 1.10][Samorodnitsky2016]
-/

public section

namespace Cslib.Probability

open Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal unitInterval

section HeterogeneousSDPI

/-- Heterogeneous `k`-bit BSC channel `N_ρ(x)` with coordinate biases `ρ : Fin k → ℝ`. -/
noncomputable def noisyVecChannel (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Bool) :=
  pi fun i => noisyBitChannel (ρ i) (hρ i) (x i)

lemma noisyVecChannel_apply (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x y : Fin k → Bool) :
    noisyVecChannel k ρ hρ x y = ∏ i : Fin k, noisyBitChannel (ρ i) (hρ i) (x i) (y i) :=
  pi_apply _ _

/-- Heterogeneous `k`-bit erasure channel `E_η(x)` with keep probabilities `η : Fin k → ℝ`. -/
noncomputable def erasureVecChannel (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) : PMF (Fin k → Option Bool) :=
  pi fun i => erasureBitChannel (η i) (hη i) (x i)

lemma erasureVecChannel_apply (k : ℕ) (η : Fin k → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin k → Bool) (z : Fin k → Option Bool) :
    erasureVecChannel k η hη x z = ∏ i : Fin k, erasureBitChannel (η i) (hη i) (x i) (z i) :=
  pi_apply _ _

/-- Coordinatewise square of a `[0, 1]`-valued bias vector remains in `[0, 1]`. -/
lemma vecSq_mem_unit {k : ℕ} {ρ : Fin k → ℝ} (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, (ρ i) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun i =>
  ⟨sq_nonneg _, by nlinarith [(hρ i).1, (hρ i).2]⟩

private lemma noisyVecChannel_succ (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (x : Fin (k + 1) → Bool) :
    noisyVecChannel (k + 1) ρ hρ x =
      (noisyBitChannel (ρ 0) (hρ 0) (x 0)).bind fun y0 =>
        (noisyVecChannel k (Fin.tail ρ) (fun i => hρ i.succ) (Fin.tail x)).map (Fin.cons y0) :=
  pi_fin_succ_dep _

private lemma erasureVecChannel_succ (k : ℕ) (η : Fin (k + 1) → ℝ)
    (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1) (x : Fin (k + 1) → Bool) :
    erasureVecChannel (k + 1) η hη x =
      (erasureBitChannel (η 0) (hη 0) (x 0)).bind fun z0 =>
        (erasureVecChannel k (Fin.tail η) (fun i => hη i.succ) (Fin.tail x)).map (Fin.cons z0) :=
  pi_fin_succ_dep _

/-- Monadic Markov-kernel conditioning: if `(C, U, A) ~ M` and `B ~ K(A)` is drawn conditionally
independently of `(C, U)` given `A`, then conditioning `(C, U, B)` on a supported value `c` yields
the pushforward of `conditionalSnd M c` through `K`. -/
private lemma conditionalSnd_bind_kernel {υ α β γ : Type*}
    (M : PMF (γ × (υ × α))) (K : α → PMF β) {c : γ} (hc : (M.map Prod.fst) c ≠ 0) :
    conditionalSnd (M.bind fun q => (K q.2.2).map (q.1, q.2.1, ·)) c =
      (conditionalSnd M c).bind fun p => (K p.2).map (p.1, ·) := by
  have hrew : (M.bind fun q => (K q.2.2).map (q.1, q.2.1, ·)) =
      (M.map Prod.fst).bind fun c' =>
        ((conditionalSnd M c').bind fun p => (K p.2).map (p.1, ·)).map (c', ·) := by
    conv_lhs => rw [← bind_conditionalSnd M, PMF.bind_bind]
    congr 1 with c' : 1
    simp [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hrew, conditionalSnd_bind_pair _ _ c hc]

/-- For a joint law `P : PMF Ω`, pushing a projection `g : Ω → β` through `condLaw`/conditioning on
`f : Ω → γ` depends only on `P.map fun ω => (f ω, g ω)`. -/
private lemma map_conditionalSnd_eq {Ω β γ : Type*} (P : PMF Ω) (f : Ω → γ) (g : Ω → β)
    {c : γ} (hc : (P.map f) c ≠ 0) :
    (conditionalSnd (P.map fun ω => (f ω, ω)) c).map g =
      conditionalSnd (P.map fun ω => (f ω, g ω)) c := by
  have hpair : (P.map fun ω => (f ω, g ω)) =
      (P.map f).bind fun c' =>
        ((conditionalSnd (P.map fun ω => (f ω, ω)) c').map g).map (c', ·) := by
    have hbc := bind_conditionalSnd (P.map fun ω => (f ω, ω))
    have hfst : (P.map fun ω => (f ω, ω)).map Prod.fst = P.map f := by
      simp [PMF.map_comp, Function.comp_def]
    have hmap := congrArg (PMF.map (Prod.map id g)) hbc
    simpa [hfst, PMF.map_bind, PMF.map_comp, Function.comp_def] using hmap.symm
  rw [hpair, conditionalSnd_bind_pair _ _ c hc]

/-- Coupled joint law `(U, X, Y, Z)` with `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)`. -/
private noncomputable def coupledVecChannels (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) {υ : Type*} (μ : PMF (υ × (Fin k → Bool))) :
    PMF (υ × (Fin k → Bool) × (Fin k → Bool) × (Fin k → Option Bool)) :=
  μ.bind fun ux =>
    (noisyVecChannel k ρ hρ ux.2).bind fun y =>
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map
        fun z => (ux.1, ux.2, y, z)

@[local simp]
private lemma pmf_map_const {α β : Type*} (p : PMF α) (b : β) :
    (p.map fun _ => b) = PMF.pure b := PMF.map_const p b

@[local simp]
private lemma pmf_bind_pure {α β : Type*} (p : PMF α) (f : α → β) :
    (p.bind fun a => PMF.pure (f a)) = p.map f := rfl

private lemma coupledVecChannels_map_UY {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.1)) =
      μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·) := by
  simp [coupledVecChannels, PMF.map_bind, PMF.map_comp, Function.comp_def]

private lemma coupledVecChannels_map_UZ {υ : Type*} (k : ℕ) (ρ : Fin k → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin k → Bool))) :
    (coupledVecChannels k ρ hρ μ).map (fun t => (t.1, t.2.2.2)) =
      μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·) := by
  simp [coupledVecChannels, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]

/-- Conditioning `coupledVecChannels (k + 1)` on a supported tail `Y' = Fin.tail Y` preserves the
single-bit Markov kernels `Y₀ ~ N_{ρ₀}(X₀)` and `Z₀ ~ E_{ρ₀²}(X₀)` given `(U, X₀)`. -/
private lemma cond_vec_Y'_law {υ : Type*} (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    {y' : Fin k → Bool}
    (hy' : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => Fin.tail t.2.2.1) y' ≠ 0) :
    let cond := conditionalSnd
      ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (Fin.tail t.2.2.1, t)) y'
    let ν := cond.map fun t => (t.1, t.2.1 0)
    cond.map (fun t => (t.1, t.2.2.1 0)) =
      ν.bind (fun p => (noisyBitChannel (ρ 0) (hρ 0) p.2).map (p.1, ·)) ∧
    cond.map (fun t => (t.1, t.2.2.2 0)) =
      ν.bind (fun p => (erasureBitChannel ((ρ 0) ^ 2) (vecSq_mem_unit hρ 0) p.2).map (p.1, ·)) := by
  set C := coupledVecChannels (k + 1) ρ hρ μ
  let M : PMF ((Fin k → Bool) × (υ × Bool)) :=
    μ.bind fun ux =>
      (noisyVecChannel k (Fin.tail ρ) (fun i => hρ i.succ) (Fin.tail ux.2)).map
        fun q => (q, (ux.1, ux.2 0))
  have hM : (C.map fun t => (Fin.tail t.2.2.1, (t.1, t.2.1 0))) = M := by
    simp [C, M, coupledVecChannels, noisyVecChannel_succ, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
  have hyM : (M.map Prod.fst) y' ≠ 0 := by
    simpa [← hM, PMF.map_comp, Function.comp_def] using hy'
  have hν : (conditionalSnd (C.map fun t => (Fin.tail t.2.2.1, t)) y').map
      (fun t => (t.1, t.2.1 0)) = conditionalSnd M y' := by
    rw [map_conditionalSnd_eq C _ _ hy', hM]
  have hY : (C.map fun t => (Fin.tail t.2.2.1, (t.1, t.2.2.1 0))) =
      M.bind fun q => (noisyBitChannel (ρ 0) (hρ 0) q.2.2).map (q.1, q.2.1, ·) := by
    simp only [C, M, coupledVecChannels, noisyVecChannel_succ, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def, pmf_map_const, Fin.tail_cons, Fin.cons_zero]
    congr 1 with ux : 1
    exact PMF.bind_comm _ _ _
  have hZ : (C.map fun t => (Fin.tail t.2.2.1, (t.1, t.2.2.2 0))) =
      M.bind fun q =>
        (erasureBitChannel ((ρ 0) ^ 2) (vecSq_mem_unit hρ 0) q.2.2).map (q.1, q.2.1, ·) := by
    simp [C, M, coupledVecChannels, noisyVecChannel_succ, erasureVecChannel_succ, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.bind_const]
  refine ⟨?_, ?_⟩
  · rw [map_conditionalSnd_eq C _ _ hy', hY, conditionalSnd_bind_kernel M _ hyM, hν]
  · rw [map_conditionalSnd_eq C _ _ hy', hZ, conditionalSnd_bind_kernel M _ hyM, hν]

/-- Conditioning `coupledVecChannels (k + 1)` on a supported head erasure `Z₀ = z₀` preserves the
`k`-coordinate tail kernels `Y' ~ N_{ρ'}(X')` and `Z' ~ E_{ρ'²}(X')` given `(U, X')`. -/
private lemma cond_vec_Z0_law {υ : Type*} (k : ℕ) (ρ : Fin (k + 1) → ℝ)
    (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin (k + 1) → Bool)))
    {z0 : Option Bool}
    (hz0 : ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => t.2.2.2 0) z0 ≠ 0) :
    let cond := conditionalSnd
      ((coupledVecChannels (k + 1) ρ hρ μ).map fun t => (t.2.2.2 0, t)) z0
    let ν' := cond.map fun t => (t.1, Fin.tail t.2.1)
    let hρ' : ∀ i, Fin.tail ρ i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
    cond.map (fun t => (t.1, Fin.tail t.2.2.1)) =
      ν'.bind (fun p => (noisyVecChannel k (Fin.tail ρ) hρ' p.2).map (p.1, ·)) ∧
    cond.map (fun t => (t.1, Fin.tail t.2.2.2)) =
      ν'.bind (fun p =>
        (erasureVecChannel k (fun i => (Fin.tail ρ i) ^ 2) (vecSq_mem_unit hρ') p.2).map
          (p.1, ·)) := by
  set C := coupledVecChannels (k + 1) ρ hρ μ
  let hρ' : ∀ i, Fin.tail ρ i ∈ Set.Icc (0 : ℝ) 1 := fun i => hρ i.succ
  let M : PMF (Option Bool × (υ × (Fin k → Bool))) :=
    μ.bind fun ux =>
      (erasureBitChannel ((ρ 0) ^ 2) (vecSq_mem_unit hρ 0) (ux.2 0)).map
        fun z => (z, (ux.1, Fin.tail ux.2))
  have hM : (C.map fun t => (t.2.2.2 0, (t.1, Fin.tail t.2.1))) = M := by
    simp [C, M, coupledVecChannels, erasureVecChannel_succ, PMF.map_bind, PMF.map_comp,
      Function.comp_def, PMF.bind_const]
  have hzM : (M.map Prod.fst) z0 ≠ 0 := by
    simpa [← hM, PMF.map_comp, Function.comp_def] using hz0
  have hν' : (conditionalSnd (C.map fun t => (t.2.2.2 0, t)) z0).map
      (fun t => (t.1, Fin.tail t.2.1)) = conditionalSnd M z0 := by
    rw [map_conditionalSnd_eq C _ _ hz0, hM]
  have hY : (C.map fun t => (t.2.2.2 0, (t.1, Fin.tail t.2.2.1))) =
      M.bind fun q => (noisyVecChannel k (Fin.tail ρ) hρ' q.2.2).map (q.1, q.2.1, ·) := by
    simp only [C, M, coupledVecChannels, noisyVecChannel_succ, erasureVecChannel_succ,
      PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.bind_const,
      pmf_map_const, Fin.tail_cons, Fin.cons_zero]
    congr 1 with ux : 1
    exact PMF.bind_comm _ _ _
  have hZ : (C.map fun t => (t.2.2.2 0, (t.1, Fin.tail t.2.2.2))) =
      M.bind fun q =>
        (erasureVecChannel k (fun i => (Fin.tail ρ i) ^ 2) (vecSq_mem_unit hρ') q.2.2).map
          (q.1, q.2.1, ·) := by
    simp [C, M, coupledVecChannels, erasureVecChannel_succ, PMF.map_bind,
      PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, PMF.bind_const]
    rfl
  refine ⟨?_, ?_⟩
  · rw [map_conditionalSnd_eq C _ _ hz0, hY, conditionalSnd_bind_kernel M _ hzM, hν']
  · rw [map_conditionalSnd_eq C _ _ hz0, hZ, conditionalSnd_bind_kernel M _ hzM, hν']

private lemma mutualInfo_cond_pair_eq {Ω υ α β : Type*} [Finite υ] [Finite α] [Finite β]
    (C : PMF Ω) (U : Ω → υ) (A : Ω → α) (B : Ω → β) {b : β} (hb : (C.map B) b ≠ 0) :
    mutualInfo ((conditionalSnd (C.map fun t => (B t, t)) b).map fun t => (U t, (A t, B t))) =
      mutualInfo ((conditionalSnd (C.map fun t => (B t, t)) b).map fun t => (U t, A t)) :=
  mutualInfo_map_congr _ U (T := A) (T' := fun t => (A t, B t)) (e := (·, b))
    (fun _ _ h => (Prod.mk.inj h).1) fun t ht => by
      rw [eq_of_mem_support_conditionalSnd_map C B hb ht]

/-- Chain-rule conditioning comparison: `I(U; (A, B)) ≤ I(U; (A', B))` whenever
`I(U; A | B = b) ≤ I(U; A' | B = b)` holds for every supported `b`. -/
private lemma mutualInfo_pair_le_of_cond {Ω υ α α' β : Type*}
    [Finite υ] [Finite α] [Finite α'] [Finite β]
    (C : PMF Ω) (U : Ω → υ) (A : Ω → α) (A' : Ω → α') (B : Ω → β)
    (hle : ∀ b, (C.map B) b ≠ 0 →
      mutualInfo ((conditionalSnd (C.map fun t => (B t, t)) b).map fun t => (U t, A t)) ≤
        mutualInfo ((conditionalSnd (C.map fun t => (B t, t)) b).map fun t => (U t, A' t))) :
    mutualInfo (C.map fun t => (U t, (A t, B t))) ≤
      mutualInfo (C.map fun t => (U t, (A' t, B t))) := by
  classical
  let := Fintype.ofFinite β
  rw [mutualInfo_map_eq_add_sum C U (fun t => (A t, B t)) B Prod.snd (fun _ => rfl),
    mutualInfo_map_eq_add_sum C U (fun t => (A' t, B t)) B Prod.snd (fun _ => rfl)]
  refine add_le_add_right (Finset.sum_le_sum fun b _ => ?_) _
  by_cases hb : (C.map B) b = 0
  · simp [hb]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  rw [mutualInfo_cond_pair_eq C U A B hb, mutualInfo_cond_pair_eq C U A' B hb]
  exact hle b hb

/-- Heterogeneous SDPI for mutual information: for `Y ~ N_ρ(X)` and `Z ~ E_{ρ²}(X)` with
coordinate biases `ρ : Fin k → [0, 1]`, we have `I(U; Y) ≤ I(U; Z)`. -/
theorem mutualInfo_noisyVecChannel_le_erasureVecChannel {υ : Type*} [Finite υ]
    (k : ℕ) (ρ : Fin k → ℝ) (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1)
    (μ : PMF (υ × (Fin k → Bool))) :
    mutualInfo (μ.bind fun ux => (noisyVecChannel k ρ hρ ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux =>
        (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) ux.2).map (ux.1, ·)) := by
  induction k with
  | zero =>
    have h0 {α : Type} [Finite α] [Subsingleton α] (m : PMF (υ × α)) : mutualInfo m = 0 :=
      le_antisymm ((mutualInfo_le_entropy_map_snd m).trans_eq <|
        entropy_eq_zero_of_subsingleton_support _ fun a _ b _ => Subsingleton.elim a b)
        (mutualInfo_nonneg m)
    rw [h0, h0]
  | succ k ih =>
    set C := coupledVecChannels (k + 1) ρ hρ μ
    rw [← coupledVecChannels_map_UY (k + 1) ρ hρ μ, ← coupledVecChannels_map_UZ (k + 1) ρ hρ μ,
      ← mutualInfo_map_congr C Prod.fst (T := fun t => t.2.2.1)
        (T' := fun t => (t.2.2.1 0, Fin.tail t.2.2.1))
        (Fin.consEquiv fun _ : Fin (k + 1) => Bool).symm.injective (fun _ _ => rfl),
      ← mutualInfo_map_congr C Prod.fst (T := fun t => t.2.2.2)
        (T' := fun t => (t.2.2.2 0, Fin.tail t.2.2.2))
        (Fin.consEquiv fun _ : Fin (k + 1) => Option Bool).symm.injective (fun _ _ => rfl)]
    have hstep1 := mutualInfo_pair_le_of_cond C Prod.fst
      (fun t => t.2.2.1 0) (fun t => t.2.2.2 0) (fun t => Fin.tail t.2.2.1) fun y' hy' => by
        obtain ⟨hY, hZ⟩ := cond_vec_Y'_law k ρ hρ μ hy'
        dsimp only [C]; rw [hY, hZ, mutualInfo_erasureBit_eq]
        exact mutualInfo_noisyBit_le _ (ρ 0) (hρ 0)
    have hstep2 := mutualInfo_pair_le_of_cond C Prod.fst
      (fun t => Fin.tail t.2.2.1) (fun t => Fin.tail t.2.2.2) (fun t => t.2.2.2 0) fun z0 hz0 => by
        obtain ⟨hY, hZ⟩ := cond_vec_Z0_law k ρ hρ μ hz0
        dsimp only [C]; rw [hY, hZ]
        exact ih (Fin.tail ρ) (fun i => hρ i.succ) _
    refine hstep1.trans ?_
    rwa [← mutualInfo_map_congr C Prod.fst (T := fun t => (Fin.tail t.2.2.1, t.2.2.2 0))
        (T' := fun t => (t.2.2.2 0, Fin.tail t.2.2.1)) Prod.swap_injective (fun _ _ => rfl),
      ← mutualInfo_map_congr C Prod.fst (T := fun t => (Fin.tail t.2.2.2, t.2.2.2 0))
        (T' := fun t => (t.2.2.2 0, Fin.tail t.2.2.2)) Prod.swap_injective (fun _ _ => rfl)]
      at hstep2

private lemma mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy
    {α β γ : Type*} [Finite β] [Finite γ]
    (μ : PMF α) (g : α → γ) (K : α → PMF β) :
    mutualInfo ((μ.map fun x => (g x, x)).bind fun ux => (K ux.2).map (ux.1, ·)) =
      entropy (μ.map g) - conditionalEntropy (μ.bind fun x => (K x).map (·, g x)) := by
  let joint := (μ.map fun x => (g x, x)).bind fun ux => (K ux.2).map (ux.1, ·)
  have hswap : joint.map Prod.swap = μ.bind fun x => (K x).map (·, g x) := by
    simp [joint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hfst : joint.map Prod.fst = μ.map g := by
    simp [joint, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [← mutualInfo_map_swap, mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy,
    PMF.map_comp, show Prod.snd ∘ Prod.swap = Prod.fst from rfl, hfst, hswap]

/-- Heterogeneous SDPI for conditional entropy: for any function `g : (Fin k → Bool) → γ`
into a finite codomain `γ` and `ρ : Fin k → [0, 1]`, `H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | N_ρ(X))`. -/
theorem conditionalEntropy_erasureVecChannel_le_noisyVecChannel {γ : Type*} [Finite γ]
    (k : ℕ) (ρ : Fin k → ℝ) (hρ : ∀ i, ρ i ∈ Set.Icc (0 : ℝ) 1)
    (g : (Fin k → Bool) → γ) (μ : PMF (Fin k → Bool)) :
    let jointZ := μ.bind fun x =>
      (erasureVecChannel k (fun i => (ρ i) ^ 2) (vecSq_mem_unit hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (noisyVecChannel k ρ hρ x).map (·, g x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro jointZ jointY
  have hsdpi := mutualInfo_noisyVecChannel_le_erasureVecChannel k ρ hρ (μ.map fun x => (g x, x))
  rw [mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy,
    mutualInfo_bind_map_eq_entropy_sub_conditionalEntropy] at hsdpi
  linarith

/-- Homogeneous `n`-bit BSC coincides with `noisyVecChannel` at constant bias `ρ`. -/
private lemma bsc_eq_noisyVecChannel (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin n → Bool) :
    Cslib.BitString.bsc ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩ x =
      noisyVecChannel n (fun _ => ρ) (fun _ => hρ) x := by
  rw [Cslib.BitString.bsc_eq_map, Cslib.BitString.bscNoise_eq_pi, noisyVecChannel]
  ext y
  rw [PMF.map_apply, tsum_fintype, pi_apply]
  have huniq (e : Fin n → Bool) : y = x + e ↔ e = x + y := by
    have hbool : ∀ a b c : Bool, a = b + c ↔ c = b + a := by decide
    exact ⟨fun h => funext fun i => (hbool ..).mp (congrFun h i),
      fun h => funext fun i => (hbool ..).mp (congrFun h i)⟩
  simp_rw [huniq]
  rw [Fintype.sum_eq_single (x + y) fun e he => ite_eq_right fun h => absurd h he]
  simp only [↓reduceIte, pi_apply]
  refine Finset.prod_congr rfl fun i _ =>
    (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [noisyBitChannel_apply_toReal, coin_apply_toReal, show (x + y) i = xor (x i) (y i) from rfl]
  cases x i <;> cases y i <;> simp <;> ring

/-- Homogeneous `n`-bit BSC-vs-BEC mutual-information SDPI: for `Y ~ bsc ((1 - ρ) / 2) X` and
`Z ~ E_{ρ²}(X)`, `I(U; Y) ≤ I(U; Z)`. -/
theorem mutualInfo_bsc_le_erasureVecChannel {υ : Type*} [Finite υ]
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (μ : PMF (υ × (Fin n → Bool))) :
    let p : I := ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩
    mutualInfo (μ.bind fun ux => (Cslib.BitString.bsc p ux.2).map (ux.1, ·)) ≤
      mutualInfo (μ.bind fun ux =>
        (erasureVecChannel n (fun _ => ρ ^ 2) (vecSq_mem_unit fun _ => hρ) ux.2).map
          (ux.1, ·)) := by
  intro p
  simpa only [p, bsc_eq_noisyVecChannel n ρ hρ] using
    mutualInfo_noisyVecChannel_le_erasureVecChannel n (fun _ => ρ) (fun _ => hρ) μ

/-- Homogeneous `n`-bit BSC-vs-BEC conditional-entropy SDPI for any finite codomain `γ`:
`H(g(X) | E_{ρ²}(X)) ≤ H(g(X) | bsc ((1 - ρ) / 2) X)`. -/
theorem conditionalEntropy_erasureVecChannel_le_bsc {γ : Type*} [Finite γ]
    (n : ℕ) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (g : (Fin n → Bool) → γ)
    (μ : PMF (Fin n → Bool)) :
    let p : I := ⟨(1 - ρ) / 2, by linarith [hρ.1, hρ.2], by linarith [hρ.1, hρ.2]⟩
    let jointZ := μ.bind fun x =>
      (erasureVecChannel n (fun _ => ρ ^ 2) (vecSq_mem_unit fun _ => hρ) x).map (·, g x)
    let jointY := μ.bind fun x => (Cslib.BitString.bsc p x).map (·, g x)
    conditionalEntropy jointZ ≤ conditionalEntropy jointY := by
  intro p jointZ jointY
  simpa only [jointY, p, bsc_eq_noisyVecChannel n ρ hρ] using
    conditionalEntropy_erasureVecChannel_le_noisyVecChannel n (fun _ => ρ) (fun _ => hρ) g μ

end HeterogeneousSDPI

end Cslib.Probability
