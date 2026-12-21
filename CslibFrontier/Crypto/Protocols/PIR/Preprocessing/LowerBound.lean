/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Shearer
import CslibFrontier.Probability.UniformOrder
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Convex.Jensen

/-!
# Non-Adaptive Space–Time Lower Bound for Preprocessing PIR

This module proves an **original standalone information-theoretic lower bound** on
`Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme` (the client-preprocessing single-server PIR model
following [ZhouParkZhengShi2024]), restricted to **non-adaptive** server probing
(`NonAdaptiveProbing`) and **exact index-hiding single-query privacy** (`IsSingleQueryPrivate`). It
is motivated by the offline/online PIR space–time tradeoff problem of [CorriganGibbsKogan2020]
(which treats general adaptive probing) and earlier server-side preprocessing bounds of
[BeimelIshaiMalkin2000], and is **not** a formalization of a cited theorem from either paper.

For databases `x : ι → Bool` with `n = |ι|`, hint space `H` (`S = log₂ |H|` bits), and server
probing at most `T` database positions non-adaptively per online query, exact index-hiding
single-query privacy forces `∑ i, (1 - h₂(δᵢ)) ≤ S * (T + 1) + T`, where `δᵢ` is the single-query
error probability at index `i` and `h₂(e) = Real.binEntropy e / Real.log 2` is the binary entropy
in bits. When every single-query error probability is zero, `n ≤ ⌈log₂ |H|⌉ * (T + 1) + T`.

The proof is elementary and has no slack. Let `X` be a uniform database and `H` the hint. For a
uniformly random ordering `σ` of `ι`, the chain rule (`entropy_map_restrict_eq_sum` from
`CslibFrontier.Probability.Shearer`) gives `∑ i, (1 - H(Xᵢ | H, X_{<σ i})) = n - H(X | H) ≤ S` for
every `σ`. If the query for index `i` probes a set `P ∌ i`, then with probability
`1 / (|P| + 1) ≥ 1 / (T + 1)` over `σ` every probed position precedes `i`; on that event,
conditioning reduces entropy (`conditionalEntropy_map_restrict_le`) and Fano's inequality bounds
`H(Xᵢ | H, X_{<σ i})` by `h₂` of the decoding error. Averaging, applying Jensen's inequality to
`h₂`, and using index-hiding single-query privacy to equate each index's marginal probe law with a
fixed reference index `i₀` (giving `∑ i, Pr[i ∈ probes] = E[|probes|] ≤ T`) yields the bound.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Preprocessing.NonAdaptiveProbing`: a bound `T` on the database
  positions probed by the server per query.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb`: the error probability of a
  single online query on a uniformly random database.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.IsSingleQueryPrivate`: for every database `x`, the
  first online query message has the same distribution for all queried indices `i, j`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Preprocessing.singleQueryErrorProb_eq_zero_of_isCorrect`,
  `Cslib.Crypto.Protocols.PIR.Preprocessing.isSingleQueryPrivate_of_isPerfectlyPrivate`:
  multi-query correctness and adaptive perfect privacy specialize to the single-query notions.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_avg`:
  `∑ i, (1 - h₂(δᵢ)) ≤ log₂ |H| * (T + 1) + T`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound`:
  `n * (1 - h₂(δ)) ≤ log₂ |H| * (T + 1) + T` for errors at most `δ ≤ 1 / 2`.
* `Cslib.Crypto.Protocols.PIR.Preprocessing.preprocessingPIR_lowerBound_perfect`:
  `n ≤ Nat.clog 2 |H| * (T + 1) + T` under zero single-query error at every index.

## References

* [H. Corrigan-Gibbs and D. Kogan, *Private Information Retrieval with Sublinear Online
  Time*][CorriganGibbsKogan2020] (motivation: general adaptive-probing offline/online PIR).
* [A. Beimel, Y. Ishai, and T. Malkin, *Reducing the Servers Computation in Private Information
  Retrieval: PIR with Preprocessing*][BeimelIshaiMalkin2000] (historical context: server-side
  preprocessing bounds).
* [M. Zhou, A. Park, W. Zheng, and E. Shi, *Piano: Extremely Simple, Single-Server PIR with
  Sublinear Server Computation*][ZhouParkZhengShi2024].
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Preprocessing

open _root_.Finset Cslib Cslib.Probability.PMF

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates strictly before `i` in the ordering `σ`. -/
private def before (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  univ.filter fun j => σ j < σ i

/-- The conditional entropy of the bit `x i` given the restriction of `x` to `s`, under `μ`. -/
private noncomputable def condBit (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) : ℝ :=
  conditionalEntropy (μ.map fun x => (s.restrict x, x i))

omit [DecidableEq ι] in
/-- Chain rule along the ordering `σ`: `H(X) = ∑ i, H(Xᵢ | X_{before σ i})`. -/
private theorem entropy_eq_sum_condBit (μ : PMF (ι → Bool)) (σ : ι ≃ Fin (Fintype.card ι)) :
    entropy μ = ∑ i, condBit μ (before σ i) i := by
  let _ : LinearOrder ι := LinearOrder.lift' σ σ.injective
  rw [← entropy_map_restrict_univ μ, entropy_map_restrict_eq_sum μ univ]
  rfl

/-- Among the orderings of `ι`, a `1 / (|P| + 1)` fraction place every element of `P` before
`i ∉ P`, directly specializing `Cslib.Probability.card_filter_greatest_mul_card`. -/
private theorem card_le_mul_card_good (P : Finset ι) (i : ι) (hi : i ∉ P) :
    Fintype.card (ι ≃ Fin (Fintype.card ι)) ≤
      (P.card + 1) * (univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => P ⊆ before σ i).card := by
  have h := Cslib.Probability.card_filter_greatest_mul_card (β := Fin (Fintype.card ι))
    (S := insert i P) (mem_insert_self i P)
  have hfilt : (univ.filter fun σ : ι ≃ Fin (Fintype.card ι) =>
        ∀ w ∈ insert i P, w ≠ i → σ w < σ i) =
      univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => P ⊆ before σ i := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp, ne_eq,
      not_true_eq_false, IsEmpty.forall_iff, true_and, subset_iff, before]
    exact ⟨fun h w hw => h w hw fun hwi => hi (hwi ▸ hw), fun h w hw _ => h hw⟩
  rw [hfilt, card_insert_of_notMem hi, mul_comm] at h
  exact h.ge

/-- Binary entropy in bits. -/
private noncomputable def h2 (e : ℝ) : ℝ := Real.binEntropy e / Real.log 2

private theorem h2_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : 0 ≤ h2 e :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg one_le_two)

private theorem h2_le_one (e : ℝ) : h2 e ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

/-- The probability under `μ` that the decoder `φ.1` misreads the bit `x i`. -/
private noncomputable def errProb (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : ℝ :=
  (μ.toOuterMeasure {x | φ.1 x ≠ x i}).toReal

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_nonneg (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : 0 ≤ errProb μ φ i :=
  ENNReal.toReal_nonneg

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_le_one (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : errProb μ φ i ≤ 1 := by
  simpa [errProb] using ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one μ _)

omit [DecidableEq ι] in
private theorem condBit_le_one (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) :
    condBit μ s i ≤ 1 :=
  conditionalEntropy_bool_le_one _

omit [DecidableEq ι] in
/-- Conditioning on more coordinates and Fano's inequality: if every coordinate probed by the
decoder `φ.1` lies in `B`, then `H(Xᵢ | X_B) ≤ h₂(Pr[φ.1 X ≠ Xᵢ])`. -/
private theorem condBit_le_h2 (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) {B : Finset ι} (hPB : φ.2 ⊆ B)
    (hdep : ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    condBit μ B i ≤ h2 (errProb μ φ i) := by
  classical
  let dec : (↥φ.2 → Bool) → Bool :=
    fun y => φ.1 fun j => if hj : j ∈ φ.2 then y ⟨j, hj⟩ else false
  have h2' := conditionalEntropy_map_le_binEntropy_add_mul_logb μ (fun x => x i) φ.2.restrict dec
  have hset : {ω | dec (φ.2.restrict ω) ≠ ω i} = {x | φ.1 x ≠ x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, dec]
    rw [hdep _ ω fun j hj => by simp [hj]]
  have hlog : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by norm_num
  rw [hset, hlog, mul_zero, add_zero] at h2'
  exact (conditionalEntropy_map_restrict_le μ hPB i).trans h2'

/-- The per-hint core inequality: averaging over a uniformly random ordering `σ` of `ι`, the
information `1 - H(Xᵢ | X_{before σ i})` is at least `1 / (T + 1)` times the decoding advantage
`1 - h₂(err)` of a decoder probing at most `T` coordinates other than `i`. -/
private theorem perHint_bound (μ : PMF (ι → Bool)) (ν : PMF (((ι → Bool) → Bool) × Finset ι))
    (T : ℕ) (i : ι)
    (hν : ∀ φ ∈ ν.support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    ∑ φ, (ν φ).toReal * ((1 - h2 (errProb μ φ i)) - if i ∈ φ.2 then 1 else 0) ≤
      ((T : ℝ) + 1) * ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i)) /
        Fintype.card (ι ≃ Fin (Fintype.card ι))) := by
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set Sc := ∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hS0 : 0 ≤ Sc := sum_nonneg fun σ _ => sub_nonneg.mpr (condBit_le_one _ _ _)
  have hR0 : 0 ≤ ((T : ℝ) + 1) * (Sc / N) := by positivity
  calc _ ≤ ∑ φ, (ν φ).toReal * (((T : ℝ) + 1) * (Sc / N)) := by
        refine sum_le_sum fun φ _ => ?_
        by_cases hφ : ν φ = 0
        · simp [hφ]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        obtain ⟨hcard, hdep⟩ := hν φ ((PMF.mem_support_iff _ _).mpr hφ)
        set e := errProb μ φ i
        have hh0 : 0 ≤ h2 e := h2_nonneg (errProb_nonneg _ _ _) (errProb_le_one _ _ _)
        have hh1 : h2 e ≤ 1 := h2_le_one e
        by_cases hiφ : i ∈ φ.2
        · simp only [hiφ, ite_true]
          linarith
        · simp only [hiφ, ite_false, sub_zero]
          set G := univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => φ.2 ⊆ before σ i
          have hsumG : (G.card : ℝ) * (1 - h2 e) ≤ Sc :=
            calc (G.card : ℝ) * (1 - h2 e) = ∑ _σ ∈ G, (1 - h2 e) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ ∑ σ ∈ G, (1 - condBit μ (before σ i) i) := sum_le_sum fun σ hσ => by
                  linarith [condBit_le_h2 μ φ i (mem_filter.mp hσ).2 hdep]
              _ ≤ Sc := sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  (fun σ _ _ => sub_nonneg.mpr (condBit_le_one _ _ _))
          have hgood' : (N : ℝ) ≤ ((T : ℝ) + 1) * G.card := by
            exact_mod_cast (card_le_mul_card_good φ.2 i hiφ).trans
              (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard 1))
          rw [mul_div_assoc', le_div_iff₀ hN]
          nlinarith [mul_le_mul_of_nonneg_left hgood' (show 0 ≤ 1 - h2 e by linarith),
            mul_le_mul_of_nonneg_left hsumG (show (0 : ℝ) ≤ (T : ℝ) + 1 by positivity)]
    _ = ((T : ℝ) + 1) * (Sc / N) := by rw [← sum_mul, sum_toReal, one_mul]

end Core

/-- Jensen's inequality for the binary entropy (in bits). -/
private theorem sum_mul_h2_le {α : Type} [Fintype α] (w e : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (he : ∀ a, 0 ≤ e a ∧ e a ≤ 1) :
    ∑ a, w a * h2 (e a) ≤ h2 (∑ a, w a * e a) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := univ)
    (fun a _ => hw0 a) hw1 (fun a _ => Set.mem_Icc.mpr (he a))
  simp only [smul_eq_mul] at h
  simp only [h2, mul_div_assoc']
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

/-- A **non-adaptive `T`-probe** structure on a client-preprocessing PIR scheme: each online query
`q` determines a set `probes q` of at most `T` database positions, and the server's answer to `q`
depends only on the database bits at those positions. -/
structure NonAdaptiveProbing {ι H R Q A : Type} (scheme : Scheme ι H R Q A) (T : ℕ) where
  /-- The database positions read by the server on query `q`. -/
  probes : Q → Finset ι
  /-- Every query probes at most `T` positions. -/
  card_probes_le : ∀ q, (probes q).card ≤ T
  /-- The answer to `q` depends only on the database bits at `probes q`. -/
  answer_depends_on_probes : ∀ (x x' : ι → Bool) (q : Q), (∀ i ∈ probes q, x i = x' i) →
    scheme.answer x q = scheme.answer x' q

variable {ι H R Q A : Type}

/-- The **single-query error probability** at index `i`: for a uniformly random database
`X ← U(ι → Bool)`, hint `h ← preprocess X` and query `(r, q) ← query h i`, the probability that
`reconstruct r (answer X q) ≠ X i`. -/
@[expose] noncomputable def singleQueryErrorProb [Fintype ι] [DecidableEq ι]
    (scheme : Scheme ι H R Q A) (i : ι) : ℝ :=
  (((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).bind fun h =>
      (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
        decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) true).toReal

/-- **Index-hiding single-query privacy**: for every database `x`, the distribution of the first
online query message (after `preprocess x`) does not depend on the queried index `i`. -/
@[expose] def IsSingleQueryPrivate (scheme : Scheme ι H R Q A) : Prop :=
  ∀ (x : ι → Bool) (i j : ι),
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h i
      pure q) =
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h j
      pure q)

/-- A perfectly correct scheme has zero single-query error at every index. -/
theorem singleQueryErrorProb_eq_zero_of_isCorrect [Fintype ι] [DecidableEq ι]
    {scheme : Scheme ι H R Q A} (hc : scheme.IsCorrect) (i : ι) :
    singleQueryErrorProb scheme i = 0 := by
  rw [singleQueryErrorProb, ENNReal.toReal_eq_zero_iff]
  left
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  supp_cases hmem with ⟨x, h, hh, ⟨r, q⟩, hrq, herr⟩
  obtain ⟨h', hh'⟩ := (ProbComp.eval
    (scheme.refresh h i r (scheme.reconstruct r (scheme.answer x q)))).support_nonempty
  have hrun := (Scheme.isCorrect_iff scheme).mp hc x [i]
    [scheme.reconstruct r (scheme.answer x q)] (by
      simp only [Scheme.runQueries, Scheme.runQueriesFrom, Scheme.step, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
      exact ⟨h, hh, _, ⟨_, ⟨(r, q), hrq, h', hh', rfl⟩, _, rfl, rfl⟩, rfl⟩)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrun
  simp [hrun] at herr

/-- Adaptive perfect privacy (`Scheme.IsPerfectlyPrivate`, hence also
`Scheme.IsPerfectlyPrivateWith` via `IsPerfectlyPrivateWith.isPerfectlyPrivate`) implies
index-hiding single-query privacy. -/
theorem isSingleQueryPrivate_of_isPerfectlyPrivate {scheme : Scheme ι H R Q A}
    (hpriv : scheme.IsPerfectlyPrivate) : IsSingleQueryPrivate scheme := by
  obtain ⟨sim, hsim⟩ := hpriv
  have heq : ∀ (x : ι → Bool) (i : ι),
      ProbComp.eval (do
        let h ← scheme.preprocess x
        let (_, q) ← scheme.query h i
        pure q) = ProbComp.eval sim := fun x i => by
    let adv : AdaptiveServer ι Q A (Option Q) :=
      ⟨fun st => pure (st, i), fun _ q => pure (some q, scheme.answer x q)⟩
    have hv := hsim (Option Q) adv x 1 none
    apply map_injective (Option.some_injective Q)
    convert hv using 1
    · simp only [Scheme.realAdaptiveView, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, adv,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_bind, PMF.bind_const, PMF.map, Function.comp_def]
    · simp [idealAdaptiveView, idealAdaptiveStep, adv]
  exact fun x i j => (heq x i).trans (heq x j).symm

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- The joint law of the hint and a uniformly random database. -/
private noncomputable def hintJoint (scheme : Scheme ι H R Q A) : PMF (H × (ι → Bool)) :=
  ((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).map (x, ·)).map Prod.swap

/-- The finite law of the decoder and probe set used by the online query at index `i`. -/
private noncomputable def probeKernel (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    PMF (((ι → Bool) → Bool) × Finset ι) :=
  (ProbComp.eval (scheme.query h i)).map fun (r, q) =>
    (fun x => scheme.reconstruct r (scheme.answer x q), probing.probes q)

omit [Fintype ι] [DecidableEq ι] [Fintype H] in
private theorem probeKernel_support (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    ∀ φ ∈ (probeKernel scheme probing i h).support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x' := by
  intro φ hφ
  supp_cases hφ [probeKernel] with ⟨⟨r, q⟩, -, rfl⟩
  refine ⟨probing.card_probes_le q, fun x x' hxx' => ?_⟩
  simp only
  rw [probing.answer_depends_on_probes x x' q hxx']

/-- Disintegration of the hint/database joint law. -/
private theorem sum_hintJoint (scheme : Scheme ι H R Q A) (G : H → (ι → Bool) → ℝ) :
    ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * G h x =
      ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * G h x := by
  have hJ : ∀ h x, (((hintJoint scheme).map Prod.fst) h).toReal *
      (conditionalSnd (hintJoint scheme) h x).toReal =
        (uniformOfFintype (ι → Bool) x).toReal *
          (ProbComp.eval (scheme.preprocess x) h).toReal := by
    intro h x
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, ← ENNReal.toReal_mul]
    congr 1
    rw [hintJoint, show (Prod.swap : (ι → Bool) × H → H × (ι → Bool)) =
      ⇑(Equiv.prodComm (ι → Bool) H) from rfl, map_equiv_apply]
    exact bind_map_prodMk_apply _ _ (x, h)
  calc _ = ∑ h, ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ((ProbComp.eval (scheme.preprocess x) h).toReal * G h x) := by
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, hJ, mul_assoc]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

/-- The single-query error probability as an average of per-hint decoding errors. -/
private theorem singleQueryErrorProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) :
    singleQueryErrorProb scheme i =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          errProb (conditionalSnd (hintJoint scheme) h) φ i := by
  classical
  have hmap : ∀ x h, ((ProbComp.eval (scheme.query h i)).map fun (r, q) =>
      decide (scheme.reconstruct r (scheme.answer x q) ≠ x i)) =
      (probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i)) := by
    intro x h
    rw [probeKernel, PMF.map_comp]
    rfl
  have hind : ∀ x h,
      (((probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i))) true).toReal =
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          (if φ.1 x ≠ x i then (1 : ℝ) else 0) := by
    intro x h
    rw [map_apply_toReal]
    refine sum_congr rfl fun φ _ => ?_
    by_cases hφ : φ.1 x = x i <;> simp [hφ]
  rw [singleQueryErrorProb]
  simp only [hmap]
  rw [bind_apply_toReal]
  simp only [bind_apply_toReal, hind]
  rw [← sum_hintJoint]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  simp only [errProb, toOuterMeasure_toReal_eq_sum_ite, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => sum_congr rfl fun x _ => ?_
  by_cases hx : φ.1 x = x i <;> simp [hx, mul_comm]

/-- Marginal first-query distribution at a reference index `i₀` over a uniform database. -/
private noncomputable def refQueryLaw (scheme : Scheme ι H R Q A) (i₀ : ι) : PMF Q :=
  (uniformOfFintype (ι → Bool)).bind fun x =>
    ProbComp.eval (do
      let h ← scheme.preprocess x
      let (_, q) ← scheme.query h i₀
      pure q)

/-- Under index-hiding privacy, the probability that the reference query probes `i` equals the
hint-averaged probability that querying `i` probes `i`. -/
private theorem refProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) (i₀ i : ι) :
    ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
        (if i ∈ s then (1 : ℝ) else 0) =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) := by
  have hlaw : (refQueryLaw scheme i₀).map probing.probes =
      (uniformOfFintype (ι → Bool)).bind fun x =>
        (ProbComp.eval (scheme.preprocess x)).bind fun h =>
          (probeKernel scheme probing i h).map Prod.snd := by
    rw [refQueryLaw, PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [hpriv x i₀ i, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg _ (funext fun h => ?_)
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, probeKernel,
      PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [hlaw, sum_bind_mul]
  have hx : ∀ x, ∑ s, (((ProbComp.eval (scheme.preprocess x)).bind fun h =>
        (probeKernel scheme probing i h).map Prod.snd) s).toReal * (if i ∈ s then (1 : ℝ) else 0) =
      ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) :=
    fun x => by
      rw [sum_bind_mul]
      exact sum_congr rfl fun h _ => congrArg _ (sum_map_mul _ _ _)
  simp_rw [hx]
  rw [← sum_hintJoint]
  simp only [← sum_mul, sum_toReal, one_mul]

omit [Fintype H] in
/-- The expected number of probes of any query distribution is at most `T`. -/
private theorem sum_queryProb_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (μ : PMF Q) :
    ∑ i, ∑ s, ((μ.map probing.probes) s).toReal * (if i ∈ s then (1 : ℝ) else 0) ≤ T := by
  rw [sum_comm]
  calc _ = ∑ s, ((μ.map probing.probes) s).toReal * (s.card : ℝ) :=
        sum_congr rfl fun s _ => by
          rw [← mul_sum]
          simp
    _ ≤ ∑ s, ((μ.map probing.probes) s).toReal * T := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : (μ.map probing.probes) s = 0
        · simp [hs]
        obtain ⟨q, -, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hs)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast probing.card_probes_le q)
          ENNReal.toReal_nonneg
    _ = T := by rw [← sum_mul, sum_toReal, one_mul]

/-- The hint leaves at least `n - log₂ |H|` bits of entropy in the database. -/
private theorem card_sub_logb_le (scheme : Scheme ι H R Q A) :
    (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card H) ≤
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        entropy (conditionalSnd (hintJoint scheme) h) := by
  rw [← conditionalEntropy_eq_sum, conditionalEntropy]
  have h1 := entropy_map_le (hintJoint scheme) Prod.snd
  have h2 : (hintJoint scheme).map Prod.snd = uniformOfFintype (ι → Bool) := by
    rw [hintJoint, PMF.map_comp]
    exact map_fst_bind_pair _ _
  have h3 : entropy (uniformOfFintype (ι → Bool)) = Fintype.card ι := by
    rw [entropy_uniform]
    simp [Real.logb_pow]
  have h4 := entropy_le_log_card ((hintJoint scheme).map Prod.fst)
  rw [h2, h3] at h1
  linarith

/-- Per-index decoding advantage minus probing probability, reduced to a hint average via Jensen. -/
private theorem index_advantage_sub_probe_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) (i₀ i : ι) :
    (1 - h2 (singleQueryErrorProb scheme i)) -
        ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
          (if i ∈ s then (1 : ℝ) else 0) ≤
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          ((1 - h2 (errProb (conditionalSnd (hintJoint scheme) h) φ i)) -
            if i ∈ φ.2 then 1 else 0) := by
  set p := (hintJoint scheme).map Prod.fst
  set μ := conditionalSnd (hintJoint scheme)
  set K := probeKernel scheme probing i
  have hjensen : ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal * h2 (errProb (μ h) φ i) ≤
      h2 (singleQueryErrorProb scheme i) := by
    rw [singleQueryErrorProb_eq scheme probing i]
    have hw1 : ∑ a : H × (((ι → Bool) → Bool) × Finset ι),
        (p a.1).toReal * (K a.1 a.2).toReal = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, sum_toReal, mul_one]
    have := sum_mul_h2_le (fun a : H × (((ι → Bool) → Bool) × Finset ι) =>
        (p a.1).toReal * (K a.1 a.2).toReal) (fun a => errProb (μ a.1) a.2 i)
      (fun a => by positivity) hw1 (fun a => ⟨errProb_nonneg _ _ _, errProb_le_one _ _ _⟩)
    simpa only [Fintype.sum_prod_type, mul_sum, mul_assoc] using this
  have hPri := refProb_eq scheme probing hpriv i₀ i
  have hexpand : ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal *
      ((1 - h2 (errProb (μ h) φ i)) - if i ∈ φ.2 then 1 else 0) =
      1 - ∑ h, (p h).toReal * ∑ φ, (K h φ).toReal * h2 (errProb (μ h) φ i) -
        ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
          (if i ∈ s then (1 : ℝ) else 0) := by
    rw [hPri]
    simp only [mul_sub, sum_sub_distrib, mul_one, sum_toReal, p, K]
  rw [hexpand]
  linarith

/-- Total hint information budget averaged over all orderings `σ` of `ι`. -/
private theorem sum_condBit_budget_le (scheme : Scheme ι H R Q A) (T : ℕ) :
    ∑ i, ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * (((T : ℝ) + 1) *
      ((∑ σ : ι ≃ Fin (Fintype.card ι),
          (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i)) /
        Fintype.card (ι ≃ Fin (Fintype.card ι)))) ≤
      ((T : ℝ) + 1) * Real.logb 2 (Fintype.card H) := by
  set p := (hintJoint scheme).map Prod.fst
  set μ := conditionalSnd (hintJoint scheme)
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set S := Real.logb 2 (Fintype.card H)
  have hN : (0 : ℝ) < N := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hσ : ∀ σ : ι ≃ Fin (Fintype.card ι),
      ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) ≤ S := fun σ => by
    calc _ ≤ ∑ h, (p h).toReal * ((Fintype.card ι : ℝ) - entropy (μ h)) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
          linarith [entropy_eq_sum_condBit (μ h) σ]
      _ = (Fintype.card ι : ℝ) - ∑ h, (p h).toReal * entropy (μ h) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_toReal, one_mul]
      _ ≤ S := by linarith [card_sub_logb_le scheme]
  have hreorder : ∑ i, ∑ h, (p h).toReal * (((T : ℝ) + 1) *
      ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit (μ h) (before σ i) i)) / N)) =
      ((T : ℝ) + 1) / N * ∑ σ : ι ≃ Fin (Fintype.card ι),
        ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) := by
    simp only [sum_div, mul_sum]
    rw [sum_comm]
    refine (sum_congr rfl fun _ _ => sum_comm).trans ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hreorder]
  calc _ ≤ ((T : ℝ) + 1) / N * ∑ _σ : ι ≃ Fin (Fintype.card ι), S :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hσ σ) (by positivity)
    _ = ((T : ℝ) + 1) * S := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← hN_def]
        field_simp

end Assembly

section LowerBound

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- Original standalone average-error space–time lower bound for client-preprocessing single-server
PIR with non-adaptive probing and exact index-hiding single-query privacy (motivated by
[CorriganGibbsKogan2020] and [BeimelIshaiMalkin2000], and not a formalization of a cited theorem
from either paper): if a scheme with `S = log₂ |H|` bits of hint satisfies `IsSingleQueryPrivate`
and its online server probes at most `T` database positions non-adaptively per query, then
`∑ i, (1 - h₂(δᵢ)) ≤ S * (T + 1) + T`, where `δᵢ` is the single-query error probability at index
`i` and `h₂ = Real.binEntropy / Real.log 2` is the binary entropy in bits. -/
theorem preprocessingPIR_lowerBound_avg (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme) :
    ∑ i : ι, (1 - Real.binEntropy (singleQueryErrorProb scheme i) / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · have ⟨h₀, _⟩ := (ProbComp.eval (scheme.preprocess isEmptyElim)).support_nonempty
    have hcard : (1 : ℝ) ≤ Fintype.card H := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨h₀⟩
    have hlog : 0 ≤ Real.logb 2 (Fintype.card H) := Real.logb_nonneg one_lt_two hcard
    simp only [univ_eq_empty, sum_empty]
    positivity
  change ∑ i : ι, (1 - h2 (singleQueryErrorProb scheme i)) ≤ _
  set Pr : ι → ℝ := fun i => ∑ s, (((refQueryLaw scheme i₀).map probing.probes) s).toReal *
    (if i ∈ s then (1 : ℝ) else 0)
  calc ∑ i, (1 - h2 (singleQueryErrorProb scheme i)) =
        ∑ i, ((1 - h2 (singleQueryErrorProb scheme i)) - Pr i) + ∑ i, Pr i := by
        rw [← sum_add_distrib]
        simp
    _ ≤ ∑ i, ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * (((T : ℝ) + 1) *
          ((∑ σ : ι ≃ Fin (Fintype.card ι),
              (1 - condBit (conditionalSnd (hintJoint scheme) h) (before σ i) i)) /
            Fintype.card (ι ≃ Fin (Fintype.card ι)))) + T := by
        refine add_le_add (sum_le_sum fun i _ =>
          (index_advantage_sub_probe_le scheme probing hpriv i₀ i).trans ?_)
          (sum_queryProb_le scheme probing (refQueryLaw scheme i₀))
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (perHint_bound _ _ T i (probeKernel_support scheme probing i h))
          ENNReal.toReal_nonneg
    _ ≤ ((T : ℝ) + 1) * Real.logb 2 (Fintype.card H) + T := by
        linarith [sum_condBit_budget_le scheme T]
    _ = Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by ring

/-- Uniform-error space–time lower bound for client-preprocessing single-server PIR: if every
single-query error probability is at most `δ ≤ 1 / 2`, then `n * (1 - h₂(δ)) ≤ S * (T + 1) + T`
with `S = log₂ |H|` and `n = |ι|`. Nonnegativity `0 ≤ δ` is derived when `ι` is nonempty and
irrelevant when `ι` is empty. -/
theorem preprocessingPIR_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme)
    {δ : ℝ} (hδ : δ ≤ 1 / 2) (herr : ∀ i, singleQueryErrorProb scheme i ≤ δ) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  refine le_trans ?_ (preprocessingPIR_lowerBound_avg scheme probing hpriv)
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  · have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg.trans (herr i₀)
    have hδ' : δ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨hδ0, by simpa [one_div] using hδ⟩
    have hmono : ∀ i, Real.binEntropy (singleQueryErrorProb scheme i) ≤ Real.binEntropy δ :=
      fun i => Real.binEntropy_strictMonoOn.monotoneOn
        ⟨ENNReal.toReal_nonneg, (herr i).trans hδ'.2⟩ hδ' (herr i)
    calc (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) =
          ∑ _i : ι, (1 - Real.binEntropy δ / Real.log 2) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i _ => by
          linarith [div_le_div_of_nonneg_right (hmono i) (Real.log_pos one_lt_two).le]

omit [Fintype ι] [DecidableEq ι] in
private theorem logb_card_le_clog :
    Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := by
  rcases Nat.eq_zero_or_pos (Fintype.card H) with h0 | hpos
  · simp [h0]
  rw [Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast hpos), Real.rpow_natCast]
  exact_mod_cast Nat.le_pow_clog one_lt_two _

/-- Integer zero-error space–time lower bound for preprocessing PIR: if every index has zero
single-query error (`singleQueryErrorProb scheme i = 0`, implied by `scheme.IsCorrect` via
`singleQueryErrorProb_eq_zero_of_isCorrect`), then with `S = ⌈log₂ |H|⌉` hint bits,
`n ≤ S * (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (hpriv : IsSingleQueryPrivate scheme)
    (herr : ∀ i, singleQueryErrorProb scheme i = 0) :
    Fintype.card ι ≤ Nat.clog 2 (Fintype.card H) * (T + 1) + T := by
  have h : (Fintype.card ι : ℝ) ≤ Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
    simpa using preprocessingPIR_lowerBound scheme probing hpriv (δ := 0) (by norm_num)
      fun i => (herr i).le
  have hlog : Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := logb_card_le_clog
  have : (Fintype.card ι : ℝ) ≤ (Nat.clog 2 (Fintype.card H) : ℝ) * ((T : ℝ) + 1) + T := by
    nlinarith [show (0 : ℝ) ≤ (T : ℝ) + 1 by positivity]
  exact_mod_cast this

end LowerBound

end Cslib.Crypto.Protocols.PIR.Preprocessing
