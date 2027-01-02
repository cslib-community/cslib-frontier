/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedOneOfNOT.CoreBound
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# BF-ROM Multi-Message Hiding Bounds for Salted Random-Oracle 1-out-of-n OT

Averages `CoreBound.bfrom_unfixed_sel_rand_of_sqdh_le` over `(a, x, r)` and splits on
`exists i != c, qPoint g a x u i in O.fixed` before the left-vs-right triangle inequality so fixed
challenge coordinates are charged once in both games:

* `Real` vs `Rand-except-c`: `(n - 1) * P / (|Salt| * q ^ 2) + 2 * T * eps`
* `Left` vs `Right` (agreeing at `c`): `(n - 1) * P / (|Salt| * q ^ 2) + 4 * T * eps`

Also supplies prime-order square-root CDH corollaries via `SqDH.saltedSqDHToCDH`.

**Scope disclosure (intermediate reduction steps, #25914):** These `BF-ROM` theorems are
intermediate reduction steps, not standalone computational security theorems. Every conditional
theorem assumes an explicit bound `eps` on the proof-built query-extraction experiment
(`saltedOneOfNOTExtractSqDHExp` or `saltedOneOfNOTExtractCDHExp`), with no adversary efficiency
class or reduction efficiency certificate. Standalone computational Square-DH / CDH security of
salted 1-out-of-`n` OT remains open.

## Main results

* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTRealRand_of_sqdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTLR_of_sqdh_le`: concrete `(P, T)`-`BF-ROM`
  Square-DH reduction steps.
* `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTRealRand_of_cdh_le`,
  `Cslib.Crypto.AIROM.SaltedOneOfNOT.bfrom_saltedOneOfNOTLR_of_cdh_le`: concrete `(P, T)`-`BF-ROM`
  CDH reduction steps via `Real.sqrt`.
-/

namespace Cslib.Crypto.AIROM.SaltedOneOfNOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section Averaging

variable {Salt G State Req : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

omit [AddCommGroup G] [Module (ZMod q) G] in
private theorem evalAgainstOracle_sample3 {P : ℕ}
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (loop : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool) :
    evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let x ← ProbOracleComp.sample ($ᵗ ZMod q)
      let r ← ProbOracleComp.sample ($ᵗ ZMod q)
      loop a x r) =
    (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun ⟨a, x, r⟩ =>
      evalAgainstOracle O.toPMF (loop a x r) := by
  simp only [evalAgainstOracle, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  have hprod (H : SaltedOneOfNOTDomain Salt G n → BitString mLen) :
      ((PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          ProbComp.eval ((loop a x r).run fun d => pure (H d))) =
      (PMF.uniformOfFintype (Salt × ZMod q × ZMod q)).bind fun ⟨a, x, r⟩ =>
        ProbComp.eval ((loop a x r).run fun d => pure (H d)) := by
    refine (congrArg _ (funext fun a => Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (ZMod q × ZMod q))
      fun ⟨x, r⟩ => ProbComp.eval ((loop a x r).run fun d => pure (H d)))).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv
      (Equiv.refl (Salt × ZMod q × ZMod q))
      fun ⟨a, x, r⟩ => ProbComp.eval ((loop a x r).run fun d => pure (H d))
  exact (congrArg (O.toPMF.bind ·) (funext hprod)).trans (PMF.bind_comm ..)

omit [Nonempty Salt] [Fintype G] in
private theorem card_fixed_bad_le {P : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P) :
    (Finset.univ.filter fun t : Salt × ZMod q × ZMod q =>
      let (a, x, r) := t
      ∃ i : NonChoice n c,
        qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ O.fixed).card ≤
    (n - 1) * P := by
  let badI (i : NonChoice n c) : Finset (Salt × ZMod q × ZMod q) :=
    Finset.univ.filter fun ⟨a, x, r⟩ =>
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ O.fixed
  have hsub : (Finset.univ.filter fun t : Salt × ZMod q × ZMod q =>
      let (a, x, r) := t
      ∃ i : NonChoice n c,
        qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ O.fixed) ⊆
      Finset.univ.biUnion badI := by
    intro t ht
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hi⟩⟩
  have hcardI (i : NonChoice n c) : (badI i).card ≤ P := by
    let f : Salt × ZMod q × ZMod q → SaltedOneOfNOTDomain Salt G n :=
      fun ⟨a, x, r⟩ => qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val
    refine (Finset.card_le_card_of_injOn f (fun _ ht => (Finset.mem_filter.mp ht).2)
      fun ⟨a₁, x₁, r₁⟩ _ ⟨a₂, x₂, r₂⟩ _ h => ?_).trans O.card_le
    simp only [f, qPoint, Prod.mk.injEq] at h
    rcases h with ⟨ha, hpk, hu, _, _⟩
    have hx : x₁ = x₂ := hg hpk
    subst hx
    have hr : r₁ = r₂ := hg (add_left_cancel (by simpa only [oneOfNOTReceiverMsg] using hu))
    exact Prod.ext ha (Prod.ext rfl hr)
  have hcardNC : Fintype.card (NonChoice n c) = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc _ ≤ (Finset.univ.biUnion badI).card := Finset.card_le_card hsub
    _ ≤ ∑ i : NonChoice n c, (badI i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : NonChoice n c, P := Finset.sum_le_sum fun i _ => hcardI i
    _ = (n - 1) * P := by rw [Finset.sum_const, Finset.card_univ, hcardNC, smul_eq_mul]

private theorem eval_extractSqDH_eq_avg {P t : ℕ}
    (g : G) (c : Fin n) (selC : Req → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) :
    (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractSqDHExp g c selC (t + 1) B)) : ℝ) =
    ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)⁻¹ * ∑ s : Salt × ZMod q × ZMod q,
      let (a, x, r) := s
      Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c selC (t + 1) a x r B)] := by
  have hcard : (Fintype.card (Salt × ZMod q × ZMod q) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
  rw [Game.coe_succProbability]
  have hexp : saltedOneOfNOTExtractSqDHExp g c selC (t + 1) B = (do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let x ← ProbOracleComp.sample ($ᵗ ZMod q)
    let r ← ProbOracleComp.sample ($ᵗ ZMod q)
    extractSqDHAt g c selC (t + 1) a x r B) := by
    simp only [saltedOneOfNOTExtractSqDHExp, saltedSqDHExperiment, oneOfNOTToSqDH,
      extractSqDHAt, bind_assoc, pure_bind]
  rw [hexp, evalAgainstOracle_sample3, Probability.PMF.uniformOfFintype_bind_apply_toReal, hcard,
    div_eq_inv_mul]

private theorem bfrom_avg_of_unfixed_le {P T : ℕ}
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (selC : Req → BitString mLen)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (loop₀ loop₁ : Salt → ZMod q → ZMod q →
      ProbOracleComp (fun _ : SaltedOneOfNOTDomain Salt G n => BitString mLen) Bool)
    (B : SaltedOneOfNOTOnline Salt G State Req q n mLen) {coeff : ℝ} (hcoeff : 0 ≤ coeff)
    (hunfixed : ∀ a x r,
      (∀ i : NonChoice n c, qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) →
      (Game.advantage (evalAgainstOracle O.toPMF (loop₀ a x r))
        (evalAgainstOracle O.toPMF (loop₁ a x r)) : ℝ) ≤
      coeff * (T : ℝ) *
        Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c selC T a x r B)]) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x ← ProbOracleComp.sample ($ᵗ ZMod q)
        let r ← ProbOracleComp.sample ($ᵗ ZMod q)
        loop₀ a x r))
      (evalAgainstOracle O.toPMF (do
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        let x ← ProbOracleComp.sample ($ᵗ ZMod q)
        let r ← ProbOracleComp.sample ($ᵗ ZMod q)
        loop₁ a x r)) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      coeff * (T : ℝ) * (Game.succProbability
        (evalAgainstOracle O.toPMF (saltedOneOfNOTExtractSqDHExp g c selC T B)) : ℝ) := by
  let bad : Salt × ZMod q × ZMod q → Prop := fun ⟨a, x, r⟩ =>
    ∃ i : NonChoice n c, qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∈ O.fixed
  let ext (t : Salt × ZMod q × ZMod q) : ℝ :=
    let (a, x, r) := t
    Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c selC T a x r B)]
  have hcard : (Fintype.card (Salt × ZMod q × ZMod q) : ℝ) =
      (Fintype.card Salt : ℝ) * (q : ℝ) ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
  have hrhs : coeff * (T : ℝ) * (Game.succProbability
        (evalAgainstOracle O.toPMF (saltedOneOfNOTExtractSqDHExp g c selC T B)) : ℝ) =
      coeff * (T : ℝ) * (((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2)⁻¹ *
        ∑ t : Salt × ZMod q × ZMod q, ext t) := by
    cases T with
    | zero => simp
    | succ t => rw [eval_extractSqDH_eq_avg g c selC O B]
  rw [evalAgainstOracle_sample3, evalAgainstOracle_sample3, hrhs]
  refine (NNReal.coe_le_coe.mpr (Game.advantage_bind_uniformOfFintype_le_avg _ _)).trans ?_
  rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_sum, hcard]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (g := fun t =>
      (if bad t then (1 : ℝ) else 0) + coeff * (T : ℝ) * ext t) fun t _ => ?_)
    (by positivity)).trans ?_
  · rcases t with ⟨a, x, r⟩
    by_cases hbad : bad (a, x, r)
    · simp only [hbad, ↓reduceIte]
      exact le_add_of_le_of_nonneg (NNReal.coe_le_one.mpr (Game.advantage_le_one _ _))
        (by positivity)
    · simp only [hbad, ↓reduceIte, zero_add]
      exact hunfixed a x r (fun i hi => hbad ⟨i, hi⟩)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, div_eq_inv_mul ((coeff * _) * _)]
    have hsum : ∑ t : Salt × ZMod q × ZMod q, (if bad t then (1 : ℝ) else 0) ≤
        (((n - 1) * P : ℕ) : ℝ) := by
      rw [Finset.sum_boole]
      exact_mod_cast card_fixed_bad_le g hg c O
    exact add_le_add (div_le_div_of_nonneg_right hsum (by positivity)) (le_of_eq (by ring))

end Averaging

/-! ### Public `BF-ROM` Sender-Security Bounds -/

section Bounds

variable {Salt G State : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914):
charges fixed challenge coordinates once (`(n - 1) * P / (|Salt| * q ^ 2) + 2 * T * eps`),
assuming `hsqdh` directly on the proof-built `saltedOneOfNOTExtractSqDHExp` with no adversary
efficiency class or reduction efficiency certificate. -/
public theorem bfrom_saltedOneOfNOTRealRand_of_sqdh_le {P T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State (Fin n → BitString mLen) q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T) {eps : ℝ}
    (hsqdh : (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractSqDHExp g c (fun req => req c) T B)) : ℝ) ≤ eps) :
    (Game.advantage
      (bfromGame O (saltedOneOfNOTRealExp q g c id) B)
      (bfromGame O (saltedOneOfNOTRandExp q g c id) B) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) * eps := by
  rw [bfromGame_eq, bfromGame_eq]
  refine (bfrom_avg_of_unfixed_le (Req := Fin n → BitString mLen) g hg c (fun req => req c) O
    (fun a x r => saltedOneOfNOTRealLoop g c id a x r B)
    (fun a x r => saltedOneOfNOTRandLoop g c id a x r B) B (coeff := 2) (by norm_num)
    fun a x r hfix =>
      bfrom_unfixed_sel_rand_of_sqdh_le g c id hunit O hB a x r hfix le_rfl).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqdh (by positivity))

private theorem advantage_lr_le_add (gL gR gRand : Game) {u : ℝ}
    (hL : (Game.advantage gL gRand : ℝ) ≤ u) (hR : (Game.advantage gR gRand : ℝ) ≤ u) :
    (Game.advantage gL gR : ℝ) ≤ 2 * u := by
  have h := Game.advantage_triangle gL gRand gR
  rw [Game.advantage_comm gRand gR] at h
  have hreal : (Game.advantage gL gR : ℝ) ≤
      (Game.advantage gL gRand : ℝ) + (Game.advantage gR gRand : ℝ) := by
    simpa only [NNReal.coe_add] using (NNReal.coe_le_coe.mpr h)
  linarith

omit [Nonempty Salt] [NeZero q] in
private theorem bfrom_unfixed_lr_le {P T : ℕ} (g : G) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T) (a : Salt) (x r : ZMod q)
    (hfix : ∀ i : NonChoice n c,
      qPoint g a x (oneOfNOTReceiverMsg g (x • g) c r) i.val ∉ O.fixed) :
    (Game.advantage
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c (lrSelect c false) a x r B))
      (evalAgainstOracle O.toPMF (saltedOneOfNOTRealLoop g c (lrSelect c true) a x r B)) : ℝ) ≤
    4 * (T : ℝ) *
      Pr[evalAgainstOracle O.toPMF (extractSqDHAt g c (fun p => p.1 c) T a x r B)] := by
  have hselL : (fun req : (Fin n → BitString mLen) × (Fin n → BitString mLen) =>
      lrSelect c false req c) = fun p => p.1 c := funext fun _ => by simp [lrSelect]
  have hselR : (fun req : (Fin n → BitString mLen) × (Fin n → BitString mLen) =>
      lrSelect c true req c) = fun p => p.1 c := funext fun _ => by simp [lrSelect]
  have hrandEq : saltedOneOfNOTRandLoop g c (lrSelect c false) a x r B =
      saltedOneOfNOTRandLoop g c (lrSelect c true) a x r B := by
    simp [saltedOneOfNOTRandLoop, lrSelect]
  have hL := bfrom_unfixed_sel_rand_of_sqdh_le g c (lrSelect c false) hunit O hB a x r hfix le_rfl
  have hR := bfrom_unfixed_sel_rand_of_sqdh_le g c (lrSelect c true) hunit O hB a x r hfix le_rfl
  rw [hselL] at hL
  rw [hselR, ← hrandEq] at hR
  have h2 := advantage_lr_le_add _ _ _ hL hR
  linarith

/-- Intermediate reduction step (not a standalone computational security theorem, #25914):
splits fixed challenge coordinates before the left-vs-right triangle inequality so they are
charged once (`(n - 1) * P / (|Salt| * q ^ 2) + 4 * T * eps`), assuming `hsqdh` directly on the
proof-built `saltedOneOfNOTExtractSqDHExp` with no adversary efficiency class or reduction
efficiency certificate. -/
public theorem bfrom_saltedOneOfNOTLR_of_sqdh_le {P T : ℕ} (g : G)
    (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (hunit : ∀ i j : Fin n, i ≠ j → IsUnit ((j.val : ZMod q) - (i.val : ZMod q)))
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T) {eps : ℝ}
    (hsqdh : (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractSqDHExp g c (fun p => p.1 c) T B)) : ℝ) ≤ eps) :
    (Game.advantage
      (bfromGame O (saltedOneOfNOTLRExp q g c false) B)
      (bfromGame O (saltedOneOfNOTLRExp q g c true) B) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) * eps := by
  rw [bfromGame_eq, bfromGame_eq, saltedOneOfNOTLRExp, saltedOneOfNOTLRExp]
  refine (bfrom_avg_of_unfixed_le
    (Req := (Fin n → BitString mLen) × (Fin n → BitString mLen))
    g hg c (fun p => p.1 c) O
    (fun a x r => saltedOneOfNOTRealLoop g c (lrSelect c false) a x r B)
    (fun a x r => saltedOneOfNOTRealLoop g c (lrSelect c true) a x r B) B
    (coeff := 4) (by norm_num) fun a x r hfix =>
      bfrom_unfixed_lr_le g c hunit O B hB a x r hfix).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqdh (by positivity))

end Bounds

section PrimeBounds

variable {Salt G State : Type} {q n mLen : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): prime-
order CDH corollary of `bfrom_saltedOneOfNOTRealRand_of_sqdh_le` via `saltedSqDHToCDH`, assuming
`hcdh` directly on the proof-built `saltedOneOfNOTExtractCDHExp` with no adversary efficiency class
or reduction efficiency certificate. -/
public theorem bfrom_saltedOneOfNOTRealRand_of_cdh_le {P T : ℕ} (hnq : n ≤ q)
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State (Fin n → BitString mLen) q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T) {eps : ℝ}
    (hcdh : (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractCDHExp g c (fun req => req c) T B)) : ℝ) ≤ eps) :
    (Game.advantage
      (bfromGame O (saltedOneOfNOTRealExp q g c id) B)
      (bfromGame O (saltedOneOfNOTRandExp q g c id) B) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      2 * (T : ℝ) * Real.sqrt eps := by
  have hsq := succProbability_saltedSqDH_of_cdh_le g hg O
    (oneOfNOTToSqDH g c (fun req => req c) T B)
    (by simpa only [bfromGame_eq, saltedOneOfNOTExtractCDHExp] using hcdh)
  rw [bfromGame_eq] at hsq
  exact bfrom_saltedOneOfNOTRealRand_of_sqdh_le g hg c
    (fun _ _ h => isUnit_sub_of_prime hnq h) O B hB hsq

/-- Intermediate reduction step (not a standalone computational security theorem, #25914): prime-
order CDH corollary of `bfrom_saltedOneOfNOTLR_of_sqdh_le` via `saltedSqDHToCDH`, assuming `hcdh`
directly on the proof-built `saltedOneOfNOTExtractCDHExp` with no adversary efficiency class or
reduction efficiency certificate. -/
public theorem bfrom_saltedOneOfNOTLR_of_cdh_le {P T : ℕ} (hnq : n ≤ q)
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g) (c : Fin n)
    (O : BitFixingOracle (SaltedOneOfNOTDomain Salt G n) (BitString mLen) P)
    (B : SaltedOneOfNOTOnline Salt G State
      ((Fin n → BitString mLen) × (Fin n → BitString mLen)) q n mLen)
    (hB : ∀ v, (B v).IsQueryBounded T) {eps : ℝ}
    (hcdh : (Game.succProbability (evalAgainstOracle O.toPMF
      (saltedOneOfNOTExtractCDHExp g c (fun p => p.1 c) T B)) : ℝ) ≤ eps) :
    (Game.advantage
      (bfromGame O (saltedOneOfNOTLRExp q g c false) B)
      (bfromGame O (saltedOneOfNOTLRExp q g c true) B) : ℝ) ≤
    (((n - 1) * P : ℕ) : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ) ^ 2) +
      4 * (T : ℝ) * Real.sqrt eps := by
  have hsq := succProbability_saltedSqDH_of_cdh_le g hg O
    (oneOfNOTToSqDH g c (fun p => p.1 c) T B)
    (by simpa only [bfromGame_eq, saltedOneOfNOTExtractCDHExp] using hcdh)
  rw [bfromGame_eq] at hsq
  exact bfrom_saltedOneOfNOTLR_of_sqdh_le g hg c (fun _ _ h => isUnit_sub_of_prime hnq h) O B hB hsq

end PrimeBounds

end Cslib.Crypto.AIROM.SaltedOneOfNOT
