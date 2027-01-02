/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Games
public import CslibFrontier.Crypto.Negligible
import CslibFrontier.Crypto.Models.AIROM.SaltedTraceableRingSig.Internal.ExculpProof
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SqrtExpect
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Positivity

/-!
# Adaptive Exculpability of Salted Traceable Ring Signatures in `BF-ROM` and `AI-ROM`

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` adaptive `qSign`-signing-query
exculpability (framing resistance) reduction steps for the salted Fujisaki-Suzuki traceable ring
signature:

* `saltedTrsExculpDLogGame`: trapdoor-free single-key forking discrete-logarithm game receiving
  only `pkStar = skStar * g` (never `skStar`), programming `H_1(a, tag) = h1 tag * g`, answering
  honest signing queries via special-HVZK without `skStar`, selecting the fresh framed signature,
  forking `H_3`, and extracting `skStar`.
* `bfrom_saltedTrsExculp_le`: for cyclic prime-order `(G, g)` (`Bijective (w => w * g)`), `n < q`,
  with `Q = (qSign + 1) * T + 3 * qSign + 5` and `Qro = (qSign + 1) * T`,
  `Pr[bfromGame O (saltedTrsExculpExperiment q n g qSign) B] <=`
  `  P / |Salt| + (Q + Q * (n^2 + Q * n^3) + qSign * (qSign + Qro) + (Qro + 1)) / q +`
  `  sqrt ((Qro + 1) * Pr[saltedTrsExculpDLogGame q n g qSign T O B])`.
* `airom_saltedTrsExculp_le_of_dlog_le`, `airom_saltedTrsExculp_le_two_of_dlog_le`,
  `airom_saltedTrsExculp_zero_le_of_dlog_le`, `negligible_airom_saltedTrsExculp_of_dlog_le`:
  concrete `(S, T)`-`AI-ROM` reduction steps (`1 <= P`, `0 < slack`), junk-free `S = 0` pure-ROM
  corollary, and sharp `Filter.Eventually` `Negligible` lift at the single balanced budget
  `trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k`.

## Scope disclosure (intermediate reduction steps)

These conditional `AI-ROM` and asymptotic bounds are reduction steps, not standalone computational
discrete-logarithm security theorems: `AIROMAdversary` is computationally unbounded (query-bounded
only, without an adversary efficiency class or reduction efficiency certificate), and each
conditional theorem assumes a uniform bound directly on the proof-built `saltedTrsExculpDLogGame`.
Standalone computational DLog security for salted TRS in `AI-ROM` remains open (tracked in #25914).
Moreover, for general `T >= 1` online adversaries, a non-trivial `hDLog` bound requires `P < q`.
-/

namespace Cslib.Crypto.AIROM.SaltedTraceableRingSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-- Trapdoor-free single-key forking DLog game for adaptive exculpability of salted TRS.
Samples `skStar <- ZMod q`, passes only `pkStar = skStar * g` to the reduction, programs
`H_1(a, tag) = h1 tag * g`, simulates up to `qSign` signing queries via special-HVZK, forks `H_3`
on the fresh framed signature, and accepts iff the extracted scalar equals `skStar`. Carries no
adversary or extractor efficiency certificate; bounding it directly is a reduction step
(#25914). -/
public noncomputable def saltedTrsExculpDLogGame {Salt Issue M G State : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Issue] [DecidableEq Issue]
    [Fintype M] [DecidableEq M] [AddCommGroup G] [Fintype G] [DecidableEq G] {P : ℕ}
    (q n : ℕ) [Module (ZMod q) G] [Fact q.Prime] (g : G) (qSign T : ℕ)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) : Game := by
  classical
  exact if hIM : Nonempty Issue ∧ Nonempty M then
    (PMF.uniformOfFintype Salt).bind
      (exculpDLogOfSalt (Classical.choice hIM.1) (Classical.choice hIM.2) g qSign T O B)
  else PMF.pure false

section ExculpBounds

variable {Salt Issue M G State : Type} {q n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Issue] [DecidableEq Issue] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [Fact q.Prime]

private theorem bind_comm_2x2 {α₁ α₂ β₁ β₂ γ : Type} (μ₁ : PMF α₁) (μ₂ : PMF α₂)
    (ν₁ : PMF β₁) (ν₂ : PMF β₂) (f : α₁ → α₂ → β₁ → β₂ → PMF γ) :
    (μ₁.bind fun x₁ => μ₂.bind fun x₂ => ν₁.bind fun y₁ => ν₂.bind fun y₂ => f x₁ x₂ y₁ y₂) =
      ν₁.bind fun y₁ => ν₂.bind fun y₂ => μ₁.bind fun x₁ => μ₂.bind fun x₂ => f x₁ x₂ y₁ y₂ := by
  have swap1 : ∀ {A B C γ : Type} (p : PMF A) (q : PMF B) (r : PMF C) (g : A → B → C → PMF γ),
      (p.bind fun a => q.bind fun b => r.bind fun c => g a b c) =
        r.bind fun c => p.bind fun a => q.bind fun b => g a b c := fun p q r g => by
    simp_rw [PMF.bind_comm q r]
    exact PMF.bind_comm p r _
  rw [swap1 μ₁ μ₂ ν₁]
  refine congrArg (ν₁.bind ·) (funext fun y₁ => swap1 μ₁ μ₂ ν₂ _)

omit [Nonempty Salt] in
private theorem exculp_resample_tag_chal {P : ℕ}
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (g : G)
    (body : (SaltedTRSTag Issue G n → ZMod q) →
      (SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q) → PMF Bool) :
    (O.toPMF.bind fun H₀ =>
      (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
          body h1 (plantTag a H₀ (fun t => h1 t • g) h1s)) =
      O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            (uniformOracle (SaltedTRSChalQuery Issue M G n) G).bind fun f₁ =>
              (uniformOracle (SaltedTRSChalQuery Issue M G n) (ZMod q)).bind fun f₂ =>
                body h1 (plantChal a (plantTag a H₀ (fun t => h1 t • g) h1s) f₁ f₂) := by
  rw [bind_resample_chal O ha]
  refine congrArg (O.toPMF.bind ·) (funext fun H₀ => ?_)
  have hcm (f₁ : SaltedTRSChalQuery Issue M G n → G)
      (f₂ : SaltedTRSChalQuery Issue M G n → ZMod q) (h1 h1s : SaltedTRSTag Issue G n → ZMod q) :
      plantTag a (plantChal a H₀ f₁ f₂) (fun t => h1 t • g) h1s =
        plantChal a (plantTag a H₀ (fun t => h1 t • g) h1s) f₁ f₂ := by
    funext d; rcases d with ⟨a', (_ | _) | _⟩ <;> simp [plantTag, plantChal]
  simp_rw [hcm]
  exact bind_comm_2x2 _ _ _ _ _

omit [Nonempty Salt] in
private theorem exculp_split_real {P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) {a : Salt}
    (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (skStar : ZMod q) :
    Pr[O.toPMF.bind fun H =>
        ProbComp.eval ((saltedTrsExculpLoop g a skStar B qSign [] none).run fun d => pure (H d))] ≤
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] +
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] +
      Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
              qSign [] none).run fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] := by
  have hnt (p : PMF Bool) : p true ≠ ⊤ := PMF.apply_ne_top p true
  rw [bind_resample_tag O ha, show (O.toPMF.bind fun H₀ => _) = (O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((saltedTrsExculpLoop g a skStar B qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))) from
      congrArg _ (funext fun _ => uniformOracle_map_comp_equiv (Equiv.ofBijective _ hg) _),
    ← ENNReal.toReal_add (hnt _) (hnt _),
    ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hnt _, hnt _⟩) (hnt _)]
  refine ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hnt _, hnt _⟩, hnt _⟩) ?_
  have hb3 {α : Type} (μ : PMF α) (f g₁ g₂ g₃ : α → PMF Bool)
      (h : ∀ x, f x true ≤ g₁ x true + g₂ x true + g₃ x true) :
      μ.bind f true ≤ μ.bind g₁ true + μ.bind g₂ true + μ.bind g₃ true := by
    simp only [PMF.bind_apply, ← tsum_add]
    exact tsum_le_tsum fun x => (mul_le_mul' le_rfl (h x)).trans_eq (by simp [mul_add])
  exact hb3 _ _ _ _ _ fun _ => hb3 _ _ _ _ _ fun _ => hb3 _ _ _ _ _ fun _ =>
    exculp_eval_le_three hnq g a skStar _ B qSign _ fun _ => by simp [trsTagBase, plantTag]

omit [Nonempty Salt] in
private theorem exculp_h2Bad_avg_le {P qSign T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    {B : SaltedTRSExculpOnline Salt Issue M G State q n} (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) (skStar : ZMod q) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    Pr[O.toPMF.bind fun H₀ =>
        (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1 =>
          (uniformOracle (SaltedTRSTag Issue G n) (ZMod q)).bind fun h1s =>
            ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckH2Bad a h1) qSign [] none).run
              fun d => pure (plantTag a H₀ (fun t => h1 t • g) h1s d))] ≤
      ((Q * (n * n + Q * (n * n * n)) : ℕ) : ℝ) / (q : ℝ) := by
  rw [bind_resample_msg O ha]
  have hcomm (H₀ : SaltedTRSDomain Salt Issue M G n → SaltedTRSOut G q)
      (h2 : SaltedTRSTag Issue G n × M → G) (h2s : SaltedTRSTag Issue G n × M → ZMod q)
      (h1 h1s : SaltedTRSTag Issue G n → ZMod q) :
      plantTag a (plantMsg a H₀ h2 h2s) (fun t => h1 t • g) h1s =
        plantMsg a (plantTag a H₀ (fun t => h1 t • g) h1s) h2 h2s :=
    funext fun d => by rcases d with ⟨_, (_ | _) | _⟩ <;> simp [plantTag, plantMsg]
  simp_rw [hcomm]
  rw [Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [bind_comm_2x2, Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [Probability.PMF.bind_apply_toReal]
  refine Probability.PMF.sum_mul_le _ _ _ fun _ => ?_
  rw [PMF.bind_comm, Probability.PMF.bind_apply_toReal]
  exact Probability.PMF.sum_mul_le _ _ _ fun _ => exculp_h2Bad_le hnq hg a skStar _ _ _ hB qSign

omit [Nonempty Salt] in
private theorem exculp_fresh_salt_le {P qSign T : ℕ} (i₀ : Issue) (m₀ : M) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T)
    {a : Salt} (ha : ∀ d ∈ O.fixed, d.1 ≠ a) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    Pr[evalAgainstOracle O.toPMF (saltedTrsExculpBody g qSign B a)] ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * Pr[exculpDLogOfSalt i₀ m₀ g qSign T O B a]) := by
  intro Q Qro
  simp only [evalAgainstOracle, saltedTrsExculpBody, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, exculpDLogOfSalt]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun skStar _ => ?_
  have hsum : ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) = (Q : ℝ) / (q : ℝ) + ((Q * (n * n + Q * (n * n * n)) : ℕ) : ℝ) / (q : ℝ) +
        ((qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) / (q : ℝ) := by
    push_cast
    ring
  rw [hsum, add_assoc]
  refine (exculp_split_real (qSign := qSign) hnq hg O B ha skStar).trans
    (add_le_add (add_le_add ?_ (exculp_h2Bad_avg_le (qSign := qSign) hnq hg O hB ha skStar)) ?_)
  · rw [exculp_resample_tag_chal O ha g fun _ H =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckUnbound g a) qSign [] none).run
        fun d => pure (H d))]
    simp_rw [Probability.PMF.bind_apply_toReal]
    exact Probability.PMF.sum_mul_le _ _ _ fun _ => Probability.PMF.sum_mul_le _ _ _ fun _ =>
      Probability.PMF.sum_mul_le _ _ _ fun _ => Probability.PMF.sum_mul_le _ _ _ fun _ => by
        rw [← Probability.PMF.bind_apply_toReal]
        exact exculp_unbound_le g a skStar _ _ hB qSign
  · rw [exculp_resample_tag_chal O ha g fun h1 H =>
      ProbComp.eval ((exculpLoopWith g a skStar B (exculpCheckGood g a (skStar • g) h1)
        qSign [] none).run fun d => pure (H d))]
    exact Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
      Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
        Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
          Probability.PMF.bind_apply_toReal_le_add_sqrt _ _ _ _ _ (by positivity) fun _ _ =>
            exculp_good_pointwise_le i₀ m₀ hnq hg qSign T B hB a skStar _ _ _ _

/-- **Concrete `(P, T)`-`BF-ROM` adaptive exculpability reduction step.** For cyclic prime-order
`(G, g)` (`Bijective (w => w * g)`), `n < q`, any `T`-query online adversary making at most `qSign`
adaptive signing queries frames the target key with probability at most
`P / |Salt| + (Q + Q * (n^2 + Q * n^3) + qSign * (qSign + Qro) + (Qro + 1)) / q +`
`sqrt ((Qro + 1) * Pr[DLog])`, where `Q = (qSign + 1) * T + 3 * qSign + 5` and
`Qro = (qSign + 1) * T`. -/
public theorem bfrom_saltedTrsExculp_le {P qSign T : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
    (B : SaltedTRSExculpOnline Salt Issue M G State q n) (hB : ∀ c, (B c).IsQueryBounded T) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (bfromGame O (saltedTrsExculpExperiment q n g qSign) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
          (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) *
          (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O B) : ℝ)) := by
  intro Q Qro
  by_cases hIM : Nonempty Issue ∧ Nonempty M
  · rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame, saltedTrsExculpExperiment,
      saltedTrsExculpDLogGame]
    simp only [hIM]
    exact bfrom_trs_search_sqrt_le O _
      (exculpDLogOfSalt (Classical.choice hIM.1) (Classical.choice hIM.2) g qSign T O B)
      (by positivity) (by positivity) fun a ha =>
        exculp_fresh_salt_le (Classical.choice hIM.1) (Classical.choice hIM.2) hnq hg O B hB ha
  · exact eval_succProb_le_of_pure_false O _ (fun a skStar =>
      saltedTrsExculpLoop g a skStar B qSign [] none) rfl (by positivity) fun _ _ _ => by
        cases qSign <;> (
          simp only [saltedTrsExculpLoop, run_bind, ProbComp.eval_bind]
          exact (congrArg _ (funext fun
            | SaltedTRSExculpAction.sign t _ m _
            | SaltedTRSExculpAction.frame t _ m _ _ _ => False.elim (hIM ⟨⟨t.issue⟩, ⟨m⟩⟩))).trans
            (PMF.bind_const _ _))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive exculpability reduction step** (multiplicative search
form, `1 <= P`, `0 < slack`). Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_le_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * (Q : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
              (q : ℝ) +
            Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_of_le (saltedTrsExculpExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsExculpExperiment g hB) A hA hP hslack fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedTrsExculp_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity))))

/-- **Concrete `(S, T)`-`AI-ROM` adaptive exculpability reduction step** (factor-2 specialization
when `(S + slack) * Q <= P`). Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_le_two_of_dlog_le {S T P qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n S) (hA : A.IsQueryBounded T)
    {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * (((qSign + 1) * T + 3 * qSign + 5 : ℕ) : ℝ) ≤ (P : ℝ))
    {epsDLog : ℝ}
    (hDLog : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString S),
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
          ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
            (q : ℝ) +
          Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog)) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_search_two_of_le (saltedTrsExculpExperiment q n g qSign)
    (fun _ hB => isQueryBounded_saltedTrsExculpExperiment g hB) A hA hslack hregime fun O σ => by
      rw [← Game.coe_succProbability]
      exact (bfrom_saltedTrsExculp_le hnq hg O (A.online σ) (hA.online_bounded σ)).trans
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hDLog O σ) (by positivity))))

/-- **Pure-ROM (`S = 0`) adaptive exculpability reduction step.** Junk-free bound without `P` or
`slack`. Intermediate reduction step (#25914). -/
public theorem airom_saltedTrsExculp_zero_le_of_dlog_le {T qSign : ℕ} (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n 0) (hA : A.IsQueryBounded T)
    {epsDLog : ℝ}
    (hDLog : ∀ O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) 0,
      (Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online Fin.elim0)) : ℝ) ≤
        epsDLog) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * epsDLog) := by
  rw [saltedTrsExculpGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) _ A (fun _ => (0, 0)) Fin.elim0]
  have h0 := bfrom_saltedTrsExculp_le (P := 0) (qSign := qSign) hnq hg
    ⟨∅, le_rfl, fun _ => (0, 0)⟩ (A.online Fin.elim0) (hA.online_bounded Fin.elim0)
  simp only [Nat.cast_zero, zero_div, zero_add] at h0
  exact h0.trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (hDLog ⟨∅, le_rfl, fun _ => (0, 0)⟩) (by positivity))))

private theorem exculp_zero_advice_lift {s T P qSign : ℕ} (hs : s = 0) (hnq : n < q) {g : G}
    (hg : Function.Bijective fun w : ZMod q => w • g)
    (A : SaltedTRSExculpAdversary Salt Issue M G State q n s) (hA : A.IsQueryBounded T)
    {b : ℝ≥0}
    (hd : ∀ (O : BitFixingOracle (SaltedTRSDomain Salt Issue M G n) (SaltedTRSOut G q) P)
      (σ : BitString s),
      Game.succProbability (saltedTrsExculpDLogGame q n g qSign T O (A.online σ)) ≤ b) :
    let Q := (qSign + 1) * T + 3 * qSign + 5
    let Qro := (qSign + 1) * T
    (Game.succProbability (saltedTrsExculpGame q n g qSign A) : ℝ) ≤
      ((Q + Q * (n * n + Q * (n * n * n)) + qSign * (qSign + Qro) + (Qro + 1) : ℕ) : ℝ) /
        (q : ℝ) +
        Real.sqrt (((Qro + 1 : ℕ) : ℝ) * (b : ℝ)) := by
  subst hs
  exact airom_saltedTrsExculp_zero_le_of_dlog_le hnq hg A hA
    (succProb_zero_of_widen (fun _ => (0, 0))
      (fun O => saltedTrsExculpDLogGame q n g qSign T O (A.online Fin.elim0))
      (fun O₁ O₂ hp => by
        classical
        exact dite_congr rfl (fun _ => congrArg (PMF.bind _) (funext fun _ => by
          simp only [exculpDLogOfSalt, hp])) (fun _ => rfl))
      fun O => hd O Fin.elim0)

end ExculpBounds

/-- **Asymptotic `AI-ROM` adaptive exculpability reduction step** at the single balanced budget
`P* k = trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k`. Intermediate reduction
step, not a standalone computational DLog theorem (#25914). -/
public theorem negligible_airom_saltedTrsExculp_of_dlog_le
    {Salt Issue M G State : ℕ → Type} {q n S T qSign : ℕ → ℕ}
    [∀ k, Fintype (Salt k)] [∀ k, Nonempty (Salt k)] [∀ k, DecidableEq (Salt k)]
    [∀ k, Fintype (Issue k)] [∀ k, DecidableEq (Issue k)]
    [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
    [∀ k, AddCommGroup (G k)] [∀ k, Fintype (G k)] [∀ k, DecidableEq (G k)]
    [∀ k, Module (ZMod (q k)) (G k)] [∀ k, Fact (q k).Prime]
    (g : ∀ k, G k) (hnq : ∀ᶠ k in Filter.atTop, n k < q k)
    (hg : ∀ᶠ k in Filter.atTop, Function.Bijective fun w : ZMod (q k) => w • g k)
    (hn : PolynomiallyBounded n) (hqSign : PolynomiallyBounded qSign) (hT : PolynomiallyBounded T)
    (hSalt : Negligible fun k => (S k : ℝ≥0) / (Fintype.card (Salt k) : ℝ≥0))
    (hq : Negligible fun k => (1 : ℝ≥0) / (q k : ℝ≥0))
    (A : ∀ k, SaltedTRSExculpAdversary (Salt k) (Issue k) (M k) (G k) (State k) (q k) (n k) (S k))
    (hA : ∀ᶠ k in Filter.atTop, (A k).IsQueryBounded (T k))
    {dlogBound : ℕ → ℝ≥0} (hdlogNeg : Negligible dlogBound)
    (hDLog : ∀ᶠ k in Filter.atTop,
      let P := trsSearchBudget (S k) ((qSign k + 1) * T k + 3 * qSign k + 5) k
      ∀ (O : BitFixingOracle (SaltedTRSDomain (Salt k) (Issue k) (M k) (G k) (n k))
          (SaltedTRSOut (G k) (q k)) P) (σ : BitString (S k)),
        Game.succProbability (saltedTrsExculpDLogGame (q k) (n k) (g k) (qSign k) (T k) O
          ((A k).online σ)) ≤ dlogBound k) :
    Negligible fun k =>
      Game.succProbability (saltedTrsExculpGame (q k) (n k) (g k) (qSign k) (A k)) := by
  let Q : ℕ → ℕ := fun k => (qSign k + 1) * T k + 3 * qSign k + 5
  let Qro : ℕ → ℕ := fun k => (qSign k + 1) * T k
  let polyQ : ℕ → ℕ := fun k =>
    Q k + Q k * (n k * n k + Q k * (n k * n k * n k)) + qSign k * (qSign k + Qro k) + (Qro k + 1)
  refine negligible_trs_search_sqrt (q := q) (S := S) (T_exp := Q) (Qro := Qro) (polyQ := polyQ)
    (saltCard := fun k => Fintype.card (Salt k)) (by fun_prop) (by fun_prop) (by fun_prop)
    hSalt hq hdlogNeg ?_ ?_
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk hS0
    exact exculp_zero_advice_lift hS0 hnqk hgk (A k) hAk hdk
  · filter_upwards [hnq, hg, hA, hDLog] with k hnqk hgk hAk hdk _
    exact airom_saltedTrsExculp_le_two_of_dlog_le (qSign := qSign k)
      (P := trsSearchBudget (S k) (Q k) k) hnqk hgk (A k) hAk
      (slack := ((k + 1 : ℕ) : ℝ)) (by positivity) (by simp [trsSearchBudget, Q])
      fun O σ => by exact_mod_cast hdk O σ

end Cslib.Crypto.AIROM.SaltedTraceableRingSig
