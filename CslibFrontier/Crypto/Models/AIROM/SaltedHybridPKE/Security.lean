/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Slice
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` and `AI-ROM` `IND-CPA` Security of Salted Hybrid KEM-DEM PKE

This module proves concrete `(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` reductions for `IND$-CPA` and
left-vs-right `IND-CPA` of the salted random-oracle hybrid KEM-DEM scheme defined in
`CslibFrontier.Crypto.Models.AIROM.SaltedHybridPKE.Defs`, reducing uniformly to the forward-only
one-wayness inversion experiment `saltedOWFInvExp`.

Each reduction yields a single uniform `2 * T`-query inverter (independent of `P`, `O`, advice,
message selector, and trapdoor `sk`). A closed non-vacuity example exercises `T = 1` with a bound
strictly `< 1`.

## Main results

* `Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_le`,
  `Cslib.Crypto.AIROM.bfrom_saltedHybridPKERealRand_uniformPK_le`: concrete `(P, T)`-`BF-ROM`
  `IND$-CPA` reductions (arbitrary and uniform `pkGen`).
* `Cslib.Crypto.AIROM.bfrom_saltedHybridPKELR_le`: concrete `(P, T)`-`BF-ROM` left-vs-right
  `IND-CPA` reduction.
* `Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_le`,
  `Cslib.Crypto.AIROM.airom_saltedHybridPKERealRand_uniformPK_le`,
  `Cslib.Crypto.AIROM.airom_saltedHybridPKELR_le`: concrete `(S, T)`-`AI-ROM` lifts.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Helpers

variable {Salt PK X State Req : Type} {n : ℕ}

private theorem avg_unif_two_mem_Icc {ι₁ ι₂ : Type} [Fintype ι₁] [Nonempty ι₁]
    [Fintype ι₂] [Nonempty ι₂] (q : ι₁ → ι₂ → ℝ) (hq : ∀ a b, 0 ≤ q a b ∧ q a b ≤ 1) :
    0 ≤ (Fintype.card ι₁ : ℝ)⁻¹ * ∑ a, (Fintype.card ι₂ : ℝ)⁻¹ * ∑ b, q a b ∧
      (Fintype.card ι₁ : ℝ)⁻¹ * ∑ a, (Fintype.card ι₂ : ℝ)⁻¹ * ∑ b, q a b ≤ 1 := by
  have h1 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, f i ≤ 1) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i)
      (by positivity)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)])
  exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ => (hq a b).1)),
    h1 _ fun a => h1 _ fun b => (hq a b).2⟩

private theorem summable_if_prob_mul {α : Type} (p : ProbComp α) (P : α → Prop) [DecidablePred P]
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1) :
    Summable (fun a => if P a then (ProbComp.eval p a).toReal * g a else 0) :=
  Summable.of_nonneg_of_le
    (fun a => by split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg (hg a).1; exact le_rfl])
    (fun a => by
      split_ifs <;>
        [exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hg a).2; exact ENNReal.toReal_nonneg])
    (Probability.PMF.summable_toReal (ProbComp.eval p))

private theorem abs_run_agree_le_bad [DecidableEq Salt] [DecidableEq PK] [DecidableEq X] {α : Type}
    (H₁ H₂ : SaltedHybridDomain Salt PK X n → BitString n) (a : Salt) (pk : PK) (x : X)
    (hagree : ∀ q, ¬ hybridBad a pk x q → H₁ q = H₂ q)
    (prog : ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) α)
    (post : α → Bool) :
    |Pr[(prog >>= fun v => pure (post v)).run fun q => pure (H₁ q)] -
      Pr[(prog >>= fun v => pure (post v)).run fun q => pure (H₂ q)]| ≤
      Pr[prog.runLog (fun q => pure (H₂ q)) >>= fun z => pure (hybridBadLog a pk x z.2)] := by
  let ind (v : α) : ℝ := if post v then 1 else 0
  have hind (v : α) : 0 ≤ ind v ∧ ind v ≤ 1 := by
    dsimp only [ind]
    split_ifs <;> norm_num
  have hsplit (H : SaltedHybridDomain Salt PK X n → BitString n) :
      Pr[(prog >>= fun v => pure (post v)).run fun q => pure (H q)] =
        (∑' z, if hybridBadLog a pk x z.2 then 0
          else (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1) +
        (∑' z, if hybridBadLog a pk x z.2
          then (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1 else 0) := by
    have hs (P : _ → Prop) [DecidablePred P] :=
      summable_if_prob_mul (prog.runLog fun q => pure (H q)) P (fun z => ind z.1) fun z => hind z.1
    rw [prob_runLog_eq_tsum, show (∑' z, if hybridBadLog a pk x z.2 then 0
          else (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1) =
        ∑' z, if ¬ hybridBadLog a pk x z.2 = true
          then (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1 else 0 from
      tsum_congr fun z => by cases hybridBadLog a pk x z.2 <;> simp,
      ← (hs (fun z => ¬ hybridBadLog a pk x z.2 = true)).tsum_add (hs _)]
    exact tsum_congr fun z => by cases hybridBadLog a pk x z.2 <;> simp [ind]
  have hgood : (∑' z, if hybridBadLog a pk x z.2 then 0
        else (ProbComp.eval (prog.runLog fun q => pure (H₁ q)) z).toReal * ind z.1) =
      ∑' z, if hybridBadLog a pk x z.2 then 0
        else (ProbComp.eval (prog.runLog fun q => pure (H₂ q)) z).toReal * ind z.1 :=
    tsum_congr fun z => by
      cases hz : hybridBadLog a pk x z.2
      · simp [eval_runLog_eq_of_good H₁ H₂ a pk x hagree prog hz]
      · simp
  have hbd (H : SaltedHybridDomain Salt PK X n → BitString n) :
      0 ≤ (∑' z, if hybridBadLog a pk x z.2
          then (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1 else 0) ∧
        (∑' z, if hybridBadLog a pk x z.2
          then (ProbComp.eval (prog.runLog fun q => pure (H q)) z).toReal * ind z.1 else 0) ≤
          Pr[prog.runLog (fun q => pure (H q)) >>= fun z => pure (hybridBadLog a pk x z.2)] := by
    refine ⟨tsum_nonneg fun z => by split_ifs <;> positivity, ?_⟩
    rw [ProbComp.eval_bind, Probability.PMF.bind_apply_toReal_tsum]
    refine Summable.tsum_le_tsum (fun z => by
        cases hybridBadLog a pk x z.2
        · simp [ProbComp.eval_pure]
        · simpa [ProbComp.eval_pure] using
            mul_le_of_le_one_right ENNReal.toReal_nonneg (hind z.1).2)
      (summable_if_prob_mul (prog.runLog fun q => pure (H q))
        (fun z => hybridBadLog a pk x z.2 = true) (fun z => ind z.1) fun z => hind z.1)
      (summable_prob_mul_le_one (prog.runLog fun q => pure (H q))
        (fun z => Pr[pure (hybridBadLog a pk x z.2)]) fun _ =>
        ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
  have hbeq := prob_bad_eq_of_agree H₁ H₂ a pk x hagree prog
  rw [hsplit H₁, hsplit H₂, hgood, add_sub_add_left_eq_sub]
  exact abs_sub_le_iff.mpr ⟨by linarith [(hbd H₁).2, (hbd H₂).1],
    by linarith [(hbd H₁).1, (hbd H₂).2]⟩

private theorem abs_avg_unif_two_le {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (u w : ι₃ → ℝ) (hu : ∀ f, 0 ≤ u f) (hw : ∀ f, 0 ≤ w f)
    (r₁ r₂ bd : ι₁ → ι₂ → ι₃ → ℝ)
    (hstep : ∀ c₁ tag f, |r₁ c₁ tag f - r₂ c₁ tag f| ≤ bd c₁ tag f) :
    |(Fintype.card ι₁ : ℝ)⁻¹ * ∑ c₁, (Fintype.card ι₂ : ℝ)⁻¹ * ∑ tag,
        ∑ f, u f * (w f * r₁ c₁ tag f) -
      (Fintype.card ι₁ : ℝ)⁻¹ * ∑ c₁, (Fintype.card ι₂ : ℝ)⁻¹ * ∑ tag,
        ∑ f, u f * (w f * r₂ c₁ tag f)| ≤
      ∑ f, u f * (w f * ((Fintype.card ι₁ : ℝ)⁻¹ * ∑ c₁,
        (Fintype.card ι₂ : ℝ)⁻¹ * ∑ tag, bd c₁ tag f)) := by
  rw [swap_unif_two u w bd, ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun c₁ _ => ?_) (by positivity)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun tag _ => ?_) (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hu f), ← mul_sub, abs_mul, abs_of_nonneg (hw f)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstep c₁ tag f) (hw f)) (hu f)

private def hybridPost : (Req × State) ⊕ Bool → Bool
  | .inr b => b
  | .inl _ => false

private noncomputable def realStage2 (a : Salt) (pk : PK) (fwd : PK → X → X)
    (sel : Req → BitString n) (x : X) (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    (Req × State) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool
  | .inr b => pure b
  | .inl (req, st) => do
    let pad ← ProbOracleComp.query (a, pk, Sum.inl x)
    let c₁ := sel req + pad
    let tag ← ProbOracleComp.query (a, pk, Sum.inr (x, c₁))
    let r ← B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))
    pure (hybridPost r)

private noncomputable def randStage2 (a : Salt) (pk : PK) (fwd : PK → X → X) (x : X)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    (Req × State) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool
  | .inr b => pure b
  | .inl (_, st) => do
    let c₁ ← ProbOracleComp.sample ($ᵗ BitString n)
    let tag ← ProbOracleComp.sample ($ᵗ BitString n)
    let r ← B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))
    pure (hybridPost r)

private noncomputable def realFixedX (a : Salt) (pk : PK) (fwd : PK → X → X)
    (sel : Req → BitString n) (x : X) (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool :=
  B (a, pk, none) >>= realStage2 a pk fwd sel x B

private noncomputable def randFixedX (a : Salt) (pk : PK) (fwd : PK → X → X) (x : X)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool :=
  B (a, pk, none) >>= randStage2 a pk fwd x B

private theorem real_rand_good_diff_le [Fintype X] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] (H₀ : SaltedHybridDomain Salt PK X n → BitString n) (a : Salt) (pk : PK)
    (fwd : PK → X → X) (x : X) (st : State) (m : BitString n)
    (B : SaltedHybridOnline Salt PK X State Req Bool n)
    (z : ((Req × State) ⊕ Bool) × List (SaltedHybridDomain Salt PK X n × BitString n))
    (hz : hybridBadLog a pk x z.2 = false) :
    let u (f : SaltedHybridInput X n → BitString n) : ℝ :=
      (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal
    let pLog (f : SaltedHybridInput X n → BitString n) : ℝ :=
      (ProbComp.eval ((B (a, pk, none)).runLog fun q => pure (plantOracle a pk H₀ f q)) z).toReal
    |∑ f, u f * (pLog f * Pr[(B (a, pk, some (st, ⟨fwd pk x, m + f (Sum.inl x),
          f (Sum.inr (x, m + f (Sum.inl x)))⟩)) >>= fun r => pure (hybridPost r)).run
            fun q => pure (plantOracle a pk H₀ f q)]) -
      ∑ f, u f * (pLog f * ((Fintype.card (BitString n) : ℝ)⁻¹ * ∑ c₁,
          (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ tag,
            Pr[(B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩)) >>= fun r => pure (hybridPost r)).run
              fun q => pure (plantOracle a pk H₀ f q)]))| ≤
      ∑ f, u f * (pLog f * ((Fintype.card (BitString n) : ℝ)⁻¹ * ∑ c₁,
        (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ tag,
          Pr[(B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))).runLog
            (fun q => pure (plantOracle a pk H₀ f q)) >>= fun z₂ =>
              pure (hybridBadLog a pk x z₂.2)])) := by
  intro u pLog
  have hpatch := eval_uniform_patchSlice x m fun f => pLog f *
    Pr[(B (a, pk, some (st, ⟨fwd pk x, m + f (Sum.inl x),
      f (Sum.inr (x, m + f (Sum.inl x)))⟩)) >>= fun r => pure (hybridPost r)).run
        fun q => pure (plantOracle a pk H₀ f q)]
  have hpatch' := hpatch.trans (congrArg _ <| Finset.sum_congr rfl fun c₁ _ =>
    congrArg _ <| Finset.sum_congr rfl fun tag _ => Finset.sum_congr rfl fun f _ => by
      have hp := eval_runLog_eq_of_good
        (plantOracle a pk H₀ (patchSlice f x m c₁ tag)) (plantOracle a pk H₀ f)
        a pk x (patchSlice_agree H₀ f a pk x m c₁ tag) (B (a, pk, none)) hz
      simp only [pLog]
      rw [hp, show patchSlice f x m c₁ tag (Sum.inl x) = m + c₁ by
        simp [patchSlice, Function.update_of_ne], BitString.add_cancel_left,
        show patchSlice f x m c₁ tag (Sum.inr (x, c₁)) = tag by simp [patchSlice]])
  rw [hpatch', swap_unif_two u pLog]
  exact abs_avg_unif_two_le u pLog (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) _ _ _ fun c₁ tag f =>
    abs_run_agree_le_bad (plantOracle a pk H₀ (patchSlice f x m c₁ tag))
      (plantOracle a pk H₀ f) a pk x (patchSlice_agree H₀ f a pk x m c₁ tag)
      (B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))) hybridPost

private theorem sum_exp_runLog_eq_tsum {ι α : Type} [Fintype ι] (u : ι → ℝ)
    (p : ι → ProbComp α) (w : ι → α → ℝ) (hw : ∀ f z, 0 ≤ w f z ∧ w f z ≤ 1) :
    ∑ f, u f * ∑' z, (ProbComp.eval (p f) z).toReal * w f z =
      ∑' z, ∑ f, u f * ((ProbComp.eval (p f) z).toReal * w f z) :=
  (Finset.sum_congr rfl fun _ _ => tsum_mul_left.symm).trans
    (Summable.tsum_finsetSum fun f _ =>
      (summable_prob_mul_le_one (p f) (w f) (hw f)).mul_left (u f)).symm

private theorem fixedX_exp_eq_tsum [Fintype X] [DecidableEq Salt] [DecidableEq PK] [DecidableEq X]
    (H₀ : SaltedHybridDomain Salt PK X n → BitString n) (a : Salt) (pk : PK)
    (B : SaltedHybridOnline Salt PK X State Req Bool n)
    (k : (Req × State) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool)
    (w : (SaltedHybridInput X n → BitString n) →
      ((Req × State) ⊕ Bool) × List (SaltedHybridDomain Salt PK X n × BitString n) → ℝ)
    (hw : ∀ f z, 0 ≤ w f z ∧ w f z ≤ 1)
    (hstep : ∀ f z, Pr[(k z.1).run fun q => pure (plantOracle a pk H₀ f q)] = w f z) :
    ∑ f, (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
        Pr[(B (a, pk, none) >>= k).run fun q => pure (plantOracle a pk H₀ f q)] =
      ∑' z, ∑ f, (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
        ((ProbComp.eval ((B (a, pk, none)).runLog fun q => pure (plantOracle a pk H₀ f q))
          z).toReal * w f z) := by
  refine (Finset.sum_congr rfl fun f _ => congrArg _ ?_).trans (sum_exp_runLog_eq_tsum _ _ w hw)
  rw [run_bind, ProbComp.eval_bind, ← ProbOracleComp.map_fst_eval_runLog (B (a, pk, none)),
    PMF.bind_map, Probability.PMF.bind_apply_toReal_tsum]
  exact tsum_congr fun z => by
    dsimp only [Function.comp_apply]
    rw [hstep f z]

private theorem abs_tsum_sub_le_tsum_bound {α β : Type} [Fintype α]
    (u : α → ℝ) (p : α → ProbComp β) (wR wI wB : α → β → ℝ)
    (hwR : ∀ f z, 0 ≤ wR f z ∧ wR f z ≤ 1) (hwI : ∀ f z, 0 ≤ wI f z ∧ wI f z ≤ 1)
    (hwB : ∀ f z, 0 ≤ wB f z ∧ wB f z ≤ 1)
    (hstep : ∀ z, |∑ f, u f * ((ProbComp.eval (p f) z).toReal * wR f z) -
      ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wI f z)| ≤
      ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wB f z)) :
    |(∑' z, ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wR f z)) -
      (∑' z, ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wI f z))| ≤
      ∑' z, ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wB f z) := by
  have hs (w : α → β → ℝ) (hw : ∀ f z, 0 ≤ w f z ∧ w f z ≤ 1) :=
    summable_sum (s := Finset.univ) fun f _ =>
      (summable_prob_mul_le_one (p f) (w f) (hw f)).mul_left (u f)
  rw [← (hs wR hwR).tsum_sub (hs wI hwI)]
  have hnorm := norm_tsum_le_tsum_norm (f := fun z =>
    (∑ f, u f * ((ProbComp.eval (p f) z).toReal * wR f z)) -
      ∑ f, u f * ((ProbComp.eval (p f) z).toReal * wI f z))
    (by simpa only [Real.norm_eq_abs] using ((hs wR hwR).sub (hs wI hwI)).abs)
  rw [Real.norm_eq_abs] at hnorm
  simp_rw [Real.norm_eq_abs] at hnorm
  exact hnorm.trans (Summable.tsum_le_tsum hstep ((hs wR hwR).sub (hs wI hwI)).abs (hs wB hwB))

private theorem abs_real_sub_rand_plant_le [Fintype X] [DecidableEq Salt] [DecidableEq PK]
    [DecidableEq X] (H₀ : SaltedHybridDomain Salt PK X n → BitString n) (a : Salt) (pk : PK)
    (fwd : PK → X → X) (sel : Req → BitString n) (x : X)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    |(∑ f, (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
        Pr[(realFixedX a pk fwd sel x B).run fun q => pure (plantOracle a pk H₀ f q)]) -
      (∑ f, (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
        Pr[(randFixedX a pk fwd x B).run fun q => pure (plantOracle a pk H₀ f q)])| ≤
      ∑ f, (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal *
        Pr[randLogProb a pk (fwd pk x) B (plantOracle a pk H₀ f) >>= fun log =>
          pure (hybridBadLog a pk x log)] := by
  let u f := (uniformOracle (SaltedHybridInput X n) (BitString n) f).toReal
  let p f := (B (a, pk, none)).runLog fun q => pure (plantOracle a pk H₀ f q)
  let Z := ((Req × State) ⊕ Bool) × List (SaltedHybridDomain Salt PK X n × BitString n)
  let wR f (z : Z) := Pr[(realStage2 a pk fwd sel x B z.1).run
    fun q => pure (plantOracle a pk H₀ f q)]
  let wI f (z : Z) := Pr[(randStage2 a pk fwd x B z.1).run
    fun q => pure (plantOracle a pk H₀ f q)]
  let wB f (z : Z) :=
    if hybridBadLog a pk x z.2 then (1 : ℝ) else match z.1 with
      | .inr _ => 0
      | .inl (_, st) => (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ c₁,
          (Fintype.card (BitString n) : ℝ)⁻¹ * ∑ tag,
            Pr[(B (a, pk, some (st, ⟨fwd pk x, c₁, tag⟩))).runLog
              (fun q => pure (plantOracle a pk H₀ f q)) >>= fun z₂ =>
                pure (hybridBadLog a pk x z₂.2)]
  have hpr {α : Type} (c : ProbComp α) (y : α) : 0 ≤ (ProbComp.eval c y).toReal ∧
      (ProbComp.eval c y).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩
  have hwR f z : 0 ≤ wR f z ∧ wR f z ≤ 1 := hpr _ _
  have hwI f z : 0 ≤ wI f z ∧ wI f z ≤ 1 := hpr _ _
  have hwB f z : 0 ≤ wB f z ∧ wB f z ≤ 1 := by
    cases hz : hybridBadLog a pk x z.2 <;> simp only [wB, hz, Bool.false_eq_true, ↓reduceIte]
    · cases z.1 with
      | inl _ => exact avg_unif_two_mem_Icc _ fun _ _ => hpr _ _
      | inr _ => exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  unfold realFixedX randFixedX
  rw [fixedX_exp_eq_tsum H₀ a pk B _ wR hwR (fun _ _ => rfl),
    fixedX_exp_eq_tsum H₀ a pk B _ wI hwI (fun _ _ => rfl)]
  refine (abs_tsum_sub_le_tsum_bound u p wR wI wB hwR hwI hwB fun z => ?_).trans_eq
    ((sum_exp_runLog_eq_tsum u p wB hwB).symm.trans (Finset.sum_congr rfl fun f _ =>
      congrArg (u f * ·) ((tsum_congr fun z => by
        dsimp only [p, wB]
        congr 1
        split_ifs
        · rfl
        · rcases z with ⟨⟨_, _⟩ | _, _⟩ <;> rfl).trans
          (sum_randLogProb_eq H₀ a pk fwd x B f).symm)))
  cases hz : hybridBadLog a pk x z.2
  · rcases z with ⟨q | _, log⟩
    · simpa only [u, p, wR, wI, wB, realStage2, randStage2, run_bind, run_query, run_sample,
        pure_bind, plantOracle, and_self, ↓reduceIte, hz, Bool.false_eq_true,
        ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul] using
        real_rand_good_diff_le H₀ a pk fwd x q.2 (sel q.1) B (.inl q, log) hz
    · simp [wR, wI, wB, realStage2, randStage2, hz]
  · simp only [wB, hz, ↓reduceIte, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    simp only [mul_one, ← mul_sub, abs_mul,
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (ProbComp.eval (p f) z).toReal)]
    rw [abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ u f)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ENNReal.toReal_nonneg
      (abs_sub_le_iff.mpr ⟨by linarith [(hwR f z).2, (hwI f z).1],
        by linarith [(hwR f z).1, (hwI f z).2]⟩)) ENNReal.toReal_nonneg

private theorem swap_sum_avg_x {ι : Type} [Fintype ι] [Fintype X]
    (u : ι → ℝ) (g : ι → X → ℝ) :
    ∑ f, u f * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X, g f x) =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X, ∑ f, u f * g f x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem good_slice_realRand_le [Fintype Salt] [Fintype PK] [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X] {P T : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (fwd : PK → X → X) (sel : Req → BitString n)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) (hB : ∀ c, (B c).IsQueryBounded T)
    (a : Salt) (pk : PK) (hfree : ∀ inp, (a, pk, inp) ∉ O.fixed) :
    |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          (Pr[(realFixedX a pk fwd sel x B).run fun q => pure (H q)] -
           Pr[(randFixedX a pk fwd x B).run fun q => pure (H q)]))| ≤
      (2 * T : ℝ) * ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          Pr[((hybridInvRed T B (a, pk, fwd pk x)).run fun q => pure (H q)) >>=
            fun x' => pure (decide (x' = x))]) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  simp_rw [tsum_fintype]
  conv_lhs =>
    arg 1
    rw [sum_toReal_plantOracle_eq O a pk hfree]
  conv_rhs =>
    arg 2
    rw [sum_toReal_plantOracle_eq O a pk hfree]
  simp_rw [swap_sum_avg_x]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card X : ℝ)⁻¹),
    mul_left_comm (2 * T : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ => ?_)
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_left_comm (2 * T : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine (abs_real_sub_rand_plant_le H a pk fwd sel x B).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun f _ => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bad_prob_le_mul_inv hB a pk fwd x (plantOracle a pk H f))
      ENNReal.toReal_nonneg

private theorem bfrom_stage1_eq_avg [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (B : SaltedHybridOnline Salt PK X State Req Bool n)
    (exp : SaltedHybridOnline Salt PK X State Req Bool n →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool)
    (stage2 : Salt → PK → X → (Req × State) ⊕ Bool →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool)
    (hstage2_inr : ∀ a pk x b, stage2 a pk x (.inr b) = pure b)
    (hexp : exp B = do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let pk ← ProbOracleComp.sample pkGen
      match ← B (a, pk, none) with
      | .inr b => pure b
      | .inl p => ProbOracleComp.sample ($ᵗ X) >>= fun x => stage2 a pk x (.inl p)) :
    (Game.succProbability (bfromGame O exp B) : ℝ) =
      ∑ pk : PK, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            Pr[(B (a, pk, none) >>= stage2 a pk x).run fun q => pure (H q)])) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  have hpull (a : Salt) (pk : PK) (H : SaltedHybridDomain Salt PK X n → BitString n) :
      Pr[ProbOracleComp.run (B (a, pk, none)) (fun q => pure (H q)) >>= fun resp =>
        (match resp with
          | .inr b => pure b
          | .inl p => ProbOracleComp.sample ($ᵗ X) >>= fun x => stage2 a pk x (.inl p)).run
          fun q => pure (H q)] =
      (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
        Pr[(B (a, pk, none) >>= stage2 a pk x).run fun q => pure (H q)] := by
    have hts (f : (Req × State) ⊕ Bool → ProbComp Bool) :
        Pr[(ProbOracleComp.run (B (a, pk, none)) fun q => pure (H q)) >>= f] =
          ∑' resp, (ProbComp.eval ((B (a, pk, none)).run fun q => pure (H q)) resp).toReal *
            Pr[f resp] := by
      rw [ProbComp.eval_bind]
      exact Probability.PMF.bind_apply_toReal_tsum _ _ true
    rw [hts]
    simp_rw [run_bind, hts]
    rw [← Summable.tsum_finsetSum (fun x _ => summable_prob_mul_le_one _ _ fun _ =>
      ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩), ← tsum_mul_left]
    refine tsum_congr fun resp => ?_
    cases resp with
    | inr _ =>
      have hcardX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X))
      simp only [hstage2_inr, run_pure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hcardX, one_mul]
    | inl _ =>
      rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul,
        ← Finset.mul_sum, mul_left_comm]
  rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    hexp]
  simp_rw [tsum_fintype, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
  have hreord := sum_reorder_avg (fun H => (O.toPMF H).toReal) (Fintype.card Salt : ℝ)⁻¹
    (fun pk => (ProbComp.eval pkGen pk).toReal)
    (fun H a pk => (Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      Pr[(B (a, pk, none) >>= stage2 a pk x).run fun q => pure (H q)])
  simp_rw [run_bind] at hreord ⊢
  exact (Finset.sum_congr rfl fun H _ => congrArg _ (congrArg _ (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun pk _ => congrArg _ (by
      simpa only [run_bind, ProbComp.probability_bind, ProbComp.eval_uniform,
        Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        using hpull a pk H)))).trans hreord

private theorem avg_four_sub {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂]
    [Fintype ι₃] [Fintype ι₄] (w₁ : ι₁ → ℝ) (c₂ : ℝ) (w₃ : ι₃ → ℝ) (c₄ : ℝ)
    (f g : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    (∑ a, w₁ a * (c₂ * ∑ b, ∑ c, w₃ c * (c₄ * ∑ d, f a b c d))) -
      (∑ a, w₁ a * (c₂ * ∑ b, ∑ c, w₃ c * (c₄ * ∑ d, g a b c d))) =
      ∑ a, w₁ a * (c₂ * ∑ b, ∑ c, w₃ c * (c₄ * ∑ d, (f a b c d - g a b c d))) := by
  simp only [← Finset.sum_sub_distrib, ← mul_sub]

private theorem bfrom_realSel_sub_rand_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X) (sel : Req → BitString n)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) :
    (Game.succProbability (bfromGame O (saltedHybridPKERealSelExp pkGen fwd sel) B) : ℝ) -
      (Game.succProbability (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ) =
      ∑ pk : PK, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            (Pr[(realFixedX a pk fwd sel x B).run fun q => pure (H q)] -
             Pr[(randFixedX a pk fwd x B).run fun q => pure (H q)]))) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  have h1 := bfrom_stage1_eq_avg O pkGen B (saltedHybridPKERealSelExp pkGen fwd sel)
    (fun a pk x => realStage2 a pk fwd sel x B) (fun _ _ _ _ => rfl) (by
      unfold saltedHybridPKERealSelExp
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun
        | .inr _ => rfl
        | .inl _ => by
          simp only [realStage2]
          exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _
            (funext fun _ => congrArg _ (funext fun q => by cases q <;> rfl))))))))
  have h2 := bfrom_stage1_eq_avg O pkGen B (saltedHybridPKERandExp pkGen fwd)
    (fun a pk x => randStage2 a pk fwd x B) (fun _ _ _ _ => rfl) (by
      unfold saltedHybridPKERandExp
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun
        | .inr _ => rfl
        | .inl _ => by
          simp only [randStage2]
          exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _
            (funext fun _ => congrArg _ (funext fun q => by cases q <;> rfl))))))))
  rw [h1, h2]
  simp_rw [tsum_fintype]
  exact avg_four_sub (fun pk => (ProbComp.eval pkGen pk).toReal) (Fintype.card Salt : ℝ)⁻¹
    (fun H => (O.toPMF H).toReal) (Fintype.card X : ℝ)⁻¹ _ _

private theorem abs_avg_fixedX_diff_le_one [Fintype Salt] [Fintype PK] [Fintype X] [Nonempty X]
    [DecidableEq Salt] [DecidableEq PK] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (e₁ e₂ : X → ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool) :
    |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          (Pr[(e₁ x).run fun q => pure (H q)] - Pr[(e₂ x).run fun q => pure (H q)]))| ≤ 1 := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  simp_rw [tsum_fintype]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (s := Finset.univ) fun H _ => ?_).trans_eq
      (Probability.PMF.sum_toReal O.toPMF))
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_of_le_one_right ENNReal.toReal_nonneg ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have hpr (p : ProbComp Bool) :=
    (⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩ : 0 ≤ Pr[p] ∧ Pr[p] ≤ 1)
  have hsum_le : ∑ x : X, |Pr[(e₁ x).run fun q => pure (H q)] -
      Pr[(e₂ x).run fun q => pure (H q)]| ≤ ∑ _x : X, (1 : ℝ) :=
    Finset.sum_le_sum fun x _ => abs_sub_le_iff.mpr
      ⟨by linarith [(hpr ((e₁ x).run fun q => pure (H q))).2,
          (hpr ((e₂ x).run fun q => pure (H q))).1],
       by linarith [(hpr ((e₁ x).run fun q => pure (H q))).1,
          (hpr ((e₂ x).run fun q => pure (H q))).2]⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum_le
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le)
    (by positivity)).trans_eq (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

private theorem abs_avg_salt_pk_le [Fintype Salt] [Fintype PK] (pkGen : ProbComp PK)
    (g : Salt → PK → ℝ) :
    |∑ pk : PK, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, g a pk)|
      ≤ ∑ pk : PK, (ProbComp.eval pkGen pk).toReal *
        ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, |g a pk|) :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity))
      ENNReal.toReal_nonneg)

private theorem avg_salt_pk_inv_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P T : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State Req Bool n) (c : ℝ) :
    ∑ pk : PK, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
      c * ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
        ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
          Pr[((hybridInvRed T B (a, pk, fwd pk x)).run fun q => pure (H q)) >>=
            fun x' => pure (decide (x' = x))])) =
      c * (Game.succProbability
        (bfromGame O (saltedOWFInvExp pkGen fwd) (hybridInvRed T B)) : ℝ) := by
  rw [bfrom_owfInv_eq_avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    simp_rw [← Finset.mul_sum]
    ring

private theorem bfrom_realRand_avg_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P T : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n) Bool n)
    (hB : ∀ c, (B c).IsQueryBounded T) {saltTerm : ℝ}
    (havg : ∀ (diff invT : Salt → PK → ℝ), (∀ a pk, diff a pk ≤ 1) → (∀ a pk, 0 ≤ invT a pk) →
      (∀ a pk, (∀ inp, (a, pk, inp) ∉ O.fixed) → diff a pk ≤ invT a pk) →
      ∑ pk, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a, diff a pk) ≤
        saltTerm + ∑ pk, (ProbComp.eval pkGen pk).toReal *
          ((Fintype.card Salt : ℝ)⁻¹ * ∑ a, invT a pk)) :
    (Game.advantage (bfromGame O (saltedHybridPKERealExp pkGen fwd) B)
      (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ) ≤
      saltTerm + (2 * T : ℝ) * (Game.succProbability
        (bfromGame O (saltedOWFInvExp pkGen fwd) (hybridInvRed T B)) : ℝ) := by
  let diff a pk := |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
    ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      (Pr[(realFixedX a pk fwd id x B).run fun q => pure (H q)] -
       Pr[(randFixedX a pk fwd x B).run fun q => pure (H q)]))|
  let invT a pk := (2 * T : ℝ) * ∑' H : SaltedHybridDomain Salt PK X n → BitString n,
    (O.toPMF H).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      Pr[((hybridInvRed T B (a, pk, fwd pk x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))])
  have h1 := (show (Game.advantage (bfromGame O (saltedHybridPKERealExp pkGen fwd) B)
      (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ) ≤
      ∑ pk, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a, diff a pk) by
    rw [Game.coe_advantage, show (saltedHybridPKERealExp pkGen fwd :
      SaltedHybridOnline Salt PK X State (BitString n) Bool n → _) =
      saltedHybridPKERealSelExp pkGen fwd id from rfl, bfrom_realSel_sub_rand_eq O pkGen fwd id B]
    exact abs_avg_salt_pk_le pkGen _)
  have h2 := havg diff invT (fun _ _ => abs_avg_fixedX_diff_le_one O _ _)
    (fun _ _ => mul_nonneg (by positivity) (tsum_nonneg fun _ => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))))
    (fun a pk hfree => good_slice_realRand_le O fwd id B hB a pk hfree)
  linarith [h1, h2, avg_salt_pk_inv_eq (T := T) O pkGen fwd B (2 * T : ℝ)]

private theorem bfrom_lr_sub_eq [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n × BitString n) Bool n) :
    (Game.succProbability (bfromGame O (saltedHybridPKELRExp pkGen fwd false) B) : ℝ) -
      (Game.succProbability (bfromGame O (saltedHybridPKELRExp pkGen fwd true) B) : ℝ) =
      ∑ pk, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a,
        ∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
          ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
            (Pr[(realFixedX a pk fwd Prod.fst x B).run fun q => pure (H q)] -
             Pr[(realFixedX a pk fwd Prod.snd x B).run fun q => pure (H q)]))) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  have hL := bfrom_realSel_sub_rand_eq O pkGen fwd Prod.fst B
  have hR := bfrom_realSel_sub_rand_eq O pkGen fwd Prod.snd B
  rw [(show ∀ a b c : ℝ, a - b = (a - c) - (b - c) from fun _ _ _ => by ring) _ _
    (Game.succProbability (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ)]
  change (Game.succProbability (bfromGame O (saltedHybridPKERealSelExp pkGen fwd Prod.fst) B) : ℝ)
    - _ - ((Game.succProbability
      (bfromGame O (saltedHybridPKERealSelExp pkGen fwd Prod.snd) B) : ℝ) - _) = _
  rw [hL, hR]
  simp_rw [tsum_fintype]
  rw [avg_four_sub (fun pk => (ProbComp.eval pkGen pk).toReal) (Fintype.card Salt : ℝ)⁻¹
    (fun H => (O.toPMF H).toReal) (Fintype.card X : ℝ)⁻¹ _ _]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _ (Finset.sum_congr rfl fun _ _ =>
      by ring))))

private theorem bfrom_lr_invRed [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype PK] [DecidableEq PK] [Fintype X] [Nonempty X] [DecidableEq X] {P T : ℕ}
    (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n × BitString n) Bool n)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.advantage (bfromGame O (saltedHybridPKELRExp pkGen fwd false) B)
      (bfromGame O (saltedHybridPKELRExp pkGen fwd true) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (4 * T : ℝ) * (Game.succProbability
          (bfromGame O (saltedOWFInvExp pkGen fwd) (hybridInvRed T B)) : ℝ) := by
  let _ : Fintype (SaltedHybridDomain Salt PK X n → BitString n) := Pi.instFintype
  let diff a pk := |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
    ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      (Pr[(realFixedX a pk fwd Prod.fst x B).run fun q => pure (H q)] -
       Pr[(realFixedX a pk fwd Prod.snd x B).run fun q => pure (H q)]))|
  let invT a pk := (4 * T : ℝ) * ∑' H : SaltedHybridDomain Salt PK X n → BitString n,
    (O.toPMF H).toReal * ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
      Pr[((hybridInvRed T B (a, pk, fwd pk x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))])
  have h1 := (show (Game.advantage (bfromGame O (saltedHybridPKELRExp pkGen fwd false) B)
      (bfromGame O (saltedHybridPKELRExp pkGen fwd true) B) : ℝ) ≤
      ∑ pk, (ProbComp.eval pkGen pk).toReal * ((Fintype.card Salt : ℝ)⁻¹ * ∑ a, diff a pk) by
    rw [Game.coe_advantage, bfrom_lr_sub_eq O pkGen fwd B]
    exact abs_avg_salt_pk_le pkGen _)
  have h2 := avg_salt_pk_bound O pkGen diff invT (fun _ _ => abs_avg_fixedX_diff_le_one O _ _)
    (fun _ _ => mul_nonneg (by positivity) (tsum_nonneg fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg))))
    (fun a pk hfree => by
      have hL := good_slice_realRand_le O fwd Prod.fst B hB a pk hfree
      have hR := good_slice_realRand_le O fwd Prod.snd B hB a pk hfree
      have htri : diff a pk ≤
          |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
              (Pr[(realFixedX a pk fwd Prod.fst x B).run fun q => pure (H q)] -
               Pr[(randFixedX a pk fwd x B).run fun q => pure (H q)]))| +
          |∑' H : SaltedHybridDomain Salt PK X n → BitString n, (O.toPMF H).toReal *
            ((Fintype.card X : ℝ)⁻¹ * ∑ x : X,
              (Pr[(realFixedX a pk fwd Prod.snd x B).run fun q => pure (H q)] -
               Pr[(randFixedX a pk fwd x B).run fun q => pure (H q)]))| :=
        (abs_sub _ _).trans_eq' (congrArg abs <| by
          simp_rw [tsum_fintype, ← Finset.sum_sub_distrib, ← mul_sub]
          exact Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _
            ((Finset.sum_sub_distrib ..).symm.trans (Finset.sum_congr rfl fun _ _ => by ring))))
      dsimp only [invT]
      linarith)
  linarith [h1, h2, avg_salt_pk_inv_eq (T := T) O pkGen fwd B (4 * T : ℝ)]

end Helpers

/-! ### Public Concrete `BF-ROM` and `AI-ROM` `IND-CPA` Theorems -/

section ConcreteBounds

variable {Salt PK X State : Type} {n : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype X] [Nonempty X] [DecidableEq X]

/-- **BF-ROM Salted Hybrid KEM-DEM `IND$-CPA` Reduction.** Exists a single uniform `2 * T`-query
inversion adversary `inv` (independent of `P`, `O`, and `sk`) bounding advantage by
`P / |Salt| + 2 * T * Pr[inv wins saltedOWFInvExp]`. -/
public theorem bfrom_saltedHybridPKERealRand_le {T : ℕ}
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n) Bool n)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∃ inv : Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ c, (inv c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ) (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P),
        (Game.advantage (bfromGame O (saltedHybridPKERealExp pkGen fwd) B)
          (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ) ≤
          (P : ℝ) / (Fintype.card Salt : ℝ) + (2 * T : ℝ) *
            (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) inv) : ℝ) :=
  ⟨hybridInvRed T B, isQueryBounded_hybridInvRed hB,
    fun _ O => bfrom_realRand_avg_le O pkGen fwd B hB (avg_salt_pk_bound O pkGen)⟩

/-- **BF-ROM Salted Hybrid KEM-DEM `IND$-CPA` Reduction (Uniform `pkGen`).** -/
public theorem bfrom_saltedHybridPKERealRand_uniformPK_le [Nonempty PK] {T : ℕ}
    (pkGen : ProbComp PK) (hunif : ProbComp.eval pkGen = PMF.uniformOfFintype PK)
    (fwd : PK → X → X) (B : SaltedHybridOnline Salt PK X State (BitString n) Bool n)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∃ inv : Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ c, (inv c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ) (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P),
        (Game.advantage (bfromGame O (saltedHybridPKERealExp pkGen fwd) B)
          (bfromGame O (saltedHybridPKERandExp pkGen fwd) B) : ℝ) ≤
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card PK : ℝ)) + (2 * T : ℝ) *
            (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) inv) : ℝ) :=
  ⟨hybridInvRed T B, isQueryBounded_hybridInvRed hB,
    fun _ O => bfrom_realRand_avg_le O pkGen fwd B hB (avg_salt_pk_uniform_bound O pkGen hunif)⟩

/-- **BF-ROM Salted Hybrid KEM-DEM Left-vs-Right `IND-CPA` Reduction.** -/
public theorem bfrom_saltedHybridPKELR_le {T : ℕ} (pkGen : ProbComp PK) (fwd : PK → X → X)
    (B : SaltedHybridOnline Salt PK X State (BitString n × BitString n) Bool n)
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∃ inv : Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ c, (inv c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ) (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P),
        (Game.advantage (bfromGame O (saltedHybridPKELRExp pkGen fwd false) B)
          (bfromGame O (saltedHybridPKELRExp pkGen fwd true) B) : ℝ) ≤
          (P : ℝ) / (Fintype.card Salt : ℝ) + (4 * T : ℝ) *
            (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) inv) : ℝ) :=
  ⟨hybridInvRed T B, isQueryBounded_hybridInvRed hB,
    fun _ O => bfrom_lr_invRed O pkGen fwd B hB⟩

private theorem airom_lift_aux {Req : Type} {S T : ℕ}
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (e₁ e₂ : SaltedHybridOnline Salt PK X State Req Bool n →
      ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) Bool)
    (he₁ : ∀ B, (∀ c, (B c).IsQueryBounded T) → (e₁ B).IsQueryBounded (2 * T + 2))
    (he₂ : ∀ B, (∀ c, (B c).IsQueryBounded T) → (e₂ B).IsQueryBounded (2 * T + 2))
    (A : SaltedHybridAdversary Salt PK X State Req Bool n S)
    (hA : A.IsQueryBounded T) (P : ℕ) (hP : 1 ≤ P) (slack : ℝ) (hslack : 0 < slack)
    (saltTerm c ε : ℝ)
    (hbf : ∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
        (σ : BitString S),
      (Game.advantage (bfromGame O e₁ (A.online σ)) (bfromGame O e₂ (A.online σ)) : ℝ) ≤
        saltTerm + c * (Game.succProbability
          (bfromGame O (saltedOWFInvExp pkGen fwd) (hybridInvRed T (A.online σ))) : ℝ))
    (hc : 0 ≤ c)
    (hε : ∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
        (σ : BitString S), (Game.succProbability
          (bfromGame O (saltedOWFInvExp pkGen fwd) (hybridInvRed T (A.online σ))) : ℝ) ≤ ε) :
    (Game.advantage (airomGame e₁ A) (airomGame e₂ A) : ℝ) ≤
      saltTerm + c * ε +
        2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
        (2 : ℝ) ^ (-slack) :=
  airom_to_bfrom_distinguish_of_le e₁ e₂ he₁ he₂ A hA hP hslack
    (ε := saltTerm + c * ε) fun O σ =>
      (hbf O σ).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hε O σ) hc))

/-- **AI-ROM Salted Hybrid KEM-DEM `IND$-CPA` Lift.** -/
public theorem airom_saltedHybridPKERealRand_le {S T : ℕ}
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State (BitString n) Bool n S)
    (hA : A.IsQueryBounded T) :
    ∃ inv : BitString S → Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ σ c, (inv σ c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (slack : ℝ), 0 < slack → ∀ (ε : ℝ),
        (∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
          (σ : BitString S),
          (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) (inv σ)) : ℝ) ≤ ε) →
        (Game.advantage (saltedHybridPKERealGame pkGen fwd A)
          (saltedHybridPKERandGame pkGen fwd A) : ℝ) ≤
          (P : ℝ) / (Fintype.card Salt : ℝ) + (2 * T : ℝ) * ε +
            2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
            (2 : ℝ) ^ (-slack) :=
  ⟨fun σ => hybridInvRed T (A.online σ),
    fun σ => isQueryBounded_hybridInvRed (hA.online_bounded σ), fun P hP slack hslack ε hε =>
      (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
        (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans
      (airom_lift_aux pkGen fwd
        (saltedHybridPKERealExp pkGen fwd) (saltedHybridPKERandExp pkGen fwd)
        (fun _ hB => isQueryBounded_saltedHybridPKERealExp pkGen fwd hB)
        (fun _ hB => (isQueryBounded_saltedHybridPKERandExp pkGen fwd hB).mono
          (Nat.le_add_right _ _))
        A hA P hP slack hslack _ _ ε
        (fun O σ => bfrom_realRand_avg_le O pkGen fwd (A.online σ) (hA.online_bounded σ)
          (avg_salt_pk_bound O pkGen))
        (by positivity) hε)⟩

/-- **AI-ROM Salted Hybrid KEM-DEM `IND$-CPA` Lift (Uniform `pkGen`).** -/
public theorem airom_saltedHybridPKERealRand_uniformPK_le [Nonempty PK] {S T : ℕ}
    (pkGen : ProbComp PK) (hunif : ProbComp.eval pkGen = PMF.uniformOfFintype PK)
    (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State (BitString n) Bool n S)
    (hA : A.IsQueryBounded T) :
    ∃ inv : BitString S → Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ σ c, (inv σ c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (slack : ℝ), 0 < slack → ∀ (ε : ℝ),
        (∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
          (σ : BitString S),
          (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) (inv σ)) : ℝ) ≤ ε) →
        (Game.advantage (saltedHybridPKERealGame pkGen fwd A)
          (saltedHybridPKERandGame pkGen fwd A) : ℝ) ≤
          (P : ℝ) / ((Fintype.card Salt : ℝ) * (Fintype.card PK : ℝ)) + (2 * T : ℝ) * ε +
            2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
            (2 : ℝ) ^ (-slack) :=
  ⟨fun σ => hybridInvRed T (A.online σ),
    fun σ => isQueryBounded_hybridInvRed (hA.online_bounded σ), fun P hP slack hslack ε hε =>
      (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
        (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans
      (airom_lift_aux pkGen fwd
        (saltedHybridPKERealExp pkGen fwd) (saltedHybridPKERandExp pkGen fwd)
        (fun _ hB => isQueryBounded_saltedHybridPKERealExp pkGen fwd hB)
        (fun _ hB => (isQueryBounded_saltedHybridPKERandExp pkGen fwd hB).mono
          (Nat.le_add_right _ _))
        A hA P hP slack hslack _ _ ε
        (fun O σ => bfrom_realRand_avg_le O pkGen fwd (A.online σ) (hA.online_bounded σ)
          (avg_salt_pk_uniform_bound O pkGen hunif))
        (by positivity) hε)⟩

/-- **AI-ROM Salted Hybrid KEM-DEM Left-vs-Right `IND-CPA` Lift.** -/
public theorem airom_saltedHybridPKELR_le {S T : ℕ}
    (pkGen : ProbComp PK) (fwd : PK → X → X)
    (A : SaltedHybridAdversary Salt PK X State (BitString n × BitString n) Bool n S)
    (hA : A.IsQueryBounded T) :
    ∃ inv : BitString S → Salt × PK × X →
        ProbOracleComp (fun _ : SaltedHybridDomain Salt PK X n => BitString n) X,
      (∀ σ c, (inv σ c).IsQueryBounded (2 * T)) ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (slack : ℝ), 0 < slack → ∀ (ε : ℝ),
        (∀ (O : BitFixingOracle (SaltedHybridDomain Salt PK X n) (BitString n) P)
          (σ : BitString S),
          (Game.succProbability (bfromGame O (saltedOWFInvExp pkGen fwd) (inv σ)) : ℝ) ≤ ε) →
        (Game.advantage (saltedHybridPKELRGame pkGen fwd false A)
          (saltedHybridPKELRGame pkGen fwd true A) : ℝ) ≤
          (P : ℝ) / (Fintype.card Salt : ℝ) + (4 * T : ℝ) * ε +
            2 * Real.log 2 * ((S : ℝ) + slack) * ((2 * T + 2 : ℕ) : ℝ) / (P : ℝ) +
            (2 : ℝ) ^ (-slack) :=
  ⟨fun σ => hybridInvRed T (A.online σ),
    fun σ => isQueryBounded_hybridInvRed (hA.online_bounded σ), fun P hP slack hslack ε hε =>
      (le_of_eq (congrArg NNReal.toReal (congrArg₂ Game.advantage
        (airomGame_congr_decEq _ _ _ _) (airomGame_congr_decEq _ _ _ _)))).trans
      (airom_lift_aux pkGen fwd
        (saltedHybridPKELRExp pkGen fwd false) (saltedHybridPKELRExp pkGen fwd true)
        (fun _ hB => isQueryBounded_saltedHybridPKELRExp pkGen fwd false hB)
        (fun _ hB => isQueryBounded_saltedHybridPKELRExp pkGen fwd true hB)
        A hA P hP slack hslack _ _ ε
        (fun O σ => bfrom_lr_invRed O pkGen fwd (A.online σ) (hA.online_bounded σ))
        (by positivity) hε)⟩

end ConcreteBounds

/-! ### Closed Non-Vacuity Witness (`T = 1`, Strictly `< 1`) -/

section NonVacuity

private noncomputable def nonVacAdv :
    SaltedHybridOnline (BitString 10) Unit (BitString 4) Unit (BitString 4) Bool 4
  | (a, (), none) => ProbOracleComp.query (a, (), Sum.inl (fun _ => false)) >>=
      fun pad => pure (.inl (pad, ()))
  | (_, (), some _) => pure (.inr false)

private theorem nonVac_invRed_avg (a : BitString 10)
    (H : SaltedHybridDomain (BitString 10) Unit (BitString 4) 4 → BitString 4) :
    (Fintype.card (BitString 4) : ℝ)⁻¹ * ∑ x : BitString 4,
      Pr[((hybridInvRed 1 nonVacAdv (a, (), x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))] = 1 / 16 := by
  let d : BitString 4 := Classical.choice inferInstance
  have hdrop {α : Type} [Fintype α] (p : ProbComp α) (b : ProbComp Bool) :
      Pr[p >>= fun _ => b] = Pr[b] := by
    rw [ProbComp.probability_bind, ← Finset.sum_mul, Probability.PMF.sum_toReal (ProbComp.eval p),
      one_mul]
  have hpr (y : BitString 4) (x : BitString 4) [Decidable (y = x)] :
      Pr[pure (decide (y = x))] = if y = x then (1 : ℝ) else 0 := by
    by_cases h : y = x <;> simp [h, ProbComp.eval_pure]
  have hx (x : BitString 4) :
      Pr[((hybridInvRed 1 nonVacAdv (a, (), x)).run fun q => pure (H q)) >>=
        fun x' => pure (decide (x' = x))] =
      2⁻¹ * ((if (fun _ : Fin 4 => false) = x then (1 : ℝ) else 0) +
        (if d = x then (1 : ℝ) else 0)) := by
    have hlog : (nonVacAdv (a, (), none)).runLog (fun q => pure (H q)) =
        pure (.inl (H (a, (), Sum.inl fun _ => false), ()),
          [((a, (), Sum.inl fun _ => false), H (a, (), Sum.inl fun _ => false))]) := by
      dsimp only [nonVacAdv, runLog]
      rw [runState_bind, runState_query]
      simp [runState_pure, StateT.run, Functor.map, StateT.map]
    rw [run_hybridInvRed_eq]
    unfold randLogProb
    rw [hlog]
    dsimp only [nonVacAdv]
    simp only [pure_bind, runLog, runState_pure, StateT.run_pure, List.append_nil, bind_assoc]
    rw [hdrop, hdrop, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, extractCand, List.getElem?_cons_zero,
      List.getElem?_cons_succ, List.getElem?_nil, and_self, ↓reduceIte, Sum.elim_inl, id_eq,
      Fintype.card_fin]
    rw [hpr]
    norm_num
    by_cases hd : d = x <;> simp [d, hd]
  simp_rw [hx, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  norm_num [BitString]

private example :
    let O : BitFixingOracle (SaltedHybridDomain (BitString 10) Unit (BitString 4) 4)
        (BitString 4) 4 := { fixed := ∅, card_le := by simp, vals := fun _ _ => false }
    (Game.advantage (bfromGame O (saltedHybridPKERealExp (pure ()) (fun _ x => x)) nonVacAdv)
      (bfromGame O (saltedHybridPKERandExp (pure ()) (fun _ x => x)) nonVacAdv) : ℝ) ≤
      1 / 256 + 1 / 8 := by
  intro O
  have hqb : ∀ c, (nonVacAdv c).IsQueryBounded 1 := by
    rintro ⟨a, ⟨⟩, _ | _⟩
    · exact (IsQueryBounded.query _).bind fun _ => .pure _ 0
    · exact .pure _ 1
  have hb := bfrom_realRand_avg_le O (pure ()) (fun _ x => x) nonVacAdv hqb
    (avg_salt_pk_bound O (pure ()))
  have hinv : (Game.succProbability
      (bfromGame O (saltedOWFInvExp (pure ()) (fun _ x => x)) (hybridInvRed 1 nonVacAdv)) : ℝ) =
      1 / 16 := by
    have hcard10 : (Fintype.card (BitString 10) : ℝ) ≠ 0 := by simp [BitString]
    rw [bfrom_owfInv_eq_avg]
    simp_rw [nonVac_invRed_avg, tsum_mul_right, Probability.PMF.tsum_toReal, one_mul]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard10, one_mul]
    norm_num [ProbComp.eval_pure]
  rw [show (Fintype.card (BitString 10) : ℝ) = 1024 by simp [BitString], hinv] at hb
  norm_num at hb ⊢
  exact hb

end NonVacuity

end Cslib.Crypto.AIROM
