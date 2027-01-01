/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedAccumulator.TargetBounds
public import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Salted Hash-Tree Accumulator: Universal and Fixed-Set Soundness via `SaltedCollision`

This module defines the universal soundness (contradiction-freeness) and fixed-set membership /
non-membership soundness games for the salted interval-partition hash-tree accumulator, reduces
them deterministically through `extractAccCollision` to
`SaltedCollision.bfrom_saltedRoCollision_le`,
and lifts the resulting `(P, T)`-`BF-ROM` bounds to `(S, T)`-`AI-ROM` bounds for arbitrary real
`slack`.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedAccumulator

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Universal and Fixed-Set Experiments and Games -/

/-- Universal soundness (contradiction-freeness) experiment: sample uniform salt `a`, run
`(acc, x, memWit, nonMemWit) <- B a`, and accept iff both proofs verify against `acc`. -/
@[expose] noncomputable def saltedAccUniversalExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out] (maxDepth : ℕ)
    (B : Salt → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let (acc, x, mw, nmw) ← B a
  let ok₁ ← verifyMemBoundedComp maxDepth a acc x mw
  if ok₁ then verifyNonMemBoundedComp maxDepth a acc x nmw else return false

/-- Fixed-set membership forgery experiment against `accRoot a H S`. -/
@[expose] noncomputable def saltedAccSetMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out]
    (S : Finset Elem) (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let root ← evalTreeComp a (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
  let (x, wit) ← B (a, root)
  if x ∉ S then verifyMemBoundedComp maxDepth a root x wit else return false

/-- Fixed-set non-membership forgery experiment against `accRoot a H S`. -/
@[expose] noncomputable def saltedAccSetNonMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out]
    (S : Finset Elem) (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let root ← evalTreeComp a (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))
  let (x, wit) ← B (a, root)
  if x ∈ S then verifyNonMemBoundedComp maxDepth a root x wit else return false

/-- `AI-ROM` game for universal accumulator soundness (contradiction-freeness). -/
@[expose] noncomputable def saltedAccUniversalGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {S : ℕ} (maxDepth : ℕ)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S Salt
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out)) : Game :=
  airomGame (saltedAccUniversalExp maxDepth) A

/-- `AI-ROM` game for fixed-set membership soundness. -/
@[expose] noncomputable def saltedAccSetMemGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {Sadv : ℕ}
    (S : Finset Elem) (maxDepth : ℕ)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out)) : Game :=
  airomGame (saltedAccSetMemExp S maxDepth) A

/-- `AI-ROM` game for fixed-set non-membership soundness. -/
@[expose] noncomputable def saltedAccSetNonMemGame {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype Elem] [LinearOrder Elem]
    [Fintype Out] [Nonempty Out] [DecidableEq Out] {Sadv : ℕ}
    (S : Finset Elem) (maxDepth : ℕ)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out)) : Game :=
  airomGame (saltedAccSetNonMemExp S maxDepth) A

/-! ### Query Bounds -/

/-- Query bound for `saltedAccUniversalExp`. -/
theorem isQueryBounded_saltedAccUniversalExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out] {maxDepth T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out)}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedAccUniversalExp maxDepth B).IsQueryBounded (T + 2 * maxDepth + 2) := by
  unfold saltedAccUniversalExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun ⟨acc, x, mw, nmw⟩ =>
      (isQueryBounded_verifyMemBoundedComp maxDepth a acc x mw).bind (m := maxDepth + 1)
        fun ok₁ => ?_).mono (by omega)
  cases ok₁
  · exact .pure false (maxDepth + 1)
  · exact isQueryBounded_verifyNonMemBoundedComp maxDepth a acc x nmw

/-- Query bound for `saltedAccSetMemExp`. -/
theorem isQueryBounded_saltedAccSetMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out]
    (S : Finset Elem) {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAccSetMemExp S maxDepth B).IsQueryBounded (T + 2 * S.card + maxDepth + 2) := by
  unfold saltedAccSetMemExp
  have hsz : (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))).size = 2 * S.card + 1 := by
    rw [size_buildAccTree _ _ le_rfl, Finset.length_sort]
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (isQueryBounded_evalTreeComp a (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))).bind fun root =>
      (hB (a, root)).bind (m := maxDepth + 1) fun ⟨x, wit⟩ => ?_).mono (by
        rw [hsz]
        omega)
  dsimp only
  split_ifs
  · exact .pure false (maxDepth + 1)
  · exact isQueryBounded_verifyMemBoundedComp maxDepth a root x wit

/-- Query bound for `saltedAccSetNonMemExp`. -/
theorem isQueryBounded_saltedAccSetNonMemExp {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [LinearOrder Elem] [DecidableEq Out]
    (S : Finset Elem) {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedAccSetNonMemExp S maxDepth B).IsQueryBounded (T + 2 * S.card + maxDepth + 2) := by
  unfold saltedAccSetNonMemExp
  have hsz : (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))).size = 2 * S.card + 1 := by
    rw [size_buildAccTree _ _ le_rfl, Finset.length_sort]
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (isQueryBounded_evalTreeComp a (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·)))).bind fun root =>
      (hB (a, root)).bind (m := maxDepth + 1) fun ⟨x, wit⟩ => ?_).mono (by
        rw [hsz]
        omega)
  dsimp only
  split_ifs
  · exact isQueryBounded_verifyNonMemBoundedComp maxDepth a root x wit
  · exact .pure false (maxDepth + 1)

/-! ### `BF-ROM` Reductions to `SaltedCollision` -/

private noncomputable def universalToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (maxDepth : ℕ)
    (B : Salt → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out))
    (a : Salt) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (AccInput Elem Out × AccInput Elem Out) := do
  let (_, x, mw, nmw) ← B a
  if mw.steps.length ≤ maxDepth ∧ nmw.steps.length ≤ maxDepth then
    let om ← traceWitnessComp a x mw
    let onm ← traceWitnessComp a x nmw
    match om, onm with
    | some o₁, some o₂ => return extractAccCollision o₁ o₂
    | _, _ => return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)
  else return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)

private theorem isQueryBounded_universalToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] {maxDepth T : ℕ}
    {B : Salt → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out)}
    (hB : ∀ a, (B a).IsQueryBounded T) (a : Salt) :
    (universalToCollision maxDepth B a).IsQueryBounded (T + 2 * maxDepth + 2) := by
  unfold universalToCollision
  refine (hB a).bind (m := 2 * maxDepth + 2) fun ⟨_, x, mw, nmw⟩ => ?_
  dsimp only
  split_ifs with h
  · refine ((isQueryBounded_traceWitnessComp a x mw).bind (m := maxDepth + 1) fun om =>
      ((isQueryBounded_traceWitnessComp a x nmw).bind (m := 0) fun onm => ?_).mono
        (by omega)).mono (by omega)
    cases om with
    | none => exact .pure _ 0
    | some o₁ =>
      cases onm with
      | none => exact .pure _ 0
      | some o₂ => exact .pure _ 0
  · exact .pure _ (2 * maxDepth + 2)

/-- **`BF-ROM` Universal Accumulator Soundness Bound.** Reducing through `extractAccCollision`
to `SaltedCollision.bfrom_saltedRoCollision_le` gives
`P / |Salt| + (T + 2 * maxDepth + 3)^2 / |Out|`. -/
theorem bfrom_saltedAccUniversal_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P maxDepth T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P)
    (B : Salt → ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out))
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAccUniversalExp maxDepth) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 2 * maxDepth + 3 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ) := by
  have hle : Pr[bfromGame O (saltedAccUniversalExp maxDepth) B] ≤
      Pr[bfromGame O SaltedCollision.saltedRoCollisionExp (universalToCollision maxDepth B)] :=
    evalAgainstOracle_mono_run O.toPMF fun H _ => by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      unfold saltedAccUniversalExp SaltedCollision.saltedRoCollisionExp
        SaltedCollision.collCheck universalToCollision
      simp only [bind_assoc, run_bind, run_sample, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support
        (ProbComp.eval ($ᵗ Salt)) true fun a _ =>
        Cslib.Probability.PMF.bind_apply_mono_on_support
          (ProbComp.eval ((B a).run fun q => pure (H q))) true fun ⟨acc, x, mw, nmw⟩ _ => ?_
      dsimp only
      rw [run_verifyMemBoundedComp]
      simp only [run_pure, ProbComp.eval_pure, PMF.pure_bind]
      by_cases h1 : (decide (mw.steps.length ≤ maxDepth) &&
          verifyMemPure a H acc x mw) = true
      · rw [ite_eq_left h1]
        rw [run_verifyNonMemBoundedComp]
        simp only [ProbComp.eval_pure]
        by_cases h2 : (decide (nmw.steps.length ≤ maxDepth) &&
            verifyNonMemPure a H acc x nmw) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          obtain ⟨hlo₁, o₁, ho₁, hr₁⟩ := verifyMemPure_eq_true_iff.mp h1.2
          obtain ⟨⟨hlo₂, _⟩, o₂, ho₂, hr₂⟩ := verifyNonMemPure_eq_true_iff.mp h2.2
          have hv₁ := traceWitness_valid ho₁
          have hv₂ := traceWitness_valid ho₂
          have hcoll := isCollision_extractAccCollision hv₁.1 hv₂.1 (hr₁.trans hr₂.symm)
            (hv₁.2.1.trans hlo₁) (hv₂.2.1.trans_lt hlo₂)
          simp [h1.1, h2.1, h2.2, run_traceWitnessComp, ho₁, ho₂, run_query,
            hcoll.1, hcoll.2]
        · simp [h2]
      · rw [ite_eq_right h1]
        simp
  have hcol := SaltedCollision.bfrom_saltedRoCollision_le O (universalToCollision maxDepth B)
    (isQueryBounded_universalToCollision hB)
  have hnum : ((T + 2 * maxDepth + 2 : ℕ) : ℝ) + 1 = ((T + 2 * maxDepth + 3 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [Game.coe_succProbability, hnum] using hle.trans hcol

private noncomputable def setMemToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (S : Finset Elem) (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (a : Salt) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (AccInput Elem Out × AccInput Elem Out) := do
  let t := buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))
  let root ← evalTreeComp a t
  let (x, wit) ← B (a, root)
  if x ∉ S ∧ wit.steps.length ≤ maxDepth then
    let oAdv ← traceWitnessComp a x wit
    let oHon ← openTreeComp a x t
    match oAdv with
    | some o₁ => return extractAccCollision o₁ oHon
    | none => return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)
  else return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)

private noncomputable def setNonMemToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (S : Finset Elem) (maxDepth : ℕ)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (a : Salt) :
    ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out)
      (AccInput Elem Out × AccInput Elem Out) := do
  let t := buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))
  let root ← evalTreeComp a t
  let (x, wit) ← B (a, root)
  if x ∈ S ∧ wit.steps.length ≤ maxDepth then
    let oHon ← openTreeComp a x t
    let oAdv ← traceWitnessComp a x wit
    match oAdv with
    | some o₂ => return extractAccCollision oHon o₂
    | none => return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)
  else return (.leaf ⊥ ⊤, .leaf ⊥ ⊤)

private theorem isQueryBounded_setMemToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (S : Finset Elem) {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (setMemToCollision S maxDepth B a).IsQueryBounded (T + 4 * S.card + maxDepth + 3) := by
  have hsz : (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))).size = 2 * S.card + 1 := by
    rw [size_buildAccTree _ _ le_rfl, Finset.length_sort]
  unfold setMemToCollision
  refine ((isQueryBounded_evalTreeComp a _).bind fun root =>
    (hB (a, root)).bind (m := (maxDepth + 1) + (2 * S.card + 1)) fun ⟨x, wit⟩ => ?_).mono (by
      rw [hsz]
      omega)
  dsimp only
  split_ifs with h
  · refine ((isQueryBounded_traceWitnessComp a x wit).bind fun oAdv =>
      (isQueryBounded_openTreeComp a x _).bind (m := 0) fun _ => ?_).mono (by
        rw [hsz]
        omega)
    cases oAdv with
    | none => exact .pure _ 0
    | some _ => exact .pure _ 0
  · exact .pure _ _

/-- **`BF-ROM` Fixed-Set Membership Soundness Bound.** Against `accRoot a H S`, no `T`-query
adversary forges a depth-`<= maxDepth` membership proof for `x not in S` with probability above
`P / |Salt| + (T + 4 * |S| + maxDepth + 4)^2 / |Out|`. -/
theorem bfrom_saltedAccSetMem_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P maxDepth T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P) (S : Finset Elem)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAccSetMemExp S maxDepth) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ) := by
  have hle : Pr[bfromGame O (saltedAccSetMemExp S maxDepth) B] ≤
      Pr[bfromGame O SaltedCollision.saltedRoCollisionExp (setMemToCollision S maxDepth B)] :=
    evalAgainstOracle_mono_run O.toPMF fun H _ => by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      unfold saltedAccSetMemExp SaltedCollision.saltedRoCollisionExp
        SaltedCollision.collCheck setMemToCollision
      simp only [bind_assoc, run_bind, run_sample, run_evalTreeComp, pure_bind, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support
        (ProbComp.eval ($ᵗ Salt)) true fun a _ =>
        Cslib.Probability.PMF.bind_apply_mono_on_support
          (ProbComp.eval ((B (a, evalTree a H (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))))).run
            fun q => pure (H q))) true fun ⟨x, wit⟩ _ => ?_
      dsimp only
      by_cases hnot : x ∉ S
      · rw [ite_eq_left hnot, run_verifyMemBoundedComp]
        by_cases hok : (decide (wit.steps.length ≤ maxDepth) &&
            verifyMemPure a H (accRoot a H S) x wit) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨hlo, o₁, ho₁, hr₁⟩ := verifyMemPure_eq_true_iff.mp hok.2
          have hv₁ := traceWitness_valid ho₁
          have ⟨hv₂, hr₂, hlo₂⟩ := openTree_nonMem_spec a H hnot
          have hcoll := isCollision_extractAccCollision hv₁.1 hv₂ (hr₁.trans hr₂.symm)
            (hv₁.2.1.trans hlo) hlo₂
          unfold accRoot at hok
          simp [hnot, hok.1, hok.2, run_traceWitnessComp, run_openTreeComp, ho₁, run_query,
            hcoll.1, hcoll.2]
        · change ProbComp.eval (pure (decide (wit.steps.length ≤ maxDepth) &&
            verifyMemPure a H (accRoot a H S) x wit)) true ≤ _
          simp [hok]
      · simp [hnot, run_pure]
  have hcol := SaltedCollision.bfrom_saltedRoCollision_le O (setMemToCollision S maxDepth B)
    (isQueryBounded_setMemToCollision S hB)
  have hnum : ((T + 4 * S.card + maxDepth + 3 : ℕ) : ℝ) + 1 =
      ((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [Game.coe_succProbability, hnum] using hle.trans hcol

private theorem isQueryBounded_setNonMemToCollision {Salt Elem Out : Type} [LinearOrder Elem]
    [DecidableEq Out] (S : Finset Elem) {maxDepth T : ℕ}
    {B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out)}
    (hB : ∀ c, (B c).IsQueryBounded T) (a : Salt) :
    (setNonMemToCollision S maxDepth B a).IsQueryBounded (T + 4 * S.card + maxDepth + 3) := by
  have hsz : (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))).size = 2 * S.card + 1 := by
    rw [size_buildAccTree _ _ le_rfl, Finset.length_sort]
  unfold setNonMemToCollision
  refine ((isQueryBounded_evalTreeComp a _).bind fun root =>
    (hB (a, root)).bind (m := (2 * S.card + 1) + (maxDepth + 1)) fun ⟨x, wit⟩ => ?_).mono (by
      rw [hsz]
      omega)
  dsimp only
  split_ifs with h
  · refine ((isQueryBounded_openTreeComp a x _).bind fun _ =>
      (isQueryBounded_traceWitnessComp a x wit).bind (m := 0) fun oAdv => ?_).mono (by
        rw [hsz]
        omega)
    cases oAdv with
    | none => exact .pure _ 0
    | some _ => exact .pure _ 0
  · exact .pure _ _

/-- **`BF-ROM` Fixed-Set Non-Membership Soundness Bound.** Against `accRoot a H S`, no `T`-query
adversary forges a depth-`<= maxDepth` non-membership proof for `x in S` with probability above
`P / |Salt| + (T + 4 * |S| + maxDepth + 4)^2 / |Out|`. -/
theorem bfrom_saltedAccSetNonMem_le {Salt Elem Out : Type}
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]
    {P maxDepth T : ℕ} (O : BitFixingOracle (Salt × AccInput Elem Out) Out P) (S : Finset Elem)
    (B : Salt × Out →
      ProbOracleComp (fun _ : Salt × AccInput Elem Out => Out) (Elem × AccWitness Elem Out))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedAccSetNonMemExp S maxDepth) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ) := by
  have hle : Pr[bfromGame O (saltedAccSetNonMemExp S maxDepth) B] ≤
      Pr[bfromGame O SaltedCollision.saltedRoCollisionExp (setNonMemToCollision S maxDepth B)] :=
    evalAgainstOracle_mono_run O.toPMF fun H _ => by
      refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
      unfold saltedAccSetNonMemExp SaltedCollision.saltedRoCollisionExp
        SaltedCollision.collCheck setNonMemToCollision
      simp only [bind_assoc, run_bind, run_sample, run_evalTreeComp, pure_bind, ProbComp.eval_bind]
      refine Cslib.Probability.PMF.bind_apply_mono_on_support
        (ProbComp.eval ($ᵗ Salt)) true fun a _ =>
        Cslib.Probability.PMF.bind_apply_mono_on_support
          (ProbComp.eval ((B (a, evalTree a H (buildAccTree ⊥ ⊤ (S.sort (· ≤ ·))))).run
            fun q => pure (H q))) true fun ⟨x, wit⟩ _ => ?_
      dsimp only
      by_cases hmem : x ∈ S
      · rw [ite_eq_left hmem, run_verifyNonMemBoundedComp]
        by_cases hok : (decide (wit.steps.length ≤ maxDepth) &&
            verifyNonMemPure a H (accRoot a H S) x wit) = true
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨hlo₂, _⟩, o₂, ho₂, hr₂⟩ := verifyNonMemPure_eq_true_iff.mp hok.2
          have hv₂ := traceWitness_valid ho₂
          have ⟨hv₁, hr₁, hlo₁⟩ := openTree_mem_spec a H hmem
          have hcoll := isCollision_extractAccCollision hv₁ hv₂.1 (hr₁.trans hr₂.symm)
            hlo₁ (hv₂.2.1.trans_lt hlo₂)
          unfold accRoot at hok
          simp [hmem, hok.1, hok.2, run_openTreeComp, run_traceWitnessComp, ho₂, run_query,
            hcoll.1, hcoll.2]
        · change ProbComp.eval (pure (decide (wit.steps.length ≤ maxDepth) &&
            verifyNonMemPure a H (accRoot a H S) x wit)) true ≤ _
          simp [hok]
      · simp [hmem, run_pure]
  have hcol := SaltedCollision.bfrom_saltedRoCollision_le O (setNonMemToCollision S maxDepth B)
    (isQueryBounded_setNonMemToCollision S hB)
  have hnum : ((T + 4 * S.card + maxDepth + 3 : ℕ) : ℝ) + 1 =
      ((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) := by
    push_cast
    ring
  simpa only [Game.coe_succProbability, hnum] using hle.trans hcol

/-! ### `(S, T)`-`AI-ROM` Presampling Lifts (Arbitrary Real `slack`) -/

section AIROMLifts

variable {Salt Elem Out : Type} [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype Elem] [LinearOrder Elem] [Fintype Out] [Nonempty Out] [DecidableEq Out]

/-- **`AI-ROM` Universal Accumulator Soundness Bound** (valid for arbitrary real `slack`). -/
theorem airom_saltedAccUniversal_le {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S Salt
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccUniversalGame maxDepth A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * maxDepth + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 2 * maxDepth + 3 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack (saltedAccUniversalExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccUniversalExp hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccUniversal_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Universal Accumulator Soundness Bound** in the regime
`(S + slack) * (T + 2 * maxDepth + 2) <= P` (valid for arbitrary real `slack`). -/
theorem airom_saltedAccUniversal_le_two {S maxDepth T P : ℕ}
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out S Salt
      (Out × Elem × AccWitness Elem Out × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * maxDepth + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccUniversalGame maxDepth A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 2 * maxDepth + 3 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack (saltedAccUniversalExp maxDepth)
    (fun _ hB => isQueryBounded_saltedAccUniversalExp hB) (by omega) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccUniversal_le O (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Fixed-Set Membership Soundness Bound** (valid for arbitrary real `slack`). -/
theorem airom_saltedAccSetMem_le {Sadv maxDepth T P : ℕ} (S : Finset Elem)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccSetMemGame S maxDepth A) : ℝ) ≤
      Real.exp (Real.log 2 * ((Sadv : ℝ) + slack) *
          ((T + 2 * S.card + maxDepth + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack (saltedAccSetMemExp S maxDepth)
    (fun _ hB => isQueryBounded_saltedAccSetMemExp S hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccSetMem_le O S (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Fixed-Set Membership Soundness Bound** in the regime
`(Sadv + slack) * (T + 2 * |S| + maxDepth + 2) <= P` (valid for arbitrary real `slack`). -/
theorem airom_saltedAccSetMem_le_two {Sadv maxDepth T P : ℕ} (S : Finset Elem)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((Sadv : ℝ) + slack) * ((T + 2 * S.card + maxDepth + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccSetMemGame S maxDepth A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack (saltedAccSetMemExp S maxDepth)
    (fun _ hB => isQueryBounded_saltedAccSetMemExp S hB) (by omega) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccSetMem_le O S (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Fixed-Set Non-Membership Soundness Bound** (valid for arbitrary real `slack`). -/
theorem airom_saltedAccSetNonMem_le {Sadv maxDepth T P : ℕ} (S : Finset Elem)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) (slack : ℝ) :
    (Game.succProbability (saltedAccSetNonMemGame S maxDepth A) : ℝ) ≤
      Real.exp (Real.log 2 * ((Sadv : ℝ) + slack) *
          ((T + 2 * S.card + maxDepth + 2 : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_of_le_any_slack (saltedAccSetNonMemExp S maxDepth)
    (fun _ hB => isQueryBounded_saltedAccSetNonMemExp S hB) A hA hP slack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccSetNonMem_le O S (A.online σ) (hA.online_bounded σ)

/-- **`AI-ROM` Fixed-Set Non-Membership Soundness Bound** in the regime
`(Sadv + slack) * (T + 2 * |S| + maxDepth + 2) <= P` (valid for arbitrary real `slack`). -/
theorem airom_saltedAccSetNonMem_le_two {Sadv maxDepth T P : ℕ} (S : Finset Elem)
    (A : AIROMAdversary (Salt × AccInput Elem Out) Out Sadv (Salt × Out)
      (Elem × AccWitness Elem Out))
    (hA : A.IsQueryBounded T) (slack : ℝ)
    (hregime : ((Sadv : ℝ) + slack) * ((T + 2 * S.card + maxDepth + 2 : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedAccSetNonMemGame S maxDepth A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            (((T + 4 * S.card + maxDepth + 4 : ℕ) : ℝ) ^ 2) / (Fintype.card Out : ℝ)) +
        (2 : ℝ) ^ (-slack) :=
  airom_search_two_any_slack (saltedAccSetNonMemExp S maxDepth)
    (fun _ hB => isQueryBounded_saltedAccSetNonMemExp S hB) (by omega) A hA slack
    hregime fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedAccSetNonMem_le O S (A.online σ) (hA.online_bounded σ)

end AIROMLifts

end Cslib.Crypto.AIROM.SaltedAccumulator
