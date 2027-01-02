/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Models.AIROM.SaltedMD.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedCollision
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Salted Merkle-Damgard Collision Resistance in `BF-ROM` and `AI-ROM`

This module proves the Merkle-Damgard collision-to-compression-collision reduction lemma via a
deterministic `(2 * (L + 1))`-query oracle extractor (`extractMDCollision`, `extractMDCollisionM`),
and reduces privately to `SaltedCollision.bfrom_saltedRoCollision_le` to obtain unconditional
`(P, T)`-`BF-ROM` and `(S, T)`-`AI-ROM` collision bounds valid at all boundaries (`P = 0`, `T = 0`,
`L = 0`), a junk-free `S = 0` corollary, and a sharp `Filter.Eventually` `Negligible` lift with
no redundant `2 ^ n <= |Salt n|` assumption.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedMD.extractMDCollision`,
  `Cslib.Crypto.AIROM.SaltedMD.extractMDCollisionM`: pure and `(2 * (L + 1))`-query
  deterministic collision extractors.

## Main results

* `Cslib.Crypto.AIROM.SaltedMD.isQueryBounded_extractMDCollisionM`,
  `Cslib.Crypto.AIROM.SaltedMD.run_extractMDCollisionM`,
  `Cslib.Crypto.AIROM.SaltedMD.extractMDCollision_spec`,
  `Cslib.Crypto.AIROM.SaltedMD.saltedMD_collision_of_eval_eq`: extractor correctness and pure
  Merkle-Damgard collision-to-compression-collision reduction.
* `Cslib.Crypto.AIROM.SaltedMD.bfrom_saltedMDColl_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / |Salt| + (T + 2 * (L + 1) - 1)^2 / |CV|`.
* `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le`,
  `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le_two`,
  `Cslib.Crypto.AIROM.SaltedMD.airom_saltedMDColl_le_of_advice_zero`: `(S, T)`-`AI-ROM` bounds
  and junk-free `S = 0` pure-ROM corollary.
* `Cslib.Crypto.AIROM.SaltedMD.negligible_airom_saltedMDColl`: asymptotic `Negligible` lift
  assuming `Negligible (S n / |Salt n|)` and `Filter.Eventually` `2 ^ n <= |CV n|`.
-/

namespace Cslib.Crypto.AIROM.SaltedMD

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

variable {Salt CV B : Type} {L : ℕ}

/-! ### Deterministic Merkle-Damgard Collision Extractor -/

private abbrev CompInput (CV B : Type) (L : ℕ) : Type := CV × MDBlock B L

private def extractListAux [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) (cv₁ cv₂ : CV) :
    List (MDBlock B L) → List (MDBlock B L) → Option (CompInput CV B L × CompInput CV B L)
  | b₁ :: r₁, b₂ :: r₂ =>
    let n₁ := saltedMDCompress H a cv₁ b₁
    let n₂ := saltedMDCompress H a cv₂ b₂
    match extractListAux H a n₁ n₂ r₁ r₂ with
    | some p => some p
    | none => if (cv₁, b₁) ≠ (cv₂, b₂) ∧ n₁ = n₂ then some ((cv₁, b₁), (cv₂, b₂)) else none
  | _, _ => none

private noncomputable def extractListAuxM [DecidableEq B] [DecidableEq CV]
    (a : Salt) (cv₁ cv₂ : CV) :
    List (MDBlock B L) → List (MDBlock B L) →
      ProbOracleComp (fun _ : OracleDom Salt CV B L => CV)
        (Option (CompInput CV B L × CompInput CV B L))
  | b₁ :: r₁, b₂ :: r₂ => do
    let n₁ ← ProbOracleComp.query (a, (cv₁, b₁))
    let n₂ ← ProbOracleComp.query (a, (cv₂, b₂))
    let found ← extractListAuxM a n₁ n₂ r₁ r₂
    return match found with
      | some p => some p
      | none => if (cv₁, b₁) ≠ (cv₂, b₂) ∧ n₁ = n₂ then some ((cv₁, b₁), (cv₂, b₂)) else none
  | _, _ => pure none

private theorem isQueryBounded_extractListAuxM [DecidableEq B] [DecidableEq CV]
    (a : Salt) :
    ∀ (cv₁ cv₂ : CV) (xs ys : List (MDBlock B L)),
      (extractListAuxM a cv₁ cv₂ xs ys).IsQueryBounded (xs.length + ys.length)
  | cv₁, cv₂, [], _ => (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
  | cv₁, cv₂, _ :: _, [] => (OracleComp.IsCostBounded.pure none 0).mono (Nat.zero_le _)
  | cv₁, cv₂, b₁ :: r₁, b₂ :: r₂ => by
    unfold extractListAuxM
    refine ((IsQueryBounded.query (a, (cv₁, b₁))).bind fun n₁ =>
      (IsQueryBounded.query (a, (cv₂, b₂))).bind fun n₂ =>
        (isQueryBounded_extractListAuxM a n₁ n₂ r₁ r₂).bind fun _ => .pure _ 0).mono ?_
    simp only [List.length_cons]
    omega

private theorem run_extractListAuxM [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) :
    ∀ (cv₁ cv₂ : CV) (xs ys : List (MDBlock B L)),
      (extractListAuxM a cv₁ cv₂ xs ys).run (fun x => pure (H x)) =
        pure (extractListAux H a cv₁ cv₂ xs ys)
  | cv₁, cv₂, [], _ => by simp [extractListAuxM, extractListAux]
  | cv₁, cv₂, _ :: _, [] => by simp [extractListAuxM, extractListAux]
  | cv₁, cv₂, b₁ :: r₁, b₂ :: r₂ => by
    simp [extractListAuxM, extractListAux, saltedMDCompress, run_bind, run_query,
      run_extractListAuxM H a]

private theorem extractListAux_valid [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) :
    ∀ (cv₁ cv₂ : CV) (xs ys : List (MDBlock B L)) (u v : CompInput CV B L),
      extractListAux H a cv₁ cv₂ xs ys = some (u, v) →
      u ≠ v ∧ H (a, u) = H (a, v)
  | _, _, [], _, _, _, h => by simp [extractListAux] at h
  | _, _, _ :: _, [], _, _, h => by simp [extractListAux] at h
  | cv₁, cv₂, b₁ :: r₁, b₂ :: r₂, u, v, h => by
    unfold extractListAux at h
    dsimp only at h
    cases hf : extractListAux H a (saltedMDCompress H a cv₁ b₁)
        (saltedMDCompress H a cv₂ b₂) r₁ r₂ with
    | some p =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      exact extractListAux_valid H a _ _ r₁ r₂ u v (h ▸ hf)
    | none =>
      rw [hf] at h
      split_ifs at h with hcond
      cases h
      exact hcond

private theorem extractListAux_isSome [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) :
    ∀ (cv₁ cv₂ : CV) (xs ys : List (MDBlock B L)),
      xs.length = ys.length →
      (cv₁ ≠ cv₂ ∨ xs ≠ ys) →
      mdFold H a cv₁ xs = mdFold H a cv₂ ys →
      (extractListAux H a cv₁ cv₂ xs ys).isSome
  | _, _, [], [], _, hne, heq => by
    simp only [mdFold_nil] at heq
    rcases hne with hcv | hxs
    · exact absurd heq hcv
    · exact absurd rfl hxs
  | _, _, [], _ :: _, hlen, _, _ => by simp at hlen
  | _, _, _ :: _, [], hlen, _, _ => by simp at hlen
  | cv₁, cv₂, b₁ :: r₁, b₂ :: r₂, hlen, hne, heq => by
    have hlen' : r₁.length = r₂.length := by simpa using hlen
    unfold extractListAux
    dsimp only
    cases hf : extractListAux H a (saltedMDCompress H a cv₁ b₁)
        (saltedMDCompress H a cv₂ b₂) r₁ r₂ with
    | some _ => rfl
    | none =>
      by_cases hpair : (cv₁, b₁) = (cv₂, b₂)
      · obtain ⟨hcv, hb⟩ := Prod.mk.inj hpair
        have hr : r₁ ≠ r₂ := by
          rcases hne with h | h
          · exact absurd hcv h
          · exact fun he => h (by rw [hb, he])
        have hsome := extractListAux_isSome H a (saltedMDCompress H a cv₁ b₁)
          (saltedMDCompress H a cv₂ b₂) r₁ r₂ hlen' (Or.inr hr)
          (by simpa [mdFold_cons] using heq)
        simp [hf] at hsome
      · by_cases hmid : saltedMDCompress H a cv₁ b₁ = saltedMDCompress H a cv₂ b₂
        · simp [hpair, hmid]
        · have hsome := extractListAux_isSome H a (saltedMDCompress H a cv₁ b₁)
            (saltedMDCompress H a cv₂ b₂) r₁ r₂ hlen' (Or.inl hmid)
            (by simpa [mdFold_cons] using heq)
          simp [hf] at hsome

/-- Deterministic compression-collision extractor for two bounded salted Merkle-Damgard messages. -/
public def extractMDCollision [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV) (m₁ m₂ : MDMsg B L) :
    Option ((CV × MDBlock B L) × (CV × MDBlock B L)) :=
  if m₁.val.length = m₂.val.length then
    extractListAux H a iv iv (saltedMDPad m₁) (saltedMDPad m₂)
  else
    let c₁ := mdFold H a iv (m₁.val.map .data)
    let c₂ := mdFold H a iv (m₂.val.map .data)
    let b₁ : MDBlock B L := .len ⟨m₁.val.length, Nat.lt_succ_of_le m₁.property⟩
    let b₂ : MDBlock B L := .len ⟨m₂.val.length, Nat.lt_succ_of_le m₂.property⟩
    if H (a, (c₁, b₁)) = H (a, (c₂, b₂)) then some ((c₁, b₁), (c₂, b₂)) else none

/-- Oracle-program version of `extractMDCollision`, making at most `2 * (L + 1)` queries. -/
public noncomputable def extractMDCollisionM [DecidableEq B] [DecidableEq CV]
    (a : Salt) (iv : CV) (m₁ m₂ : MDMsg B L) :
    ProbOracleComp (fun _ : OracleDom Salt CV B L => CV)
      (Option ((CV × MDBlock B L) × (CV × MDBlock B L))) :=
  if m₁.val.length = m₂.val.length then
    extractListAuxM a iv iv (saltedMDPad m₁) (saltedMDPad m₂)
  else do
    let c₁ ← mdFoldM a iv (m₁.val.map .data)
    let c₂ ← mdFoldM a iv (m₂.val.map .data)
    let b₁ : MDBlock B L := .len ⟨m₁.val.length, Nat.lt_succ_of_le m₁.property⟩
    let b₂ : MDBlock B L := .len ⟨m₂.val.length, Nat.lt_succ_of_le m₂.property⟩
    let y₁ ← ProbOracleComp.query (a, (c₁, b₁))
    let y₂ ← ProbOracleComp.query (a, (c₂, b₂))
    return if y₁ = y₂ then some ((c₁, b₁), (c₂, b₂)) else none

/-- `extractMDCollisionM` makes at most `2 * (L + 1)` oracle queries. -/
public theorem isQueryBounded_extractMDCollisionM [DecidableEq B] [DecidableEq CV]
    (a : Salt) (iv : CV) (m₁ m₂ : MDMsg B L) :
    (extractMDCollisionM a iv m₁ m₂).IsQueryBounded (2 * (L + 1)) := by
  unfold extractMDCollisionM
  split_ifs
  · exact (isQueryBounded_extractListAuxM a iv iv (saltedMDPad m₁) (saltedMDPad m₂)).mono (by
      have h1 := saltedMDPad_length_le m₁
      have h2 := saltedMDPad_length_le m₂
      omega)
  · refine ((isQueryBounded_mdFoldM a iv (m₁.val.map .data)).bind fun c₁ =>
      (isQueryBounded_mdFoldM a iv (m₂.val.map .data)).bind fun c₂ =>
        (IsQueryBounded.query _).bind fun _ =>
          (IsQueryBounded.query _).bind fun _ => .pure _ 0).mono ?_
    simp only [List.length_map]
    have h1 := m₁.property
    have h2 := m₂.property
    omega

/-- Running `extractMDCollisionM` against a fixed oracle `H` returns `extractMDCollision`. -/
@[simp] public theorem run_extractMDCollisionM [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV) (m₁ m₂ : MDMsg B L) :
    (extractMDCollisionM a iv m₁ m₂).run (fun x => pure (H x)) =
      pure (extractMDCollision H a iv m₁ m₂) := by
  unfold extractMDCollisionM extractMDCollision
  split_ifs
  · exact run_extractListAuxM H a iv iv _ _
  · simp [run_bind, run_query, run_mdFoldM]

/-- **Extractor correctness.** Distinct messages `m1 != m2` with equal salted Merkle-Damgard
digest yield a salt-`a` compression collision `u != v` with `H (a, u) = H (a, v)`. -/
public theorem extractMDCollision_spec [DecidableEq B] [DecidableEq CV]
    (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV) {m₁ m₂ : MDMsg B L}
    (hne : m₁ ≠ m₂) (hhash : saltedMDEval H a iv m₁ = saltedMDEval H a iv m₂) :
    ∃ u v : CV × MDBlock B L,
      extractMDCollision H a iv m₁ m₂ = some (u, v) ∧ u ≠ v ∧ H (a, u) = H (a, v) := by
  unfold extractMDCollision
  split_ifs with hlen
  · have hpadLen : (saltedMDPad m₁).length = (saltedMDPad m₂).length := by
      simp [saltedMDPad, hlen]
    have hpadNe : saltedMDPad m₁ ≠ saltedMDPad m₂ := fun e => hne (saltedMDPad_injective e)
    have hsome := extractListAux_isSome H a iv iv (saltedMDPad m₁) (saltedMDPad m₂)
      hpadLen (Or.inr hpadNe) hhash
    obtain ⟨⟨u, v⟩, huv⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨u, v, huv, extractListAux_valid H a iv iv _ _ u v huv⟩
  · have hcol : H (a, (mdFold H a iv (m₁.val.map .data),
        .len ⟨m₁.val.length, Nat.lt_succ_of_le m₁.property⟩)) =
        H (a, (mdFold H a iv (m₂.val.map .data),
        .len ⟨m₂.val.length, Nat.lt_succ_of_le m₂.property⟩)) := by
      simpa only [saltedMDEval_eq, saltedMDCompress] using hhash
    refine ⟨_, _, ite_eq_left hcol, fun he => hlen ?_, hcol⟩
    have hbl := (Prod.mk.inj he).2
    exact Fin.mk.inj (MDBlock.len.inj hbl)

/-- **Pure Merkle-Damgard collision-to-compression-collision reduction.** Any collision of
`saltedMDEval H a iv` yields a salt-`a` collision of `saltedMDCompress H a`. -/
public theorem saltedMD_collision_of_eval_eq
    (H : OracleDom Salt CV B L → CV) (a : Salt) (iv : CV) {m₁ m₂ : MDMsg B L}
    (hne : m₁ ≠ m₂) (hhash : saltedMDEval H a iv m₁ = saltedMDEval H a iv m₂) :
    ∃ u v : CV × MDBlock B L,
      u ≠ v ∧ saltedMDCompress H a u.1 u.2 = saltedMDCompress H a v.1 v.2 := by
  classical
  obtain ⟨u, v, _, hne', hcol⟩ := extractMDCollision_spec H a iv hne hhash
  exact ⟨u, v, hne', hcol⟩

/-! ### `BF-ROM`, `AI-ROM`, and Asymptotic Collision-Resistance Bounds -/

section Bounds

variable [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype CV] [Nonempty CV] [DecidableEq CV]
  [Fintype B] [DecidableEq B]

private noncomputable def mdCollToRo (iv : CV) (L : ℕ)
    (B' : Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L)) :
    Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV)
      ((CV × MDBlock B L) × (CV × MDBlock B L)) := fun a => do
  let o ← B' a
  let found ← extractMDCollisionM a iv o.msg₁ o.msg₂
  let d : CV × MDBlock B L := (Classical.arbitrary CV, .len ⟨0, Nat.zero_lt_succ L⟩)
  return found.getD (d, d)

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype CV] [Fintype B] in
private theorem isQueryBounded_mdCollToRo (iv : CV) {L T : ℕ}
    {B' : Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L)}
    (hB : ∀ a, (B' a).IsQueryBounded T) :
    ∀ a, (mdCollToRo iv L B' a).IsQueryBounded (T + 2 * (L + 1)) := fun a => by
  unfold mdCollToRo
  refine ((hB a).bind fun o =>
    (isQueryBounded_extractMDCollisionM a iv o.msg₁ o.msg₂).bind fun _ => .pure _ 0).mono
      (by omega)

omit [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype CV] [Fintype B] in
private theorem prob_mdColl_le_collCheck (iv : CV) {L : ℕ}
    (H : OracleDom Salt CV B L → CV) (a : Salt)
    (p : ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L)) :
    Pr[(do
      let o ← p
      let h₁ ← saltedMDEvalM a iv o.msg₁
      let h₂ ← saltedMDEvalM a iv o.msg₂
      return decide (o.msg₁ ≠ o.msg₂ ∧ h₁ = h₂)).run fun x => pure (H x)] ≤
      Pr[(SaltedCollision.collCheck a (do
        let o ← p
        let found ← extractMDCollisionM a iv o.msg₁ o.msg₂
        let d : CV × MDBlock B L := (Classical.arbitrary CV, .len ⟨0, Nat.zero_lt_succ L⟩)
        return found.getD (d, d))).run fun x => pure (H x)] := by
  simp only [SaltedCollision.collCheck, run_bind, run_saltedMDEvalM, run_extractMDCollisionM,
    run_query, run_pure, pure_bind, bind_assoc]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun o _ => ?_
  simp only [ProbComp.eval_pure, PMF.pure_apply]
  by_cases h : o.msg₁ ≠ o.msg₂ ∧ saltedMDEval H a iv o.msg₁ = saltedMDEval H a iv o.msg₂
  · obtain ⟨u, v, huv, hne, heq⟩ := extractMDCollision_spec H a iv h.1 h.2
    simp [h, huv, hne, heq]
  · simp only [not_and_or, not_not] at h
    rcases h with hmsg | hdig
    · simp [hmsg]
    · simp [hdig]

/-- **BF-ROM Salted Merkle-Damgard Collision Bound.** Against any `P`-bit-fixing oracle `O`,
every `T`-query algorithm finds a collision under a uniform salt with probability at most
`P / |Salt| + (T + 2 * (L + 1) + 1)^2 / |CV|`. Valid for all `P, T, L : Nat`. -/
public theorem bfrom_saltedMDColl_le {P T L : ℕ} (iv : CV)
    (O : BitFixingOracle (OracleDom Salt CV B L) CV P)
    (B' : Salt → ProbOracleComp (fun _ : OracleDom Salt CV B L => CV) (MDCollOutput B L))
    (hB : ∀ a, (B' a).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedMDCollExp iv L) B') : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        ((T + 2 * (L + 1) + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card CV : ℝ) := by
  have hle : (Game.succProbability (bfromGame O (saltedMDCollExp iv L) B') : ℝ) ≤
      (Game.succProbability
        (bfromGame O SaltedCollision.saltedRoCollisionExp (mdCollToRo iv L B')) : ℝ) := by
    simp only [Game.coe_succProbability, bfromGame, evalAgainstOracle,
      Probability.PMF.bind_apply_toReal]
    refine Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    unfold saltedMDCollExp SaltedCollision.saltedRoCollisionExp
    rw [run_bind, run_sample, ProbComp.probability_bind,
      run_bind, run_sample, ProbComp.probability_bind]
    refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact prob_mdColl_le_collCheck iv H a (B' a)
  have hcoll := SaltedCollision.bfrom_saltedRoCollision_le O (mdCollToRo iv L B')
    (isQueryBounded_mdCollToRo iv hB)
  have hnum : ((T + 2 * (L + 1) : ℕ) : ℝ) + 1 = ((T + 2 * (L + 1) + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hnum] at hcoll
  exact hle.trans hcoll

/-- **AI-ROM Salted Merkle-Damgard Collision Bound.** Valid for all `1 <= P` and `0 < slack`. -/
public theorem airom_saltedMDColl_le {S T L P : ℕ} (iv : CV)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S Salt (MDCollOutput B L))
    (hA : A.IsQueryBounded T) (hP : 1 ≤ P) {slack : ℝ} (hslack : 0 < slack) :
    (Game.succProbability (saltedMDCollGame iv L A) : ℝ) ≤
      Real.exp (Real.log 2 * ((S : ℝ) + slack) * ((T + 2 * (L + 1) : ℕ) : ℝ) / (P : ℝ)) *
          ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((T + 2 * (L + 1) + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card CV : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  unfold saltedMDCollGame
  exact airom_to_bfrom_search_of_le (saltedMDCollExp iv L)
    (fun _ hB => isQueryBounded_saltedMDCollExp iv hB) A hA hP hslack fun O σ => by
      simpa only [Game.coe_succProbability] using
        bfrom_saltedMDColl_le iv O (A.online σ) (hA.online_bounded σ)

/-- **AI-ROM Salted Merkle-Damgard Collision Bound in the Regime
`(S + slack) * (T + 2 * (L + 1)) <= P`.** -/
public theorem airom_saltedMDColl_le_two {S T L P : ℕ} (iv : CV)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S Salt (MDCollOutput B L))
    (hA : A.IsQueryBounded T) {slack : ℝ} (hslack : 0 < slack)
    (hregime : ((S : ℝ) + slack) * ((T + 2 * (L + 1) : ℕ) : ℝ) ≤ (P : ℝ)) :
    (Game.succProbability (saltedMDCollGame iv L A) : ℝ) ≤
      2 * ((P : ℝ) / (Fintype.card Salt : ℝ) +
            ((T + 2 * (L + 1) + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card CV : ℝ)) +
        (2 : ℝ) ^ (-slack) := by
  let M : ℕ := T + 2 * (L + 1) + 1
  have hbf : (bfromMaxSucc (OracleDom Salt CV B L) CV P T (saltedMDCollExp iv L) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + (M : ℝ) ^ 2 / (Fintype.card CV : ℝ) := by
    let bound : ℝ≥0 := (P : ℝ≥0) / (Fintype.card Salt : ℝ≥0) +
      (M : ℝ≥0) ^ 2 / (Fintype.card CV : ℝ≥0)
    have hle : bfromMaxSucc (OracleDom Salt CV B L) CV P T (saltedMDCollExp iv L) ≤ bound :=
      bfromMaxSucc_le fun O B' hB => by
        rw [← NNReal.coe_le_coe]
        simpa [bound, M] using bfrom_saltedMDColl_le iv O B' hB
    simpa [bound] using NNReal.coe_le_coe.mpr hle
  unfold saltedMDCollGame
  exact (airom_to_bfrom_search_two (saltedMDCollExp iv L)
    (fun _ hB => isQueryBounded_saltedMDCollExp iv hB) A hA hslack hregime).trans
    (add_le_add (mul_le_mul_of_nonneg_left hbf zero_le_two) le_rfl)

/-- **Junk-free `S = 0` Pure-ROM Salted Merkle-Damgard Collision Bound.** With zero advice bits,
no presampling or salt-size loss occurs. -/
public theorem airom_saltedMDColl_le_of_advice_zero {S T L : ℕ} (hS : S = 0) (iv : CV)
    (A : AIROMAdversary (OracleDom Salt CV B L) CV S Salt (MDCollOutput B L))
    (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedMDCollGame iv L A) : ℝ) ≤
      ((T + 2 * (L + 1) + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card CV : ℝ) := by
  subst hS
  let v₀ : OracleDom Salt CV B L → CV := fun _ => Classical.arbitrary CV
  let σ₀ : BitString 0 := fun i => Fin.elim0 i
  have hgame := airomGame_zero_advice_eq_bfromGame (P := 0) (saltedMDCollExp iv L) A v₀ σ₀
  rw [saltedMDCollGame, hgame]
  simpa using bfrom_saltedMDColl_le iv ⟨∅, Nat.zero_le 0, v₀⟩ (A.online σ₀) (hA.online_bounded σ₀)

end Bounds

/-- **Asymptotic `AI-ROM` Salted Merkle-Damgard Collision Resistance.** For polynomially bounded
`T` and `L`, `Negligible (S n / |Salt n|)`, and eventually `2 ^ n <= |CV n|`, every
`(S n, T n)`-`AI-ROM` adversary family has negligible collision probability. No redundant
`2 ^ n <= |Salt n|` assumption is required. -/
public theorem negligible_airom_saltedMDColl {Salt CV B : ℕ → Type}
    [∀ n, Fintype (Salt n)] [∀ n, Nonempty (Salt n)] [∀ n, DecidableEq (Salt n)]
    [∀ n, Fintype (CV n)] [∀ n, Nonempty (CV n)] [∀ n, DecidableEq (CV n)]
    [∀ n, Fintype (B n)] [∀ n, DecidableEq (B n)]
    {S T L : ℕ → ℕ} (iv : ∀ n, CV n) (hT : PolynomiallyBounded T) (hL : PolynomiallyBounded L)
    (hSalt : Negligible (fun n => (S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)))
    (hCV : ∀ᶠ n in Filter.atTop, 2 ^ n ≤ Fintype.card (CV n))
    (A : ∀ n, AIROMAdversary (OracleDom (Salt n) (CV n) (B n) (L n)) (CV n) (S n) (Salt n)
      (MDCollOutput (B n) (L n)))
    (hA : ∀ n, (A n).IsQueryBounded (T n)) :
    Negligible (fun n => Game.succProbability (saltedMDCollGame (iv n) (L n) (A n))) := by
  let Texp : ℕ → ℕ := fun n => T n + 2 * (L n + 1)
  let polyS : ℕ → ℕ := fun n => 2 * (n + 2) * Texp n
  let polyCV : ℕ → ℕ := fun n => 2 * (Texp n + 1) * (Texp n + 1)
  have hTexp : PolynomiallyBounded Texp :=
    hT.add ((PolynomiallyBounded.const 2).mul (hL.add (.const 1)))
  have hpolyS : PolynomiallyBounded polyS :=
    ((PolynomiallyBounded.const 2).mul (PolynomiallyBounded.id.add (.const 2))).mul hTexp
  have hpolyCV : PolynomiallyBounded polyCV :=
    ((PolynomiallyBounded.const 2).mul (hTexp.add (.const 1))).mul (hTexp.add (.const 1))
  have hneg : Negligible (fun n =>
      (polyS n : ℝ≥0) * ((S n : ℝ≥0) / (Fintype.card (Salt n) : ℝ≥0)) +
        (polyCV n : ℝ≥0) / (2 : ℝ≥0) ^ n + ((2 : ℝ≥0) ^ (n + 1))⁻¹) :=
    ((hSalt.polynomiallyBounded_mul hpolyS).add (by negligible)).add (by negligible)
  refine negligible_of_eventually_le hneg ?_
  filter_upwards [hCV] with n hCVn
  have hCV' : (2 : ℝ) ^ n ≤ (Fintype.card (CV n) : ℝ) := by exact_mod_cast hCVn
  have hcvTerm : ((Texp n + 1 : ℕ) : ℝ) ^ 2 / (Fintype.card (CV n) : ℝ) ≤
      ((Texp n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hCV'
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  by_cases hS0 : S n = 0
  · have hb := airom_saltedMDColl_le_of_advice_zero hS0 (iv n) (A n) (hA n)
    have h2 : ((Texp n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ n ≤ (polyCV n : ℝ) / (2 : ℝ) ^ n := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [polyCV, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [sq_nonneg ((Texp n + 1 : ℕ) : ℝ)]
    linarith [show (0 : ℝ) ≤ (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) by
        positivity,
      show (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ by positivity]
  · have hS1 : (1 : ℝ) ≤ (S n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hS0
    have hb := airom_saltedMDColl_le_two (iv n) (A n) (hA n)
      (P := (S n + (n + 1)) * Texp n) (slack := ((n + 1 : ℕ) : ℝ))
      (by positivity) (le_of_eq (by
        simp only [Texp]
        push_cast
        ring))
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at hb
    have hSaltTerm : 2 * ((((S n + (n + 1)) * Texp n : ℕ) : ℝ) / (Fintype.card (Salt n) : ℝ)) ≤
        (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
      have hSne : (S n : ℝ) + ((n : ℝ) + 1) ≤ ((n : ℝ) + 2) * (S n : ℝ) := by nlinarith
      have hrew : (polyS n : ℝ) * ((S n : ℝ) / (Fintype.card (Salt n) : ℝ)) =
          2 * ((((n : ℝ) + 2) * (S n : ℝ)) * (Texp n : ℝ) / (Fintype.card (Salt n) : ℝ)) := by
        simp only [polyS, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
      rw [hrew]
      push_cast
      gcongr
    have h2 : 2 * (((Texp n + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ n) = (polyCV n : ℝ) / (2 : ℝ) ^ n := by
      simp only [polyCV, Nat.cast_mul, Nat.cast_ofNat]
      ring
    linarith

end Cslib.Crypto.AIROM.SaltedMD
