/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompEnv
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.WramOmega
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic

/-!
# Skeleton Evaluation and Table-Entry Writers for DT Precomputation

Implements and verifies the Word-RAM skeleton-evaluation and decision-tree entry writers
(`dtTestSkelProg`, `dtWriteFoundEntry`, `dtWriteTrivialEntry`) consumed by
`DecisionTree.PrecompMaskSearch` and `DecisionTree.PrecompSearch` as steps toward
[PettieRamachandran2002], Theorem 5.8 (#8624; Section 4.1, p. 23 and Section 5.1, pp. 25–26,
Corollary 5.6 and Theorem 5.8), reusing `DecisionTree.PrecompEnv` without depending on
`DecisionTree.PrecompKruskal`.

## Main definitions

* `dtCheckOnePermStep`, `dtCheckOnePermStepSafe`, `TestSkelInv`: single-permutation skeleton
  walk + leaf-consistency step and its loop invariant across base-`e` codes.
* `dtTestSkelProg`, `dtTestSkelProgSafe`: clears `leafSeen` and `leafAns`, then loops over
  `0 .. d.2 - 1` reading stored answers from `permAns` (`0` as skip marker) and checking leaf
  consistency; returns `1` iff the skeleton determines `Cslib.Multigraph.msf` at every leaf.
* `dtWriteFoundEntry`, `dtWriteFoundEntrySafe`, `dtWriteTrivialEntry`, `dtWriteTrivialEntrySafe`:
  allocates and writes complete decision-tree table entries (`e ≥ 2` and `e ≤ 1`).

## Main results

* `dtCheckOnePermStep_spec`: single-step framed specification advancing `TestSkelInv`.
* `dtTestSkelProg_spec`, `realizes_dtTestSkelProg`: framed specification and `work = 0`
  Word-RAM realization of `dtTestSkelProg`.
* `dtWriteFoundEntry_spec`, `realizes_dtWriteFoundEntry`: framed specification and `work = 0`
  Word-RAM realization of `dtWriteFoundEntry`.
* `dtWriteTrivialEntry_spec`, `realizes_dtWriteTrivialEntry`: framed specification and `work = 0`
  Word-RAM realization of `dtWriteTrivialEntry`.

## References

* [Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), pp. 16–34, 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Skeleton Walk and Single-Permutation Consistency Check -/

/-- Environment record for walking a radix-packed candidate decision-tree skeleton on a base-`e`
permutation code. -/
structure DTSkelWalkEnv where
  /-- Base address of first-endpoint array of `allPairs e`. -/
  allPairA : ℕ
  /-- Base address of second-endpoint array of `allPairs e`. -/
  allPairB : ℕ
  /-- Base address of `(e.choose 2)^k` power table. -/
  powSkelArr : ℕ
  /-- Base address of `e^j` power table. -/
  powEArr : ℕ
  /-- Number of unordered edge pairs `e.choose 2`. -/
  numPairs : ℕ
  /-- Number of active edges `e`. -/
  e : ℕ
  /-- Radix-packed skeleton code. -/
  skelCode : ℕ
  /-- Base-`e` permutation code being evaluated. -/
  code : ℕ
  deriving DecidableEq

/-- Faithful 8-word encoding of `DTSkelWalkEnv`. -/
word_enc_structure dtSkelWalkEnvWords : DTSkelWalkEnv where
  allPairA : wordWords, allPairB : wordWords, powSkelArr : wordWords,
  powEArr : wordWords, numPairs : wordWords, e : wordWords,
  skelCode : wordWords, code : wordWords

/-- Registered `WordEncoding` instance for `DTSkelWalkEnv`. -/
instance : WordEncoding DTSkelWalkEnv := ⟨8, dtSkelWalkEnvWords⟩

private structure DTWriteIntEnv where
  intBase : ℕ
  allPairA : ℕ
  allPairB : ℕ
  powSkelArr : ℕ
  numPairs : ℕ
  skelCode : ℕ
  deriving DecidableEq

private word_enc_structure dtWriteIntEnvWords : DTWriteIntEnv where
  intBase : wordWords, allPairA : wordWords, allPairB : wordWords,
  powSkelArr : wordWords, numPairs : wordWords, skelCode : wordWords

private instance : WordEncoding DTWriteIntEnv := ⟨6, dtWriteIntEnvWords⟩

/-- One comparison step walking a radix-packed candidate skeleton from 1-based heap node `x.2`
down to either `2 * x.2` or `2 * x.2 + 1`. -/
def dtEvalSkelWalkStep (x : DTSkelWalkEnv × ℕ) : Memory.Prog ℕ := do
  let pw ← Memory.read (x.1.powSkelArr + (x.2 - 1))
  let pk := (x.1.skelCode / pw) % x.1.numPairs
  let a ← Memory.read (x.1.allPairA + pk)
  let b ← Memory.read (x.1.allPairB + pk)
  let pwa ← Memory.read (x.1.powEArr + a)
  let pwb ← Memory.read (x.1.powEArr + b)
  if (x.1.code / pwa) % x.1.e < (x.1.code / pwb) % x.1.e then
    pure (2 * x.2)
  else
    pure (2 * x.2 + 1)

/-- Word-RAM safety precondition for `dtEvalSkelWalkStep`. -/
def dtEvalSkelWalkStepSafe (w : ℕ) (x : DTSkelWalkEnv × ℕ)
    (s : Memory.State) : Prop :=
  let pw := s.mem (x.1.powSkelArr + (x.2 - 1))
  let pk := (x.1.skelCode / pw) % x.1.numPairs
  let a := s.mem (x.1.allPairA + pk)
  let b := s.mem (x.1.allPairB + pk)
  Fits w 2 ∧ 1 ≤ x.2 ∧ 1 ≤ x.1.numPairs ∧ 1 ≤ x.1.e ∧ Fits w (2 * x.2 + 1) ∧
  pw ≠ 0 ∧ s.mem (x.1.powEArr + a) ≠ 0 ∧ s.mem (x.1.powEArr + b) ≠ 0 ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtEvalSkelWalkStep x))

private theorem realizes_dtEvalSkelWalkStep : Realizes .exact
    dtEvalSkelWalkStep (appendWords dtSkelWalkEnvWords WordEncoding.encode)
    WordEncoding.encode dtEvalSkelWalkStepSafe (fun _ _ => 0) := by
  unfold dtEvalSkelWalkStep
  realize
  all_goals
    obtain ⟨h2, h1, hnp, he, h2n, hpw, hpa, hpb, hv⟩ := h
    dsimp only [dtEvalSkelWalkStep, StateTransitionSpec.clientHistory] at hv
    simp only [StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.read, Memory.step_read, Memory.valid] at hv
    first | exact hpw | exact hpa | exact hpb | omega | fits [h2n]

/-- Read-only framed specification for iterating `dtEvalSkelWalkStep` for `d` levels from root `1`,
returning `walkSkelNode e he2 skelCode d 1 (permOfCode _ code hcp)` in `5 * d` operations. -/
theorem dtEvalSkelWalk_loop_spec {w powSkelArr allPairA allPairB powEArr e d skelCode
    code : ℕ} {s : Memory.State} (h2 : Fits w 2)
    (he2 : 2 ≤ e) (h2d1_fit : Fits w (2 ^ (d + 1)))
    (hps : powSkelArr + (2 ^ d - 1) ≤ s.frontier) (haa : allPairA + e.choose 2 ≤ s.frontier)
    (hab : allPairB + e.choose 2 ≤ s.frontier) (hpe : powEArr + e ≤ s.frontier)
    (hpows : ∀ k ≤ 2 ^ d - 1, s.mem (powSkelArr + k) = (e.choose 2) ^ k)
    (hpowe : ∀ j ≤ e, s.mem (powEArr + j) = e ^ j)
    (hpairs_e : HoldsAllPairs e allPairA allPairB s.mem)
    (hcp : CodeIsPerm e code) :
    let wEnv : DTSkelWalkEnv :=
      ⟨allPairA, allPairB, powSkelArr, powEArr, e.choose 2, e, skelCode, code⟩
    iterationSafe dtEvalSkelWalkStep dtEvalSkelWalkStepSafe w wEnv d 1 s ∧
    Memory.FramedTriple w s (iterate dtEvalSkelWalkStep wEnv d 1) (5 * d) ∅ fun r t =>
      r = walkSkelNode e he2 skelCode d 1 (permOfCode (by omega : 1 ≤ e) code hcp) ∧ t = s := by
  let p := permOfCode (by omega : 1 ≤ e) code hcp
  have hnp_pos : 1 ≤ e.choose 2 := Nat.choose_pos he2
  refine Memory.FramedTriple.iterate
    (fun k node t => t = s ∧ 1 ≤ node ∧ node < 2 ^ (k + 1) ∧
      walkSkelNode e he2 skelCode (d - k) node p = walkSkelNode e he2 skelCode d 1 p)
    ⟨rfl, le_rfl, by simp, rfl⟩ (fun k hk node t ⟨ht, h1, hlt, hwalk⟩ _ => ?_)
    fun node t ⟨ht, _, _, hw⟩ _ => ⟨by simpa [walkSkelNode] using hw, ht⟩
  subst ht
  have hpw : t.mem (powSkelArr + (node - 1)) = (e.choose 2) ^ (node - 1) := hpows _ (by wram_omega)
  let pk := (skelCode / t.mem (powSkelArr + (node - 1))) % e.choose 2
  have hpk_lt : pk < e.choose 2 := Nat.mod_lt _ hnp_pos
  let pr := (allPairs e)[pk]'(by rw [length_allPairs]; exact hpk_lt)
  obtain ⟨hpa_eq, hpb_eq⟩ := hpairs_e pk hpk_lt
  have ha_lt : t.mem (allPairA + pk) < e := hpa_eq ▸ pr.1.isLt
  have hb_lt : t.mem (allPairB + pk) < e := hpb_eq ▸ pr.2.isLt
  have hwalk_unfold : walkSkelNode e he2 skelCode (d - k) node p =
      if (p pr.1).val < (p pr.2).val then
        walkSkelNode e he2 skelCode (d - (k + 1)) (2 * node) p
      else walkSkelNode e he2 skelCode (d - (k + 1)) (2 * node + 1) p := by
    rw [show d - k = (d - (k + 1)) + 1 by omega]
    dsimp only [walkSkelNode]
    rw [show (skelCode / (e.choose 2) ^ (node - 1)) % e.choose 2 = pk by dsimp only [pk]; rw [hpw]]
    simp only [length_allPairs, hpk_lt, ↓reduceDIte, pr]
  have hcond : ((code / t.mem (powEArr + t.mem (allPairA + pk))) % e <
      (code / t.mem (powEArr + t.mem (allPairB + pk))) % e) ↔ (p pr.1).val < (p pr.2).val := by
    rw [hpa_eq, hpb_eq, hpowe _ pr.1.isLt.le, hpowe _ pr.2.isLt.le]
    rfl
  have hpw0 : t.mem (powSkelArr + (node - 1)) ≠ 0 := by
    rw [hpw]
    positivity
  have hpa0 : t.mem (powEArr + t.mem (allPairA + pk)) ≠ 0 := by
    rw [hpowe _ ha_lt.le]
    positivity
  have hpb0 : t.mem (powEArr + t.mem (allPairB + pk)) ≠ 0 := by
    rw [hpowe _ hb_lt.le]
    positivity
  refine Memory.FramedTriple.safe_and ?_ fun hv => ⟨h2, h1, hnp_pos, (by omega : 1 ≤ e),
    by wram_omega, hpw0, hpa0, hpb0, hv⟩
  unfold dtEvalSkelWalkStep
  framed_walk
  · wram_omega
  all_goals
    refine ⟨rfl, by omega, by wram_omega, ?_⟩
    rw [← hwalk, hwalk_unfold]
  · simp only [hcond.mp ‹_›, ↓reduceIte]
  · simp only [mt hcond.mpr ‹_›, ↓reduceIte]

private def dtLeafUpdate (x : DTCheckPermEnv × ℕ × ℕ × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let seen ← Memory.read (x.1.env.bufB.leafSeen + x.2.2.1)
  if seen = 0 then
    Memory.write (x.1.env.bufB.leafSeen + x.2.2.1) 1
    Memory.write (x.1.env.bufB.leafAns + x.2.2.1) (x.2.2.2 - 1)
    pure (x.2.1 + 1, 1)
  else
    let cur ← Memory.read (x.1.env.bufB.leafAns + x.2.2.1)
    pure (x.2.1 + 1, if cur = x.2.2.2 - 1 then 1 else 0)

private def dtLeafUpdateSafe (w : ℕ) (x : DTCheckPermEnv × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  Fits w 2 ∧ 1 ≤ x.2.2.2 ∧ Fits w (x.2.1 + 1) ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtLeafUpdate x))

private theorem realizes_dtLeafUpdate : Realizes .exact
    dtLeafUpdate (appendWords dtCheckPermEnvWords WordEncoding.encode)
    WordEncoding.encode dtLeafUpdateSafe (fun _ _ => 0) := by
  unfold dtLeafUpdate
  realize
  all_goals
    obtain ⟨h2, hpa, hidx, hv⟩ := h
    dsimp only [dtLeafUpdate, StateTransitionSpec.clientHistory] at hv
    by_cases h0 : s.mem (d.1.env.bufB.leafSeen + d.2.2.1) = 0 <;>
      simp only [h0, ↓reduceIte, StateTransitionSpec.runClient_lift_bind',
        StateTransitionSpec.validHistory_cons, StateTransitionSpec.stepFn, Memory.read,
        Memory.write, Memory.step_read, Memory.step_write, Memory.valid] at hv <;>
      first | exact hpa | fits

private theorem dtLeafUpdate_spec {w : ℕ} {cenv : DTCheckPermEnv} {idx l pa : ℕ}
    {s : Memory.State} (h2 : Fits w 2) (hpa1 : 1 ≤ pa) (hpa_fit : Fits w pa)
    (hidx_fit : Fits w (idx + 1))
    (hls_lt : cenv.env.bufB.leafSeen + l < s.frontier)
    (hla_lt : cenv.env.bufB.leafAns + l < s.frontier)
    (hdisj : cenv.env.bufB.leafAns + l ≠ cenv.env.bufB.leafSeen + l) :
    dtLeafUpdateSafe w (cenv, idx, l, pa) s ∧
    Memory.FramedTriple w s (dtLeafUpdate (cenv, idx, l, pa)) 3
      {cenv.env.bufB.leafSeen + l, cenv.env.bufB.leafAns + l} fun res s' =>
      s'.frontier = s.frontier ∧
      (s.mem (cenv.env.bufB.leafSeen + l) = 0 →
        res = (idx + 1, 1) ∧ s'.mem (cenv.env.bufB.leafSeen + l) = 1 ∧
        s'.mem (cenv.env.bufB.leafAns + l) = pa - 1) ∧
      (s.mem (cenv.env.bufB.leafSeen + l) ≠ 0 →
        s' = s ∧ res = if s.mem (cenv.env.bufB.leafAns + l) = pa - 1
          then (idx + 1, 1) else (idx + 1, 0)) := by
  refine Memory.FramedTriple.safe_and ?_ fun hv => ⟨h2, hpa1, hidx_fit, hv⟩
  unfold dtLeafUpdate
  framed_walk
  · exact ⟨rfl, fun _ => ⟨rfl, by simp [Function.update_of_ne hdisj.symm], by simp⟩,
      fun h => (h ‹_›).elim⟩
  · exact ⟨rfl, fun h => absurd h ‹_›, fun _ => ⟨rfl, by split_ifs <;> rfl⟩⟩

/-- Evaluates candidate skeleton `cEnv.skelCode` on permutation code `k` (skipping when the
running flag `acc = 0` or `permAns[k] = 0`) and updates `leafSeen`/`leafAns`. -/
def dtCheckOnePermStep : DTCheckPermEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (cEnv, (k, acc)) => do
    let pa ← Memory.read (cEnv.permAns + k)
    if acc = 0 then pure (k + 1, 0)
    else if pa = 0 then pure (k + 1, 1)
    else
      let node ← iterate dtEvalSkelWalkStep
        ⟨cEnv.env.bufB.allPairA, cEnv.env.bufB.allPairB, cEnv.env.bufC.powSkelArr,
          cEnv.env.bufC.powEArr, cEnv.numPairs, cEnv.e, cEnv.skelCode, k⟩ cEnv.d 1
      dtLeafUpdate (cEnv, k, node - cEnv.pow2d, pa)

/-- Word-RAM safety precondition for `dtCheckOnePermStep`. -/
def dtCheckOnePermStepSafe (w : ℕ) : DTCheckPermEnv × (ℕ × ℕ) → Memory.State → Prop
  | (cEnv, (k, acc)), s =>
    let pa := s.mem (cEnv.permAns + k)
    let wEnv : DTSkelWalkEnv := ⟨cEnv.env.bufB.allPairA, cEnv.env.bufB.allPairB,
      cEnv.env.bufC.powSkelArr, cEnv.env.bufC.powEArr, cEnv.numPairs, cEnv.e, cEnv.skelCode, k⟩
    let node := (Memory.spec 0).clientResult s (iterate dtEvalSkelWalkStep wEnv cEnv.d 1)
    Fits w 2 ∧ Fits w (k + 1) ∧ cEnv.permAns + k < s.frontier ∧
    (acc ≠ 0 → pa ≠ 0 →
      cEnv.pow2d ≤ node ∧
      iterationSafe dtEvalSkelWalkStep dtEvalSkelWalkStepSafe w wEnv cEnv.d 1 s ∧
      dtLeafUpdateSafe w (cEnv, k, node - cEnv.pow2d, pa)
        ((Memory.spec 0).clientState s (iterate dtEvalSkelWalkStep wEnv cEnv.d 1)))

private theorem realizes_dtCheckOnePermStep : Realizes .exact
    dtCheckOnePermStep (appendWords dtCheckPermEnvWords WordEncoding.encode)
    WordEncoding.encode dtCheckOnePermStepSafe (fun _ _ => 0) := by
  unfold dtCheckOnePermStep
  realize [realizes_dtEvalSkelWalkStep, realizes_dtLeafUpdate]
  all_goals
    rcases d with ⟨cEnv, k, acc⟩
    obtain ⟨h2, hidx, hlt, hbr⟩ := h
    first
    | exact (hbr ‹_› ‹_›).1
    | exact iterationSafe_imp (hbr ‹_› ‹_›).2.1 (fun _ => rfl) (fun _ _ hs => hs)
    | exact (hbr ‹_› ‹_›).2.2
    | fits
    | (dsimp only; fits)

/-- Leaf index reached by skeleton `skelCode` at depth `d` on decoded permutation `code`. -/
@[expose] noncomputable def dtSkelLeafOf {e : ℕ} (he2 : 2 ≤ e) (skelCode d c : ℕ)
    (hc : CodeIsPerm e c) : ℕ :=
  walkSkelNode e he2 skelCode d 1 (permOfCode (by omega : 1 ≤ e) c hc) - 2 ^ d

/-- Bounds `2 ^ d ≤ walkSkelNode ...` and `dtSkelLeafOf ... < 2 ^ d`. -/
theorem dtSkelLeafOf_bounds {e : ℕ} (he2 : 2 ≤ e) (skelCode d c : ℕ) (hc : CodeIsPerm e c) :
    2 ^ d ≤ walkSkelNode e he2 skelCode d 1 (permOfCode (by omega : 1 ≤ e) c hc) ∧
    dtSkelLeafOf he2 skelCode d c hc < 2 ^ d := by
  have hb := walkSkelNode_bounds e he2 skelCode (permOfCode (by omega : 1 ≤ e) c hc) d 1 le_rfl
  dsimp only [dtSkelLeafOf]
  omega

/-- Loop invariant for `dtTestSkelProg` after checking base-`e` codes `0 .. k - 1` against
candidate skeleton `skelCode` at depth `d`. -/
@[expose] def TestSkelInv (env : DTPrecompEnv) {e : ℕ} (he2 : 2 ≤ e)
    (d permAns skelCode : ℕ) (s : Memory.State) (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
  st.1 = k ∧ (st.2 = 0 ∨ st.2 = 1) ∧ t.frontier = s.frontier ∧
  (∀ l < 2 ^ d, t.mem (env.bufB.leafSeen + l) = 0 ∨ t.mem (env.bufB.leafSeen + l) = 1) ∧
  (∀ l < 2 ^ d, t.mem (env.bufB.leafAns + l) < 2 ^ e) ∧
  (∀ l < 2 ^ d, t.mem (env.bufB.leafSeen + l) = 1 → ∃ c < k, ∃ hc : CodeIsPerm e c,
    dtSkelLeafOf he2 skelCode d c hc = l ∧ t.mem (env.bufB.leafAns + l) = s.mem (permAns + c) - 1) ∧
  (st.2 = 1 → ∀ c < k, ∀ hc : CodeIsPerm e c,
    t.mem (env.bufB.leafSeen + dtSkelLeafOf he2 skelCode d c hc) = 1 ∧
    t.mem (env.bufB.leafAns + dtSkelLeafOf he2 skelCode d c hc) = s.mem (permAns + c) - 1) ∧
  (st.2 = 0 → ∃ c₁ < k, ∃ c₂ < k, ∃ h₁ : CodeIsPerm e c₁, ∃ h₂ : CodeIsPerm e c₂,
    dtSkelLeafOf he2 skelCode d c₁ h₁ = dtSkelLeafOf he2 skelCode d c₂ h₂ ∧
      s.mem (permAns + c₁) ≠ s.mem (permAns + c₂))

/-- Advances `TestSkelInv` from `k` to `k + 1` without modifying `leafSeen` or `leafAns`. -/
theorem TestSkelInv.stutter {env : DTPrecompEnv} {e d permAns skelCode k acc acc' : ℕ}
    {he2 : 2 ≤ e} {s t : Memory.State}
    (hinv : TestSkelInv env he2 d permAns skelCode s k (k, acc) t)
    (h01 : acc' = 0 ∨ acc' = 1) (himp : acc' = 1 → acc = 1)
    (hk1 : acc' = 1 → ∀ hc : CodeIsPerm e k,
      t.mem (env.bufB.leafSeen + dtSkelLeafOf he2 skelCode d k hc) = 1 ∧
      t.mem (env.bufB.leafAns + dtSkelLeafOf he2 skelCode d k hc) = s.mem (permAns + k) - 1)
    (hk0 : acc' = 0 → ∃ c₁ < k + 1, ∃ c₂ < k + 1, ∃ h₁ : CodeIsPerm e c₁,
      ∃ h₂ : CodeIsPerm e c₂,
        dtSkelLeafOf he2 skelCode d c₁ h₁ = dtSkelLeafOf he2 skelCode d c₂ h₂ ∧
        s.mem (permAns + c₁) ≠ s.mem (permAns + c₂)) :
    TestSkelInv env he2 d permAns skelCode s (k + 1) (k + 1, acc') t := by
  obtain ⟨-, -, htfr, hs01, hla_lt, hls1, hacc1, -⟩ := hinv
  refine ⟨rfl, h01, htfr, hs01, hla_lt,
    fun l hl h1 => let ⟨c, hck, hcp, hlc, hac⟩ := hls1 l hl h1; ⟨c, by omega, hcp, hlc, hac⟩,
    fun h1 c hc hcp => ?_, hk0⟩
  by_cases hck : c < k
  · exact hacc1 (himp h1) c hck hcp
  · obtain rfl : c = k := by omega
    exact hk1 h1 hcp

/-- Advances `TestSkelInv` when permutation code `k` visits an unseen leaf (`leafSeen[l] = 0`). -/
theorem TestSkelInv.record_fresh {env : DTPrecompEnv} {e d permAns skelCode k : ℕ}
    {he2 : 2 ≤ e} {s t t' : Memory.State}
    (hinv : TestSkelInv env he2 d permAns skelCode s k (k, 1) t)
    (hcp : CodeIsPerm e k) (hfr' : t'.frontier = t.frontier)
    (h0 : t.mem (env.bufB.leafSeen + dtSkelLeafOf he2 skelCode d k hcp) = 0)
    (hls1' : t'.mem (env.bufB.leafSeen + dtSkelLeafOf he2 skelCode d k hcp) = 1)
    (hla1' : t'.mem (env.bufB.leafAns + dtSkelLeafOf he2 skelCode d k hcp) =
      s.mem (permAns + k) - 1)
    (hpa_lt_2e : s.mem (permAns + k) - 1 < 2 ^ e)
    (hoth : ∀ l < 2 ^ d, l ≠ dtSkelLeafOf he2 skelCode d k hcp →
      t'.mem (env.bufB.leafSeen + l) = t.mem (env.bufB.leafSeen + l) ∧
      t'.mem (env.bufB.leafAns + l) = t.mem (env.bufB.leafAns + l)) :
    TestSkelInv env he2 d permAns skelCode s (k + 1) (k + 1, 1) t' := by
  obtain ⟨-, -, htfr, hs01, hla_lt, hls1, hacc1, -⟩ := hinv
  let l₀ := dtSkelLeafOf he2 skelCode d k hcp
  refine ⟨rfl, .inr rfl, hfr'.trans htfr,
    fun l hl => if hll : l = l₀ then hll ▸ hls1' ▸ .inr rfl else (hoth l hl hll).1 ▸ hs01 l hl,
    fun l hl => if hll : l = l₀ then hll ▸ hla1' ▸ hpa_lt_2e else (hoth l hl hll).2 ▸ hla_lt l hl,
    fun l hl hl1 => if hll : l = l₀ then ⟨k, by omega, hcp, hll.symm, by rw [hll, hla1']⟩ else by
      rw [(hoth l hl hll).1] at hl1
      obtain ⟨c, hck, hcp', hlc, hac⟩ := hls1 l hl hl1
      exact ⟨c, by omega, hcp', hlc, (hoth l hl hll).2.trans hac⟩,
    fun _ c hc hcp' => ?_, (absurd · Nat.one_ne_zero)⟩
  by_cases hck : c < k
  · obtain ⟨hs_c, ha_c⟩ := hacc1 rfl c hck hcp'
    have hne : dtSkelLeafOf he2 skelCode d c hcp' ≠ l₀ := fun heq => by
      dsimp only [l₀] at heq
      rw [heq] at hs_c
      omega
    obtain ⟨h1, h2⟩ := hoth _ (dtSkelLeafOf_bounds he2 skelCode d c hcp').2 hne
    exact ⟨h1.trans hs_c, h2.trans ha_c⟩
  · obtain rfl : c = k := by omega
    exact ⟨hls1', hla1'⟩

/-- Derives the soundness and completeness postconditions of `dtTestSkelProg` from the final
`TestSkelInv` state at `k = e ^ e`. -/
theorem testSkelInv_sound_and_complete {env : DTPrecompEnv} {mask e d permAns skelCode res : ℕ}
    {he2 : 2 ≤ e} {he_eq : e = (maskEdgePairs env.r0 mask).length} {s t : Memory.State}
    (hinv : TestSkelInv env he2 d permAns skelCode s (e ^ e) (e ^ e, res) t)
    (hperm : ∀ code < e ^ e,
      (s.mem (permAns + code) = 0 ↔ ¬CodeIsPerm e code) ∧
      ∀ hcp : CodeIsPerm e code,
        let p := permOfCode (by omega : 1 ≤ e) code hcp
        let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
        let p' : Equiv.Perm (Fin (maskEdgePairs env.r0 mask).length) := σ.symm.trans (p.trans σ)
        s.mem (permAns + code) =
          maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ) + 1) :
    (res = 1 → ∀ p : Equiv.Perm (Fin e),
      let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
      let p' : Equiv.Perm (Fin (maskEdgePairs env.r0 mask).length) := σ.symm.trans (p.trans σ)
      t.mem (env.bufB.leafAns + (walkSkelNode e he2 skelCode d 1 p - 2 ^ d)) =
        maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ)) ∧
    ((∀ p q : Equiv.Perm (Fin e),
      walkSkelNode e he2 skelCode d 1 p = walkSkelNode e he2 skelCode d 1 q →
      let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
      Cslib.Multigraph.msf (endsOfMask env.r0 mask) (σ.symm.trans (p.trans σ)) Finset.univ =
        Cslib.Multigraph.msf (endsOfMask env.r0 mask) (σ.symm.trans (q.trans σ)) Finset.univ) →
      res = 1) := by
  obtain ⟨-, h01, -, -, -, -, h1m, h0m⟩ := hinv
  refine ⟨fun hres1 p => ?_, fun hgood => h01.resolve_left fun h0 => ?_⟩
  · have hc := codeIsPerm_permCode p
    have hmem := h1m hres1 (permCode p) (permCode_lt p) hc
    have hpa := (hperm (permCode p) (permCode_lt p)).2 hc
    dsimp only [dtSkelLeafOf] at hmem
    rw [permOfCode_permCode _ p] at hmem hpa
    rw [hmem.2, hpa]
    simp
  · obtain ⟨c₁, hc₁, c₂, hc₂, h₁, h₂, hl_eq, hne⟩ := h0m h0
    have hb₁ := (dtSkelLeafOf_bounds he2 skelCode d c₁ h₁).1
    have hb₂ := (dtSkelLeafOf_bounds he2 skelCode d c₂ h₂).1
    dsimp only [dtSkelLeafOf] at hl_eq
    have hmsf := hgood (permOfCode (by omega) c₁ h₁) (permOfCode (by omega) c₂ h₂) (by omega)
    exact hne (by
      rw [(hperm c₁ hc₁).2 h₁, (hperm c₂ hc₂).2 h₂]
      dsimp only at hmsf ⊢
      rw [hmsf])

/-- Single-step framed specification for `dtCheckOnePermStep`, advancing `TestSkelInv` by one
base-`e` permutation code `k < e ^ e`. -/
theorem dtCheckOnePermStep_spec {w baseFront mask e d permAns skelCode k : ℕ}
    {env : DTPrecompEnv} {s s2 t : Memory.State} {st : ℕ × ℕ}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s) (hlay : DTEnvLayout env baseFront)
    (hbf : baseFront ≤ permAns) (hpa_lt : permAns + e ^ e ≤ s.frontier)
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hd_le : d ≤ env.maxD) (hfit_ee : Fits w (e ^ e + 1)) (h2d1_fit : Fits w (2 ^ (d + 1)))
    (hpows : ∀ j ≤ 2 ^ d - 1, s.mem (env.bufC.powSkelArr + j) = (e.choose 2) ^ j)
    (hm_in : DTMaskIn env he_eq permAns (by omega) s)
    (hk : k < e ^ e)
    (hinv : TestSkelInv env he2 d permAns skelCode s k st t)
    (hs2_fr : s2.frontier = s.frontier)
    (hs2_mod : Memory.Modifies
      (Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
        Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d)) s s2)
    (htm : Memory.Modifies
      (Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
        Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d)) s2 t) :
    let cEnv : DTCheckPermEnv := ⟨env, e, d, 2 ^ d, e.choose 2, permAns, skelCode⟩
    let S := Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
      Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d)
    dtCheckOnePermStepSafe w (cEnv, st) t ∧
    Memory.FramedTriple w t (dtCheckOnePermStep (cEnv, st)) (4 + 5 * d) S
      (TestSkelInv env he2 d permAns skelCode s (k + 1)) := by
  intro cEnv S
  obtain ⟨-, -, -, -, -, -, hpa_pb, hpb_la, -, -, -, hab_ws, hla_ls, -, hls_pe, hls_ps, hls_ws⟩ :=
    hlay.buf_bounds
  obtain ⟨-, -, -, -, hpe_ps, hps_ws, hpe_ws, -, -, -, -⟩ := hlay.work_bounds
  obtain ⟨hpowe, hpairs_e, _, hperm⟩ := hm_in
  have hnp_le : e.choose 2 ≤ env.maxD := hlay.2.2.2.1 ▸ Nat.choose_le_choose 2 he_le
  have h2d_le : 2 ^ d ≤ 2 ^ env.maxD := by wram_omega
  have h2d_pos := Nat.two_pow_pos d
  have h2md_pos := Nat.two_pow_pos env.maxD
  have hbf_fr : baseFront ≤ s.frontier := hbf.trans ((Nat.le_add_right _ _).trans hpa_lt)
  rcases st with ⟨idx, acc⟩
  have hinv' := hinv
  obtain ⟨hidx, hacc01, htfr, hs01, -, hls1, -, hacc0⟩ := hinv
  dsimp only at hidx hacc01 hacc0
  subst idx
  have ht_s : ∀ a < s.frontier, a ∉ S → t.mem a = s.mem a := fun a ha haS =>
    (htm.mem_eq_of_not_mem (by omega) haS).trans (hs2_mod.mem_eq_of_not_mem ha haS)
  have hpa_eq : t.mem (permAns + k) = s.mem (permAns + k) := ht_s _ (by omega) (by region_omega)
  have hk_fit : Fits w (k + 1) := by fits
  have hpa_k_lt : permAns + k < t.frontier := by omega
  unfold dtCheckOnePermStep
  rcases hacc01 with rfl | rfl
  · refine ⟨⟨h2, hk_fit, hpa_k_lt, fun h => absurd rfl h⟩,
      (Memory.FramedTriple.read_bind (c := 0) hpa_k_lt ?_).mono (by omega) fun _ _ => id⟩
    simp only [↓reduceIte]
    obtain ⟨c₁, hc₁, c₂, hc₂, h₁, h₂, hleq, hne⟩ := hacc0 rfl
    exact .pure <| hinv'.stutter (.inl rfl) (absurd · Nat.zero_ne_one) (absurd · Nat.zero_ne_one)
      fun _ => ⟨c₁, by omega, c₂, by omega, h₁, h₂, hleq, hne⟩
  by_cases hpa0 : t.mem (permAns + k) = 0
  · refine ⟨⟨h2, hk_fit, hpa_k_lt, fun _ h0 => absurd hpa0 h0⟩,
      (Memory.FramedTriple.read_bind (c := 0) hpa_k_lt ?_).mono (by omega) fun _ _ => id⟩
    simp only [Nat.one_ne_zero, ↓reduceIte, hpa0]
    exact .pure <| hinv'.stutter (.inr rfl) (fun _ => rfl)
      (fun _ hcp => absurd hcp ((hperm k hk).1.mp (hpa_eq ▸ hpa0))) (absurd · Nat.one_ne_zero)
  have hcp : CodeIsPerm e k := by_contra fun h => hpa0 (hpa_eq ▸ (hperm k hk).1.mpr h)
  have hpa_mask := (hperm k hk).2 hcp
  have hpa1 : 1 ≤ s.mem (permAns + k) := by rw [hpa_mask]; omega
  have hpa_lt_2e : s.mem (permAns + k) - 1 < 2 ^ e := by
    rw [hpa_mask, Nat.add_sub_cancel]
    exact (maskOfFinset_lt _).trans_le (by rw [← he_eq])
  obtain ⟨hwk_safe, hwk⟩ := dtEvalSkelWalk_loop_spec (w := w) (s := t)
    (powSkelArr := env.bufC.powSkelArr) (allPairA := env.bufB.allPairA)
    (allPairB := env.bufB.allPairB) (powEArr := env.bufC.powEArr) (skelCode := skelCode) h2 he2
    h2d1_fit (by omega) (by omega) (by omega) (by omega)
    (fun j hj => (ht_s _ (by omega) (by region_omega)).trans (hpows j hj))
    (fun j hj => (ht_s _ (by omega) (by region_omega)).trans (hpowe j hj))
    (fun pk hpk => ⟨(ht_s _ (by omega) (by region_omega)).trans (hpairs_e pk hpk).1,
      (ht_s _ (by omega) (by region_omega)).trans (hpairs_e pk hpk).2⟩) hcp
  obtain ⟨-, -, -, hwk_res, hwk_st⟩ := framedTriple_iff_realization.mp hwk
  obtain ⟨hlb, hleaf_lt⟩ := dtSkelLeafOf_bounds he2 skelCode d k hcp
  obtain ⟨hlu_safe, hlu⟩ := dtLeafUpdate_spec (s := t) (cenv := cEnv) (idx := k)
    (l := dtSkelLeafOf he2 skelCode d k hcp) (pa := t.mem (permAns + k)) h2 (hpa_eq ▸ hpa1)
    (hpa_eq ▸ hwf.mem_fits _) hk_fit (by region_omega) (by region_omega) (by region_omega)
  refine ⟨⟨h2, hk_fit, hpa_k_lt, fun _ _ => ⟨by rw [hwk_res]; exact hlb, hwk_safe,
    by rw [hwk_res, hwk_st]; exact hlu_safe⟩⟩,
    (Memory.FramedTriple.read_bind (c := 5 * d + 3) hpa_k_lt ?_).mono (by omega) fun _ _ => id⟩
  simp only [Nat.one_ne_zero, ↓reduceIte, hpa0]
  refine .call_eq hwk (Set.empty_subset _) (hlu.weaken (by region_omega)
    fun res t' ⟨ht'fr, hz, hnz⟩ hm' => ?_)
  dsimp only [cEnv] at hm' hz hnz
  by_cases h0 : t.mem (env.bufB.leafSeen + dtSkelLeafOf he2 skelCode d k hcp) = 0
  · obtain ⟨rfl, hls1', hla1'⟩ := hz h0
    exact hinv'.record_fresh hcp ht'fr h0 hls1' (hla1'.trans (congrArg (· - 1) hpa_eq)) hpa_lt_2e
      fun l hl hne =>
        ⟨hm'.mem_eq_of_not_mem (by omega) (by simp; omega),
          hm'.mem_eq_of_not_mem (by omega) (by simp; omega)⟩
  · obtain ⟨rfl, rfl⟩ := hnz h0
    have hs1 := (hs01 _ hleaf_lt).resolve_left h0
    obtain ⟨c₀, hc₀, hcp₀, hl₀, ha₀⟩ := hls1 _ hleaf_lt hs1
    split_ifs with hmatch
    · exact hinv'.stutter (.inr rfl) (fun _ => rfl)
        (fun _ _ => ⟨hs1, by rw [hmatch, hpa_eq]⟩) (absurd · Nat.one_ne_zero)
    · exact hinv'.stutter (.inl rfl) (absurd · Nat.zero_ne_one) (absurd · Nat.zero_ne_one)
        fun _ => ⟨c₀, by omega, k, by omega, hcp₀, hcp, hl₀,
          fun heq => hmatch (by rw [ha₀, heq, hpa_eq])⟩

/-! ## Section 2: Full Skeleton Tester (`dtTestSkelProg`) -/

/-- Clears `leafSeen` and `leafAns`, then evaluates candidate skeleton `d.1.skelCode` across
`0 .. d.2 - 1` by reading stored answers from `d.1.permAns` (using `0` as a skip marker) and
checking leaf consistency in `leafSeen`/`leafAns`; returns `1` iff no two nonzero `permAns`
entries reaching the same leaf disagree. Under the hypotheses of `dtTestSkelProg_spec`
(precomputed permutation-answer table `DTMaskIn`, disjoint `DTEnvLayout` workspace, initialized
power tables `powEArr`/`powSkelArr`, and `d.2 = e ^ e`), returns `1` iff `skelCode` uniquely
determines `Cslib.Multigraph.msf` at every leaf (and writes leaf MSF masks to `leafAns`). -/
def dtTestSkelProg (d : DTCheckPermEnv × ℕ) : Memory.Prog ℕ := do
  let _ ← fillConstProg d.1.env.bufB.leafSeen 0 d.1.pow2d
  let _ ← fillConstProg d.1.env.bufB.leafAns 0 d.1.pow2d
  let res ← iterate dtCheckOnePermStep d.1 d.2 (0, 1)
  pure res.2

/-- Word-RAM safety precondition for `dtTestSkelProg`. -/
def dtTestSkelProgSafe (w : ℕ) (d : DTCheckPermEnv × ℕ) (s : Memory.State) : Prop :=
  let s1 := (Memory.spec 0).clientState s (fillConstProg d.1.env.bufB.leafSeen 0 d.1.pow2d)
  let s2 := (Memory.spec 0).clientState s1 (fillConstProg d.1.env.bufB.leafAns 0 d.1.pow2d)
  Fits w 2 ∧ Fits w d.1.pow2d ∧
  d.1.env.bufB.leafSeen + d.1.pow2d ≤ s.frontier ∧
  d.1.env.bufB.leafAns + d.1.pow2d ≤ s1.frontier ∧
  iterationSafe dtCheckOnePermStep dtCheckOnePermStepSafe w d.1 d.2 (0, 1) s2

/-- Uniform `Realizes .exact` certificate for `dtTestSkelProg` with `work = 0`. -/
theorem realizes_dtTestSkelProg : Realizes .exact
    dtTestSkelProg (appendWords dtCheckPermEnvWords WordEncoding.encode)
    WordEncoding.encode dtTestSkelProgSafe (fun _ _ => 0) := by
  unfold dtTestSkelProg
  realize [realizes_fillConstProg, realizes_dtCheckOnePermStep]
  all_goals
    obtain ⟨h2, hp2d, hls, hla, hchk⟩ := h
    first
    | exact hls
    | exact hla
    | exact iterationSafe_imp hchk (fun _ => rfl) (fun _ _ hs => hs)
    | fits

private theorem fillConstPair_spec {w base1 base2 val count : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hv : Fits w val) (hc : Fits w count)
    (h1 : base1 + count ≤ s.frontier) (h2 : base2 + count ≤ s.frontier)
    (hdisj : base2 + count ≤ base1 ∨ base1 + count ≤ base2) :
    let p1 := fillConstProg base1 val count
    let p2 := fillConstProg base2 val count
    let s1 := (Memory.spec 0).clientState s p1
    let s2 := (Memory.spec 0).clientState s1 p2
    s1.frontier = s.frontier ∧ s2.frontier = s.frontier ∧ Memory.WellFormed w s2 ∧
    Memory.Modifies (Set.Ico base1 (base1 + count) ∪ Set.Ico base2 (base2 + count)) s s2 ∧
    (∀ l < count, s2.mem (base1 + l) = val ∧ s2.mem (base2 + l) = val) ∧
    Memory.FramedTriple w s p1 count (Set.Ico base1 (base1 + count))
      (fun _ t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
        ∀ l < count, t.mem (base1 + l) = val) ∧
    Memory.FramedTriple w s1 p2 count (Set.Ico base2 (base2 + count))
      (fun _ t => t.frontier = s1.frontier ∧ Memory.WellFormed w t ∧
        ∀ l < count, t.mem (base2 + l) = val) := by
  have hfc1 := fillConstProg_spec (base := base1) hwf hv hc h1
  obtain ⟨-, -, hm1, hfr1, hwf1, hz1⟩ := framedTriple_iff_realization.mp hfc1
  have hfc2 := fillConstProg_spec (base := base2) hwf1 hv hc (by rw [hfr1]; exact h2)
  obtain ⟨-, -, hm2, hfr2, hwf2, hz2⟩ := framedTriple_iff_realization.mp hfc2
  exact ⟨hfr1, hfr2.trans hfr1, hwf2,
    (hm1.mono Set.subset_union_left).trans (hm2.mono Set.subset_union_right),
    fun l hl => ⟨(hm2.mem_eq_of_not_mem (by omega) (by
      rcases hdisj with hd | hd <;> region_omega)).trans (hz1 l hl), hz2 l hl⟩,
    hfc1, hfc2⟩

/-- Framed specification of `dtTestSkelProg`: given a disjoint `DTEnvLayout` workspace,
initialized `powSkelArr` power table, precomputed `DTMaskIn` permutation-answer table, and full
`e ^ e` range, proves `dtTestSkelProg` returns `1` whenever `skelCode` determines
`Cslib.Multigraph.msf` at every leaf, and when `res = 1` writes each permutation's
`maskOfFinset` MSF mask into `leafAns`. -/
theorem dtTestSkelProg_spec {w baseFront mask e d permAns skelCode : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (hlay : DTEnvLayout env baseFront) (hbf : baseFront ≤ permAns)
    (hpa_lt : permAns + e ^ e ≤ s.frontier)
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hd_le : d ≤ env.maxD) (hfit_ee : Fits w (e ^ e + 1))
    (hpows : ∀ k ≤ 2 ^ d - 1, s.mem (env.bufC.powSkelArr + k) = (e.choose 2) ^ k)
    (hm_in : DTMaskIn env he_eq permAns (by omega) s) :
    let cEnv : DTCheckPermEnv := ⟨env, e, d, 2 ^ d, e.choose 2, permAns, skelCode⟩
    let prog := dtTestSkelProg (cEnv, e ^ e)
    let S := Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
      Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d)
    dtTestSkelProgSafe w (cEnv, e ^ e) s ∧
    Memory.FramedTriple w s prog (2 * 2 ^ d + e ^ e * (4 + 5 * d)) S fun res s' =>
      (res = 0 ∨ res = 1) ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      (∀ l < 2 ^ d, s'.mem (env.bufB.leafAns + l) < 2 ^ e) ∧
      (res = 1 → ∀ p : Equiv.Perm (Fin e),
        let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
        let p' : Equiv.Perm (Fin (maskEdgePairs env.r0 mask).length) := σ.symm.trans (p.trans σ)
        s'.mem (env.bufB.leafAns + (walkSkelNode e he2 skelCode d 1 p - 2 ^ d)) =
          maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ)) ∧
      ((∀ p q : Equiv.Perm (Fin e),
        walkSkelNode e he2 skelCode d 1 p = walkSkelNode e he2 skelCode d 1 q →
        let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
        Cslib.Multigraph.msf (endsOfMask env.r0 mask) (σ.symm.trans (p.trans σ)) Finset.univ =
          Cslib.Multigraph.msf (endsOfMask env.r0 mask) (σ.symm.trans (q.trans σ)) Finset.univ) →
        res = 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hla_ls, -, -, -, hls_ws⟩ := hlay.buf_bounds
  have h2d_le : 2 ^ d ≤ 2 ^ env.maxD := by wram_omega
  have h2d_pos := Nat.two_pow_pos d
  have h2md_pos := Nat.two_pow_pos env.maxD
  have hbf_fr : baseFront ≤ s.frontier := hbf.trans ((Nat.le_add_right _ _).trans hpa_lt)
  have h2d1_fit : Fits w (2 ^ (d + 1)) := by wram_omega [hwf.frontier_fits, pow_succ' 2 d]
  have h2d_fit : Fits w (2 ^ d) := by wram_omega [h2d1_fit]
  let cEnv : DTCheckPermEnv := ⟨env, e, d, 2 ^ d, e.choose 2, permAns, skelCode⟩
  let S := Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
    Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d)
  obtain ⟨hfr1, hfr2, hwf2, hs2_mod, hz12, hfc1, hfc2⟩ := fillConstPair_spec
    (base1 := env.bufB.leafSeen) (base2 := env.bufB.leafAns) (val := 0) (count := 2 ^ d)
    hwf (by fits) h2d_fit (by omega) (by omega) (.inl (by omega))
  set s1 := (Memory.spec 0).clientState s (fillConstProg env.bufB.leafSeen 0 (2 ^ d))
  set s2 := (Memory.spec 0).clientState s1 (fillConstProg env.bufB.leafAns 0 (2 ^ d))
  have hinit : TestSkelInv env he2 d permAns skelCode s 0 (0, 1) s2 :=
    ⟨rfl, .inr rfl, hfr2, fun l hl => .inl (hz12 l hl).1,
      fun l hl => by rw [(hz12 l hl).2]; exact Nat.two_pow_pos _,
      fun l hl h1 => by rw [(hz12 l hl).1] at h1; omega,
      fun _ _ hc => absurd hc (Nat.not_lt_zero _), fun h0 => absurd h0 Nat.one_ne_zero⟩
  obtain ⟨hsafe, hit⟩ := Memory.FramedTriple.iterate
    (Q := TestSkelInv env he2 d permAns skelCode s (e ^ e))
    (TestSkelInv env he2 d permAns skelCode s) hinit
    (fun k hk st t hinv htm => dtCheckOnePermStep_spec h2 hwf hlay hbf hpa_lt he2 he_le he_eq
      hd_le hfit_ee h2d1_fit hpows hm_in hk hinv hfr2 hs2_mod htm)
    fun _ _ h _ => h
  refine ⟨⟨h2, h2d_fit, by dsimp only; omega, by dsimp only; rw [hfr1]; omega, hsafe⟩, ?_⟩
  unfold dtTestSkelProg
  refine (Memory.FramedTriple.seq hfc1 Set.subset_union_left <| .seq hfc2 Set.subset_union_right <|
    .call (hit.wellFormed hwf2) subset_rfl fun ⟨k_end, res⟩ t ⟨hinv_end, hwf'⟩ _ => by
      have hk_end := hinv_end.1
      dsimp only at hk_end
      subst k_end
      obtain ⟨hsound, hcomp⟩ := testSkelInv_sound_and_complete hinv_end hm_in.2.2.2
      exact .pure (c := 0) ⟨hinv_end.2.1, hinv_end.2.2.1, hwf', hinv_end.2.2.2.2.1,
        hsound, hcomp⟩).mono
    (le_of_eq (by rw [Nat.mul_comm (4 + 5 * d)]; omega)) fun _ _ => id

/-! ## Section 3: Decision-Tree Entry Writers (`dtWriteFoundEntry`, `dtWriteTrivialEntry`) -/

private def dtWriteIntNodesStep (x : DTWriteIntEnv × ℕ) : Memory.Prog ℕ := do
  let pw ← Memory.read (x.1.powSkelArr + x.2)
  let pk := (x.1.skelCode / pw) % x.1.numPairs
  let a ← Memory.read (x.1.allPairA + pk)
  let b ← Memory.read (x.1.allPairB + pk)
  Memory.write (x.1.intBase + 2 * x.2) a
  Memory.write (x.1.intBase + 2 * x.2 + 1) b
  pure (x.2 + 1)

private def dtWriteIntNodesStepSafe (w : ℕ) (x : DTWriteIntEnv × ℕ) (s : Memory.State) : Prop :=
  Fits w 2 ∧ 1 ≤ x.1.numPairs ∧ Fits w (x.2 + 1) ∧ s.mem (x.1.powSkelArr + x.2) ≠ 0 ∧
  (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (dtWriteIntNodesStep x))

private theorem realizes_dtWriteIntNodesStep : Realizes .exact
    dtWriteIntNodesStep (appendWords dtWriteIntEnvWords WordEncoding.encode)
    WordEncoding.encode dtWriteIntNodesStepSafe (fun _ _ => 0) := by
  unfold dtWriteIntNodesStep
  realize
  all_goals
    obtain ⟨h2, hnp, hidx, hnz, hv⟩ := h
    dsimp only [dtWriteIntNodesStep, StateTransitionSpec.clientHistory] at hv
    simp only [StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.read, Memory.write, Memory.step_read, Memory.step_write,
      Memory.valid] at hv
    first | exact hnz | omega | fits

private theorem dtWriteIntNodes_loop_spec {w intBase allPairA allPairB powSkelArr e skelCode
    len : ℕ} {s : Memory.State} (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (he2 : 2 ≤ e) (hlen : Fits w len)
    (hib : intBase + 2 * len ≤ s.frontier) (haa : allPairA + e.choose 2 ≤ s.frontier)
    (hab : allPairB + e.choose 2 ≤ s.frontier) (hpows_lt : powSkelArr + len ≤ s.frontier)
    (hdisjA : allPairA + e.choose 2 ≤ intBase ∨ intBase + 2 * len ≤ allPairA)
    (hdisjB : allPairB + e.choose 2 ≤ intBase ∨ intBase + 2 * len ≤ allPairB)
    (hdisjP : powSkelArr + len ≤ intBase ∨ intBase + 2 * len ≤ powSkelArr)
    (hpows : ∀ k < len, s.mem (powSkelArr + k) = (e.choose 2) ^ k) :
    let env : DTWriteIntEnv := ⟨intBase, allPairA, allPairB, powSkelArr, e.choose 2, skelCode⟩
    let prog := iterate dtWriteIntNodesStep env len 0
    let S := Set.Ico intBase (intBase + 2 * len)
    iterationSafe dtWriteIntNodesStep dtWriteIntNodesStepSafe w env len 0 s ∧
    Memory.FramedTriple w s prog (5 * len) S fun _ s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∀ k < len,
        s'.mem (intBase + 2 * k) =
          s.mem (allPairA + (skelCode / (e.choose 2) ^ k) % e.choose 2) ∧
        s'.mem (intBase + 2 * k + 1) =
          s.mem (allPairB + (skelCode / (e.choose 2) ^ k) % e.choose 2) := by
  intro env prog S
  have hnp_pos : 1 ≤ e.choose 2 := Nat.choose_pos he2
  refine Memory.FramedTriple.iterate
    (fun k st t => (st = k ∧ t.frontier = s.frontier ∧ ∀ j < k,
      t.mem (intBase + 2 * j) = s.mem (allPairA + (skelCode / (e.choose 2) ^ j) % e.choose 2) ∧
      t.mem (intBase + 2 * j + 1) = s.mem (allPairB + (skelCode / (e.choose 2) ^ j) % e.choose 2)) ∧
      Memory.WellFormed w t)
    ⟨⟨rfl, rfl, by simp⟩, hwf⟩ (fun k hk st t ⟨⟨hst, htfr, hprev⟩, hwt⟩ htm => ?_)
    fun _ _ ⟨⟨_, hfr, h⟩, hwf'⟩ _ => ⟨hfr, hwf', h⟩
  subst st
  have hpw : t.mem (powSkelArr + k) = (e.choose 2) ^ k :=
    (htm.mem_eq_of_not_mem (by omega) (by region_omega)).trans (hpows k hk)
  let pk := (skelCode / t.mem (powSkelArr + k)) % e.choose 2
  have hpk_lt : pk < e.choose 2 := Nat.mod_lt _ hnp_pos
  have hpa_eq : t.mem (allPairA + pk) = s.mem (allPairA + pk) :=
    htm.mem_eq_of_not_mem (by omega) (by region_omega)
  have hpb_eq : t.mem (allPairB + pk) = s.mem (allPairB + pk) :=
    htm.mem_eq_of_not_mem (by omega) (by region_omega)
  have hpw0 : t.mem (powSkelArr + k) ≠ 0 := by
    rw [hpw]
    positivity
  refine Memory.FramedTriple.safe_and (.wellFormed hwt ?_) fun hv =>
    ⟨h2, hnp_pos, by fits, hpw0, hv⟩
  unfold dtWriteIntNodesStep
  framed_walk
  · exact hwt.mem_fits _
  · exact hwt.mem_fits _
  refine ⟨rfl, htfr, fun j hj => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · update_simp
    exact hprev j hj
  · update_simp
    exact ⟨hpw ▸ hpa_eq, hpw ▸ hpb_eq⟩

private theorem dtHoldsCompleteTreeCast {e₁ e₂ : ℕ} (he : e₁ = e₂)
    {dInit intBase leafBase d node : ℕ} {mem : ℕ → ℕ} (T : MSFDT e₁)
    (hcomp : T.IsComplete d) (hhold : HoldsCompleteTree dInit intBase leafBase d node mem T) :
    let σ := (Fin.castOrderIso he).toEquiv
    ((T.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ).IsComplete d ∧
    HoldsCompleteTree dInit intBase leafBase d node mem
      ((T.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ) := by
  subst he
  have hσ : (Fin.castOrderIso rfl).toEquiv = Equiv.refl (Fin e₁) := by
    ext x
    rfl
  have hid : (T.mapLeaves (Finset.map (Fin.castOrderIso rfl).toEquiv.toEmbedding)).liftEmb
      (Fin.castOrderIso rfl).toEquiv = T := by
    rw [hσ]
    have hm : Finset.map (Equiv.refl (Fin e₁)).toEmbedding = id := by
      ext s x
      simp
    rw [hm, MSFTree.mapLeaves_id]
    exact MSFTree.liftEmb_id T
  dsimp only
  rw [hid]
  exact ⟨hcomp, hhold⟩

/-- Bridges a serialized `skelToTree` decision tree in memory into an `MSFDT` witness indexed by
`(maskEdgePairs r0 mask).length` satisfying `IsComplete`, `Correct`, and `HoldsCompleteTree`. -/
theorem skelToTree_cast_correct {r0 mask e d intBase leafBase allPairA allPairB skelCode : ℕ}
    {mem : ℕ → ℕ} (he2 : 2 ≤ e) (he_eq : e = (maskEdgePairs r0 mask).length)
    (leafMask : ℕ → ℕ)
    (hleaf_lt : ∀ l < 2 ^ d, leafMask l < 2 ^ e)
    (hpairs : HoldsAllPairs e allPairA allPairB mem)
    (hint : ∀ k < 2 ^ d - 1,
      let pk := (skelCode / (e.choose 2) ^ k) % e.choose 2
      mem (intBase + 2 * k) = mem (allPairA + pk) ∧
      mem (intBase + 2 * k + 1) = mem (allPairB + pk))
    (hleaf : ∀ l < 2 ^ d, mem (leafBase + l) = leafMask l)
    (hleaf_good : ∀ p : Equiv.Perm (Fin e),
      let σ : Fin e ≃ Fin (maskEdgePairs r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
      let p' : Equiv.Perm (Fin (maskEdgePairs r0 mask).length) := σ.symm.trans (p.trans σ)
      leafMask (walkSkelNode e he2 skelCode d 1 p - 2 ^ d) =
        maskOfFinset (Cslib.Multigraph.msf (endsOfMask r0 mask) p' Finset.univ)) :
    ∃ T : MSFDT (maskEdgePairs r0 mask).length, T.IsComplete d ∧
      T.Correct (endsOfMask r0 mask) ∧ HoldsCompleteTree d intBase leafBase d 1 mem T := by
  let σ : Fin e ≃ Fin (maskEdgePairs r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
  let T₀ : MSFDT e := skelToTree e he2 d skelCode leafMask d 1
  have hT₀_hold : HoldsCompleteTree d intBase leafBase d 1 mem T₀ :=
    holdsCompleteTree_skelToTree he2 leafMask hleaf_lt hpairs hint hleaf d 1 le_rfl
      (by rw [Nat.sub_self, Nat.pow_zero])
      (by rw [Nat.sub_self, Nat.zero_add, Nat.pow_one]; decide)
  obtain ⟨hT_comp, hT_hold⟩ := dtHoldsCompleteTreeCast he_eq T₀
    (skelToTree_isComplete e he2 d skelCode leafMask d 1) hT₀_hold
  refine ⟨(T₀.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ, hT_comp,
    (MSFDT.correct_iff _ _).mpr fun p' => ?_, hT_hold⟩
  let p : Equiv.Perm (Fin e) := σ.trans (p'.trans σ.symm)
  have hσp : σ.symm.trans (p.trans σ) = p' := by
    ext x
    simp [p]
  rw [MSFTree.liftEmb_eval σ _ p p' (fun a b => by simp [p, σ]), MSFTree.mapLeaves_eval,
    skelToTree_eval_eq_leafMask]
  have hlg := hleaf_good p
  dsimp only at hlg
  rw [hσp] at hlg
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, hlg, testBit_maskOfFinset, decide_eq_true_eq]
  exact ⟨fun ⟨a, ⟨_, hm⟩, ha_eq⟩ =>
      (congrArg (· ∈ _) (Fin.ext (congrArg Fin.val ha_eq))).mp hm,
    fun hi => ⟨σ.symm i, ⟨(σ.symm i).isLt.trans_eq he_eq,
      (congrArg (· ∈ _) (Fin.ext (by simp [σ]))).mpr hi⟩, σ.apply_symm_apply i⟩⟩

/-- Allocates and writes a depth-`d` decision-tree table entry for skeleton `d.2`. -/
def dtWriteFoundEntry (d : DTSkelEnv × ℕ) : Memory.Prog Unit := do
  let epBlk ← Memory.allocBlockDirty (2 + d.1.e + 2 * (d.1.pow2d - 1) + d.1.pow2d)
  Memory.write (d.1.env.bufA.tableBase + d.1.mask) epBlk.base
  Memory.write epBlk.base d.1.e
  Memory.write (epBlk.base + 1) d.1.d
  Memory.copy d.1.env.bufA.edgePair (epBlk.base + 2) d.1.e
  let _ ← iterate dtWriteIntNodesStep
    ⟨epBlk.base + 2 + d.1.e, d.1.env.bufB.allPairA, d.1.env.bufB.allPairB,
      d.1.env.bufC.powSkelArr, d.1.numPairs, d.2⟩ (d.1.pow2d - 1) 0
  Memory.copy d.1.env.bufB.leafAns (epBlk.base + 2 + d.1.e + 2 * (d.1.pow2d - 1)) d.1.pow2d

/-- Word-RAM safety precondition for `dtWriteFoundEntry`. -/
def dtWriteFoundEntrySafe (w : ℕ) (d : DTSkelEnv × ℕ) (s : Memory.State) : Prop :=
  let sz := 2 + d.1.e + 2 * (d.1.pow2d - 1) + d.1.pow2d
  let ep := s.frontier
  let s0 : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
    (d.1.env.bufA.tableBase + d.1.mask) ep) ep d.1.e) (ep + 1) d.1.d, s.frontier + sz⟩
  let s1 := (Memory.spec 0).clientState s0 (Memory.copy d.1.env.bufA.edgePair (ep + 2) d.1.e)
  let intEnv : DTWriteIntEnv := ⟨ep + 2 + d.1.e, d.1.env.bufB.allPairA, d.1.env.bufB.allPairB,
    d.1.env.bufC.powSkelArr, d.1.numPairs, d.2⟩
  let s2 := (Memory.spec 0).clientState s1
    (iterate dtWriteIntNodesStep intEnv (d.1.pow2d - 1) 0)
  Fits w 2 ∧ 1 ≤ d.1.pow2d ∧ Fits w (s.frontier + sz) ∧
  d.1.env.bufA.tableBase + d.1.mask < s.frontier + sz ∧ ep + 1 < s.frontier + sz ∧
  d.1.env.bufA.edgePair + d.1.e ≤ s.frontier + sz ∧ ep + 2 + d.1.e ≤ s.frontier + sz ∧
  iterationSafe dtWriteIntNodesStep dtWriteIntNodesStepSafe w intEnv (d.1.pow2d - 1) 0 s1 ∧
  d.1.env.bufB.leafAns + d.1.pow2d ≤ s2.frontier ∧
  ep + 2 + d.1.e + 2 * (d.1.pow2d - 1) + d.1.pow2d ≤ s2.frontier

/-- Uniform `Realizes .exact` certificate for `dtWriteFoundEntry` with `work = 0`. -/
theorem realizes_dtWriteFoundEntry : Realizes .exact
    dtWriteFoundEntry (appendWords dtSkelEnvWords WordEncoding.encode)
    WordEncoding.encode dtWriteFoundEntrySafe (fun _ _ => 0) := by
  unfold dtWriteFoundEntry
  set_option realize.stageLoopEnv true in
  realize [realizes_allocBlockDirty, realizes_copy, realizes_dtWriteIntNodesStep]
  all_goals
    repeat rw [Memory.clientState_allocBlockDirty] at *
    simp only [Memory.clientResult_allocBlockDirty] at *
    obtain ⟨h2, hp2d, hfr, htb, hep1, heps, hepd, hint, hls, hld⟩ := h
    first
    | exact hp2d
    | exact heps
    | exact hepd
    | exact hint
    | exact hls
    | exact hld
    | fits [hp2d, hfr]

/-- Framed specification of `dtWriteFoundEntry` establishing `DTMaskEntryValid`. -/
theorem dtWriteFoundEntry_spec {w baseFront mask e d permAns powE numSkels skelCode : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (hlay : DTEnvLayout env baseFront) (hbf : baseFront ≤ s.frontier)
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hd_le : d ≤ env.maxD) (hmask : mask < env.numMasks)
    (hfit_fr : Fits w (s.frontier + (2 + e + 2 * (2 ^ d - 1) + 2 ^ d)))
    (hpows : ∀ k < 2 ^ d - 1, s.mem (env.bufC.powSkelArr + k) = (e.choose 2) ^ k)
    (hpairs_e : HoldsAllPairs e env.bufB.allPairA env.bufB.allPairB s.mem)
    (hmask_ep : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length),
      s.mem (env.bufA.edgePair + j) =
        pairIdx (maskEdgePairs env.r0 mask)[j].1.val (maskEdgePairs env.r0 mask)[j].2.val)
    (hleaf_lt : ∀ l < 2 ^ d, s.mem (env.bufB.leafAns + l) < 2 ^ e)
    (hleaf_good : ∀ p : Equiv.Perm (Fin e),
      let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
      let p' : Equiv.Perm (Fin (maskEdgePairs env.r0 mask).length) := σ.symm.trans (p.trans σ)
      s.mem (env.bufB.leafAns + (walkSkelNode e he2 skelCode d 1 p - 2 ^ d)) =
        maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ)) :
    let sEnv : DTSkelEnv := ⟨env, mask, e, d, 2 ^ d, e.choose 2, permAns, powE, numSkels⟩
    let prog := dtWriteFoundEntry (sEnv, skelCode)
    let sz := 2 + e + 2 * (2 ^ d - 1) + 2 ^ d
    let S : Set ℕ := {env.bufA.tableBase + mask} ∪ Set.Ico s.frontier (s.frontier + sz)
    dtWriteFoundEntrySafe w (sEnv, skelCode) s ∧
    Memory.FramedTriple w s prog (4 + 2 * e + 7 * 2 ^ d) S fun _ s' =>
      s'.frontier = s.frontier + sz ∧ Memory.WellFormed w s' ∧
      DTMaskEntryValid env.r0 env.bufA.tableBase mask d s' ∧
      s'.mem (env.bufA.tableBase + mask) = s.frontier := by
  obtain ⟨htb_r0, hr0_r1, hr1_eu, heu_ev, hev_ep, hep_pa, -, -, -, -⟩ := hlay.edges_bounds
  obtain ⟨-, -, -, -, -, -, hpa_pb, hpb_la, -, -, -, -, -, -, -, -, -⟩ := hlay.buf_bounds
  obtain ⟨-, -, -, -, -, hps_ws, -, hla_ps, -, -, -⟩ := hlay.work_bounds
  have h2d_le : 2 ^ d ≤ 2 ^ env.maxD := by wram_omega
  have h2d_pos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
  have hnp_pos : 1 ≤ e.choose 2 := Nat.choose_pos he2
  have hnp_le : e.choose 2 ≤ env.maxD := hlay.2.2.2.1 ▸ Nat.choose_le_choose 2 he_le
  let ep := s.frontier
  let sz := 2 + e + 2 * (2 ^ d - 1) + 2 ^ d
  let S : Set ℕ := {env.bufA.tableBase + mask} ∪ Set.Ico ep (ep + sz)
  let s0 : Memory.State := ⟨Function.update (Function.update (Function.update s.mem
    (env.bufA.tableBase + mask) ep) ep e) (ep + 1) d, s.frontier + sz⟩
  have hwf0 : Memory.WellFormed w s0 := ⟨hfit_fr, fun a => by
    simp only [s0, Function.update_apply]
    split_ifs <;> first | exact hwf.mem_fits _ | fits [hfit_fr]⟩
  have hc1 := (Memory.FramedTriple.copy (w := w) (s := s0) (src := env.bufA.edgePair)
    (dst := ep + 2) (n := e) (by left; omega) (by wram_omega) (by wram_omega)
    (fun _ _ => hwf0.mem_fits _)
    (Q := fun _ t => t = ⟨ArrayCopy.copyPrefix s0.mem env.bufA.edgePair (ep + 2) e,
      s.frontier + sz⟩) rfl).wellFormed hwf0
  obtain ⟨_, s1, -, hs1_def, hc1_eq, -, hs1_eq, hs1_wf⟩ := hc1.exists_eq
  have hs1_mem : s1.mem = ArrayCopy.copyPrefix s0.mem env.bufA.edgePair (ep + 2) e :=
    congrArg Memory.State.mem hs1_eq
  have hs1_fr : s1.frontier = s.frontier + sz := congrArg Memory.State.frontier hs1_eq
  have hs1_lt : ∀ a < ep + 2, s1.mem a = s0.mem a := fun a ha => by
    rw [hs1_mem, ArrayCopy.copyPrefix_outside (by omega)]
  have hs1_below : ∀ a < ep, a ≠ env.bufA.tableBase + mask → s1.mem a = s.mem a :=
    fun a ha hne => by
      rw [hs1_lt a (by omega)]
      dsimp only [s0]
      update_simp
  have hs1_ep : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length), s1.mem (ep + 2 + j) =
      pairIdx (maskEdgePairs env.r0 mask)[j].1.val (maskEdgePairs env.r0 mask)[j].2.val :=
    fun j hj => by
      rw [hs1_mem, ArrayCopy.copyPrefix_read (he_eq ▸ hj)]
      dsimp only [s0]
      have : env.bufA.edgePair + j ≠ env.bufA.tableBase + mask := by omega
      have : env.bufA.edgePair + j < ep := by omega
      update_simp
      exact hmask_ep j hj
  obtain ⟨hint_safe, hint_tri⟩ := dtWriteIntNodes_loop_spec (w := w) (intBase := ep + 2 + e)
    (allPairA := env.bufB.allPairA) (allPairB := env.bufB.allPairB)
    (powSkelArr := env.bufC.powSkelArr) (e := e) (skelCode := skelCode) (len := 2 ^ d - 1)
    h2 hs1_wf he2 (by fits [hfit_fr]) (by region_omega) (by region_omega)
    (by region_omega) (by region_omega) (by left; omega) (by left; omega) (by left; omega)
    (fun k hk => by rw [hs1_below _ (by omega) (by omega)]; exact hpows k hk)
  obtain ⟨_, s2, -, hs2_def, hint_eq, hs2_mod, hs2_fr, hs2_wf, hint_arr⟩ := hint_tri.exists_eq
  have hs2_fr' : s2.frontier = s.frontier + sz := hs2_fr.trans hs1_fr
  have hs2_below : ∀ a < ep + 2 + e, s2.mem a = s1.mem a := fun a ha =>
    hs2_mod.mem_eq_of_not_mem (by wram_omega [hs1_fr]) (by simp only [Set.mem_Ico]; omega)
  let s3 : Memory.State := ⟨ArrayCopy.copyPrefix s2.mem env.bufB.leafAns
    (ep + 2 + e + 2 * (2 ^ d - 1)) (2 ^ d), s2.frontier⟩
  obtain ⟨_, _, -, -, hc2_eq, -, rfl, hwf3⟩ := ((Memory.FramedTriple.copy (w := w) (s := s2)
    (src := env.bufB.leafAns) (dst := ep + 2 + e + 2 * (2 ^ d - 1)) (n := 2 ^ d) (by left; omega)
    (by rw [hs2_fr']; omega) (by wram_omega [hs2_fr'])
    (fun _ _ => hs2_wf.mem_fits _) (Q := fun _ t => t = s3) rfl).wellFormed hs2_wf).exists_eq
  refine ⟨⟨h2, h2d_pos, hfit_fr, by wram_omega, by wram_omega, by wram_omega, by wram_omega,
      hs1_def ▸ hint_safe, hs1_def ▸ hs2_def ▸ by wram_omega [hs2_fr'],
      hs1_def ▸ hs2_def ▸ by wram_omega [hs2_fr']⟩, ?_⟩
  dsimp only [dtWriteFoundEntry]
  framed_triple [hwf.frontier_fits, hfit_fr]
  have hs3_before : ∀ a < ep + 2 + e + 2 * (2 ^ d - 1), s3.mem a = s2.mem a :=
    fun a ha => ArrayCopy.copyPrefix_outside (by omega)
  have hs3_below : ∀ a < ep + 2 + e, s3.mem a = s1.mem a := fun a ha =>
    (hs3_before a (by omega)).trans (hs2_below a ha)
  have hs3_orig : ∀ a < ep, a ≠ env.bufA.tableBase + mask → s3.mem a = s.mem a :=
    fun a ha hne => (hs3_below a (by omega)).trans (hs1_below a ha hne)
  have hptr : s3.mem (env.bufA.tableBase + mask) = ep := by
    rw [hs3_below _ (by omega), hs1_lt _ (by omega)]
    dsimp only [s0]
    update_simp
  refine ⟨hs2_fr', hwf3, ?_, hptr⟩
  dsimp only [DTMaskEntryValid]
  rw [hptr, hs3_below _ (by omega), hs1_lt _ (by omega), hs3_below _ (by omega),
    hs1_lt _ (by omega)]
  refine ⟨by dsimp only [s0]; update_simp; exact he_eq, by dsimp only [s0]; update_simp,
    fun j hj => by rw [hs3_below _ (by have := he_eq ▸ hj; omega)]; exact hs1_ep j hj,
    ?_, by wram_omega [hs2_fr']⟩
  simpa only [← he_eq] using skelToTree_cast_correct he2 he_eq
    (fun l => s.mem (env.bufB.leafAns + l)) hleaf_lt
    (fun pk hpk => ⟨(hs3_orig _ (by omega) (by omega)).trans (hpairs_e pk hpk).1,
      (hs3_orig _ (by omega) (by omega)).trans (hpairs_e pk hpk).2⟩)
    (fun k hk => by
      let pk := skelCode / e.choose 2 ^ k % e.choose 2
      have hpk_lt : pk < e.choose 2 := Nat.mod_lt _ hnp_pos
      obtain ⟨h1a, h1b⟩ := hint_arr k hk
      exact ⟨(hs3_before _ (by omega)).trans
          (h1a.trans (hs3_below (env.bufB.allPairA + pk) (by omega)).symm),
        (hs3_before _ (by omega)).trans
          (h1b.trans (hs3_below (env.bufB.allPairB + pk) (by omega)).symm)⟩)
    (fun l hl => by
      dsimp only [s3]
      rw [ArrayCopy.copyPrefix_read hl, hs2_below _ (by omega),
        hs1_below _ (by omega) (by omega)])
    hleaf_good

/-- Allocates and writes a depth-`0` decision-tree table entry for `e ≤ 1` edges. -/
def dtWriteTrivialEntry (x : ℕ × ℕ × ℕ × ℕ) : Memory.Prog Unit := do
  let (tableBase, mask, e, edgePair) := x
  let epBlk ← Memory.allocBlockDirty (2 + e + 1)
  Memory.write (tableBase + mask) epBlk.base
  Memory.write epBlk.base e
  Memory.write (epBlk.base + 1) 0
  if e = 1 then
    let p ← Memory.read edgePair
    Memory.write (epBlk.base + 2) p
    Memory.write (epBlk.base + 3) 1
  else
    Memory.write (epBlk.base + 2) 0

/-- Word-RAM safety precondition for `dtWriteTrivialEntry`. -/
def dtWriteTrivialEntrySafe (w : ℕ) (x : ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  let (tableBase, mask, e, edgePair) := x
  let sz := 2 + e + 1
  Fits w 2 ∧ e ≤ 1 ∧ Fits w (s.frontier + sz) ∧
  tableBase + mask < s.frontier + sz ∧ s.frontier + 1 < s.frontier + sz ∧
  (e = 1 → edgePair < s.frontier + sz)

/-- Uniform `Realizes .exact` certificate for `dtWriteTrivialEntry` with `work = 0`. -/
theorem realizes_dtWriteTrivialEntry : Realizes .exact
    dtWriteTrivialEntry WordEncoding.encode WordEncoding.encode
    dtWriteTrivialEntrySafe (fun _ _ => 0) := by
  unfold dtWriteTrivialEntry
  realize [realizes_allocBlockDirty]
  all_goals
    try simp only [Memory.clientResult_allocBlockDirty] at *
    obtain ⟨h2, he1, hfr, htb, hep1, hed⟩ := h
    proj_nf at *
    fits

/-- Framed specification of `dtWriteTrivialEntry` establishing `DTMaskEntryValid` at depth `0`. -/
theorem dtWriteTrivialEntry_spec {w r0 tableBase mask e edgePair : ℕ}
    {s : Memory.State} (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (he_le : e ≤ 1) (he_eq : e = (maskEdgePairs r0 mask).length)
    (htb : tableBase + 2 ^ r0.choose 2 ≤ s.frontier) (hmask : mask < 2 ^ r0.choose 2)
    (hep : edgePair + e ≤ s.frontier)
    (hdisj : tableBase + 2 ^ r0.choose 2 ≤ edgePair ∨ edgePair + e ≤ tableBase)
    (hfit : Fits w (s.frontier + 4))
    (hpairs : ∀ j (hj : j < (maskEdgePairs r0 mask).length),
      s.mem (edgePair + j) =
        pairIdx (maskEdgePairs r0 mask)[j].1.val (maskEdgePairs r0 mask)[j].2.val) :
    let prog := dtWriteTrivialEntry (tableBase, mask, e, edgePair)
    let sz := 2 + e + 1
    let S : Set ℕ := {tableBase + mask} ∪ Set.Ico s.frontier (s.frontier + sz)
    dtWriteTrivialEntrySafe w (tableBase, mask, e, edgePair) s ∧
    Memory.FramedTriple w s prog 8 S fun _ s' =>
      s'.frontier = s.frontier + sz ∧ Memory.WellFormed w s' ∧
      s'.mem (tableBase + mask) = s.frontier ∧ DTMaskEntryValid r0 tableBase mask 0 s' := by
  let ep := s.frontier
  have hfit_sz : Fits w (s.frontier + (2 + e + 1)) := by fits
  let S : Set ℕ := {tableBase + mask} ∪ Set.Ico ep (ep + (2 + e + 1))
  have htri_raw : Memory.FramedTriple w s (dtWriteTrivialEntry (tableBase, mask, e, edgePair)) 7 S
      fun _ s' => s'.frontier = s.frontier + (2 + e + 1) ∧ s'.mem (tableBase + mask) = ep ∧
        s'.mem ep = e ∧ s'.mem (ep + 1) = 0 ∧
        (e = 1 → s'.mem (ep + 2) = s.mem edgePair ∧ s'.mem (ep + 3) = 1) ∧
        (e = 0 → s'.mem (ep + 2) = 0) := by
    dsimp only [dtWriteTrivialEntry]
    framed_walk
    · rcases hdisj with h | h <;> (update_simp; exact hwf.mem_fits _)
    · refine ⟨rfl, by update_simp, by update_simp, by update_simp, fun _ => ?_, fun h0 => by omega⟩
      rcases hdisj with h | h <;> (update_simp; exact ⟨rfl, rfl⟩)
    · refine ⟨rfl, by update_simp, by update_simp, by update_simp,
        fun h1 => absurd h1 ‹_›, fun _ => by update_simp⟩
  refine ⟨⟨h2, he_le, hfit_sz, by omega, by omega,
      fun _ => by omega⟩, ((htri_raw.wellFormed hwf).mono (by omega) ?_)⟩
  rintro _ s' ⟨⟨hfr, hptr, hep_m, hd_m, h1m, h0m⟩, hwf'⟩
  refine ⟨hfr, hwf', hptr, ?_⟩
  dsimp only [DTMaskEntryValid]
  rw [hptr, hep_m, hd_m]
  refine ⟨he_eq ▸ rfl, rfl, fun j hj => ?_, ?_, by rw [hfr]; omega⟩
  · by_cases he1 : e = 1
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [Nat.add_zero, (h1m he1).1]
      exact hpairs 0 hj
    · omega
  · by_cases he1 : e = 1
    · let i0 : Fin (maskEdgePairs r0 mask).length := ⟨0, by omega⟩
      refine ⟨.leaf {i0}, MSFTree.isComplete_leaf, (MSFDT.correct_iff _ _).mpr fun p => ?_,
        holdsCompleteTree_leaf.mpr ⟨le_rfl, by decide, ?_⟩⟩
      · dsimp only [MSFTree.eval]
        ext x
        have hx0 : x = i0 := Fin.ext (by omega)
        subst hx0
        simp only [Finset.mem_singleton, true_iff]
        rw [Cslib.Multigraph.mem_msf_iff p (Quot.out_eq (endsOfMask r0 mask i0)).symm]
        refine ⟨Finset.mem_univ _, fun hc => ?_⟩
        have hflt : {f | f ∈ (Finset.univ : Finset (Fin (maskEdgePairs r0 mask).length)) ∧
            p f < p i0} = ∅ := by
          ext f
          simp only [Finset.mem_univ, true_and, Set.mem_empty_iff_false, iff_false]
          exact not_lt.mpr (Fin.le_of_eq (Fin.ext (by omega)))
        rw [hflt, Cslib.Multigraph.joins_empty_iff] at hc
        have hns := ((isSimple_iff _).mp (endsOfMask_isSimple r0 mask)).1 i0
        rw [← Quot.out_eq (endsOfMask r0 mask i0), Sym2.mk_isDiag_iff] at hns
        exact hns hc
      · rw [show ep + 2 + (maskEdgePairs r0 mask).length + 2 * (2 ^ 0 - 1) + (1 - 2 ^ 0) =
          ep + 3 by omega, (h1m he1).2]
        simp [maskOfFinset, i0]
    · exact dtMaskEntryValid_empty_leaf (by omega) (h0m (by omega))

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
