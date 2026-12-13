/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive ROM Soundness and Knowledge Soundness for Unpadded Heap-BCS

Proves explicit non-asymptotic adaptive two-channel random-oracle soundness and straight-line
(zero-rewinding) round-by-round knowledge soundness for the unpadded `2 * n` binary-heap BCS
transform (`CslibFrontier.Crypto.Protocols.BCS.HeapMerkle.Proto`) over arbitrary per-round leaf
counts `sizes : Fin r → ℕ` (with no `n = 2 ^ d` power-of-two requirement).

Directly tracking the two-channel trace invariant (`TraceCollisionFree`, RBR non-escape per
Fiat–Shamir query, and snapshot root stability) yields the concrete bound
`(t_FS + r) * ε_rbr + Q_MT * ((3 * Q_MT + r * (t_FS + r)) * (1 / 2 ^ σ))` (without an extra
`(t_FS + r) ^ 2 / |Chal|` out-of-order state-restoration penalty). The knowledge-soundness bound
uses the deterministic-extraction predicate `IOPDeterministicRoundByRoundKnowledgeSoundness`
(matching `CslibFrontier.Crypto.Protocols.BCS.ROM.KnowledgeSoundness`, strictly stronger than
[ChiesaYogev2024], Definition 31.1.6).

## Main definitions

* `heapBcsExtractWitness`, `heapBcsExtractTranscript`: straight-line witness and prefix-transcript
  extractors from the Merkle trace.
* `heapBcsSoundnessProg`, `heapBcsSoundnessGame`: adaptive two-channel ROM soundness program and
  experiment.
* `heapBcsExecROM`, `heapBcsKnowledgeSoundnessGame`: combined execution and straight-line ROM
  knowledge-soundness experiment (extracting from the prover's Merkle trace before verification).

## Main results

* `heapBcsSoundnessGame_eq_run_bcsMemoize`: equivalence with `bcsMemoize σ`.
* `heapBcs_rom_soundness_bound`, `heapBcs_rom_soundness_bound_of_prover_verifier`: adaptive ROM
  soundness bounds under combined or separate prover/verifier Merkle budgets.
* `heapBcs_rom_knowledgeSoundness_bound`,
  `heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier`: adaptive straight-line ROM knowledge
  soundness bounds under deterministic round-by-round extraction.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
  (unpadded heap-Merkle extension; locator not verified).
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapters 25, 26, and 31 (compare Theorem 25.2.1, Theorem 26.1.1, and Definition 31.1.6;
  unpadded heap extension locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.BCS.HeapMerkle

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.BCS Cslib.Probability Cslib.OracleComp
open Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Straight-line trace extractors and two-channel ROM games -/

section ROMGames

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- Straight-line witness extractor applying `iopExtract` to the prover's heap-extracted oracles. -/
@[expose] def heapBcsExtractWitness (sizes : Fin r → ℕ)
    (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit) (decSym : List Bool → Sym)
    (defaultSym : Sym) (trMT : List (List Bool × List Bool)) (x : Stmt)
    (roots : Fin r → List Bool) : Wit :=
  iopExtract x (heapBcsExtractOracles sizes decSym defaultSym trMT d roots)

/-- Prefix IOP transcript extracted from a Merkle trace `trMT`, root list `rts`, and challenge list
`chals`, using round-`i` heap size `sizes ⟨i, _⟩` (defaulting to `1` for `i ≥ r`). -/
@[expose] def heapBcsExtractTranscript (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    (rts : List (List Bool)) (chals : List Chal) : List (OracleTable d Sym × Chal) :=
  (rts.zip chals).mapIdx fun i (rt, c) =>
    (heapBcsExtractTable decSym defaultSym trMT d (if hi : i < r then sizes ⟨i, hi⟩ else 1) rt, c)

open Classical in
/-- Two-channel ROM soundness program for `heapBcsVerifyROM`. -/
@[expose] noncomputable def heapBcsSoundnessProg (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (sizes : Fin r → ℕ) (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) Bool := do
  let (x, prf) ← P
  let ok ← heapBcsVerifyROM iop sizes encSym x prf
  return decide (x ∉ lang) && ok

/-- Adaptive two-channel ROM soundness game for `heapBcsVerifyROM`. -/
@[expose] noncomputable def heapBcsSoundnessGame [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  (OracleComp.runWith (RandomOracle.answer (bcsOracleDist Stmt Chal σ))
    (heapBcsSoundnessProg iop sizes encSym lang P) (fun _ => none)).map Prod.fst

/-- `heapBcsSoundnessGame` equals the output marginal of `bcsMemoize σ` from `([], [])`. -/
theorem heapBcsSoundnessGame_eq_run_bcsMemoize [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool) (lang : Set Stmt)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) :
    heapBcsSoundnessGame iop sizes encSym lang P σ =
      ((OracleComp.interpret (bcsMemoize σ)
        (heapBcsSoundnessProg iop sizes encSym lang P)).run ([], [])).map Prod.fst := by
  rw [heapBcsSoundnessGame, show bcsOracleDist Stmt Chal σ =
      sumHandler (spec₁ := MerkleHashSpec) (spec₂ := BCSFSSpec Stmt Chal)
        (fun _ => BitString.uniformList σ) (fun _ => PMF.uniformOfFintype Chal) from
    funext fun | .inl _ => rfl | .inr _ => rfl]
  exact (RandomOracle.map_fst_run_interpret_memoizeSum_nil _ _ _).symm

/-- Combined prover-and-verifier ROM execution returning `((x, prf), ok)`. -/
@[expose] def heapBcsExecROM (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (encSym : Sym → List Bool)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) :
    OracleComp (BCSROMSpec Stmt Chal) ((Stmt × BCSProof r Sym) × Bool) := do
  let (x, prf) ← P
  let ok ← heapBcsVerifyROM iop sizes encSym x prf
  return ((x, prf), ok)

open Classical in
/-- Straight-line ROM knowledge-soundness game: extracts `w` from the prover's own Merkle trace
`trP` before running `heapBcsVerifyROM`, and returns `true` iff `ok = true ∧ ¬ rel x w`. -/
@[expose] noncomputable def heapBcsKnowledgeSoundnessGame [BEq Stmt] [BEq Chal]
    [Fintype Chal] [Nonempty Chal] (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ)
    (rel : Stmt → Wit → Prop) (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym) (defaultSym : Sym)
    (P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)) (σ : ℕ) : PMF Bool :=
  StateT.run' (s := (([], []) : BCSTraceState Stmt Chal)) do
    let (x, prf) ← OracleComp.interpret (bcsMemoize σ) P
    let (trP, _) ← get
    let w := heapBcsExtractWitness sizes iopExtract decSym defaultSym trP x prf.roots
    let ok ← OracleComp.interpret (bcsMemoize σ) (heapBcsVerifyROM iop sizes encSym x prf)
    return ok && decide (¬ rel x w)

end ROMGames

/-! ### 2. Direct two-channel trace invariant and union bound -/

section TraceInvariant

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

private theorem heapBcsExtractTable_cons_of_ne (decSym : List Bool → Sym) (defaultSym : Sym)
    (trMT : List (List Bool × List Bool)) (q : List Bool) {ans rt : List Bool} (d n : ℕ)
    (hrt : ans ≠ rt) (hch : ∀ p ∈ trMT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    heapBcsExtractTable decSym defaultSym ((q, ans) :: trMT) d n rt =
      heapBcsExtractTable decSym defaultSym trMT d n rt := by
  funext idx
  simp only [heapBcsExtractTable, heapExtractLeafFromTrace,
    extractLeafFromTrace_cons_of_ne trMT q (heapDepth n idx.val) (heapPos n idx.val) hrt hch]

private theorem heapBcsExtractTranscript_cons_of_ne (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool)) (q : List Bool)
    {ans : List Bool} {rts : List (List Bool)} (chals : List Chal)
    (hrts : ∀ rt ∈ rts, ans ≠ rt)
    (hch : ∀ p ∈ trMT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    heapBcsExtractTranscript sizes decSym defaultSym d ((q, ans) :: trMT) rts chals =
      heapBcsExtractTranscript sizes decSym defaultSym d trMT rts chals := by
  refine List.ext_getElem (by simp only [heapBcsExtractTranscript, List.length_mapIdx])
    fun i hi₁ _ => ?_
  simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip]
  have hmem : rts[i]'(by
      simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_zip] at hi₁
      omega) ∈ rts := List.getElem_mem _
  rw [heapBcsExtractTable_cons_of_ne decSym defaultSym trMT q d _ (hrts _ hmem) hch]

private theorem heapBcsExtractTranscript_append_singleton (sizes : Fin r → ℕ)
    (decSym : List Bool → Sym) (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    {rts : List (List Bool)} {chals : List Chal} (hlen : rts.length = chals.length)
    (hlt : rts.length < r) (rt : List Bool) (c : Chal) :
    heapBcsExtractTranscript sizes decSym defaultSym d trMT (rts ++ [rt]) (chals ++ [c]) =
      heapBcsExtractTranscript sizes decSym defaultSym d trMT rts chals ++
        [(heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length, hlt⟩) rt, c)] := by
  have hzlen : (rts.zip chals).length = rts.length := by
    rw [List.length_zip, ← hlen, Nat.min_self]
  refine List.ext_getElem ?_ fun i hi₁ _ => ?_
  · simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_append, List.length_zip,
      List.length_singleton, ← hlen, Nat.min_self]
  · simp only [heapBcsExtractTranscript, List.length_mapIdx, List.length_zip, List.length_append,
      List.length_singleton, ← hlen, Nat.min_self] at hi₁
    by_cases hi : i < rts.length
    · simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip,
        List.getElem_append_left hi, List.getElem_append_left (hlen ▸ hi)]
      rw [List.getElem_append_left (by rw [List.length_mapIdx, hzlen]; exact hi)]
      simp only [List.getElem_mapIdx, List.getElem_zip]
    · obtain rfl : i = rts.length := by omega
      simp only [heapBcsExtractTranscript, List.getElem_mapIdx, List.getElem_zip, hlt, ↓reduceDIte]
      rw [List.getElem_append_right (le_refl rts.length), List.getElem_append_right hlen.ge,
        List.getElem_append_right (by rw [List.length_mapIdx, hzlen])]
      simp only [List.getElem_singleton]

private theorem heapBcsExtractTranscript_ofFn (sizes : Fin r → ℕ) (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (trMT : List (List Bool × List Bool))
    (roots : Fin r → List Bool) (chals : Fin r → Chal) :
    heapBcsExtractTranscript sizes decSym defaultSym d trMT (List.ofFn roots) (List.ofFn chals) =
      List.ofFn fun j : Fin r =>
        (heapBcsExtractOracles sizes decSym defaultSym trMT d roots j, chals j) := by
  refine List.ext_getElem (by simp only [heapBcsExtractTranscript, List.length_mapIdx,
      List.length_zip, List.length_ofFn, Nat.min_self]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp only [heapBcsExtractTranscript, heapBcsExtractOracles, List.getElem_mapIdx,
    List.getElem_zip, List.getElem_ofFn, hi, ↓reduceDIte]

/-- Single-entry RBR non-escape condition on a recorded Fiat–Shamir pair `(q, c)`. -/
private def heapFSEntryGood (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (trMT : List (List Bool × List Bool)) (e : BCSFSQuery Stmt Chal × Chal) : Prop :=
  match e with
  | ((x, rts, prev), c) =>
    ∀ (h1 : 0 < rts.length) (h2 : rts.length ≤ r), prev.length + 1 = rts.length → guard x →
      let pref := heapBcsExtractTranscript sizes decSym defaultSym d trMT rts.dropLast prev
      let π := heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length - 1, by omega⟩)
        (rts.getLast (List.ne_nil_of_length_pos h1))
      doomed x pref → goodStep x pref π c

/-- Two-channel trace invariant with root-extraction stability relative to snapshot `snap`. -/
private def heapGoodState (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop)
    (snap st : BCSTraceState Stmt Chal) : Prop :=
  TraceCollisionFree st.1 ∧
    (∀ e ∈ st.2, heapFSEntryGood sizes decSym defaultSym guard doomed goodStep st.1 e) ∧
    (∀ e ∈ snap.2, e ∈ st.2) ∧
    (∀ rt ∈ snap.2.flatMap (fun ((_, rts, _), _) => rts.take r), ∀ n idx,
      heapExtractLeafFromTrace st.1 n rt idx = heapExtractLeafFromTrace snap.1 n rt idx)

/-- Empty trace state satisfies `heapGoodState` against itself. -/
private theorem heapGoodState_nil (sizes : Fin r → ℕ) (decSym : List Bool → Sym) (defaultSym : Sym)
    (guard : Stmt → Prop) (doomed : Stmt → List (OracleTable d Sym × Chal) → Prop)
    (goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop) :
    heapGoodState sizes decSym defaultSym guard doomed goodStep ([], []) ([], []) :=
  ⟨traceCollisionFree_nil, (fun _ h => by cases h), (fun _ h => h), (fun _ _ _ _ => rfl)⟩

/-- Prepending a fresh MT answer outside `bcsForbiddenDigests` preserves `heapGoodState`. -/
private theorem heapGoodState_cons_mt {sizes : Fin r → ℕ} {decSym : List Bool → Sym}
    {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {snap : BCSTraceState Stmt Chal} {trMT : List (List Bool × List Bool)}
    {trFS : List (BCSFSQuery Stmt Chal × Chal)} (q : List Bool) {ans : List Bool}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap (trMT, trFS))
    (hnot : ans ∉ bcsForbiddenDigests r (trMT, trFS)) :
    heapGoodState sizes decSym defaultSym guard doomed goodStep snap ((q, ans) :: trMT, trFS) := by
  rcases hg with ⟨hfree, hfs, hsub, hstab⟩
  obtain ⟨hnoOut, hnoCh, hnoRt⟩ := mem_bcsForbiddenDigests_not_elim hnot
  refine ⟨traceCollisionFree_cons_iff.mpr ⟨hfree, fun p hp heq => absurd heq (hnoOut p hp)⟩,
    fun e he => ?_, hsub, fun rt hrt n idx => ?_⟩
  · rcases e with ⟨⟨x, rts, prev⟩, c⟩
    intro h1 h2 hpl hgx
    have hneRt : ∀ u ∈ rts, ans ≠ u := fun u hu heq => hnoRt (List.mem_flatMap.mpr
      ⟨((x, rts, prev), c), he, by dsimp only; rwa [List.take_of_length_le h2, heq]⟩)
    dsimp only
    rw [heapBcsExtractTranscript_cons_of_ne sizes decSym defaultSym d trMT q prev
        (fun u hu => hneRt u (List.dropLast_subset _ hu)) hnoCh,
      heapBcsExtractTable_cons_of_ne decSym defaultSym trMT q d _
        (hneRt _ (List.getLast_mem _)) hnoCh]
    exact hfs _ he h1 h2 hpl hgx
  · obtain ⟨e, he, hrtE⟩ := List.mem_flatMap.mp hrt
    have hne : ans ≠ rt := fun heq => hnoRt (List.mem_flatMap.mpr ⟨e, hsub e he, heq ▸ hrtE⟩)
    rw [heapExtractLeafFromTrace,
      extractLeafFromTrace_cons_of_ne trMT q (heapDepth n idx) (heapPos n idx) hne hnoCh]
    exact hstab rt hrt n idx

/-- Under `heapFSEntryGood`, any `ValidFSChain` for a guarded statement stays `doomed`. -/
private theorem doomed_of_validFSChain {sizes : Fin r → ℕ} {decSym : List Bool → Sym}
    {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hstep : ∀ x pref π c, doomed x pref → goodStep x pref π c → doomed x (pref ++ [(π, c)]))
    {trMT : List (List Bool × List Bool)} {trFS : List (BCSFSQuery Stmt Chal × Chal)}
    (hfs : ∀ e ∈ trFS, heapFSEntryGood sizes decSym defaultSym guard doomed goodStep trMT e)
    {x : Stmt} (hgx : guard x) (hinit : doomed x [])
    {roots : Fin r → List Bool} {chals : Fin r → Chal}
    (hchain : ValidFSChain trFS x (List.ofFn roots) (List.ofFn chals)) :
    doomed x (List.ofFn fun j : Fin r =>
      (heapBcsExtractOracles sizes decSym defaultSym trMT d roots j, chals j)) := by
  have haux : ∀ (k : ℕ), k ≤ r → doomed x (heapBcsExtractTranscript sizes decSym defaultSym d trMT
      ((List.ofFn roots).take k) ((List.ofFn chals).take k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.take_zero, heapBcsExtractTranscript, List.zip_nil_left, List.mapIdx_nil]
      exact hinit
    | succ k ih =>
      intro hk
      have hkr : k < r := hk
      have hmem := hchain.2 k (by rwa [List.length_ofFn])
      have hrtT : (List.ofFn roots).take (k + 1) = (List.ofFn roots).take k ++ [roots ⟨k, hkr⟩] :=
        by rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.getElem_ofFn]
      have hchT : (List.ofFn chals).take (k + 1) = (List.ofFn chals).take k ++ [chals ⟨k, hkr⟩] :=
        by rw [List.take_succ_eq_append_getElem (by rwa [List.length_ofFn]), List.getElem_ofFn]
      have hlenR : ((List.ofFn roots).take k).length = k := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left hkr.le]
      have hlenC : ((List.ofFn chals).take k).length = k := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left hkr.le]
      have hlenR1 : ((List.ofFn roots).take (k + 1)).length = k + 1 := by
        rw [hrtT, List.length_append, hlenR, List.length_singleton]
      simp only [List.getElem_ofFn] at hmem
      have hgs := hfs _ hmem (by omega) (by omega) (by omega) hgx
      simp only [hrtT, List.dropLast_concat, List.getLast_concat, List.length_append, hlenR,
        List.length_singleton, Nat.add_sub_cancel] at hgs
      rw [hrtT, hchT, heapBcsExtractTranscript_append_singleton sizes decSym defaultSym d trMT
        (hlenR.trans hlenC.symm) (by omega)]
      simp only [hlenR]
      exact hstep x _ _ _ (ih hkr.le) (hgs (ih hkr.le))
  have hfull := haux r le_rfl
  rw [List.take_of_length_le (by rw [List.length_ofFn]),
    List.take_of_length_le (by rw [List.length_ofFn]), heapBcsExtractTranscript_ofFn] at hfull
  exact hfull

/-- Multi-step length bound for `memoize` under an `IsQueryBounded` budget. -/
private theorem length_le_of_mem_support_run_memoize {ι R α : Type} [BEq ι] (dist : ι → PMF R)
    {prog : OracleComp (fun _ : ι => R) α} {n : ℕ} (hn : IsQueryBounded prog n) :
    ∀ {tr tr' : List (ι × R)} {a : α},
      (a, tr') ∈ ((OracleComp.interpret (memoize dist) prog).run tr).support →
      tr'.length ≤ tr.length + n := by
  induction hn with
  | pure b n =>
    intro tr tr' a h
    supp_cases h [run_interpret_pure] with ⟨rfl, rfl⟩
    omega
  | liftBind q cont n _ ih =>
    intro tr tr' a h
    supp_cases h [run_interpret_bind, run_interpret_query] with ⟨⟨v, tr₁⟩, h₁, h₂⟩
    have hl₁ := RandomOracle.length_le_of_mem_support_memoize dist q tr h₁
    have hl₂ := ih v h₂
    dsimp only at hl₁ hl₂
    omega

/-- Single-step MT failure probability for `heapGoodState` under `bcsMemoize σ`. -/
private theorem bcsMemoize_inl_bad_le [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (σ M F : ℕ) (snap : BCSTraceState Stmt Chal) (q : List Bool)
    {trMT : List (List Bool × List Bool)} {trFS : List (BCSFSQuery Stmt Chal × Chal)}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap (trMT, trFS))
    (hm : trMT.length ≤ M) (hf : trFS.length ≤ F) :
    (bcsMemoize σ (.inl q) (trMT, trFS)).toOuterMeasure
      {y | ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap y.2} ≤
      ((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ) := by
  classical
  rw [bcsMemoize, RandomOracle.memoizeSum_inl, PMF.toOuterMeasure_map_apply]
  cases hlk : trMT.lookup q with
  | some v =>
    rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg, not_true_eq_false, ↓reduceIte, zero_le]
  | none =>
    rw [memoize_of_none _ _ _ hlk]
    change ((BitString.uniformList σ).map fun a => (a, (q, a) :: trMT)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    refine ((BitString.uniformList σ).toOuterMeasure.mono fun ans hans => ?_).trans
      ((toOuterMeasure_uniformList_mem_list_le σ (bcsForbiddenDigests r (trMT, trFS))).trans ?_)
    · by_contra hnot
      exact hans (heapGoodState_cons_mt q hg hnot)
    · gcongr
      exact_mod_cast (length_bcsForbiddenDigests_le r (trMT, trFS)).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 3 hm) (Nat.mul_le_mul_left r hf))

/-- Single-step FS failure probability for `heapGoodState` under `bcsMemoize σ`. -/
private theorem bcsMemoize_inr_bad_le [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym} {guard : Stmt → Prop}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x, guard x → ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    (σ : ℕ) (snap : BCSTraceState Stmt Chal) (q : BCSFSQuery Stmt Chal)
    {trMT : List (List Bool × List Bool)} {trFS : List (BCSFSQuery Stmt Chal × Chal)}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap (trMT, trFS)) :
    (bcsMemoize σ (.inr q) (trMT, trFS)).toOuterMeasure
      {y | ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap y.2} ≤ ε_rbr := by
  classical
  rw [bcsMemoize, RandomOracle.memoizeSum_inr, PMF.toOuterMeasure_map_apply]
  cases hlk : trFS.lookup q with
  | some c =>
    rw [memoize_of_some _ _ _ _ hlk, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hg, not_true_eq_false, ↓reduceIte, zero_le]
  | none =>
    rw [memoize_of_none _ _ _ hlk]
    change ((PMF.uniformOfFintype Chal).map fun c => (c, (q, c) :: trFS)).toOuterMeasure _ ≤ _
    rw [PMF.toOuterMeasure_map_apply]
    rcases q with ⟨x, rts, prev⟩
    rcases hg with ⟨hfree, hfs, hsub, hstab⟩
    have hsub' : ∀ c, ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap
        (trMT, ((x, rts, prev), c) :: trFS) →
        ¬ heapFSEntryGood sizes decSym defaultSym guard doomed goodStep trMT
          ((x, rts, prev), c) := fun c hbad hnew =>
      hbad ⟨hfree, fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hnew) (hfs e),
        fun e he => List.mem_cons_of_mem _ (hsub e he), hstab⟩
    by_cases hcond : 0 < rts.length ∧ rts.length ≤ r ∧ prev.length + 1 = rts.length ∧ guard x ∧
        doomed x (heapBcsExtractTranscript sizes decSym defaultSym d trMT rts.dropLast prev)
    · rcases hcond with ⟨h1, h2, hpl, hgx, hdm⟩
      let π := heapBcsExtractTable decSym defaultSym trMT d (sizes ⟨rts.length - 1, by omega⟩)
        (rts.getLast (List.ne_nil_of_length_pos h1))
      refine le_trans ((PMF.uniformOfFintype Chal).toOuterMeasure.mono ?_)
        (hesc x hgx _ π hdm)
      intro c hc hgs
      exact hsub' c hc fun _ _ _ _ _ => hgs
    · refine le_trans ((PMF.uniformOfFintype Chal).toOuterMeasure.mono (s₂ := ∅) ?_) ?_
      · intro c hc
        exact hsub' c hc fun h1 h2 hpl hgx hdm => (hcond ⟨h1, h2, hpl, hgx, hdm⟩).elim
      · have h0 : (PMF.uniformOfFintype Chal).toOuterMeasure ∅ = 0 :=
          (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr (Set.disjoint_empty _)
        exact le_trans (le_of_eq h0) zero_le

/-- Two-channel union bound on the probability that `prog` breaks `heapGoodState`. -/
private theorem toOuterMeasure_bcsMemoize_not_good_le [BEq Stmt] [BEq Chal] [Fintype Chal]
    [Nonempty Chal] {α : Type} {sizes : Fin r → ℕ} {decSym : List Bool → Sym} {defaultSym : Sym}
    {guard : Stmt → Prop} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x, guard x → ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    (σ M F : ℕ) (snap : BCSTraceState Stmt Chal)
    {prog : OracleComp (BCSROMSpec Stmt Chal) α} {m f : ℕ}
    (hMT : IsCostBounded bcsMTCost prog m) (hFS : IsCostBounded bcsFSCost prog f)
    {st : BCSTraceState Stmt Chal}
    (hg : heapGoodState sizes decSym defaultSym guard doomed goodStep snap st)
    (hm : st.1.length + m ≤ M) (hf : st.2.length + f ≤ F) :
    ((OracleComp.interpret (bcsMemoize σ) prog).run st).toOuterMeasure
      {y | ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap y.2} ≤
      (f : ℝ≥0∞) * ε_rbr +
        (m : ℝ≥0∞) * (((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  set pMT : ℝ≥0∞ := ((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)
  induction hMT generalizing st f with
  | pure a m =>
    classical
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, hg, not_true_eq_false, ↓reduceIte, zero_le]
  | liftBind q cont m _ ih =>
    obtain ⟨hleF, hcontF⟩ := IsCostBounded.liftBind_iff.mp hFS
    rcases st with ⟨trMT, trFS⟩
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind]
    cases q with
    | inl qMT =>
      simp only [bcsMTCost, bcsFSCost, Nat.sub_zero] at hm hcontF ⊢
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {y | ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap y.2} _
        ((f : ℝ≥0∞) * ε_rbr + (m : ℝ≥0∞) * pMT) ?_).trans ?_
      · rintro ⟨a, trMT', trFS'⟩ hmem hok
        simp only [Set.mem_ofPred_eq, not_not] at hok
        obtain ⟨tr₁', hmem', heq⟩ := RandomOracle.mem_support_memoizeSum_inl.mp hmem
        cases heq
        have hl := RandomOracle.length_le_of_mem_support_memoize _ qMT trMT hmem'
        exact ih a (hcontF a) hok (by dsimp only at hl hm ⊢; omega) hf
      · refine (add_le_add (bcsMemoize_inl_bad_le σ M F snap qMT hg
          (by omega) (by dsimp only at hf; omega)) le_rfl).trans_eq ?_
        simp only [Nat.cast_add, Nat.cast_one, pMT]
        ring
    | inr qFS =>
      simp only [bcsMTCost, bcsFSCost, Nat.add_zero] at hm hleF hcontF ⊢
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {y | ¬ heapGoodState sizes decSym defaultSym guard doomed goodStep snap y.2} _
        (((f - 1 : ℕ) : ℝ≥0∞) * ε_rbr + (m : ℝ≥0∞) * pMT) ?_).trans ?_
      · rintro ⟨a, trMT', trFS'⟩ hmem hok
        simp only [Set.mem_ofPred_eq, not_not] at hok
        obtain ⟨tr₂', hmem', heq⟩ := RandomOracle.mem_support_memoizeSum_inr.mp hmem
        cases heq
        have hl := RandomOracle.length_le_of_mem_support_memoize _ qFS trFS hmem'
        exact ih a (hcontF a) hok hm (by dsimp only at hl hf ⊢; omega)
      · refine (add_le_add (bcsMemoize_inr_bad_le hesc σ snap qFS hg) le_rfl).trans_eq ?_
        rw [show (f : ℝ≥0∞) = 1 + ((f - 1 : ℕ) : ℝ≥0∞) by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hleF]]
        ring

end TraceInvariant

/-! ### 3. Adaptive ROM soundness and straight-line RBR knowledge soundness -/

section ROMBounds

variable {r d : ℕ} {Stmt Wit Sym Chal : Type}

/-- **Adaptive two-channel ROM soundness** of `heapBcsVerifyROM` for arbitrary per-round heap sizes
`sizes : Fin r → ℕ` (no power-of-two requirement). -/
theorem heapBcs_rom_soundness_bound [DecidableEq Stmt] [DecidableEq Chal] [Fintype Chal]
    [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {lang : Set Stmt} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (heapBcsSoundnessProg iop sizes encSym lang P) Q_MT) :
    heapBcsSoundnessGame iop sizes encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hFS_tot :
      IsCostBounded bcsFSCost (heapBcsSoundnessProg iop sizes encSym lang P) (t_FS + r) :=
    hFS.bind fun (x, prf) =>
      (isCostBounded_bcsFSCost_heapBcsVerifyROM iop sizes encSym x prf).bind fun _ => .pure _ 0
  rw [heapBcsSoundnessGame_eq_run_bcsMemoize, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure_mono _ fun y hy => ?_).trans
    (toOuterMeasure_bcsMemoize_not_good_le hescape σ Q_MT (t_FS + r) ([], [])
      hMT hFS_tot (heapGoodState_nil sizes decSym defaultSym _ _ _)
      (by simp only [List.length_nil, Nat.zero_add, le_refl])
      (by simp only [List.length_nil, Nat.zero_add, le_refl]))
  rcases y with ⟨b, trMT, trFS⟩
  rcases hy with ⟨hb, hsupp⟩
  rintro ⟨hfree, hfs, -, -⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hb
  subst hb
  supp_cases hsupp [heapBcsSoundnessProg, run_interpret_bind, run_interpret_pure] with
    ⟨⟨⟨x, prf⟩, st₁⟩, -, ⟨ok, st₂⟩, hver, hret, rfl⟩
  have hret' := hret.symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hret'
  rcases hret' with ⟨hx, rfl⟩
  obtain ⟨chals, hchain, hiop⟩ :=
    exists_validFSChain_and_iopVerify_of_mem_support_heapBcsVerifyROM iop sizes hdec
      defaultSym σ x prf hver hfree
  have hdm := doomed_of_validFSChain hrbr.step_doomed hfs hx (hrbr.init_doomed x hx) hchain
  exact Bool.false_ne_true ((hrbr.reject_of_doomed x _ chals hdm).symm.trans hiop)

/-- Separate prover/verifier Merkle-budget form of `heapBcs_rom_soundness_bound`. -/
theorem heapBcs_rom_soundness_bound_of_prover_verifier [DecidableEq Stmt] [DecidableEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {lang : Set Stmt} {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hrbr : IOPRoundByRoundSoundness iop lang doomed goodStep) {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x ∉ lang, ∀ pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) q_V) :
    heapBcsSoundnessGame iop sizes encSym lang P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  heapBcs_rom_soundness_bound sizes hrbr hescape hdec defaultSym σ hFS
    (hMT.bind_on_support fun (x, prf) hm => (hV x prf hm).bind fun _ => .pure _ 0)

/-- Left inversion of `IsCostBounded` on a monadic `bind`. -/
private theorem isCostBounded_of_bind_left {ι : Type} {spec : OracleSpec ι} {α β : Type}
    {cost : ι → ℕ} {p : OracleComp spec α} {k : α → OracleComp spec β} {m : ℕ}
    (h : IsCostBounded cost (p >>= k) m) : IsCostBounded cost p m := by
  induction p generalizing m with
  | pure a => exact .pure a m
  | liftBind q cont ih =>
    obtain ⟨hle, hc⟩ := IsCostBounded.liftBind_iff.mp h
    exact IsCostBounded.liftBind_iff.mpr ⟨hle, fun a => ih a (hc a)⟩

/-- Right inversion of `IsCostBounded` for any outcome in the support of a stateful run of `p`. -/
private theorem isCostBounded_of_bind_run_support {ι S : Type} {spec : OracleSpec ι} {α β : Type}
    {cost : ι → ℕ} {handler : (q : ι) → StateT S PMF (spec q)}
    {p : OracleComp spec α} {k : α → OracleComp spec β} {m : ℕ}
    (h : IsCostBounded cost (p >>= k) m) {s s' : S} {a : α}
    (hmem : (a, s') ∈ ((OracleComp.interpret handler p).run s).support) :
    IsCostBounded cost (k a) m := by
  induction p using OracleComp.induction generalizing m s with
  | pure b =>
    supp_cases hmem [run_interpret_pure] with ⟨rfl, rfl⟩
    exact h
  | query_bind q cont ih =>
    obtain ⟨-, hc⟩ := IsCostBounded.liftBind_iff.mp h
    supp_cases hmem [PFunctor.FreeM.bind_eq_bind, run_interpret_bind, run_interpret_query] with
      ⟨⟨v, s₁⟩, -, hrest⟩
    exact (ih v (hc v) hrest).mono (Nat.sub_le _ _)

/-- Verifier-phase failure bound for straight-line knowledge soundness from a good prover state. -/
private theorem ks_verify_phase_le [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {sizes : Fin r → ℕ}
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ M F m : ℕ)
    (x : Stmt) (prf : BCSProof r Sym) {trP : List (List Bool × List Bool)}
    {trFS₁ : List (BCSFSQuery Stmt Chal × Chal)}
    (hVMT : IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) m)
    (hg : heapGoodState sizes decSym defaultSym (fun _ => True) doomed goodStep ([], [])
      (trP, trFS₁)) (hm : trP.length + m ≤ M) (hf : trFS₁.length + r ≤ F) :
    ((OracleComp.interpret (bcsMemoize σ) (heapBcsVerifyROM iop sizes encSym x prf)).run
      (trP, trFS₁)).toOuterMeasure {y | y.1 = true ∧
        ¬ rel x (heapBcsExtractWitness sizes iopExtract decSym defaultSym trP x prf.roots)} ≤
      (r : ℝ≥0∞) * ε_rbr +
        (m : ℝ≥0∞) * (((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  set pMT : ℝ≥0∞ := ((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)
  unfold heapBcsVerifyROM at hVMT ⊢
  simp only [run_interpret_bind, Probability.PMF.monad_bind_eq_bind]
  refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
    {y | ¬ heapGoodState sizes decSym defaultSym (fun _ => True) doomed goodStep ([], []) y.2} _
    ((m : ℝ≥0∞) * pMT) ?_).trans ?_
  · rintro ⟨chals', trP', trFS₂'⟩ hchMem hchGood
    have hopenMT := isCostBounded_of_bind_run_support hVMT hchMem
    supp_cases hchMem [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftRight] with
      ⟨⟨chals, trFS₂⟩, hfsRun, rfl, rfl, rfl⟩
    have hchain := validFSChain_of_mem_support_bcsChallengesProg x prf.roots hfsRun
    have hfsLen := length_le_of_mem_support_run_memoize _
      (isQueryBounded_bcsChallengesProg x prf.roots) hfsRun
    rcases not_not.mp hchGood with ⟨hfree₂, hfs₂, -, -⟩
    refine (PMF.toOuterMeasure_mono _ fun y hy => ?_).trans
      ((toOuterMeasure_bcsMemoize_not_good_le (fun x _ => hesc x) σ M F (trP, trFS₂) hopenMT
        (IsCostBounded.liftLeft_of_cost_inl_eq_zero (fun _ => rfl) _)
        ⟨hfree₂, hfs₂, fun _ h => h, fun _ _ _ _ => rfl⟩ hm (by dsimp only; omega)).trans_eq (by
          simp only [Nat.cast_zero, zero_mul, zero_add]
          rfl))
    rcases y with ⟨ok, trMT₃', trFS₃'⟩
    rcases hy with ⟨⟨rfl, hnrel⟩, hs⟩
    rintro ⟨hfree, hfs, -, hstab⟩
    supp_cases hs [bcsMemoize, RandomOracle.run_interpret_memoizeSum_liftLeft] with
      ⟨⟨_, trMT₃⟩, hmtRun, rfl, rfl, rfl⟩
    have hiop := iopVerify_of_mem_support_heapBcsVerifyOpeningsProg iop sizes hdec defaultSym σ
      x prf chals hmtRun hfree
    have hdm := doomed_of_validFSChain hks.step_doomed hfs trivial (hks.init_doomed x) hchain
    have horac : heapBcsExtractOracles sizes decSym defaultSym trMT₃ d prf.roots =
        heapBcsExtractOracles sizes decSym defaultSym trP d prf.roots := funext fun j =>
      funext fun idx => by
        simp only [heapBcsExtractOracles, heapBcsExtractTable,
          hstab (prf.roots j) (mem_flatMap_take_of_validFSChain hchain j)]
    exact hnrel (by
      rw [heapBcsExtractWitness, ← horac]
      exact hks.extract_of_doomed x _ _ hdm hiop)
  · refine add_le_add ((toOuterMeasure_bcsMemoize_not_good_le (fun x _ => hesc x) σ M F
      ([], []) (IsCostBounded.liftRight_of_cost_inr_eq_zero (fun _ => rfl) _)
      ((isQueryBounded_bcsChallengesProg x prf.roots).liftRight fun _ => le_rfl)
      hg (by dsimp only; omega) hf).trans_eq ?_) le_rfl
    simp only [Nat.cast_zero, zero_mul, add_zero]

open Classical in
/-- Post-prover continuation of `heapBcsKnowledgeSoundnessGame`. -/
private noncomputable def ksCont [BEq Stmt] [BEq Chal] [Fintype Chal] [Nonempty Chal]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (sizes : Fin r → ℕ) (rel : Stmt → Wit → Prop)
    (iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit) (encSym : Sym → List Bool)
    (decSym : List Bool → Sym) (defaultSym : Sym) (σ : ℕ) :
    (Stmt × BCSProof r Sym) × BCSTraceState Stmt Chal → PMF Bool
  | ((x, prf), (trP, trFS)) =>
    ((OracleComp.interpret (bcsMemoize σ)
      (heapBcsVerifyROM iop sizes encSym x prf)).run (trP, trFS)).map fun y =>
        y.1 && decide (¬ rel x
          (heapBcsExtractWitness sizes iopExtract decSym defaultSym trP x prf.roots))

/-- Prover-phase induction bounding `ksCont` under combined Merkle budget `m` and FS budget `f`. -/
private theorem ks_prover_phase_le [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} {sizes : Fin r → ℕ}
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hesc : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ M F : ℕ)
    {Q : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {f m : ℕ}
    (hfQ : IsCostBounded bcsFSCost Q f)
    (hmQ : IsCostBounded bcsMTCost (heapBcsExecROM iop sizes encSym Q) m)
    {st : BCSTraceState Stmt Chal}
    (hg : heapGoodState sizes decSym defaultSym (fun _ => True) doomed goodStep ([], []) st)
    (hm : st.1.length + m ≤ M) (hf : st.2.length + (f + r) ≤ F) :
    (((OracleComp.interpret (bcsMemoize σ) Q).run st).bind
      (ksCont iop sizes rel iopExtract encSym decSym defaultSym σ)).toOuterMeasure {true} ≤
      ((f + r : ℕ) : ℝ≥0∞) * ε_rbr +
        (m : ℝ≥0∞) * (((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  set pMT : ℝ≥0∞ := ((3 * M + r * F : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)
  induction hfQ generalizing m st with
  | pure xp f =>
    rcases xp, st with ⟨⟨x, prf⟩, ⟨trP, trFS₁⟩⟩
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure, PMF.pure_bind, ksCont,
      PMF.toOuterMeasure_map_apply, Set.preimage, Set.mem_singleton_iff, Bool.and_eq_true,
      decide_eq_true_eq]
    refine (ks_verify_phase_le hks hesc hdec defaultSym σ M F m x prf
      (isCostBounded_of_bind_left hmQ) hg hm (by dsimp only at hf; omega)).trans ?_
    gcongr
    exact_mod_cast Nat.le_add_left r f
  | liftBind q cont f _ ih =>
    rcases st with ⟨trMT, trFS⟩
    obtain ⟨hleM, hcontM⟩ := IsCostBounded.liftBind_iff.mp hmQ
    simp only [interp_norm, Probability.PMF.monad_bind_eq_bind, PMF.bind_bind]
    cases q with
    | inl qMT =>
      simp only [bcsMTCost, bcsFSCost, Nat.add_zero] at hleM hcontM hf ⊢
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {y | ¬ heapGoodState sizes decSym defaultSym (fun _ => True) doomed goodStep ([], []) y.2}
        _ (((f + r : ℕ) : ℝ≥0∞) * ε_rbr + ((m - 1 : ℕ) : ℝ≥0∞) * pMT) ?_).trans ?_
      · rintro ⟨a, trMT', trFS'⟩ hmem hok
        obtain ⟨tr₁', hmem', heq⟩ := RandomOracle.mem_support_memoizeSum_inl.mp hmem
        cases heq
        have hl := RandomOracle.length_le_of_mem_support_memoize _ qMT trMT hmem'
        exact ih a (hcontM a) (not_not.mp hok) (by dsimp only at hl hm ⊢; omega) hf
      · refine (add_le_add (bcsMemoize_inl_bad_le σ M F ([], []) qMT hg
          (by dsimp only at hm; omega) (by omega)) le_rfl).trans_eq ?_
        rw [show (m : ℝ≥0∞) = 1 + ((m - 1 : ℕ) : ℝ≥0∞) by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hleM]]
        ring
    | inr qFS =>
      simp only [bcsMTCost, bcsFSCost, Nat.sub_zero] at hcontM hf ⊢
      refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
        {y | ¬ heapGoodState sizes decSym defaultSym (fun _ => True) doomed goodStep ([], []) y.2}
        _ (((f + r : ℕ) : ℝ≥0∞) * ε_rbr + (m : ℝ≥0∞) * pMT) ?_).trans ?_
      · rintro ⟨a, trMT', trFS'⟩ hmem hok
        obtain ⟨tr₂', hmem', heq⟩ := RandomOracle.mem_support_memoizeSum_inr.mp hmem
        cases heq
        have hl := RandomOracle.length_le_of_mem_support_memoize _ qFS trFS hmem'
        exact ih a (hcontM a) (not_not.mp hok) hm (by dsimp only at hl hf ⊢; omega)
      · refine (add_le_add (bcsMemoize_inr_bad_le (fun x _ => hesc x) σ ([], []) qFS hg)
          le_rfl).trans_eq ?_
        simp only [Nat.cast_add, Nat.cast_one]
        ring

/-- **Adaptive straight-line ROM knowledge soundness** of `heapBcsVerifyROM` for arbitrary
per-round heap sizes `sizes : Fin r → ℕ` (extracts from `trP` before the verifier runs;
deterministic-extraction specialization via `IOPDeterministicRoundByRoundKnowledgeSoundness`). -/
theorem heapBcs_rom_knowledgeSoundness_bound [BEq Stmt] [LawfulBEq Stmt] [BEq Chal] [LawfulBEq Chal]
    [Fintype Chal] [Nonempty Chal] {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_FS Q_MT : ℕ}
    (hFS : IsCostBounded bcsFSCost P t_FS)
    (hMT : IsCostBounded bcsMTCost (heapBcsExecROM iop sizes encSym P) Q_MT) :
    heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        (Q_MT : ℝ≥0∞) * (((3 * Q_MT + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) := by
  have hgame : heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym
      P σ = ((OracleComp.interpret (bcsMemoize σ) P).run ([], [])).bind
        (ksCont iop sizes rel iopExtract encSym decSym defaultSym σ) := by
    simp only [heapBcsKnowledgeSoundnessGame, StateT.run'_eq, StateT.run_bind, StateT.run_get,
      StateT.run_pure, pmf_norm, PMF.monad_map_eq_map, PMF.map]
    rfl
  rw [hgame, ← PMF.toOuterMeasure_apply_singleton]
  exact ks_prover_phase_le hks hescape hdec defaultSym σ Q_MT (t_FS + r) hFS hMT
    (heapGoodState_nil _ _ _ _ _ _)
    (by simp only [List.length_nil, Nat.zero_add, le_refl])
    (by simp only [List.length_nil, Nat.zero_add, le_refl])

/-- Separate prover/verifier Merkle-budget form of `heapBcs_rom_knowledgeSoundness_bound`. -/
theorem heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier [BEq Stmt] [LawfulBEq Stmt]
    [BEq Chal] [LawfulBEq Chal] [Fintype Chal] [Nonempty Chal]
    {iop : PublicCoinIOP r d Stmt Wit Sym Chal} (sizes : Fin r → ℕ)
    {rel : Stmt → Wit → Prop} {iopExtract : Stmt → (Fin r → OracleTable d Sym) → Wit}
    {doomed : Stmt → List (OracleTable d Sym × Chal) → Prop}
    {goodStep : Stmt → List (OracleTable d Sym × Chal) → OracleTable d Sym → Chal → Prop}
    (hks : IOPDeterministicRoundByRoundKnowledgeSoundness iop rel iopExtract doomed goodStep)
    {ε_rbr : ℝ≥0∞}
    (hescape : ∀ x pref π, doomed x pref →
      (PMF.uniformOfFintype Chal).toOuterMeasure {c | ¬ goodStep x pref π c} ≤ ε_rbr)
    {encSym : Sym → List Bool} {decSym : List Bool → Sym}
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym) (σ : ℕ)
    {P : OracleComp (BCSROMSpec Stmt Chal) (Stmt × BCSProof r Sym)} {t_MT t_FS q_V : ℕ}
    (hMT : IsCostBounded bcsMTCost P t_MT) (hFS : IsCostBounded bcsFSCost P t_FS)
    (hV : ∀ x prf, (x, prf) ∈ P.support →
      IsCostBounded bcsMTCost (heapBcsVerifyROM iop sizes encSym x prf) q_V) :
    heapBcsKnowledgeSoundnessGame iop sizes rel iopExtract encSym decSym defaultSym P σ true ≤
      ((t_FS + r : ℕ) : ℝ≥0∞) * ε_rbr +
        ((t_MT + q_V : ℕ) : ℝ≥0∞) *
          (((3 * (t_MT + q_V) + r * (t_FS + r) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ σ)) :=
  heapBcs_rom_knowledgeSoundness_bound sizes hks hescape hdec defaultSym σ hFS
    (hMT.bind_on_support fun (x, prf) hm => (hV x prf hm).bind fun _ => .pure _ 0)

end ROMBounds

/-! ### 4. Closed non-vacuous odd-`n` concrete witness (`n = 5`, mixed depths `2` and `3`) -/

section OddWitness

private def heapWitness5IOP : PublicCoinIOP 1 3 Bool (Fin 5 → Bool) Bool (Fin 5) where
  proveRound _ _ w _ idx := if h : idx.val < 5 then w ⟨idx.val, h⟩ else false
  queries _ c := [(0, ⟨(c 0).val, by have := (c 0).isLt; omega⟩)]
  decide x c ans := (x || c 0 == 0) && (ans == [true])

private def heapWitness5Rel (x : Bool) (w : Fin 5 → Bool) : Prop :=
  x = true ∧ ∀ i : Fin 5, w i = true

private def heapWitness5Good (x : Bool) (_ : List (OracleTable 3 Bool × Fin 5))
    (π : OracleTable 3 Bool) (c : Fin 5) : Prop :=
  if x = true then (π ⟨c.val, by omega⟩ = true → ∀ i : Fin 5, π ⟨i.val, by omega⟩ = true)
  else c ≠ 0

private def heapWitness5Doomed (x : Bool) (pref : List (OracleTable 3 Bool × Fin 5)) : Prop :=
  ∀ p ∈ pref, heapWitness5Good x [] p.1 p.2

private theorem heapWitness5_escape (x : Bool) (pref : List (OracleTable 3 Bool × Fin 5))
    (π : OracleTable 3 Bool) (_ : heapWitness5Doomed x pref) :
    (PMF.uniformOfFintype (Fin 5)).toOuterMeasure {c | ¬ heapWitness5Good x pref π c} ≤ 4 / 5 := by
  have hcard_le : ∀ (s : Finset (Fin 5)), s.card ≤ 4 →
      (PMF.uniformOfFintype (Fin 5)).toOuterMeasure (s : Set (Fin 5)) ≤ 4 / 5 := by
    intro s hs
    rw [PMF.toOuterMeasure_apply_fintype]
    have hsum : ∑ c : Fin 5, (s : Set (Fin 5)).indicator (PMF.uniformOfFintype (Fin 5)) c =
        ∑ _c ∈ s, ((5 : ℝ≥0∞)⁻¹) := by
      simp only [Set.indicator_apply, Finset.mem_coe, PMF.uniformOfFintype_apply, Fintype.card_fin,
        Nat.cast_ofNat]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]) fun _ _ => rfl
    rw [hsum, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact ENNReal.div_le_div_right (by exact_mod_cast hs) 5
  cases x with
  | false =>
    refine ((PMF.uniformOfFintype (Fin 5)).toOuterMeasure.mono (s₂ := ({0} : Finset (Fin 5)))
      fun c hc => ?_).trans (hcard_le {0} (by decide))
    simp only [Set.mem_ofPred_eq, heapWitness5Good, Bool.false_eq_true, ↓reduceIte, not_not] at hc
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, hc]
  | true =>
    by_cases hall : ∀ i : Fin 5, π ⟨i.val, by omega⟩ = true
    · refine ((PMF.uniformOfFintype (Fin 5)).toOuterMeasure.mono (s₂ := (∅ : Finset (Fin 5)))
        fun c hc => ?_).trans (hcard_le ∅ (by decide))
      exact (hc (by
        simp only [heapWitness5Good, ↓reduceIte]
        exact fun _ => hall)).elim
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      refine ((PMF.uniformOfFintype (Fin 5)).toOuterMeasure.mono
        (s₂ := (Finset.univ.erase i₀ : Finset (Fin 5))) fun c hc => ?_).trans
        (hcard_le (Finset.univ.erase i₀) (by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]))
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro rfl
      exact hc (by
        simp only [heapWitness5Good, ↓reduceIte]
        intro h
        exact (hi₀ h).elim)

private theorem heapWitness5_rbr :
    IOPDeterministicRoundByRoundKnowledgeSoundness heapWitness5IOP heapWitness5Rel
      (fun _ o i => o 0 ⟨i.val, by omega⟩) heapWitness5Doomed heapWitness5Good where
  init_doomed _ _ h := by cases h
  step_doomed _ _ _ _ hd hg p hp :=
    (List.mem_append.mp hp).elim (hd p) (fun h => by rw [List.mem_singleton.mp h]; exact hg)
  extract_of_doomed x o cs hd hv := by
    have hg := hd (o 0, cs 0) (List.mem_ofFn.mpr ⟨0, rfl⟩)
    simp only [iopVerify, iopAnswers, heapWitness5IOP, List.map_cons, List.map_nil,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.cons.injEq, and_true] at hv
    cases x with
    | false =>
      simp only [heapWitness5Good, Bool.false_eq_true, ↓reduceIte] at hg
      exact (hg (hv.1.resolve_left Bool.false_ne_true)).elim
    | true =>
      simp only [heapWitness5Good, ↓reduceIte] at hg
      exact ⟨rfl, hg hv.2⟩

/-- Closed, non-vacuous odd-`n = 5` witness (not a power of two, mixed leaf depths `2` and `3`):
honest `heapBcsVerify` accepts at both depth-2 (`c = 0`) and depth-3 (`c = 3`) leaves, and both
`heapBcs_rom_soundness_bound` and `heapBcs_rom_knowledgeSoundness_bound` hold at `σ = 16` with an
explicit RHS satisfying `0 < rhs < 1`. -/
private example :
    let sizes : Fin 1 → ℕ := fun _ => 5
    let enc : Bool → List Bool := fun b => [b]
    let dec : List Bool → Bool := fun l => l.headD false
    let H : List Bool → List Bool → List Bool := fun _ _ => List.replicate 16 false
    let ext : Bool → (Fin 1 → OracleTable 3 Bool) → (Fin 5 → Bool) :=
      fun _ o i => o 0 ⟨i.val, by omega⟩
    let P : OracleComp (BCSROMSpec Bool (Fin 5)) (Bool × BCSProof 1 Bool) :=
      pure (false, { roots := fun _ => [], openings := [] })
    let rhs : ℝ≥0∞ := ((0 + 1 : ℕ) : ℝ≥0∞) * (4 / 5) +
      ((0 + 4 : ℕ) : ℝ≥0∞) * (((3 * (0 + 4) + 1 * (0 + 1) : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ 16))
    (¬ ∃ m : ℕ, 5 = 2 ^ m) ∧ heapDepth 5 0 = 2 ∧ heapDepth 5 3 = 3 ∧
    heapBcsVerify heapWitness5IOP sizes H [] enc (fun _ _ => 0) true
      (heapBcsProve heapWitness5IOP sizes H [] enc (fun _ _ => 0) true (fun _ => true)) = true ∧
    heapBcsVerify heapWitness5IOP sizes H [] enc (fun _ _ => 3) true
      (heapBcsProve heapWitness5IOP sizes H [] enc (fun _ _ => 3) true (fun _ => true)) = true ∧
    heapBcsSoundnessGame heapWitness5IOP sizes enc {x | ∃ w, heapWitness5Rel x w} P 16 true ≤ rhs ∧
    heapBcsKnowledgeSoundnessGame heapWitness5IOP sizes heapWitness5Rel ext enc dec false
      P 16 true ≤ rhs ∧
    0 < rhs ∧ rhs < 1 := by
  dsimp only
  have hnotpow : ¬ ∃ m : ℕ, 5 = 2 ^ m := by
    rintro ⟨m, hm⟩
    match m with
    | 0 | 1 | 2 => norm_num at hm
    | m + 3 =>
      have h8 : 8 ≤ 2 ^ (m + 3) := by
        rw [Nat.pow_add]
        exact Nat.le_mul_of_pos_left 8 (Nat.two_pow_pos m)
      omega
  have hcomp : IOPCompleteness heapWitness5IOP heapWitness5Rel := by
    rintro x w ⟨rfl, hw⟩ cs
    simp only [iopVerify, iopAnswers, iopProverOracles, heapWitness5IOP, List.map_cons,
      List.map_nil, (cs 0).isLt, ↓reduceDIte, hw, Bool.true_or, beq_self_eq_true, Bool.and_self]
  have hrng : HeapQueriesInRange heapWitness5IOP (fun _ => 5) := by
    intro _ cs j idx hm
    simp only [heapWitness5IOP, List.mem_singleton] at hm
    cases hm
    exact (cs 0).isLt
  have hV : ∀ x prf, (x, prf) ∈ (pure (false, { roots := fun _ => [], openings := [] }) :
        OracleComp (BCSROMSpec Bool (Fin 5)) (Bool × BCSProof 1 Bool)).support →
      IsCostBounded bcsMTCost (heapBcsVerifyROM heapWitness5IOP (fun _ => 5)
        (fun b => [b]) x prf) 4 := fun x prf _ => by
    have h := isCostBounded_bcsMTCost_heapBcsVerifyROM_of_queries_le heapWitness5IOP (fun _ => 5)
      (fun b => [b]) x prf (K := 1) (nMax := 5) (fun _ => le_rfl) (fun _ => le_rfl)
    have hclog5 : Nat.clog 2 5 = 3 := by decide
    rwa [hclog5, Nat.one_mul] at h
  have hdec : Function.LeftInverse (fun l : List Bool => l.headD false) (fun b : Bool => [b]) :=
    fun _ => rfl
  refine ⟨hnotpow, by decide, by decide,
    heapBcsVerify_heapBcsProve_eq_true hcomp hrng _ [] (fun _ => List.length_replicate) _ _
      ⟨rfl, fun _ => rfl⟩,
    heapBcsVerify_heapBcsProve_eq_true hcomp hrng _ [] (fun _ => List.length_replicate) _ _
      ⟨rfl, fun _ => rfl⟩,
    heapBcs_rom_soundness_bound_of_prover_verifier (fun _ => 5)
      heapWitness5_rbr.toRoundByRoundSoundness
      (fun x _ pref π hd => heapWitness5_escape x pref π hd.2) hdec false 16
      (.pure _ 0) (.pure _ 0) hV,
    heapBcs_rom_knowledgeSoundness_bound_of_prover_verifier (fun _ => 5) heapWitness5_rbr
      heapWitness5_escape hdec false 16 (.pure _ 0) (.pure _ 0) hV, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg (by norm_num) zero_le
  · ennreal_to_real
    norm_num

end OddWitness

end Cslib.Crypto.Protocols.BCS.HeapMerkle
