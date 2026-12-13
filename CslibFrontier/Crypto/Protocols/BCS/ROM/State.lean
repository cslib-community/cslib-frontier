/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.BCS.ROM.Extract
public import CslibFrontier.Crypto.Protocols.BCS.ROM.Protocol
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.List.OfFn

/-!
# Two-channel list-trace ROM state and bad-event target lists for BCS

Defines the two-channel association-list state `BCSTraceState`, the memoizing random-oracle handler
`bcsMemoize`, recorded Fiat–Shamir chains (`ValidFSChain`), partial IOP transcript extraction
(`bcsExtractTranscript`), and the per-channel bad-event target lists `bcsForbiddenDigests`
(restricted to the first `r` roots of each Fiat–Shamir query) and `fsOutOfOrderTargets`
([BenSassonChiesaSpooner2016]; [ChiesaYogev2024], Chapters 18, 25, and 26).

## Main definitions

* `Cslib.Crypto.Protocols.BCS.BCSTraceState`, `Cslib.Crypto.Protocols.BCS.bcsMemoize`: two-channel
  association-list trace state and memoizing random-oracle handler.
* `Cslib.Crypto.Protocols.BCS.ValidFSChain`, `Cslib.Crypto.Protocols.BCS.bcsExtractTranscript`:
  recorded Fiat–Shamir chain predicate and straight-line partial IOP transcript reconstruction.
* `Cslib.Crypto.Protocols.BCS.bcsForbiddenDigests`: digests that a fresh Merkle hash answer must
  avoid to preserve collision freedom and root-extraction stability.
* `Cslib.Crypto.Protocols.BCS.fsOutOfOrderTargets`: previously queried challenge components that
  bound out-of-order Fiat–Shamir chain guessing.

## Main results

* `Cslib.Crypto.Protocols.BCS.bcsExtractTranscript_append_singleton`,
  `Cslib.Crypto.Protocols.BCS.bcsExtractTranscript_ofFn`,
  `Cslib.Crypto.Protocols.BCS.bcsExtractTranscript_cons_of_ne`: structural and non-inverting Merkle
  trace-extension lemmas for `bcsExtractTranscript`.
* `Cslib.Crypto.Protocols.BCS.length_bcsForbiddenDigests_le`,
  `Cslib.Crypto.Protocols.BCS.mem_bcsForbiddenDigests_not_elim`,
  `Cslib.Crypto.Protocols.BCS.mem_flatMap_take_of_validFSChain`,
  `Cslib.Crypto.Protocols.BCS.length_fsOutOfOrderTargets_le`: cardinality and membership lemmas
  for `bcsForbiddenDigests` and `fsOutOfOrderTargets`.

## References

* [E. Ben-Sasson, A. Chiesa, N. Spooner, *Interactive Oracle Proofs*][BenSassonChiesaSpooner2016]
* [A. Chiesa, E. Yogev, *Building Cryptographic Proofs from Hash Functions*][ChiesaYogev2024],
  Chapters 18, 25, and 26.
-/

public section

namespace Cslib.Crypto.Protocols.BCS

open Cslib.Crypto Turing.MultiTapeTM Cslib.Probability Cslib.OracleComp

/-- List-cache state for the two-channel BCS random oracle: a Merkle hash trace `st.1` and a
transcript-chained Fiat–Shamir trace `st.2`. -/
abbrev BCSTraceState (Stmt Chal : Type) : Type :=
  List (List Bool × List Bool) × List (BCSFSQuery Stmt Chal × Chal)

/-- Two-channel association-list handler implementing
`RandomOracle.answer (bcsOracleDist Stmt Chal σ)`: Merkle queries are memoized in the first trace
and Fiat–Shamir queries in the second. -/
noncomputable abbrev bcsMemoize {Stmt Chal : Type} [BEq Stmt] [BEq Chal]
    [Fintype Chal] [Nonempty Chal] (σ : ℕ) :
    (q : List Bool ⊕ BCSFSQuery Stmt Chal) →
      StateT (BCSTraceState Stmt Chal) PMF (BCSROMSpec Stmt Chal q) :=
  RandomOracle.memoizeSum (fun _ : List Bool => BitString.uniformList σ)
    (fun _ : BCSFSQuery Stmt Chal => PMF.uniformOfFintype Chal)

/-- A pair `(rts, chals)` of Merkle roots and challenges forms a valid recorded Fiat–Shamir chain
for statement `x` in `tr_FS` if `rts` and `chals` have equal length and, at every round index
`i < rts.length`, the transcript-chained query `(x, rts.take (i + 1), chals.take i)` is recorded in
`tr_FS` with answer `chals[i]`. -/
@[expose] def ValidFSChain {Stmt Chal : Type} (tr_FS : List (BCSFSQuery Stmt Chal × Chal))
    (x : Stmt) (rts : List (List Bool)) (chals : List Chal) : Prop :=
  ∃ hlen : rts.length = chals.length,
    ∀ (i : ℕ) (hi : i < rts.length),
      ((x, rts.take (i + 1), chals.take i), chals[i]'(hlen ▸ hi)) ∈ tr_FS

/-- Extract the partial IOP transcript `[(π_0, c_0), ..., (π_{k-1}, c_{k-1})]` associated with a
root prefix `rts` and challenge prefix `chals` from Merkle trace `tr_MT`. -/
@[expose] def bcsExtractTranscript {Sym Chal : Type} (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (tr_MT : List (List Bool × List Bool))
    (rts : List (List Bool)) (chals : List Chal) : List (OracleTable d Sym × Chal) :=
  (rts.zip chals).map fun (rt, c) => (bcsExtractTable decSym defaultSym tr_MT d rt, c)

@[simp]
theorem bcsExtractTranscript_nil_left {Sym Chal : Type} (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (tr_MT : List (List Bool × List Bool)) (chals : List Chal) :
    bcsExtractTranscript decSym defaultSym d tr_MT [] chals = [] :=
  rfl

theorem bcsExtractTranscript_append_singleton {Sym Chal : Type} (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (tr_MT : List (List Bool × List Bool))
    {rts : List (List Bool)} {chals : List Chal} (hlen : rts.length = chals.length)
    (rt : List Bool) (c : Chal) :
    bcsExtractTranscript decSym defaultSym d tr_MT (rts ++ [rt]) (chals ++ [c]) =
      bcsExtractTranscript decSym defaultSym d tr_MT rts chals ++
        [(bcsExtractTable decSym defaultSym tr_MT d rt, c)] := by
  simp only [bcsExtractTranscript, List.zip_append hlen, List.zip_cons_cons, List.zip_nil_left,
    List.map_append, List.map_cons, List.map_nil]

theorem bcsExtractTranscript_ofFn {r d : ℕ} {Sym Chal : Type} (decSym : List Bool → Sym)
    (defaultSym : Sym) (tr_MT : List (List Bool × List Bool))
    (roots : Fin r → List Bool) (chals : Fin r → Chal) :
    bcsExtractTranscript decSym defaultSym d tr_MT (List.ofFn roots) (List.ofFn chals) =
      List.ofFn fun j : Fin r =>
        (bcsExtractOracles decSym defaultSym tr_MT d roots j, chals j) := by
  refine List.ext_getElem (by simp [bcsExtractTranscript]) fun k hk₁ hk₂ => ?_
  simp only [List.length_ofFn] at hk₂
  simp [bcsExtractTranscript, bcsExtractOracles]

theorem bcsExtractTranscript_cons_of_ne {Sym Chal : Type} (decSym : List Bool → Sym)
    (defaultSym : Sym) (d : ℕ) (tr_MT : List (List Bool × List Bool)) (q : List Bool)
    {ans : List Bool} {rts : List (List Bool)} (chals : List Chal)
    (hrts : ∀ rt ∈ rts, ans ≠ rt)
    (hchildren : ∀ p ∈ tr_MT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) :
    bcsExtractTranscript decSym defaultSym d ((q, ans) :: tr_MT) rts chals =
      bcsExtractTranscript decSym defaultSym d tr_MT rts chals :=
  List.map_congr_left fun ⟨rt, _⟩ hmem =>
    congrArg (·, _) (bcsExtractTable_cons_of_ne decSym defaultSym tr_MT q
      (hrts rt (List.of_mem_zip hmem).1) hchildren)

/-- Digests that a fresh Merkle hash output must avoid to preserve `TraceCollisionFree` and
root-extraction stability: existing Merkle outputs, left/right child digests of existing Merkle
queries, and the first `r` roots of every existing Fiat–Shamir query. Restricting each Fiat–Shamir
entry via `List.take r` makes the list length independent of adversarial Fiat–Shamir root-list
sizes. -/
@[expose] def bcsForbiddenDigests (r : ℕ) {Stmt Chal : Type}
    (st : BCSTraceState Stmt Chal) : List (List Bool) :=
  st.1.map Prod.snd ++ st.1.map (fun (q, _) => undelimit q) ++
    st.1.map (fun (q, _) => dropDelimited q) ++
    st.2.flatMap (fun ((_, rts, _), _) => rts.take r)

theorem length_bcsForbiddenDigests_le (r : ℕ) {Stmt Chal : Type}
    (st : BCSTraceState Stmt Chal) :
    (bcsForbiddenDigests r st).length ≤ 3 * st.1.length + r * st.2.length := by
  have hfs : (st.2.flatMap (fun ((_, rts, _), _) => rts.take r)).length ≤ r * st.2.length := by
    simpa only [Nat.mul_comm] using List.length_flatMap_le (l := st.2)
      (f := fun ((_, rts, _), _) => rts.take r) (k := r)
      fun ⟨⟨_, rts, _⟩, _⟩ _ => List.length_take_le r rts
  rw [bcsForbiddenDigests, List.length_append, List.length_append, List.length_append,
    List.length_map, List.length_map, List.length_map]
  omega

/-- Unpack `ans ∉ bcsForbiddenDigests r (tr_MT, tr_FS)` into collision freedom against existing
Merkle digests, avoidance of existing Merkle child digests, and avoidance of the first `r` roots of
every Fiat–Shamir query in `tr_FS`. -/
theorem mem_bcsForbiddenDigests_not_elim {r : ℕ} {Stmt Chal : Type}
    {tr_MT : List (List Bool × List Bool)} {tr_FS : List (BCSFSQuery Stmt Chal × Chal)}
    {ans : List Bool} (hnot : ans ∉ bcsForbiddenDigests r (tr_MT, tr_FS)) :
    (∀ p ∈ tr_MT, p.2 ≠ ans) ∧
      (∀ p ∈ tr_MT, ans ≠ undelimit p.1 ∧ ans ≠ dropDelimited p.1) ∧
      (ans ∉ tr_FS.flatMap (fun ((_, rts, _), _) => rts.take r)) := by
  simp only [bcsForbiddenDigests, List.mem_append, List.mem_map, not_or, not_exists,
    not_and] at hnot
  rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, fun ⟨q, d'⟩ hp => ⟨fun h => h2 (q, d') hp h.symm, fun h => h3 (q, d') hp h.symm⟩, h4⟩

/-- Every root `roots j` of a valid `r`-round Fiat–Shamir chain in `tr_FS` appears among the first
`r` roots of some entry of `tr_FS`. -/
theorem mem_flatMap_take_of_validFSChain {r : ℕ} {Stmt Chal : Type}
    {tr_FS : List (BCSFSQuery Stmt Chal × Chal)} {x : Stmt}
    {roots : Fin r → List Bool} {chals : List Chal}
    (hchain : ValidFSChain tr_FS x (List.ofFn roots) chals) (j : Fin r) :
    roots j ∈ tr_FS.flatMap (fun ((_, rts, _), _) => rts.take r) := by
  rw [List.mem_flatMap]
  refine ⟨_, hchain.2 j.val (by simp [j.isLt]), ?_⟩
  dsimp only
  rw [List.take_of_length_le (by simp [Nat.succ_le_of_lt j.isLt]), ← rootPrefix_eq_take_ofFn]
  exact List.mem_ofFn.mpr ⟨Fin.last j.val, by simp⟩

/-- Candidate challenges at challenge-list index `idx` already anticipated by existing Fiat–Shamir
trace entries (used to bound out-of-order Fiat–Shamir chain guessing). -/
@[expose] def fsOutOfOrderTargets {Stmt Chal : Type} (idx : ℕ)
    (tr_FS : List (BCSFSQuery Stmt Chal × Chal)) : List Chal :=
  tr_FS.filterMap fun ((_, _, prev), _) => prev[idx]?

theorem length_fsOutOfOrderTargets_le {Stmt Chal : Type} (idx : ℕ)
    (tr_FS : List (BCSFSQuery Stmt Chal × Chal)) :
    (fsOutOfOrderTargets idx tr_FS).length ≤ tr_FS.length :=
  List.length_filterMap_le _ _

end Cslib.Crypto.Protocols.BCS
