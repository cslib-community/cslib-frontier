/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UnbalancedFuzzyPSI.Schedule

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Unbalanced `L_∞` Fuzzy Private Set Intersection via Spatial-Hash Partitioned cPIR

Original formalization of unbalanced `L_∞` fuzzy PSI built on spatial-hash partitioned single-server
computational PIR (`CslibFrontier.Crypto.Protocols.UnbalancedFuzzyPSI.Schedule`,
`CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned`, and
`CslibFrontier.Crypto.Protocols.StructureAwarePSI.SpatialHashing`), motivated by Meng, Wang, Zhou,
and Liang ([MengWangZhouLiang2026], USENIX Security 2026):

1. **Unified protocol execution (`unbalancedFPSI`)**: a single `ProbComp (Transcript n)`
   distribution bundling the prefix-free framed batch server query `Transcript.queryWord`, total
   bit communication `Transcript.comm`, and decoded client output `Transcript.output` across
   `R * P` padded cPIR slots (`eval_map_output_unbalancedFPSI`,
   `eval_map_queryWord_unbalancedFPSI`).
2. **Exact correctness and communication bounds**:
   - `unbalancedFPSI_correct` / `unbalancedFPSI_correct_of_le`: with perfectly correct per-partition
     cPIR, faithful keys, and no overloaded partition (`≤ R` real keys per partition;
     `R = n * 2 ^ d` always suffices), the client outputs `fuzzyMatch δ X Y` with probability one
     (zero false negatives and zero false positives).
   - `unbalancedFPSI_comm_bound` / `unbalancedFPSI_comm_lt`: worst-case communication is at most
     `R * ∑ c, B c κ` bits, yielding strict sublinear communication `< M` when `R * (P * b) < M`.
3. **Computational client privacy and retrieval-level sender privacy**:
   - `unbalancedFPSI_client_advantage_le_sum` / `unbalancedFPSI_client_advantage_le_mul`: concrete
     `R * P`-slot hybrid advantage bound for any pair of client sets `Y₀, Y₁` (even of different
     sizes).
   - `unbalancedFPSI_client_private`: uniform strict-PPT `ComputationallyIndistinguishable` server
     views from per-partition `SingleServerCPIR.IsCompPrivate` and PPT query sampling.
   - `unbalancedFPSI_retrieval_sender_private`: storing exact ball-membership bits ensures identical
     retrieved slot-bit distributions whenever two server sets induce the same ideal output on `Y`
     and agree on the public dummy keys.
4. **Universal raw-center leakage trap**:
   - `unbalancedFPSI_rawCenter_leakage`: for every dimension `d > 0` and radius `δ > 0`, storing raw
     server centers in spatial-hash cells leaks a non-matching center at distance `2 * δ > δ` via
     a cover-cell query even when ideal fuzzy-PSI outputs are both empty, whereas exact ball bits
     agree (`false`).
   - `rawCenterPIR_retrieved_ne`: any perfectly correct cPIR over `rawCenterDB` yields distinct
     retrieved distributions whenever two server sets disagree on a cover cell's raw payload.

## Scope

* Original formalization motivated by [MengWangZhouLiang2026]; primary paper PDFs were not locally
  inspected for internal theorem or section locators.
* **Fixed protocol dimensions**: `d`, `P`, `R`, `n`, `N`, and the key space `K` are fixed outside
  the security parameter `κ`, inherited from `SingleServerCPIR` and `PartitionedCPIR`.
* **Honest-but-curious server (client privacy)**: `unbalancedFPSI_client_private` bounds passive
  server distinguishability of the framed batch query word `Transcript.queryWord` across all
  `R * P` slots.
* **Retrieval-level sender privacy**: `unbalancedFPSI_retrieval_sender_private` proves exact
  equality of the client's retrieved slot-bit distributions (`batchRun`), not full raw cPIR server
  answers: ordinary single-server cPIR does not hide unqueried database entries at the answer level
  (full transcript-level sender privacy requires symmetric PIR or OPRF-masked payloads). The
  `hdummy` premise requires agreement on the public dummy keys (satisfied automatically when dummy
  keys lie outside all server `δ`-balls).

## Main definitions

* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.Transcript`, `.clientOutput`, `.transcriptOf`,
  `.unbalancedFPSI`: unified protocol execution and transcript type.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.rawCenterAt`, `.rawCenterDB`: naive raw-center cell
  payload and partitioned database for the leakage counterexample.

## Main results

* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.unbalancedFPSI_correct`,
  `.unbalancedFPSI_correct_of_le`: exact zero-error fuzzy-PSI correctness.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.unbalancedFPSI_comm_bound`,
  `.unbalancedFPSI_comm_lt`: worst-case and strict sublinear communication bounds.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.unbalancedFPSI_client_advantage_le_sum`,
  `.unbalancedFPSI_client_advantage_le_mul`, `.unbalancedFPSI_client_private`: concrete `R * P`-slot
  hybrid bound and uniform strict-PPT client privacy.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.unbalancedFPSI_retrieval_sender_private`:
  retrieval-level sender privacy of exact ball-membership bits.
* `Cslib.Crypto.Protocols.UnbalancedFuzzyPSI.unbalancedFPSI_rawCenter_leakage`,
  `.rawCenterPIR_retrieved_ne`: universal raw-center sender-leakage counterexample.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [S. Meng, X. Wang, X. Zhou, and B. Liang, *Unbalanced Fuzzy Private Set Intersection for `L_∞`
  Distance: Achieving Sublinear Communication with Large Set Size*][MengWangZhouLiang2026],
  USENIX Security 2026.
* [G. Garimella, M. Rosulek, and J. Singh, *Structure-Aware Private Set Intersection, with
  Applications to Fuzzy Matching*][GarimellaRosulekSingh2022], CRYPTO 2022, pp. 323–352.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.UnbalancedFuzzyPSI

open Cslib Cslib.Crypto Cslib.Probability Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Crypto.Protocols.StructureAwarePSI Turing.MultiTapeTM
open scoped BigOperators NNReal

/-! ### 1. Unified Execution Distribution -/

/-- One execution transcript: the framed server-visible query word, total bits exchanged, and the
client's decoded output set. -/
structure Transcript (n : ℕ) where
  /-- Prefix-free framed tuple of all `R * P` slot queries (the server's entire view). -/
  queryWord : List Bool
  /-- Total query plus answer bit length over all `R * P` slots. -/
  comm : ℕ
  /-- Client output: indices of client points declared to be fuzzy matches. -/
  output : Finset (Fin n)

section Execution

variable {d P : ℕ} {K : Type} [DecidableEq K]

/-- Client output from the `R * P` retrieved bits: `Y b` is declared matched if some real slot
whose key addresses `Y b` returned `true`. -/
@[expose] def clientOutput (pp : UFPSIParams d P K) {n : ℕ} (Y : Fin n → Fin d → ℤ)
    (res : Fin (pp.R * P) → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun b =>
    ∃ j, ((slotKey pp Y j).any fun k => decide (pp.point k = Y b) && res j) = true

/-- Transcript produced from per-slot sampled `(state, query)` pairs `r`. -/
@[expose] def transcriptOf (pp : UFPSIParams d P K) (S : PartitionedCPIR P (colorFiber pp.color))
    {N n : ℕ} (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) (κ : ℕ)
    (r : (j : Fin (pp.R * P)) → List Bool × List Bool) : Transcript n :=
  let qs := fun j => (r j).2
  let ans := batchAnswer (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R) qs
  { queryWord := encFinFn (pp.R * P) encBits qs
    comm := ∑ j, ((qs j).length + (ans j).length)
    output := clientOutput pp Y (batchReconstruct (repeatCPIR S pp.R) κ (scheduleIdx pp Y)
      (fun j => (r j).1) ans) }

/-- **Unbalanced `L_∞` fuzzy PSI (`unbalancedFPSI`)**: one batch of `R * P` independent cPIR slot
queries on the spatial-hash partitioned ball-membership database, querying every partition in every
round (real or dummy key). Correctness, communication, and client privacy all refer to this single
execution distribution. -/
@[expose] def unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) : ProbComp (Transcript n) :=
  transcriptOf pp S X Y κ <$>
    OracleComp.pi fun j => ((repeatCPIR S pp.R).proto j).query κ (scheduleIdx pp Y j)

/-- The client output marginal of `unbalancedFPSI` is the decoded output of `batchRun`. -/
theorem eval_map_output_unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      (ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y))).map (clientOutput pp Y) := by
  have hrun : ∀ j,
      ((repeatCPIR S pp.R).proto j).run κ (repeatDB (spatialPartitionDB pp X) pp.R j)
          (scheduleIdx pp Y j) =
        (fun rq : List Bool × List Bool =>
          ((repeatCPIR S pp.R).proto j).reconstruct κ (scheduleIdx pp Y j) rq.1
            (((repeatCPIR S pp.R).proto j).answer κ (repeatDB (spatialPartitionDB pp X) pp.R j)
              rq.2)) <$>
          ((repeatCPIR S pp.R).proto j).query κ (scheduleIdx pp Y j) := fun j => by
    rw [SingleServerCPIR.run_eq, bind_pure_comp]
  rw [eval_batchRun]
  simp only [unbalancedFPSI, hrun, ProbComp.eval_pi_map, ProbComp.eval_map, PMF.map_comp]
  rfl

/-- The server-view marginal of `unbalancedFPSI` is the framed batch query word. -/
theorem eval_map_queryWord_unbalancedFPSI (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.queryWord =
      ProbComp.eval (batchServerQueryWord (repeatCPIR S pp.R) κ (scheduleIdx pp Y)) := by
  have hsq : ∀ j, ((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y j) =
      Prod.snd <$> ((repeatCPIR S pp.R).proto j).query κ (scheduleIdx pp Y j) := fun j =>
    SingleServerCPIR.serverQuery_eq _ _ _
  rw [batchServerQueryWord_eq, ProbComp.eval_map, eval_batchServerQuery]
  simp only [unbalancedFPSI, hsq, ProbComp.eval_pi_map, ProbComp.eval_map, PMF.map_comp]
  rfl

/-! ### 2. Exact Correctness and Communication Bounds -/

/-- With perfectly correct per-partition cPIR, the retrieved slot bits are exactly the
ball-membership bits of the scheduled keys. -/
theorem unbalancedFPSI_retrieved (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) (Y : Fin n → Fin d → ℤ) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y)) =
      PMF.pure fun j => pp.ballBitDB X (scheduleIdx pp Y j).val :=
  isCorrect_partitionedCPIR (repeatCPIR S pp.R) (fun j => hS (slotColor j)) κ _ _

/-- Exact decoding of the retrieved bits: zero false negatives (every match has a scheduled real
slot when no partition is overloaded) and zero false positives (exact ball-membership bits). -/
theorem clientOutput_retrieved (pp : UFPSIParams d P K) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) :
    clientOutput pp Y (fun j => pp.ballBitDB X (scheduleIdx pp Y j).val) = fuzzyMatch pp.δ X Y := by
  ext b
  simp only [clientOutput, fuzzyMatch, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    rcases hk : slotKey pp Y j with _ | k
    · simp [hk] at hj
    · simp only [hk, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hj
      obtain ⟨hpt, hbit⟩ := hj
      simpa only [UFPSIParams.ballBitDB, scheduleIdx_val_of_slotKey pp hk, hpt, ballBit,
        decide_eq_true_eq] using hbit
  · intro hb
    obtain ⟨j, hj⟩ := exists_slotKey_of_mem pp hload
      ((mem_clientKeys_iff pp Y _).mpr ⟨b, fun _ => false, rfl⟩)
    refine ⟨j, ?_⟩
    simp only [hj, Option.any_some, UFPSIParams.ballBitDB, scheduleIdx_val_of_slotKey pp hj,
      pp.point_queryKey hfaith, ballBit, decide_true, Bool.true_and, decide_eq_true_eq]
    exact hb

/-- **Exact correctness (`unbalancedFPSI_correct`)**: with perfectly correct per-partition cPIR,
faithful keys, and no overloaded partition (`≤ R` real keys each; `R = n * 2 ^ d` always suffices),
the client outputs `fuzzyMatch pp.δ X Y` with probability one. -/
theorem unbalancedFPSI_correct (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      PMF.pure (fuzzyMatch pp.δ X Y) := by
  rw [eval_map_output_unbalancedFPSI, unbalancedFPSI_retrieved pp S hS, PMF.pure_map,
    clientOutput_retrieved pp X hfaith hload]

/-- Exact correctness with the always-sufficient round count `n * 2 ^ d ≤ R`. -/
theorem unbalancedFPSI_correct_of_le (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect) {N n : ℕ}
    (X : Fin N → Fin d → ℤ) {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hR : n * 2 ^ d ≤ pp.R) (κ : ℕ) :
    (ProbComp.eval (unbalancedFPSI pp S X Y κ)).map Transcript.output =
      PMF.pure (fuzzyMatch pp.δ X Y) :=
  unbalancedFPSI_correct pp S hS X hfaith (fun c => (length_keysOfColor_le pp Y c).trans hR) κ

/-- **Communication bound (`unbalancedFPSI_comm_bound`)**: if partition `c` uses a cPIR with
worst-case communication `B c`, every execution exchanges at most `R * ∑ c, B c κ` bits. -/
theorem unbalancedFPSI_comm_bound (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) {t : Transcript n}
    (ht : t ∈ (ProbComp.eval (unbalancedFPSI pp S X Y κ)).support) :
    t.comm ≤ pp.R * ∑ c : Fin P, B c κ := by
  supp_cases ht [unbalancedFPSI] with ⟨r, hr, rfl⟩
  rw [ProbComp.mem_support_pi_iff] at hr
  rw [← sum_slotColor]
  dsimp only [transcriptOf, batchAnswer, repeatCPIR]
  exact Finset.sum_le_sum fun j _ =>
    hB (slotColor j) κ (repeatDB (spatialPartitionDB pp X) pp.R j) (scheduleIdx pp Y j)
      (r j).1 (r j).2 (hr j)

/-- **Sublinear communication**: if every partition's cPIR costs at most `b` bits and
`R * (P * b) < M`, every execution exchanges strictly fewer than `M` bits (e.g., `M = N`). -/
theorem unbalancedFPSI_comm_lt (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) {b M : ℕ} (hb : ∀ c, B c κ ≤ b) (hM : pp.R * (P * b) < M)
    {t : Transcript n} (ht : t ∈ (ProbComp.eval (unbalancedFPSI pp S X Y κ)).support) :
    t.comm < M := by
  refine lt_of_le_of_lt ((unbalancedFPSI_comm_bound pp S hB X Y κ ht).trans ?_) hM
  refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun c _ => hb c).trans_eq ?_)
  simp

/-! ### 3. Computational Client Privacy and Retrieval-Level Sender Privacy -/

private theorem bind_queryWord_eq (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n : ℕ} (X : Fin N → Fin d → ℤ)
    (Y : Fin n → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment) :
    ((ProbComp.eval (unbalancedFPSI pp S X Y κ)).bind fun t => ProbComp.eval (A t.queryWord)) =
      ProbComp.eval (batchServerQuery (repeatCPIR S pp.R) κ (scheduleIdx pp Y) >>=
        fun qs => A (encFinFn (pp.R * P) encBits qs)) := by
  have h := congrArg (fun p => p.bind fun w => ProbComp.eval (A w))
    (eval_map_queryWord_unbalancedFPSI pp S X Y κ)
  simp only [PMF.bind_map] at h
  refine h.trans ?_
  rw [batchServerQueryWord_eq]
  simp only [pmf_norm]

/-- **Concrete `R * P`-slot hybrid bound**: the advantage of any test `A` on the server's view
for client sets `Y₀` versus `Y₁` (of possibly different sizes) is at most the sum of the `R * P`
single-slot cPIR advantages of `partitionedCPIR_parallel_advantage_le_sum`. -/
theorem unbalancedFPSI_client_advantage_le_sum (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ)
    (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment) :
    Game.advantage
        ((ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).bind fun t => ProbComp.eval (A t.queryWord))
        ((ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).bind fun t => ProbComp.eval (A t.queryWord))
      ≤ ∑ j : Fin (pp.R * P),
        Game.advantage
          (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₀ j) >>=
            slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
              (fun qs => A (encFinFn (pp.R * P) encBits qs)) κ j))
          (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₁ j) >>=
            slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
              (fun qs => A (encFinFn (pp.R * P) encBits qs)) κ j)) := by
  rw [bind_queryWord_eq, bind_queryWord_eq]
  exact partitionedCPIR_parallel_advantage_le_sum _ _ _ κ _

/-- Uniform corollary: if every slot advantage is at most `ε`, the server's advantage in telling
`Y₀` from `Y₁` is at most `(pp.R * P : ℕ) * ε`. -/
theorem unbalancedFPSI_client_advantage_le_mul (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ)
    (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) (κ : ℕ) (A : List Bool → Experiment)
    {ε : ℝ≥0}
    (hslot : ∀ j : Fin (pp.R * P),
      Game.advantage
        (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₀ j) >>=
          slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
            (fun qs => A (encFinFn (pp.R * P) encBits qs)) κ j))
        (ProbComp.eval (((repeatCPIR S pp.R).proto j).serverQuery κ (scheduleIdx pp Y₁ j) >>=
          slotDistinguisher (repeatCPIR S pp.R) (scheduleIdx pp Y₀) (scheduleIdx pp Y₁)
            (fun qs => A (encFinFn (pp.R * P) encBits qs)) κ j)) ≤ ε) :
    Game.advantage
        ((ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).bind fun t => ProbComp.eval (A t.queryWord))
        ((ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).bind fun t => ProbComp.eval (A t.queryWord))
      ≤ (pp.R * P : ℕ) * ε := by
  refine (unbalancedFPSI_client_advantage_le_sum pp S X Y₀ Y₁ κ A).trans ?_
  calc
    _ ≤ ∑ _ : Fin (pp.R * P), ε := Finset.sum_le_sum fun j _ => hslot j
    _ = (pp.R * P : ℕ) * ε := by simp

/-- **Computational client privacy (`unbalancedFPSI_client_private`)**: if every per-partition
cPIR is `IsCompPrivate` with uniform strict-PPT query samplers, then for any two client sets
`Y₀, Y₁` (even of different sizes) the server's framed query views in `unbalancedFPSI` are
`ComputationallyIndistinguishable`; in particular the server never learns which partitions hold
real queries. -/
theorem unbalancedFPSI_client_private (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hpriv : ∀ c, (S.proto c).IsCompPrivate)
    (hppt : ∀ c i, IsPPTOn encUnary encBits (fun κ => (S.proto c).serverQuery κ i))
    {N n₀ n₁ : ℕ} (X : Fin N → Fin d → ℤ) (Y₀ : Fin n₀ → Fin d → ℤ) (Y₁ : Fin n₁ → Fin d → ℤ) :
    ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (unbalancedFPSI pp S X Y₀ κ)).map Transcript.queryWord)
      (fun κ => (ProbComp.eval (unbalancedFPSI pp S X Y₁ κ)).map Transcript.queryWord) := by
  simp only [eval_map_queryWord_unbalancedFPSI]
  exact isCompPrivate_partitionedCPIR (repeatCPIR S pp.R) (fun j => hpriv (slotColor j))
    (scheduleIdx pp Y₀) (scheduleIdx pp Y₁) (fun j => hppt _ _) (fun j => hppt _ _)

/-- **Retrieval-level sender privacy of exact ball bits**: if two server sets induce the same
ideal output on `Y` and agree on the (public, input-independent) dummy keys, the client's
retrieved slot bits have identical distributions; nothing about non-matching centers is retrieved
(full transcript-level sender privacy requires symmetric PIR or OPRF-masked payloads). -/
theorem unbalancedFPSI_retrieval_sender_private (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color)) (hS : ∀ c, (S.proto c).IsCorrect)
    {N N' n : ℕ} {X : Fin N → Fin d → ℤ} {X' : Fin N' → Fin d → ℤ} {Y : Fin n → Fin d → ℤ}
    (hfaith : pp.IsFaithfulOn Y) (hmatch : fuzzyMatch pp.δ X Y = fuzzyMatch pp.δ X' Y)
    (hdummy : ∀ c, pp.ballBitDB X (pp.dummy c).val = pp.ballBitDB X' (pp.dummy c).val) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X) pp.R)
        (scheduleIdx pp Y)) =
      ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (spatialPartitionDB pp X') pp.R)
        (scheduleIdx pp Y)) := by
  rw [unbalancedFPSI_retrieved pp S hS, unbalancedFPSI_retrieved pp S hS]
  congr 1
  funext j
  rcases scheduleIdx_cases pp Y j with h | h
  · rw [h]
    exact hdummy _
  · obtain ⟨b, s, hk⟩ := (mem_clientKeys_iff pp Y _).mp h
    rw [← hk]
    simp only [UFPSIParams.ballBitDB, pp.point_queryKey hfaith, ballBit_eq_decide_mem_fuzzyMatch,
      hmatch]

end Execution

/-! ### 4. Raw-Center Leakage Trap -/

section RawCenter

variable {d N : ℕ}

/-- The naive (insecure) cell payload: the raw server center stored in grid cell `g`, if any. -/
@[expose] def rawCenterAt (δ : ℕ) (X : Fin N → Fin d → ℤ) (g : Fin d → ℤ) :
    Option (Fin d → ℤ) :=
  ((List.finRange N).find? fun i => decide (gridCell δ (X i) = g)).map X

/-- On a `2δ`-separated server set, the raw payload of an occupied cell is its unique center. -/
theorem rawCenterAt_eq_some {δ : ℕ} {X : Fin N → Fin d → ℤ} (hX : IsSeparated δ X) {i : Fin N}
    {g : Fin d → ℤ} (hi : gridCell δ (X i) = g) : rawCenterAt δ X g = some (X i) := by
  unfold rawCenterAt
  rcases h : (List.finRange N).find? (fun i => decide (gridCell δ (X i) = g)) with _ | j
  · rw [List.find?_eq_none] at h
    exact absurd (decide_eq_true hi) (h i (List.mem_finRange i))
  · have hj : gridCell δ (X j) = g := by simpa using List.find?_some h
    rw [Option.map_some, gridCell_injective_of_separated hX (hj.trans hi.symm)]

/-- The raw payload of an empty cell is `none`. -/
theorem rawCenterAt_eq_none {δ : ℕ} {X : Fin N → Fin d → ℤ} {g : Fin d → ℤ}
    (h : ∀ i, gridCell δ (X i) ≠ g) : rawCenterAt δ X g = none := by
  unfold rawCenterAt
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro i _ hi
  exact h i (of_decide_eq_true hi)

/-- The naive raw-center partitioned database: key `k` stores `rawCenterAt δ X (cell k)`. -/
@[expose] def rawCenterDB {P : ℕ} {K : Type} (pp : UFPSIParams d P K) (X : Fin N → Fin d → ℤ) :
    PartitionedDB P (colorFiber pp.color) (Option (Fin d → ℤ)) :=
  partitionDB pp.color fun k => rawCenterAt pp.δ X (pp.cell k)

private theorem distLinf_const (hd : 0 < d) (a b : ℤ) :
    distLinf (fun _ : Fin d => a) (fun _ => b) = (a - b).natAbs :=
  le_antisymm (distLinf_le_iff.mpr fun _ => le_rfl)
    ((distLinf_le_iff (x := fun _ : Fin d => a) (y := fun _ => b)).mp le_rfl ⟨0, hd⟩)

private theorem ediv_eq_of_le_of_lt {a w q : ℤ} (hw : 0 < w) (h₁ : w * q ≤ a)
    (h₂ : a < w * q + w) : a / w = q :=
  ((Int.ediv_emod_unique (r := a - w * q) hw).mpr
    ⟨sub_add_cancel a (w * q), sub_nonneg.mpr h₁, sub_lt_iff_lt_add'.mpr h₂⟩).1

/-- **Raw-center leakage (`unbalancedFPSI_rawCenter_leakage`)**: in every dimension `d > 0` and
radius `δ > 0`, the client point `y = (2δ, …, 2δ)` matches neither `X = {(4δ, …, 4δ)}` nor
`X' = {(8δ + 4, …)}` (identical ideal outputs), yet the raw-center payload of the cover cell
`coverCell δ y (fun _ => true)` returns the non-matching center `X 0` at distance exactly
`2 * δ > δ` for `X` and `none` for `X'`, so raw cell-center storage breaks sender privacy, while
the exact ball bits of `y` agree (`false`) on both. -/
theorem unbalancedFPSI_rawCenter_leakage (hd : 0 < d) {δ : ℕ} (hδ : 0 < δ) :
    let y : Fin d → ℤ := fun _ => 2 * δ
    let X : Fin 1 → Fin d → ℤ := fun _ _ => 4 * δ
    let X' : Fin 1 → Fin d → ℤ := fun _ _ => 8 * δ + 4
    fuzzyMatch δ X (fun _ : Fin 1 => y) = ∅ ∧ fuzzyMatch δ X' (fun _ : Fin 1 => y) = ∅ ∧
      rawCenterAt δ X (coverCell δ y fun _ => true) = some (X 0) ∧
      distLinf y (X 0) = 2 * δ ∧ δ < distLinf y (X 0) ∧
      rawCenterAt δ X' (coverCell δ y fun _ => true) = none ∧
      ballBit δ X y = false ∧ ballBit δ X' y = false := by
  intro y X X'
  have hw : (0 : ℤ) < ((2 * δ + 1 : ℕ) : ℤ) := by omega
  have hcast : ((2 * δ + 1 : ℕ) : ℤ) = 2 * (δ : ℤ) + 1 := by omega
  have hcov : coverCell δ y (fun _ => true) = fun _ => 1 := funext fun _ => by
    simp only [coverCell, ↓reduceIte, y]
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hX : gridCell δ (X 0) = fun _ => 1 := funext fun _ => by
    simp only [gridCell, X]
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hX' : gridCell δ (X' 0) = fun _ => 4 := funext fun _ => by
    simp only [gridCell, X']
    exact ediv_eq_of_le_of_lt hw (by rw [hcast]; omega) (by rw [hcast]; omega)
  have hd₀ : distLinf y (X 0) = 2 * δ := by
    simp only [y, X, distLinf_const hd]
    omega
  have hd₁ : distLinf y (X' 0) = 6 * δ + 4 := by
    simp only [y, X', distLinf_const hd]
    omega
  have hsep : IsSeparated δ X := fun i j hij => absurd (Subsingleton.elim i j) hij
  have hnm : ∀ i, ¬ distLinf y (X i) ≤ δ := fun i => by
    rw [Subsingleton.elim i 0, hd₀]
    omega
  have hnm' : ∀ i, ¬ distLinf y (X' i) ≤ δ := fun i => by
    rw [Subsingleton.elim i 0, hd₁]
    omega
  refine ⟨?_, ?_, rawCenterAt_eq_some hsep (i := 0) (hX.trans hcov.symm), hd₀, by omega,
    rawCenterAt_eq_none fun i => ?_, ?_, ?_⟩
  · simpa [fuzzyMatch, Finset.filter_eq_empty_iff] using hnm
  · simpa [fuzzyMatch, Finset.filter_eq_empty_iff] using hnm'
  · rw [Subsingleton.elim i 0, hX', hcov]
    intro h
    have := congrFun h ⟨0, hd⟩
    omega
  · simpa [ballBit] using hnm
  · simpa [ballBit] using hnm'

/-- **Protocol-level raw-center leakage**: with any perfectly correct cPIR on the raw-center
database, if two server sets disagree on the raw payload of one cover cell of a client point,
the client's retrieved distributions differ (a deterministic client distinguisher exists), even
when the ideal fuzzy-PSI outputs coincide as in `unbalancedFPSI_rawCenter_leakage`. -/
theorem rawCenterPIR_retrieved_ne {P : ℕ} {K : Type} [DecidableEq K] (pp : UFPSIParams d P K)
    (S : PartitionedCPIR P (colorFiber pp.color) (Option (Fin d → ℤ)))
    (hS : ∀ c, (S.proto c).IsCorrect) {N' n : ℕ} {X : Fin N → Fin d → ℤ}
    {X' : Fin N' → Fin d → ℤ} {Y : Fin n → Fin d → ℤ} (hfaith : pp.IsFaithfulOn Y)
    (hload : ∀ c, (keysOfColor pp Y c).length ≤ pp.R) (b : Fin n) (s : Fin d → Bool)
    (hne : rawCenterAt pp.δ X (coverCell pp.δ (Y b) s) ≠
      rawCenterAt pp.δ X' (coverCell pp.δ (Y b) s)) (κ : ℕ) :
    ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (rawCenterDB pp X) pp.R)
        (scheduleIdx pp Y)) ≠
      ProbComp.eval (batchRun (repeatCPIR S pp.R) κ (repeatDB (rawCenterDB pp X') pp.R)
        (scheduleIdx pp Y)) := by
  rw [isCorrect_partitionedCPIR _ (fun j => hS (slotColor j)),
    isCorrect_partitionedCPIR _ (fun j => hS (slotColor j))]
  intro h
  have hfun := Set.singleton_eq_singleton_iff.mp
    (by simpa only [PMF.support_pure] using congrArg PMF.support h)
  obtain ⟨j, hj⟩ := exists_slotKey_of_mem pp hload
    ((mem_clientKeys_iff pp Y _).mpr ⟨b, s, rfl⟩)
  have hval := congrFun hfun j
  simp only [repeatDB, rawCenterDB, partitionDB, scheduleIdx_val_of_slotKey pp hj,
    (hfaith b s).1] at hval
  exact hne hval

end RawCenter

/-! ### 5. Concrete Non-Vacuity Witness -/

section Witness

private noncomputable def downloadCPIR (ι : Type) [Fintype ι] : SingleServerCPIR ι Bool where
  query _ _ := pure ([], [])
  answer _ x _ := List.ofFn fun j => x ((Fintype.equivFin ι).symm j)
  reconstruct _ i _ ans := ans.getD (Fintype.equivFin ι i) false

private theorem isCorrect_downloadCPIR (ι : Type) [Fintype ι] : (downloadCPIR ι).IsCorrect := by
  intro n x i
  rw [SingleServerCPIR.run_eq]
  simp [downloadCPIR]

private theorem hasCommBound_downloadCPIR (ι : Type) [Fintype ι] :
    (downloadCPIR ι).HasCommBound fun _ => Fintype.card ι := by
  intro n x i r q h
  supp_cases h [downloadCPIR] with ⟨rfl, rfl⟩
  simp [downloadCPIR]

private theorem isCompPrivate_downloadCPIR (ι : Type) [Fintype ι] :
    (downloadCPIR ι).IsCompPrivate := fun i₀ i₁ => by
  have heq : ∀ i, (fun n => ProbComp.eval ((downloadCPIR ι).serverQuery n i)) =
      fun _ => PMF.pure ([] : List Bool) := fun i => funext fun n => by
    rw [SingleServerCPIR.serverQuery_eq]
    simp [downloadCPIR]
  rw [heq i₀, heq i₁]
  exact ComputationallyIndistinguishable.refl _

private structure WKey where
  c0 : Fin 2
  c1 : Fin 2
  o0 : Fin 4
  o1 : Fin 4
  deriving DecidableEq

private instance : Fintype WKey :=
  Fintype.ofEquiv (Fin 2 × Fin 2 × Fin 4 × Fin 4)
    { toFun := fun ⟨c0, c1, o0, o1⟩ => ⟨c0, c1, o0, o1⟩
      invFun := fun k => (k.c0, k.c1, k.o0, k.o1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def wCellColor (g : Fin 2 → ℤ) : Fin 4 :=
  ⟨(2 * g 0 + g 1).toNat % 4, Nat.mod_lt _ (by decide)⟩

private def wCell (k : WKey) : Fin 2 → ℤ := ![(k.c0 : ℤ), (k.c1 : ℤ)]

private def wDummyKey (c : Fin 4) : WKey where
  c0 := ⟨c.val / 2, by have := c.isLt; omega⟩
  c1 := ⟨c.val % 2, by have := c.isLt; omega⟩
  o0 := 0
  o1 := 0

private theorem wDummyKey_color : ∀ c, wCellColor (wCell (wDummyKey c)) = c := by decide

private def wParams : UFPSIParams 2 4 WKey where
  δ := 1
  R := 1
  key g o :=
    ⟨⟨(g 0).toNat % 2, Nat.mod_lt _ (by decide)⟩, ⟨(g 1).toNat % 2, Nat.mod_lt _ (by decide)⟩,
      ⟨(o 0 + 1).toNat % 4, Nat.mod_lt _ (by decide)⟩,
      ⟨(o 1 + 1).toNat % 4, Nat.mod_lt _ (by decide)⟩⟩
  cell := wCell
  offset k := ![(k.o0 : ℤ) - 1, (k.o1 : ℤ) - 1]
  cellColor := wCellColor
  dummy c := ⟨wDummyKey c, wDummyKey_color c⟩

private noncomputable def wS : PartitionedCPIR 4 (colorFiber wParams.color) :=
  ⟨fun c => downloadCPIR (colorFiber wParams.color c)⟩

/- Concrete non-vacuity witness (`d = 2, δ = 1, P = 4, R = 1`) on `2δ`-separated
`X = {(0,0), (4,4), (0,8), (8,0)}` vs `X' = {(0,0), (0,8), (8,0)}`: jointly witnesses exact match
`{0}` for `(1,1)`, exact non-match `∅` for `(2,2)`, `t.comm ≤ 64` (across all 64 keys partitioned
into `P = 4` buckets), retrieval-level sender privacy of exact ball bits on `X` vs `X'`, and
raw-center leakage of the non-matching center `(4,4)` at distance `2 > 1` on `X` vs `none` on `X'`.
-/
private example :
    let X : Fin 4 → Fin 2 → ℤ := ![![0, 0], ![4, 4], ![0, 8], ![8, 0]]
    let X' : Fin 3 → Fin 2 → ℤ := ![![0, 0], ![0, 8], ![8, 0]]
    let yIn : Fin 1 → Fin 2 → ℤ := ![![1, 1]]
    let yOut : Fin 1 → Fin 2 → ℤ := ![![2, 2]]
    IsSeparated 1 X ∧
      (∀ c, (wS.proto c).IsCorrect ∧ (wS.proto c).IsCompPrivate) ∧
      (∀ κ, (ProbComp.eval (unbalancedFPSI wParams wS X yIn κ)).map Transcript.output =
        PMF.pure {0}) ∧
      (∀ κ, (ProbComp.eval (unbalancedFPSI wParams wS X yOut κ)).map Transcript.output =
        PMF.pure ∅) ∧
      (∀ κ t, t ∈ (ProbComp.eval (unbalancedFPSI wParams wS X yIn κ)).support → t.comm ≤ 64) ∧
      (∀ κ, ProbComp.eval (batchRun (repeatCPIR wS wParams.R) κ
          (repeatDB (spatialPartitionDB wParams X) wParams.R) (scheduleIdx wParams yOut)) =
        ProbComp.eval (batchRun (repeatCPIR wS wParams.R) κ
          (repeatDB (spatialPartitionDB wParams X') wParams.R) (scheduleIdx wParams yOut))) ∧
      rawCenterAt 1 X (coverCell 1 (yOut 0) fun _ => true) = some (X 1) ∧
      rawCenterAt 1 X' (coverCell 1 (yOut 0) fun _ => true) = none ∧
      distLinf (yOut 0) (X 1) = 2 ∧ 1 < distLinf (yOut 0) (X 1) := by
  intro X X' yIn yOut
  have hsep : IsSeparated 1 X := by
    unfold IsSeparated
    decide
  have hfaithIn : wParams.IsFaithfulOn yIn := by
    unfold UFPSIParams.IsFaithfulOn
    decide
  have hfaithOut : wParams.IsFaithfulOn yOut := by
    unfold UFPSIParams.IsFaithfulOn
    decide
  have hloadIn : ∀ c, (keysOfColor wParams yIn c).length ≤ wParams.R := by decide
  have hloadOut : ∀ c, (keysOfColor wParams yOut c).length ≤ wParams.R := by decide
  have hmatchIn : fuzzyMatch 1 X yIn = {0} := by decide
  have hmatchOut : fuzzyMatch 1 X yOut = ∅ := by decide
  have hmatchEq : fuzzyMatch 1 X yOut = fuzzyMatch 1 X' yOut := by decide
  have hdummyEq : ∀ c, wParams.ballBitDB X (wParams.dummy c).val =
      wParams.ballBitDB X' (wParams.dummy c).val := by decide
  have hScorr : ∀ c, (wS.proto c).IsCorrect := fun _ => isCorrect_downloadCPIR _
  have hScomm : ∀ c, (wS.proto c).HasCommBound
      fun _ => Fintype.card (colorFiber wParams.color c) :=
    fun _ => hasCommBound_downloadCPIR _
  have hcard : ∑ c : Fin 4, Fintype.card (colorFiber wParams.color c) = 64 := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv wParams.color)]
    decide
  refine ⟨hsep, fun c => ⟨hScorr c, isCompPrivate_downloadCPIR _⟩,
    fun κ => (unbalancedFPSI_correct wParams wS hScorr X hfaithIn hloadIn κ).trans
      (congrArg PMF.pure hmatchIn),
    fun κ => (unbalancedFPSI_correct wParams wS hScorr X hfaithOut hloadOut κ).trans
      (congrArg PMF.pure hmatchOut),
    fun κ t ht => ?_,
    fun κ => unbalancedFPSI_retrieval_sender_private wParams wS hScorr hfaithOut hmatchEq
      hdummyEq κ,
    by decide, by decide, by decide, by decide⟩
  have h := unbalancedFPSI_comm_bound wParams wS hScomm X yIn κ ht
  rw [hcard] at h
  simpa [wParams] using h

end Witness

end Cslib.Crypto.Protocols.UnbalancedFuzzyPSI
