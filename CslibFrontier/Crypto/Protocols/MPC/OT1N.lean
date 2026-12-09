/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT.Sequential

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# 1-out-of-`N` Oblivious Transfer from 1-out-of-2 Oblivious Transfer

**Standalone concrete reduction** (relates to #1212; motivated by [BrassardCrepeauRobert1987],
not claiming a primary-source-checked internal theorem locator): implements 1-out-of-`N`
oblivious transfer (`ot1NFunctionality (k + 2) M`) over any finite additive abelian group `M`
from `k + 1` sequential invocations of 1-out-of-2 oblivious transfer (`otSpec M`, via
`seqBatchOTSchedule (k + 1) M`), `k` uniform sender masks, and zero extra communication rounds,
with exact zero-error semi-honest privacy against all four static coalitions `I : Finset (Fin 2)`
and unrestricted `ProbComp` simulators (no `IsPPTOn` witness).

At `N = 4` and `M = Bool`, `ot1NSpec 4 Bool`, `ot1NAnswer`, `ot1NWorld 4 Bool`, and
`ot1NFunctionality 4 Bool` are definitionally equal to `ot14Spec`, `ot14Answer`, `ot14World`, and
`ot14World ()` from `CslibFrontier.Crypto.Protocols.MPC.SharedMul`, so `bcrOT1NProtocol 2 Bool`,
`bcrOT1NSim 2 Bool`, and `perfectSemiHonestPrivate_bcrOT1N 2 Bool` plug in directly with zero casts
(verified in `CslibFrontierTests.Crypto.MPCOT1N`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ot1NSpec`, `Cslib.Crypto.Protocols.MPC.ot1NAnswer`,
  `Cslib.Crypto.Protocols.MPC.ot1NWorld`, `Cslib.Crypto.Protocols.MPC.ot1NFunctionality`
* `Cslib.Crypto.Protocols.MPC.BCRCoins`, `Cslib.Crypto.Protocols.MPC.bcrOT1NProtocol`,
  `Cslib.Crypto.Protocols.MPC.bcrView`, `Cslib.Crypto.Protocols.MPC.bcrOT1NSim`

## Main results

* `Cslib.Crypto.Protocols.MPC.evalWith_bcrOT1NProtocol`: exact execution characterization.
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_bcrOT1N`: exact zero-error semi-honest
  privacy for all four static coalitions `I : Finset (Fin 2)` (use `.semiHonestAdvantage_eq_zero`
  for distinguishing advantage, and `oracleRounds_seqBatchOTSchedule` for the round count `k + 1`).

## References

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-Nothing Disclosure of
  Secrets*][BrassardCrepeauRobert1987].
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability

/-! ### General 1-out-of-`N` Oblivious Transfer Specification -/

/-- Two-party 1-out-of-`N` oblivious transfer oracle specification over message type `M`:
slot `0` (sender) submits an `N`-tuple `Fin N → M` and receives `Unit`; slot `1` (receiver)
submits an index `Fin N` and receives the selected message `M`. -/
@[expose, reducible] def ot1NSpec (N : ℕ) (M : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases (Fin N → M) (fun _ => Fin N)
  Answer _ := Fin.cases Unit (fun _ => M)

/-- Deterministic answer tuple for `ot1NSpec N M`: `()` to the sender (slot `0`) and
`q 0 (q 1)` to the receiver (slot `1`). -/
@[expose] def ot1NAnswer {N : ℕ} {M : Type}
    (q : (s : Fin 2) → (ot1NSpec N M).Query () s) (s : Fin 2) :
    (ot1NSpec N M).Answer () s :=
  Fin.cases () (fun _ => q 0 (q 1)) s

/-- Ideal memoryless oracle world for `ot1NSpec N M`. -/
@[expose] def ot1NWorld (N : ℕ) (M : Type) : MultiOracleWorld (ot1NSpec N M) :=
  fun _ q => pure (ot1NAnswer q)

/-- Ideal two-party 1-out-of-`N` oblivious transfer functionality over `M`. -/
@[expose] def ot1NFunctionality (N : ℕ) (M : Type) :
    Functionality 2 ((ot1NSpec N M).Query ()) ((ot1NSpec N M).Answer ()) :=
  Functionality.ofDeterministic ot1NAnswer

/-! ### Linear-Masking Reduction from 1-out-of-2 OT -/

/-- Private randomness types for `bcrOT1NProtocol k M`: the sender (party `0`) draws `k` uniform
masks `Fin k → M`, and the receiver (party `1`) uses no coins. -/
abbrev BCRCoins (k : ℕ) (M : Type) : Fin 2 → Type :=
  Fin.cases (Fin k → M) (fun _ => Unit)

private def bcrCoins {k : ℕ} {M : Type} (r : Fin k → M) (i : Fin 2) : BCRCoins k M i :=
  Fin.cases r (fun _ => ()) i

/-- Independent local coin samplers: party `0` samples `Fin k → M` uniformly, party `1` returns
`()`. -/
@[expose] noncomputable def bcrSampleCoins (k : ℕ) (M : Type) [Fintype M] [Nonempty M]
    (i : Fin 2) : ProbComp (BCRCoins k M i) :=
  Fin.cases (motive := fun i => ProbComp (BCRCoins k M i))
    (ProbComp.uniform (Fin k → M)) (fun _ => pure ()) i

/-- Cumulative sum of the first `j` sender masks: `∑_{u < j} r u`. -/
@[expose] def bcrPrefixMask {k : ℕ} {M : Type} [AddCommGroup M]
    (r : Fin k → M) (j : Fin (k + 1)) : M :=
  ∑ u : Fin k with u.val < j.val, r u

/-- Sender's pair of inputs to the `j`-th `otSpec M` call: for `j < k`,
`(m j + ∑_{u < j} r u, r j)`; for `j = k`, `(m k + ∑_{u < k} r u, m (k + 1) + ∑_{u < k} r u)`. -/
@[expose] def bcrSenderQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (m : Fin (k + 2) → M) (r : Fin k → M) : M × M :=
  (m j.castSucc + bcrPrefixMask r j,
    if h : j.val < k then r ⟨j.val, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j)

/-- Receiver's choice bit in the `j`-th `otSpec M` call: `decide (j < idx)`. -/
@[expose] def bcrReceiverQuery {k : ℕ} (j : Fin (k + 1)) (idx : Fin (k + 2)) : Bool :=
  decide (j.val < idx.val)

/-- Combined per-party query for round `j : Fin (k + 1)`. -/
@[expose] def bcrQuery {k : ℕ} {M : Type} [AddCommGroup M]
    (j : Fin (k + 1)) (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s → OTIn M s)
    (fun st => bcrSenderQuery j st.1 st.2)
    (fun _ st => bcrReceiverQuery j st.1) s

/-- Receiver's output reconstruction: at `j* = min idx k`, subtract the sum of earlier OT answers
from `ans j*`. -/
@[expose] def bcrReceiverOutput {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (ans : Fin (k + 1) → M) : M :=
  let jStar : Fin (k + 1) := ⟨min idx.val k, by omega⟩
  ans jStar - ∑ u : Fin k with u.val < jStar.val, ans u.castSucc

/-- Combined per-party output extraction. -/
@[expose] def bcrOutput {k : ℕ} {M : Type} [AddCommGroup M] (s : Fin 2) :
    (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s :=
  Fin.cases
    (motive := fun s => (ot1NSpec (k + 2) M).Query () s × BCRCoins k M s →
      (Fin (k + 1) → OTOut M s) → (ot1NSpec (k + 2) M).Answer () s)
    (fun _ _ => ())
    (fun _ st ans => bcrReceiverOutput (M := M) st.1 ans) s

/-- Linear-masking protocol realizing `ot1NFunctionality (k + 2) M` over any finite additive
abelian group `M` from `k + 1` sequential invocations of `otSpec M` and zero extra messages. -/
@[expose] noncomputable def bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    Protocol 2 (otSpec M) (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) where
  sampleCoins := bcrSampleCoins k M
  steps := seqOTSteps (k + 1) bcrQuery bcrOutput

/-! ### Exact Execution Characterization and Correctness -/

/-- The receiver's actual sequence of `k + 1` OT answers on inputs `(m, idx)` and masks `r`. -/
@[expose] def bcrReceiverRealAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (j : Fin (k + 1)) : M :=
  if j.val < idx.val then
    if h : j.val < k then r ⟨j.val, h⟩ else m ⟨k + 1, by omega⟩ + bcrPrefixMask r j
  else
    m j.castSucc + bcrPrefixMask r j

private theorem otOutputs_bcrQuery_one {k : ℕ} {M : Type} [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (j : Fin (k + 1)) :
    otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1 =
      bcrReceiverRealAns (x 0) (x 1) r j := by
  change (if decide (j.val < (x 1).val) then (bcrSenderQuery j (x 0) r).2
    else (bcrSenderQuery j (x 0) r).1) = bcrReceiverRealAns (x 0) (x 1) r j
  by_cases hlt : j.val < (x 1).val <;> simp [bcrSenderQuery, bcrReceiverRealAns, hlt]

private theorem bcrReceiverRealAns_at_jStar {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverRealAns m idx r ⟨min idx.val k, by omega⟩ =
      m idx + bcrPrefixMask r ⟨min idx.val k, by omega⟩ := by
  by_cases hle : idx.val ≤ k
  · have hmin : min idx.val k = idx.val := min_eq_left hle
    simp [bcrReceiverRealAns, hmin]
  · have hidx_eq : idx.val = k + 1 := by omega
    have hidx : (⟨k + 1, by omega⟩ : Fin (k + 2)) = idx := by ext; dsimp; omega
    simp [bcrReceiverRealAns, hidx_eq, hidx]

private theorem bcrReceiverRealAns_of_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M)
    (j : Fin (k + 1)) (hj : j.val < min idx.val k) :
    bcrReceiverRealAns m idx r j = r ⟨j.val, by omega⟩ := by
  have h1 : j.val < idx.val := by omega
  have h2 : j.val < k := by omega
  simp [bcrReceiverRealAns, h1, h2]

private theorem bcrReceiverOutput_realAns {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverOutput idx (bcrReceiverRealAns m idx r) = m idx := by
  unfold bcrReceiverOutput
  dsimp only
  rw [bcrReceiverRealAns_at_jStar]
  have hsum : (∑ u : Fin k with u.val < min idx.val k, bcrReceiverRealAns m idx r u.castSucc) =
      bcrPrefixMask r ⟨min idx.val k, by omega⟩ :=
    Finset.sum_congr rfl fun u hu => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact bcrReceiverRealAns_of_lt m idx r u.castSucc hu
  rw [hsum, add_sub_cancel_right]

/-- Honest view of party `i` in `bcrOT1NProtocol k M` on inputs `x` and sender masks `r`. -/
@[expose] def bcrView (k : ℕ) (M : Type) [AddCommGroup M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i)
    (r : Fin k → M) (i : Fin 2) :
    PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) (seqBatchOTSchedule (k + 1) M) i :=
  Fin.cases
    (motive := fun i => PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
      (seqBatchOTSchedule (k + 1) M) i)
    ⟨x 0, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩
    (fun | ⟨0, _⟩ => ⟨x 1, (), seqOTReceived (k + 1) 1
      (bcrReceiverRealAns (M := M) (x 0) (x 1) r)⟩) i

private theorem eval_pi_bcrSampleCoins (k : ℕ) (M : Type) [Fintype M] [Nonempty M] :
    ProbComp.eval (OracleComp.pi (bcrSampleCoins k M)) =
      (PMF.uniformOfFintype (Fin k → M)).map bcrCoins := by
  rw [OracleComp.pi_succ, ProbComp.eval_bind, PMF.map]
  refine congr (congrArg PMF.bind (ProbComp.eval_uniform (Fin k → M))) (funext fun r => ?_)
  have h1 : ProbComp.eval (OracleComp.pi fun i : Fin 1 => bcrSampleCoins k M i.succ) =
      PMF.pure (Fin.cons (α := fun j : Fin 1 => BCRCoins k M j.succ) () fun i => i.elim0) := by
    rw [OracleComp.pi_succ, ProbComp.eval_bind, OracleComp.pi_zero]
    change (ProbComp.eval (pure ())).bind (fun a : Unit =>
      ProbComp.eval (Fin.cons (α := fun j : Fin 1 => BCRCoins k M j.succ) a <$>
        pure (fun i : Fin 0 => i.elim0))) = _
    simp only [pmf_norm]
  rw [ProbComp.eval_map, h1, PMF.pure_map]
  exact congrArg PMF.pure (funext (β := BCRCoins k M) fun i => by fin_cases i <;> rfl)

/-- Exact characterization of `bcrOT1NProtocol k M` in `otWorld M`: sampling `r : Fin k → M`
uniformly determines both parties' views (`bcrView k M x r`) and yields `ot1NAnswer x`. -/
theorem evalWith_bcrOT1NProtocol (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (x : (i : Fin 2) → (ot1NSpec (k + 2) M).Query () i) :
    (bcrOT1NProtocol k M).evalWith (otWorld M) x =
      (PMF.uniformOfFintype (Fin k → M)).map fun r => (bcrView k M x r, ot1NAnswer x) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (bcrSampleCoins k M))).bind _ = _
  rw [eval_pi_bcrSampleCoins, PMF.bind_map, PMF.map]
  congr 1
  funext r
  dsimp only [Function.comp_def, bcrOT1NProtocol]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  have hview : (fun i =>
      (⟨x i, bcrCoins r i,
        seqOTReceived (k + 1) i fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) i⟩ :
        PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
          (seqBatchOTSchedule (k + 1) M) i)) =
      bcrView k M x r := by
    funext i
    fin_cases i
    · rfl
    · simp only [bcrView, bcrCoins]
      congr 1
      exact congrArg (seqOTReceived (k + 1) 1) (funext (otOutputs_bcrQuery_one x r))
  refine Prod.ext hview ?_
  funext i
  dsimp only [Protocol.outputOfView]
  rw [outputAt_seqOTSteps]
  fin_cases i
  · rfl
  · change bcrReceiverOutput (M := M) (x 1)
        (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) = x 0 (x 1)
    rw [show (fun j => otOutputs (fun s => bcrQuery j s (x s, bcrCoins r s)) 1) =
        bcrReceiverRealAns (x 0) (x 1) r from funext (otOutputs_bcrQuery_one x r)]
    exact bcrReceiverOutput_realAns (x 0) (x 1) r

/-! ### Closed-Form Lower-Unitriangular Affine Bijection on Sender Masks -/

private def bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) (t : Fin k) : M :=
  if t.val < min idx.val k then
    r t
  else
    m ⟨t.val + 1, by omega⟩ + ∑ u : Fin k with u.val ≤ t.val, r u

private theorem sum_le_eq_add_sum_lt {k : ℕ} {M : Type} [AddCommGroup M]
    (f : Fin k → M) (t : Fin k) :
    (∑ u : Fin k with u.val ≤ t.val, f u) = f t + ∑ u : Fin k with u.val < t.val, f u := by
  have hfilter : (Finset.univ.filter fun u : Fin k => u.val ≤ t.val) =
      insert t (Finset.univ.filter fun u : Fin k => u.val < t.val) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert]
  simp

private theorem bcrMaskForward_injective {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) :
    Function.Injective (bcrMaskForward m idx) := by
  intro r₁ r₂ h
  suffices ∀ n (hn : n < k), r₁ ⟨n, hn⟩ = r₂ ⟨n, hn⟩ from funext fun t => this t.val t.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have ht := congrFun h ⟨n, hn⟩
    unfold bcrMaskForward at ht
    by_cases hlt : n < min idx.val k
    · simpa [hlt] using ht
    · simp only [hlt, ↓reduceIte, add_right_inj] at ht
      rw [sum_le_eq_add_sum_lt r₁ ⟨n, hn⟩, sum_le_eq_add_sum_lt r₂ ⟨n, hn⟩] at ht
      have hpre : (∑ u : Fin k with u.val < n, r₁ u) = ∑ u : Fin k with u.val < n, r₂ u :=
        Finset.sum_congr rfl fun u hu =>
          ih u.val (Finset.mem_filter.mp hu).2 u.isLt
      exact add_right_cancel (hpre ▸ ht)

private noncomputable def bcrMaskEquiv {k : ℕ} {M : Type} [AddCommGroup M] [Fintype M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) : (Fin k → M) ≃ (Fin k → M) :=
  Equiv.ofBijective (bcrMaskForward m idx)
    (Finite.injective_iff_bijective.mp (bcrMaskForward_injective m idx))

/-! ### All-Coalition Simulator and Perfect Semi-Honest Privacy -/

/-- Simulated receiver OT answers built solely from receiver input `idx`, ideal output `y`, and
`k` uniform group elements `z : Fin k → M`. -/
@[expose] def bcrReceiverSimAns {k : ℕ} {M : Type} [AddCommGroup M]
    (idx : Fin (k + 2)) (y : M) (z : Fin k → M) (j : Fin (k + 1)) : M :=
  if hlt : j.val < min idx.val k then
    z ⟨j.val, by omega⟩
  else if heq : j.val = min idx.val k then
    y + ∑ u : Fin k with u.val < min idx.val k, z u
  else
    z ⟨j.val - 1, by omega⟩

private theorem bcrReceiverSimAns_bcrMaskForward {k : ℕ} {M : Type} [AddCommGroup M]
    (m : Fin (k + 2) → M) (idx : Fin (k + 2)) (r : Fin k → M) :
    bcrReceiverSimAns idx (m idx) (bcrMaskForward m idx r) =
      bcrReceiverRealAns m idx r := by
  funext j
  unfold bcrReceiverSimAns
  split_ifs with hlt heq
  · rw [bcrReceiverRealAns_of_lt m idx r j hlt]
    simp [bcrMaskForward, hlt]
  · rw [show j = ⟨min idx.val k, by omega⟩ from Fin.ext heq, bcrReceiverRealAns_at_jStar]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [bcrMaskForward, hu]
  · have hnot_idx : ¬ j.val < idx.val := by omega
    have hnot_prev : ¬ (j.val - 1) < min idx.val k := by omega
    have hidx_eq : (⟨(j.val - 1) + 1, by omega⟩ : Fin (k + 2)) = j.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    simp only [bcrMaskForward, hnot_prev, ↓reduceIte, hidx_eq, bcrReceiverRealAns, hnot_idx]
    unfold bcrPrefixMask
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- All-coalition simulator for `bcrOT1NProtocol k M` covering every static `I : Finset (Fin 2)`. -/
@[expose] noncomputable def bcrOT1NSim (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M]
    (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule (k + 1) M)
      ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M) ((ot1NSpec (k + 2) M).Answer ()) I :=
  fun xI yI =>
    if h0 : (0 : Fin 2) ∈ I then
      if h1 : (1 : Fin 2) ∈ I then do
        let r ← ProbComp.uniform (Fin k → M)
        return fun i => bcrView k M (Fin.cases (xI ⟨0, h0⟩) (fun _ => xI ⟨1, h1⟩)) r i.val
      else do
        let r ← ProbComp.uniform (Fin k → M)
        return fun ⟨i, hi⟩ =>
          have h : i = 0 := by
            fin_cases i
            · rfl
            · exact absurd hi h1
          h ▸ (⟨xI ⟨0, h0⟩, r, seqOTReceived (k + 1) 0 (fun _ => ())⟩ :
            PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
              (seqBatchOTSchedule (k + 1) M) 0)
    else if h1 : (1 : Fin 2) ∈ I then do
      let z ← ProbComp.uniform (Fin k → M)
      return fun ⟨i, hi⟩ =>
        have h : i = 1 := by
          fin_cases i
          · exact absurd hi h0
          · rfl
        h ▸ (⟨xI ⟨1, h1⟩, (), seqOTReceived (k + 1) 1
          (bcrReceiverSimAns (M := M) (xI ⟨1, h1⟩) (yI ⟨1, h1⟩) z)⟩ :
          PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
            (seqBatchOTSchedule (k + 1) M) 1)
    else
      pure fun ⟨i, hi⟩ => False.elim (by
        fin_cases i
        · exact h0 hi
        · exact h1 hi)

/-- Perfect semi-honest privacy of `bcrOT1NProtocol k M` realizing `ot1NFunctionality (k + 2) M`
in `otWorld M` against every static coalition `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_bcrOT1N (k : ℕ) (M : Type) [AddCommGroup M] [Fintype M] :
    PerfectSemiHonestPrivate (bcrOT1NProtocol k M) (otWorld M)
      (ot1NFunctionality (k + 2) M) (bcrOT1NSim k M) := by
  refine perfectSemiHonestPrivate_of_deterministic _ _ _ _ ?_ ?_
  · intro I x
    rw [evalWith_bcrOT1NProtocol, PMF.map_comp]
    unfold bcrOT1NSim
    by_cases h0 : (0 : Fin 2) ∈ I <;> by_cases h1 : (1 : Fin 2) ∈ I
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      congr 1
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      refine congrArg _ (funext fun r => congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_))
      fin_cases i
      · rfl
      · exact absurd hi h1
    · simp only [h0, h1, ↓reduceDIte, pmf_norm, ProbComp.eval_uniform]
      rw [PMF.map]
      relabel_uniform (bcrMaskEquiv (x 0) (x 1)).symm with r
      refine congrArg PMF.pure (funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact absurd hi h0
      · exact congrArg
          (fun ans => (⟨x 1, (), seqOTReceived (k + 1) 1 ans⟩ :
            PartyView ((ot1NSpec (k + 2) M).Query ()) (BCRCoins k M)
              (seqBatchOTSchedule (k + 1) M) 1))
          (by
            have h := bcrReceiverSimAns_bcrMaskForward (x 0) (x 1)
              ((bcrMaskEquiv (x 0) (x 1)).symm r)
            rwa [show bcrMaskForward (x 0) (x 1) ((bcrMaskEquiv (x 0) (x 1)).symm r) = r from
              (bcrMaskEquiv (x 0) (x 1)).apply_symm_apply r] at h)
    · simp only [h0, h1, ↓reduceDIte, ProbComp.eval_pure]
      refine (PMF.map_const (PMF.uniformOfFintype (Fin k → M)) _).symm.trans ?_
      refine congrArg (fun f => PMF.map f _) (funext fun _ => funext fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact absurd hi h0
      · exact absurd hi h1
  · intro x r hr
    rw [evalWith_bcrOT1NProtocol] at hr
    rcases (PMF.mem_support_map_iff _ _ _).mp hr with ⟨_, _, hEq⟩
    exact (congrArg Prod.snd hEq).symm

end Cslib.Crypto.Protocols.MPC
