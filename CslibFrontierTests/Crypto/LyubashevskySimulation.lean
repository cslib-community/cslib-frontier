/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.View
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.RandomOracle
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Programming
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Commitment
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Extraction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Lyubashevsky.Signature.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm

/-!
# Lyubashevsky Random-Oracle, Programming, Commitment, Extraction, and Simulation Tests

Consolidated tests for Lyubashevsky view indistinguishability, random-oracle abort handling,
programming, commitment collisions, extraction, and signing-simulation equivalence.
-/

set_option linter.privateModule false

section


open Cslib Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal _root_.Matrix

namespace LyubashevskyViewTests

def A : Matrix (Fin 1) (Fin 2) (ZMod 17) := Matrix.of fun _ j => if j = 0 then 1 else 0

def secret : Matrix (Fin 2) (Fin 1) ℤ := Matrix.of fun i _ => if i = 1 then 1 else 0

def key : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17) := (A, 0)

noncomputable def P := lyubashevsky 1 2 1 17 3 1

def challenge (w : Fin 1 → ZMod 17) : BitString 1 := fun _ => decide (w 0 = 0)

theorem zero_valid : lyubashevskyRelation 1 0 key := by
  constructor
  · simp [key]
  · intro i j
    norm_num

theorem secret_valid : lyubashevskyRelation 1 secret key := by
  constructor
  · ext i j
    simp [key, A, secret, Matrix.mul_apply]
  · intro i j
    simp only [secret, Matrix.of_apply]
    split_ifs <;> norm_num

example : secret ≠ 0 := by
  intro h
  have hi := congrArg (fun S : Matrix (Fin 2) (Fin 1) ℤ => S 1 0) h
  norm_num [secret] at hi

example : challenge 0 0 = true ∧ challenge 1 0 = false := by decide

/-- The two witnesses yield the same law even when the commitment chooses the challenge. -/
example :
    ((P.commit 0 key).map fun ts => (ts.1, P.respond 0 key ts.2 (challenge ts.1))) =
    (P.commit secret key).map fun ts => (ts.1, P.respond secret key ts.2 (challenge ts.1)) :=
  lyubashevsky_attempt_view_eq (by decide) (by decide) zero_valid secret_valid challenge

/-- A nonzero commitment is retained on an aborted attempt with positive probability. -/
example : 0 < ((P.commit 0 key).map fun ts =>
    (ts.1, P.respond 0 key ts.2 (challenge ts.1))) (1, none) := by
  apply (PMF.apply_pos_iff _ _).mpr
  simp only [P, lyubashevsky, PMF.map_comp, Function.comp_def]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨![1, 3], (mem_support_uniformOfFinset_iff _ _).mpr ?_, ?_⟩
  · rw [mem_intBox]
    intro i
    fin_cases i <;> norm_num
  · norm_num [key, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mem_intBox,
      Fin.forall_fin_two]
    funext i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Successful responses also have positive probability in the same fixture. -/
example : 0 < ((P.commit 0 key).map fun ts =>
    (ts.1, P.respond 0 key ts.2 (challenge ts.1))) (0, some 0) := by
  apply (PMF.apply_pos_iff _ _).mpr
  simp only [P, lyubashevsky, PMF.map_comp, Function.comp_def]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨0, (mem_support_uniformOfFinset_iff _ _).mpr (zero_mem_intBox 3), ?_⟩
  norm_num
  funext i
  simp [Matrix.mulVec, dotProduct]

example :
    fsAbortSignBounded P (fun pair : Unit × (Fin 1 → ZMod 17) => challenge pair.2) 3 0 key () =
      fsAbortSignBounded P (fun pair : Unit × (Fin 1 → ZMod 17) => challenge pair.2)
        3 secret key () :=
  lyubashevskySignBounded_witness_eq (by decide) (by decide) zero_valid secret_valid _ () 3

end LyubashevskyViewTests

end

section


open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol ROMSignature
open LyubashevskyViewTests

namespace LyubashevskyRandomOracleTests

abbrev Query := Unit × (Fin 1 → ZMod 17)
abbrev Digest := BitString 1
abbrev Cache := List (Query × Digest)

noncomputable abbrev protocol := lyubashevsky 1 2 1 17 3 1

def badCoins : (Fin 1 → ZMod 17) × (Fin 2 → ℤ) := (1, ![1, 3])

theorem respond_bad (c : Digest) : protocol.respond 0 key ![1, 3] c = none := by
  simp only [protocol, lyubashevsky, Matrix.zero_mulVec, add_zero]
  norm_num [mem_intBox, Fin.forall_fin_two]

theorem respond_good (c : Digest) : protocol.respond 0 key (0 : Fin 2 → ℤ) c = some 0 := by
  simp [protocol, lyubashevsky]

/-- The abort fixture is an actual possible commitment and mask, with nonzero public matrix. -/
theorem bad_coins_mem : badCoins ∈ (protocol.commit 0 key).support := by
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨![1, 3], (mem_support_uniformOfFinset_iff _ _).mpr ?_, ?_⟩
  · rw [mem_intBox]
    intro i
    fin_cases i <;> norm_num
  · apply Prod.ext
    · funext i
      norm_num [key, A, badCoins, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rfl

private theorem oracle_run (q : Query) (cache : Cache) :
    (oracle Digest q).run cache = memoize (fun _ => PMF.uniformOfFintype Digest) q cache := rfl

/-- An aborted new hash query is still sampled and stored in the actual final cache. -/
theorem abort_new_query :
    (interpret (oracle Digest)
      (fiatShamirAbortSign protocol (0, key) () 1 (fun _ => badCoins))).run [] =
    (PMF.uniformOfFintype Digest).map fun c => (none, [(((), 1), c)]) := by
  simp [fiatShamirAbortSign, oracle_run, memoize, PMF.map, respond_bad, badCoins,
    Function.comp_def]

/-- Repeating that aborted point reuses its first digest: two calls leave only one cache entry. -/
theorem repeated_abort_query :
    (interpret (oracle Digest)
      (fiatShamirAbortSign protocol (0, key) () 2 (fun _ => badCoins))).run [] =
    (PMF.uniformOfFintype Digest).map fun c => (none, [(((), 1), c)]) := by
  simp [fiatShamirAbortSign, oracle_run, memoize, PMF.map, respond_bad, badCoins,
    Fin.tail, Function.comp_def]

/-- A later external query reads exactly the digest stored by the aborted attempt. -/
example : (do
    let signed ← (interpret (oracle Digest)
      (fiatShamirAbortSign protocol (0, key) () 1 (fun _ => badCoins))).run []
    let answer ← (oracle Digest ((), 1)).run signed.2
    return (signed, answer)) =
    (PMF.uniformOfFintype Digest).map fun c =>
      ((none, [(((), 1), c)]), (c, [(((), 1), c)])) := by
  rw [abort_new_query]
  simp [oracle_run, memoize, PMF.map, Function.comp_def]

/-- The actual sampled signer has positive probability of this retained aborted cache entry. -/
example :
    0 < (((lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 1).signCoins (0, key) ()).bind
      fun coins => (interpret (oracle Digest)
        ((lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 1).sign (0, key) () coins)).run [])
      (none, [(((), 1), fun _ => false)]) := by
  apply (PMF.apply_pos_iff _ _).mpr
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨fun _ => badCoins, ?_, ?_⟩
  · exact (mem_support_iid_iff _ _).mpr fun _ => bad_coins_mem
  · change (none, [(((), 1), fun _ => false)]) ∈
      ((interpret (oracle Digest)
        (fiatShamirAbortSign protocol (0, key) () 1 (fun _ => badCoins))).run []).support
    rw [abort_new_query]
    exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨fun _ => false, by simp, rfl⟩

/-- A success does not stop later hash effects. Both different points are retained, and the
returned signature is the earlier success even though the later attempt aborts. -/
theorem success_then_abort :
    (interpret (oracle Digest)
      (fiatShamirAbortSign protocol (0, key) () 2
        ![(0, (0 : Fin 2 → ℤ)), badCoins])).run [] = do
        let c₀ ← PMF.uniformOfFintype Digest
        let c₁ ← PMF.uniformOfFintype Digest
        return (some (0, 0), [(((), 1), c₁), (((), 0), c₀)]) := by
  simp [fiatShamirAbortSign, oracle_run, memoize, PMF.map, respond_good,
    badCoins, List.lookup_cons, Function.comp_def,
    show (((), (1 : Fin 1 → ZMod 17)) == ((), 0)) = false by decide]

/-- Both masks in the success-then-abort execution can actually be sampled honestly. -/
example : ![(0, (0 : Fin 2 → ℤ)), badCoins] ∈ (iid (protocol.commit 0 key) 2).support := by
  apply (mem_support_iid_iff (protocol.commit 0 key) _).mpr
  intro i
  fin_cases i
  · apply (PMF.mem_support_map_iff _ _ _).mpr
    refine ⟨0, (mem_support_uniformOfFinset_iff _ _).mpr (zero_mem_intBox 3), ?_⟩
    simp [protocol, lyubashevsky]
  · exact bad_coins_mem

/-- Optional aborts are explicitly rejected, so this is not a total-correctness assertion. -/
example : (lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 2).verify key () none =
    (pure false : OracleComp (fun _ : Query => Digest) Bool) := rfl

/-- Zero attempts abort without changing the cache, but the requested message is logged. -/
example (cache : Cache) (log : List Unit) :
    handler (lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 0) (0, key) (.inl ())
      (cache, log) = PMF.pure (none, (cache, () :: log)) := by
  simp [handler, lyubashevskyROMSignature, fiatShamirAbort, iid, fiatShamirAbortSign]

/-- Distinct valid witnesses of this nonzero public matrix give the same full adaptive view. -/
example {α : Type}
    (program : OracleComp (ForgerSpec Unit Query
      (Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) Digest) α)
    (cache : Cache) (log : List Unit) :
    (interpret (handler (lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 3)
      (0, key)) program).run (cache, log) =
    (interpret (handler (lyubashevskyROMSignature Unit 1 2 1 17 1 3 1 3)
      (secret, key)) program).run (cache, log) :=
  lyubashevskyROMSignature_forger_run_eq (by decide) (by decide) zero_valid secret_valid
    program (cache, log)

end LyubashevskyRandomOracleTests

end

section


open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol ROMSignature
open scoped ENNReal

open LyubashevskyViewTests LyubashevskyRandomOracleTests

namespace LyubashevskyProgrammingTests

noncomputable def program (point : Query) : StateT Cache PMF Digest := fun cache =>
  (PMF.uniformOfFintype Digest).map fun c => (c, (point, c) :: cache)

private theorem program_run (q : Query) (cache : Cache) :
    (program q).run cache =
      (PMF.uniformOfFintype Digest).map (fun c => (c, (q, c) :: cache)) := rfl

private theorem oracle_run (q : Query) (cache : Cache) :
    (oracle Digest q).run cache = memoize (fun _ => PMF.uniformOfFintype Digest) q cache := rfl

/-- Neither handler performs any query when the actual signer is given zero attempts. -/
example (cache : Cache) :
    ((iid (protocol.commit 0 key) 0).bind fun coins =>
      (interpret (oracle Digest) (fiatShamirAbortSign protocol (0, key) () 0 coins)).run
        cache) =
    ((iid (protocol.commit 0 key) 0).bind fun coins =>
      (interpret program (fiatShamirAbortSign protocol (0, key) () 0 coins)).run cache) := by
  simp [iid, fiatShamirAbortSign]

/-- At an empty cache, one actual sampled signing attempt has exactly the same full law. -/
example :
    ((iid (protocol.commit 0 key) 1).bind fun coins =>
      (interpret (oracle Digest)
        (fiatShamirAbortSign protocol (0, key) () 1 coins)).run []) =
    ((iid (protocol.commit 0 key) 1).bind fun coins =>
      (interpret program (fiatShamirAbortSign protocol (0, key) () 1 coins)).run []) := by
  simp [fiatShamirAbortSign, oracle_run, memoize, program_run, PMF.map,
    Function.comp_def]

/-- Programming retains the commitment even when this supported attempt aborts. -/
example :
    (interpret program
      (fiatShamirAbortSign protocol (0, key) () 1 (fun _ => badCoins))).run [] =
    (PMF.uniformOfFintype Digest).map fun c => (none, [(((), 1), c)]) := by
  simp [fiatShamirAbortSign, program_run, PMF.map, respond_bad, badCoins,
    Function.comp_def]

/-- A repeated point is still read after first success: memoization retains one digest. -/
theorem read_repeated_success :
    (interpret (oracle Digest)
      (fiatShamirAbortSign protocol (0, key) () 2 (fun _ => (0, (0 : Fin 2 → ℤ))))).run [] =
    (PMF.uniformOfFintype Digest).map fun c => (some (0, 0), [(((), 0), c)]) := by
  simp [fiatShamirAbortSign, oracle_run, memoize, PMF.map, respond_good,
    Fin.tail, Function.comp_def]

/-- Programming samples again and retains both entries after the first success. The newer
entry can disagree with the earlier digest, which is exactly the collision being charged. -/
theorem program_repeated_success :
    (interpret program
      (fiatShamirAbortSign protocol (0, key) () 2
        (fun _ => (0, (0 : Fin 2 → ℤ))))).run [] = do
      let c₀ ← PMF.uniformOfFintype Digest
      let c₁ ← PMF.uniformOfFintype Digest
      return (some (0, 0), [(((), 0), c₁), (((), 0), c₀)]) := by
  simp [fiatShamirAbortSign, program_run, PMF.map, respond_good,
    Fin.tail, Function.comp_def]

/-- The collision path is supported by the real mask sampler, not an impossible coin tape. -/
example : (fun _ : Fin 2 => (0, (0 : Fin 2 → ℤ))) ∈ (iid (protocol.commit 0 key) 2).support := by
  apply (mem_support_iid_iff _ _).mpr
  intro i
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨0, (mem_support_uniformOfFinset_iff _ _).mpr (zero_mem_intBox 3), ?_⟩
  simp [protocol, lyubashevsky]

/-- Distinct programmed digests after success occur with positive probability. -/
example : 0 < ((interpret program
    (fiatShamirAbortSign protocol (0, key) () 2 (fun _ => (0, (0 : Fin 2 → ℤ))))).run [])
      (some (0, 0), [(((), 0), fun _ => true), (((), 0), fun _ => false)]) := by
  rw [program_repeated_success]
  apply (PMF.apply_pos_iff _ _).mpr
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  exact ⟨fun _ => false, by simp,
    fun _ => true, by simp, rfl⟩

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev Mat := Matrix (Fin 1) (Fin 8) (ZMod 17)

/-- This client uses the canonical scheme's actual coin law and signing program. -/
noncomputable def signingRun (answer : Query → StateT Cache PMF Digest) := do
  let A ← PMF.uniformOfFintype Mat
  let coins ← (lyubashevskyROMSignature Unit 1 8 1 17 1 3 1 2).signCoins (0, (A, 0)) ()
  let out ← (interpret answer
    ((lyubashevskyROMSignature Unit 1 8 1 17 1 3 1 2).sign (0, (A, 0)) () coins)).run []
  return (A, out)

/-- The actual averaged two-attempt laws have a nontrivial bound, including full caches. -/
example : CloseTo (signingRun (oracle Digest)) (signingRun program) (1 / 10) := by
  have h := (closeTo_lyubashevskySign_program 1 8 1 17 3 1 2 0 (by decide)
    (fun _ => PMF.pure ()) (fun _ => 0) (fun _ _ => 0) (fun _ => ()) (fun _ => [])
    (by intro A h hh; simp)).map (fun out => (out.1, out.2.2))
  have he : (∑ j ∈ Finset.range 2, ((0 + j : ℕ) / (17 : ℝ≥0∞) ^ 1 +
      ENNReal.ofReal (Real.sqrt ((17 : ℝ) ^ 1 / ((2 * 3 + 1 : ℕ) : ℝ) ^ 8) / 2))) ≤
      1 / 10 := by
    have hs : Real.sqrt ((17 : ℝ) / 7 ^ 8) / 2 ≤ 1 / 1000 := by
      have ht : Real.sqrt ((17 : ℝ) / 7 ^ 8) ≤ 1 / 500 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.cast_ofNat, pow_one, Nat.reduceMul, Nat.reduceAdd]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    have hz : 0 ≤ Real.sqrt ((17 : ℝ) / 7 ^ 8) / 2 := by positivity
    norm_num only [Nat.reducePow] at hs hz
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_ofReal hz,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_zero, ENNReal.toReal_ofNat,
      zero_div, zero_add]
    linarith
  have h' := h.mono he
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.map_bind, PMF.pure_map] at h'
  unfold signingRun program
  simpa only [lyubashevskyROMSignature, fiatShamirAbort, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind] using h'

end LyubashevskyProgrammingTests

end

section

namespace CslibFrontierTests.Crypto.LyubashevskyCommitment

open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SigmaProtocol
open scoped Matrix ENNReal

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev Mat := Matrix (Fin 1) (Fin 8) (ZMod 17)

def secret : Matrix (Fin 8) (Fin 1) ℤ := Matrix.of fun _ _ => 1

def publicPart (A : Mat) : Matrix (Fin 1) (Fin 1) (ZMod 17) := A * secret.map Int.cast

def cache : List ((Unit × (Fin 1 → ZMod 17)) × Bool) := [(((), 0), false)]

noncomputable def hitAt (A : Mat) : PMF Bool :=
  ((lyubashevsky 1 8 1 17 3 1).commit secret (A, publicPart A)).map
    (fun view => (cache.lookup ((), view.1)).isSome)

noncomputable def realHit : PMF Bool := do
  let A ← PMF.uniformOfFintype Mat
  hitAt A

theorem zero_matrix_hit : hitAt 0 = PMF.pure true := by
  simp only [hitAt, lyubashevsky, Matrix.zero_mulVec, PMF.map_comp, Function.comp_def,
    cache, List.lookup_cons_self, Option.isSome_some]
  exact PMF.map_const _ _

theorem hitAt_positive (A : Mat) : 0 < hitAt A true := by
  apply bot_lt_iff_ne_bot.mpr
  apply (PMF.mem_support_iff _ _).mp
  simp only [hitAt, lyubashevsky, PMF.map_comp, Function.comp_def]
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨0, (mem_support_uniformOfFinset_iff _ _).mpr (zero_mem_intBox 3), ?_⟩
  have hz : A *ᵥ (fun _ => (0 : ZMod 17)) = 0 := Matrix.mulVec_zero A
  simp only [Pi.zero_apply, Int.cast_zero, hz, cache, List.lookup_cons_self, Option.isSome_some]

theorem realHit_positive : 0 < realHit true := by
  apply bot_lt_iff_ne_bot.mpr
  apply (PMF.mem_support_iff _ _).mp
  change true ∈ ((PMF.uniformOfFintype Mat).bind hitAt).support
  apply (PMF.mem_support_bind_iff _ _ _).mpr
  refine ⟨0, mem_support_uniformOfFintype 0, ?_⟩
  rw [zero_matrix_hit]
  simp

def nonzeroMatrix : Mat := Matrix.of fun _ j => if j = 0 then 1 else 0

example : nonzeroMatrix ≠ 0 := by
  intro h
  have hentry := congrArg (fun A : Mat => A 0 0) h
  norm_num [nonzeroMatrix] at hentry

example : 0 < hitAt nonzeroMatrix true := hitAt_positive _

theorem realHit_le : (realHit true).toReal ≤ 3 / 50 := by
  have h := lyubashevsky_commit_lookup_le 1 8 1 17 3 1 1 (by decide)
    (fun _ => PMF.pure ()) (fun _ => secret) (fun A _ => publicPart A)
    (fun _ => ()) (fun _ => cache) (by intro A h hh; simp [cache])
  have hreal : realHit true ≤ (1 : ℝ≥0∞) / 17 +
      ENNReal.ofReal (Real.sqrt ((17 : ℝ) / 7 ^ 8) / 2) := by
    norm_num only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.pure_bind, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, pow_one] at h
    simpa only [realHit, hitAt, PMF.map, PMF.monad_bind_eq_bind, Function.comp_def,
      show (7 : ℝ) ^ 8 = 5764801 by norm_num] using h
  have hs : Real.sqrt ((17 : ℝ) / 7 ^ 8) / 2 ≤ 1 / 1000 := by
    have ht : Real.sqrt ((17 : ℝ) / 7 ^ 8) ≤ 1 / 500 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hsmall : realHit true ≤ (1 : ℝ≥0∞) / 17 + ENNReal.ofReal (1 / 1000) :=
    hreal.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hs))
  have ht := ENNReal.toReal_mono (by finiteness) hsmall
  norm_num [ENNReal.toReal_add] at ht
  linarith

example :
    (do
      let A ← PMF.uniformOfFintype Mat
      let view ← (lyubashevsky 1 8 1 17 3 1).commit secret (A, publicPart A)
      return ([] : List ((Unit × (Fin 1 → ZMod 17)) × Bool)).lookup
        ((), view.1) |>.isSome) = PMF.pure false := by
  simp only [List.lookup_nil, Option.isSome_none, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_const]

example :
    (do
      let A ← PMF.uniformOfFintype Mat
      let view ← lyubashevskySimulate 1 8 1 17 3 3 (A, publicPart A) (fun _ => true)
      return view.any (fun wz : (Fin 1 → ZMod 17) × (Fin 8 → ℤ) =>
        (cache.lookup ((), wz.1)).isSome)) true ≤
      ((1 : ℝ≥0∞) / 7) ^ 8 *
        (1 / 17 + ENNReal.ofReal (Real.sqrt (17 : ℝ) / 2)) := by
  have h := lyubashevskySimulate_lookup_le 1 8 1 17 3 3 1 (by decide) (by decide)
    (fun _ => PMF.pure ()) (fun A _ => publicPart A) (fun _ _ => true)
    (fun _ => ()) (fun _ => cache) (by intro A h hh; simp [cache])
  norm_num only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, pow_one, one_pow, div_one] at h
  exact h

-- The sampled history retains A and fresh public randomness. Both the cache target and the
-- simulator shift depend on that history; neither can depend on the later sampled response.
example :
    (do
      let A ← PMF.uniformOfFintype Mat
      let h ← (PMF.uniformOfFintype Bool).map (A, ·)
      let view ← lyubashevskySimulate 1 8 1 17 3 1
        (A, if h.2 then publicPart h.1 else 0) (fun _ => true)
      return view.any (fun wz : (Fin 1 → ZMod 17) × (Fin 8 → ℤ) =>
        ([((h.2, h.1 *ᵥ (fun _ => 1)), false)].lookup (h.2, wz.1)).isSome)) true ≤
      ((2 * (3 - 1) + 1 : ℕ) / (2 * 3 + 1 : ℝ≥0∞)) ^ 8 *
        (1 / (17 : ℝ≥0∞) ^ 1 + ENNReal.ofReal
          (Real.sqrt ((17 : ℝ) ^ 1 / ((2 * (3 - 1) + 1 : ℕ) : ℝ) ^ 8) / 2)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    lyubashevskySimulate_lookup_le 1 8 1 17 3 1 1 (by decide) (by decide)
    (fun A => (PMF.uniformOfFintype Bool).map (A, ·))
    (fun _ h => if h.2 then publicPart h.1 else 0) (fun _ _ => true) Prod.snd
    (fun h => [((h.2, h.1 *ᵥ (fun _ => 1)), false)]) (by intro A h hh; exact le_rfl)

example :
    (do
      let A ← PMF.uniformOfFintype (Matrix (Fin 0) (Fin 1) (ZMod 17))
      let view ← (lyubashevsky 0 1 1 17 3 1).commit 0 (A, 0)
      return ([(((), 0), false)] : List ((Unit × (Fin 0 → ZMod 17)) × Bool)).lookup
        ((), view.1) |>.isSome) = PMF.pure true := by
  have hw (w : Fin 0 → ZMod 17) : w = 0 := Subsingleton.elim _ _
  simp only [hw, List.lookup_cons_self, Option.isSome_some, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_const]

end CslibFrontierTests.Crypto.LyubashevskyCommitment

end

section

open Cslib Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol
open scoped ENNReal _root_.Matrix

namespace LyubashevskyExtractionTests

private def A : Matrix (Fin 1) (Fin 8) (ZMod 17) := Matrix.of fun _ j => if j = 0 then 1 else 0

private def response (T : Matrix (Fin 1) (Fin 1) (ZMod 17)) : Fin 8 → ℤ :=
  fun j => if j = 0 then (T 0 0).valMinAbs else 0

private noncomputable def kernel (T : Matrix (Fin 1) (Fin 1) (ZMod 17)) : PMF (Fin 8 → ℤ) :=
  PMF.pure (response T)

example : A 0 0 = 1 ∧ A 0 1 = 0 := by decide

private theorem public_response (S : Matrix (Fin 8) (Fin 1) ℤ)
    (hS : ∀ i j, |S i j| ≤ 1) :
    response (A * S.map Int.cast) = fun i => if i = 0 then S 0 0 else 0 := by
  have h : ((S 0 0 : ℤ) : ZMod 17).valMinAbs = S 0 0 := by
    rw [ZMod.valMinAbs_spec]
    have hb := abs_le.mp (hS 0 0)
    exact ⟨rfl, by omega, by omega⟩
  have hT : (A * S.map (Int.cast : ℤ → ZMod 17) :
      Matrix (Fin 1) (Fin 1) (ZMod 17)) 0 0 = (S 0 0 : ZMod 17) := by
    simp [A, Matrix.mul_apply]
  unfold response
  rw [hT, h]

private theorem accepting (S : Matrix (Fin 8) (Fin 1) ℤ)
    (hS : ∀ i j, |S i j| ≤ 1) :
    (lyubashevsky 1 8 1 17 3 1).Accepts (A, A * S.map Int.cast) 0
      (fun _ => false) (some 0) ∧
    (lyubashevsky 1 8 1 17 3 1).Accepts (A, A * S.map Int.cast) 0
      (fun _ => true) (some (response (A * S.map Int.cast))) := by
  rw [lyubashevsky_accepts_some_iff, lyubashevsky_accepts_some_iff]
  constructor
  · have hc : (Int.cast ∘ lyubashevskyChallenge (fun _ : Fin 1 => false) :
        Fin 1 → ZMod 17) = 0 := by funext i; rfl
    simp [hc]
  · constructor
    · rw [public_response S hS, mem_intBox]
      intro i
      split_ifs
      · exact (hS 0 0).trans (by norm_num)
      · norm_num
    · rw [public_response S hS]
      ext i
      simp [A, Matrix.mulVec, dotProduct, Matrix.mul_apply, lyubashevskyChallenge]

/-- This concrete kernel accepts with probability one, while its folded vector succeeds as
homogeneous SIS with positive probability. It only reads T, and A is nonzero. -/
example :
    0 < ((iid (uniformOfFinset (intBox (Fin 8) 1) (intBox_nonempty 1)) 1).bind fun cols =>
      let S : Matrix (Fin 8) (Fin 1) ℤ := Matrix.of fun i j => cols j i
      (kernel (A * S.map Int.cast)).map fun z => decide
        (SIS.IsSolution A 5 (0 - z - S *ᵥ
          (lyubashevskyChallenge (fun _ => false) - lyubashevskyChallenge (fun _ => true)))))
        true := by
  have h := lyubashevsky_fork_success_le_sis_add (η := 1) (γ := 3) (β := 1)
    A kernel (fun _ => 0) (fun _ _ => false) (fun _ _ => true) (fun _ => 0) id
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, id_eq] at h
  have hleft : ((iid (uniformOfFinset (intBox (Fin 8) 1) (intBox_nonempty 1)) 1).bind
      fun cols =>
        let S : Matrix (Fin 8) (Fin 1) ℤ := Matrix.of fun i j => cols j i
        (kernel (A * S.map Int.cast)).map fun z => decide
          ((fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) ∧
            (lyubashevsky 1 8 1 17 3 1).Accepts (A, A * S.map Int.cast) 0
              (fun _ => false) (some 0) ∧
            (lyubashevsky 1 8 1 17 3 1).Accepts (A, A * S.map Int.cast) 0
              (fun _ => true) (some z))) true = 1 := by
    apply le_antisymm (PMF.coe_le_one _ _) (le_bind_apply_on_support _ ?_)
    intro cols hcols
    have hS (i : Fin 8) (j : Fin 1) : |cols j i| ≤ 1 :=
      mem_intBox.mp ((mem_support_uniformOfFinset_iff _ _).mp
        ((mem_support_iid_iff _ _).mp hcols j)) i
    have ha := accepting (Matrix.of fun i j => cols j i) hS
    simp only [kernel, PMF.pure_map, ha.1, ha.2]
    norm_num [funext_iff]
  simp only [PMF.map, Function.comp_def] at hleft
  rw [hleft] at h
  by_contra hn
  have hz := le_antisymm (not_lt.mp hn) (zero_le)
  simp only [PMF.map, Function.comp_def] at hz
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd] at h
  rw [hz] at h
  norm_num at h
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)] at h
  norm_num at h

/-- Empty challenges never form a distinct fork, regardless of the public-key kernel. -/
theorem empty_challenge_prediction_eq_zero {n m q η : ℕ} [NeZero q] {Ω : Type}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (K : Matrix (Fin n) (Fin 0) (ZMod q) → PMF Ω)
    (c c' : Ω → BitString 0) (d : Ω → Fin m → ℤ) :
    ((iid (uniformOfFinset (intBox (Fin m) η) (intBox_nonempty η)) 0).bind fun cols =>
      let S : Matrix (Fin m) (Fin 0) ℤ := Matrix.of fun i j => cols j i
      (K (A * S.map Int.cast)).map fun out => decide
        (c out ≠ c' out ∧ d out = S *ᵥ
          (lyubashevskyChallenge (c out) - lyubashevskyChallenge (c' out)))) true = 0 := by
  apply le_antisymm _ zero_le
  simpa using lyubashevsky_predict_difference_le (η := η) A K c c' d

/-- Radius zero really loses all secret uncertainty: distinct-challenge prediction is certain. -/
example :
    ((iid (uniformOfFinset (intBox (Fin 8) 0) (intBox_nonempty 0)) 1).bind fun cols =>
      let S : Matrix (Fin 8) (Fin 1) ℤ := Matrix.of fun i j => cols j i
      (PMF.pure ()).map fun _ => decide
        ((fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) ∧
          (0 : Fin 8 → ℤ) = S *ᵥ (lyubashevskyChallenge (fun _ => false) -
            lyubashevskyChallenge (fun _ => true)))) true = 1 := by
  apply le_antisymm (PMF.coe_le_one _ _) (le_bind_apply_on_support _ ?_)
  intro cols hcols
  have hs : (Matrix.of fun i j => cols j i : Matrix (Fin 8) (Fin 1) ℤ) = 0 := by
    ext i j
    have hb := abs_le.mp (mem_intBox.mp ((mem_support_uniformOfFinset_iff _ _).mp
      ((mem_support_iid_iff _ _).mp hcols j)) i)
    change cols j i = 0
    omega
  simp only [hs, Matrix.zero_mulVec, PMF.pure_map]
  norm_num [funext_iff]

example : 2 * (2 * (3 - 1) + 1 * 1) < (17 : ℕ) := by decide

end LyubashevskyExtractionTests

end

section


open Cslib Cslib.Probability Cslib.Probability.PMF Cslib.OracleComp Cslib.Interactive
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SigmaProtocol ROMSignature
open LyubashevskyViewTests LyubashevskyRandomOracleTests
open scoped ENNReal _root_.Matrix

namespace LyubashevskySimulationTests

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

noncomputable def H_fixed : Matrix (Fin 1) (Fin 2) (ZMod 17) →
    PMF (Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17)) :=
  fun _ => PMF.pure key

theorem zero_relation (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (_hh : h ∈ (H_fixed A).support) :
    lyubashevskyRelation 1 0 (A, key.2) := by
  simp only [H_fixed, PMF.mem_support_pure_iff] at _hh
  subst _hh
  constructor
  · ext i j
    simp [key]
  · intro i j
    norm_num

/-- Test 1: Zero later reads continuation makes at most 0 queries. -/
theorem zero_reads_bounded (_A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (_h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (_sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    IsQueryBounded (pure () : OracleComp (fun _ : Query => Digest) Unit) 0 :=
  IsCostBounded.pure () 0

/-- Test 1: Application of `closeTo_lyubashevskySign_simulate` with zero later reads. -/
theorem zero_reads_closeTo :
    CloseTo
      (lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) (fun _ _ _ => pure ()))
      (lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) (fun _ _ _ => pure ()))
      ((Nat.cast 0 : ℝ≥0∞) / (Nat.cast 17 : ℝ≥0∞) ^ 1 +
        ENNReal.ofReal (Real.sqrt ((Nat.cast 17 : ℝ) ^ 1 / ((2 * 3 + 1 : ℕ) : ℝ) ^ 2) / 2)) :=
  closeTo_lyubashevskySign_simulate 1 2 1 17 1 3 1 0 (by decide) (by decide) (by decide)
    H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => ()) (fun _ => [])
    (fun _ _ _ => pure ()) (fun _ _ _ _ => IsCostBounded.pure () 0)

/-- Test 1: When the continuation makes zero oracle queries, the visible programmed
and simulated experiments are identically distributed. -/
theorem zero_reads_visible_eq :
    lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) (fun _ _ sig => pure sig) =
    lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) (fun _ _ sig => pure sig) :=
  lyubashevskySignVisibleProg_eq_sim_of_pure 1 2 1 17 1 3 1 (by decide) (by decide)
    H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => ()) (fun _ => [])
    (fun _ _ sig => sig)

abbrev BoolQuery := Bool × (Fin 1 → ZMod 17)

/-- Test 2 (avoid): Continuation querying `(true, 0)` with message type `Bool`. -/
def avoidCont (_ : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (_ : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (_ : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    OracleComp (fun _ : BoolQuery => Digest) Digest :=
  OracleComp.query (true, 0)

theorem avoid_bounded (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    IsQueryBounded (avoidCont A h sig) 1 :=
  IsCostBounded.query (spec := fun _ : BoolQuery => Digest) (cost := fun _ => 1) (true, 0)

/-- The avoid query `(true, 0)` is provably disjoint from the programmed signing key
`(false, coin.1)` for all coin commits because `true ≠ false`. -/
theorem avoid_key_disjoint (coin : (Fin 1 → ZMod 17) × (Fin 2 → ℤ)) :
    (true, (0 : Fin 1 → ZMod 17)) ≠ (false, coin.1) := by
  intro h
  injection h with hmsg _
  contradiction

theorem avoid_closeTo :
    CloseTo
      (lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => false) (fun _ => []) avoidCont)
      (lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => false) (fun _ => []) avoidCont)
      ((Nat.cast 1 : ℝ≥0∞) / (Nat.cast 17 : ℝ≥0∞) ^ 1 +
        ENNReal.ofReal (Real.sqrt ((Nat.cast 17 : ℝ) ^ 1 / ((2 * 3 + 1 : ℕ) : ℝ) ^ 2) / 2)) :=
  closeTo_lyubashevskySign_simulate 1 2 1 17 1 3 1 1 (by decide) (by decide) (by decide)
    H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => false) (fun _ => [])
    avoidCont (fun A h sig _ => avoid_bounded A h sig)

/-- Test 2 (hit): Continuation querying commitment point on acceptance makes at most 1 query. -/
def hitCont (_ : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (_ : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    OracleComp (fun _ : Query => Digest) (Option Digest) :=
  match sig with
  | some (t, _) => some <$> OracleComp.query ((), t)
  | none => pure none

theorem hit_bounded (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    IsQueryBounded (hitCont A h sig) 1 := by
  dsimp only [hitCont]
  cases sig with
  | none => exact IsCostBounded.pure none 1
  | some tz =>
    exact IsCostBounded.liftBind (spec := fun _ : Query => Digest) (cost := fun _ => 1)
      ((), tz.1) (fun a => pure (some a)) 0 (fun _ => .pure _ 0)

/-- Test 2 (hit): Application of `closeTo_lyubashevskySign_simulate` to `hitCont`. -/
theorem hit_closeTo :
    CloseTo
      (lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) hitCont)
      (lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) hitCont)
      ((Nat.cast 1 : ℝ≥0∞) / (Nat.cast 17 : ℝ≥0∞) ^ 1 +
        ENNReal.ofReal (Real.sqrt ((Nat.cast 17 : ℝ) ^ 1 / ((2 * 3 + 1 : ℕ) : ℝ) ^ 2) / 2)) :=
  closeTo_lyubashevskySign_simulate 1 2 1 17 1 3 1 1 (by decide) (by decide) (by decide)
    H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => ()) (fun _ => [])
    hitCont (fun A h sig _ => hit_bounded A h sig)

/-- A query hitting an existing cache entry returns the cached digest deterministically. -/
theorem hit_returns_c {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D]
    (q : Q) (c : D) (cache : List (Q × D)) :
    (interpret (oracle D) (OracleComp.query q)).run ((q, c) :: cache) =
      PMF.pure (c, (q, c) :: cache) := by
  simp only [OracleComp.interpret_query, oracle, memoize, List.lookup_cons_self,
    StateT.run, PMF.monad_pure_eq_pure]

/-- Test 2 (hit): Because `hitCont` queries only accepted commitments, both visible experiments
return `some c` on acceptance via `hit_returns_c` and `none` on abort, agreeing identically. -/
theorem hit_visible_eq :
    lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) hitCont =
    lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) hitCont := by
  have hprog_run (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
      (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
      (t : Fin 1 → ZMod 17) (c : Digest) (resp : Option (Fin 2 → ℤ)) :
      ((interpret (oracle Digest) (hitCont A h (resp.map fun z => (t, z)))).run
        ((((), t), c) :: ([] : Cache))).map (fun out => (A, h, out.1)) =
      PMF.pure (A, h, resp.map fun _ => c) := by
    cases resp with
    | none =>
      simp only [Option.map_none, hitCont, interp_norm, pmf_norm]
    | some z =>
      rw [Option.map_some, hitCont, interpret_map, StateT.run_map, hit_returns_c]
      simp only [PMF.monad_map_eq_map, PMF.pure_map, Option.map_some]
  have hsim_run (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
      (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
      (c : Digest) (view : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
      ((interpret (oracle Digest) (hitCont A h view)).run
        (lyubashevskySimCache () c ([] : Cache) view)).map (fun out => (A, h, out.1)) =
      PMF.pure (A, h, view.map fun _ => c) := by
    rcases view with _ | ⟨t, z⟩
    · simp only [Option.map_none, hitCont, lyubashevskySimCache_none, interp_norm, pmf_norm]
    · rw [Option.map_some, hitCont, lyubashevskySimCache_some, interpret_map,
        StateT.run_map, hit_returns_c]
      simp only [PMF.monad_map_eq_map, PMF.pure_map]
  rw [lyubashevskySignVisibleProg_eq_bind_full, lyubashevskySignVisibleSim_eq_bind_full]
  dsimp only [lyubashevskySignFullProg, lyubashevskySignFullSim]
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1 with A : 1
  refine PMF.bind_congr_on_support (H_fixed A) _ _ fun h hh => ?_
  simp only [hprog_run, hsim_run]
  rw [PMF.bind_comm]
  congr 1 with c : 1
  have hhvzk := (lyubashevsky_nonAbortSpecialHVZK (n := 1) (m := 2) (k := 1) (q := 17)
    (γ := 3) (β := 1) (by decide) (by decide)).acceptedTranscript_eq
    (0 : Matrix (Fin 2) (Fin 1) ℤ) (A, key.2) (zero_relation A h hh) c
  have hmap := congrArg (PMF.map fun view : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ)) =>
    (A, h, view.map fun _ => c)) hhvzk.symm
  simpa only [acceptedTranscript, transcript, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Option.map_map, Function.comp_def] using hmap

/-- A query missing an existing cache entry samples a fresh uniform digest and updates cache. -/
theorem avoid_miss_cache {Q D : Type} [DecidableEq Q] [Fintype D] [Nonempty D]
    (q q' : Q) (c : D) (cache : List (Q × D)) (hne : q' ≠ q)
    (hlookup : cache.lookup q' = none) :
    (interpret (oracle D) (OracleComp.query q')).run ((q, c) :: cache) =
      (PMF.uniformOfFintype D).map (fun d => (d, (q', d) :: (q, c) :: cache)) := by
  have hlook : (((q, c) :: cache).lookup q') = none := by
    simp [List.lookup_cons, beq_false_of_ne hne, hlookup]
  simp only [OracleComp.interpret_query, oracle, memoize, hlook, StateT.run,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map]
  rfl

/-- Test 2 (avoid): Because `(true, 0) ≠ (false, t)` (`avoid_key_disjoint`), `avoid_miss_cache`
shows the disjoint query misses the signing cache entry even when observing `(sig, digest)`,
yielding exact equality between `lyubashevskySignVisibleProg` and `lyubashevskySignVisibleSim`. -/
theorem avoid_visible_eq :
    lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
      (fun _ => false) (fun _ => []) (fun A h sig => (sig, ·) <$> avoidCont A h sig) =
    lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
      (fun _ => false) (fun _ => []) (fun A h sig => (sig, ·) <$> avoidCont A h sig) := by
  have hcons (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
      (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
      (t : Fin 1 → ZMod 17) (c : Digest)
      (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
      ((interpret (oracle Digest) ((sig, ·) <$> avoidCont A h sig)).run
        (((false, t), c) :: ([] : List (BoolQuery × Digest)))).map
          (fun out => (A, h, out.1)) =
      (PMF.uniformOfFintype Digest).map fun d => (A, h, (sig, d)) := by
    have hmiss := avoid_miss_cache (q := (false, t)) (q' := (true, (0 : Fin 1 → ZMod 17)))
      c ([] : List (BoolQuery × Digest)) (avoid_key_disjoint (t, 0)) rfl
    rw [avoidCont, interpret_map, StateT.run_map, hmiss]
    simp only [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]
  have hsim_run (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
      (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
      (c : Digest) (view : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
      ((interpret (oracle Digest) ((view, ·) <$> avoidCont A h view)).run
        (lyubashevskySimCache false c ([] : List (BoolQuery × Digest)) view)).map
          (fun out => (A, h, out.1)) =
      (PMF.uniformOfFintype Digest).map fun d => (A, h, (view, d)) := by
    rcases view with _ | ⟨t, z⟩
    · rw [lyubashevskySimCache_none, avoidCont, interpret_map, StateT.run_map,
        OracleComp.interpret_query, oracle, StateT.run, memoize_of_none _ _ _ rfl]
      simp [PMF.map, Function.comp_def]
    · rw [lyubashevskySimCache_some]
      exact hcons A h t c (some (t, z))
  rw [lyubashevskySignVisibleProg_eq_bind_full, lyubashevskySignVisibleSim_eq_bind_full]
  have hprog :
      (lyubashevskySignFullProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => false) (fun _ => [])).bind (fun (A, h, sig, curCache) =>
          ((interpret (oracle Digest) ((sig, ·) <$> avoidCont A h sig)).run curCache).map
            fun out => (A, h, out.1)) =
      ((lyubashevskySignFullProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => false) (fun _ => [])).map fun (A, h, sig, _) => (A, h, sig)).bind
          fun r => (PMF.uniformOfFintype Digest).map fun d => (r.1, r.2.1, (r.2.2, d)) := by
    dsimp only [lyubashevskySignFullProg]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind, hcons]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  have hsim :
      (lyubashevskySignFullSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => false) (fun _ => [])).bind (fun (A, h, view, curCache) =>
          ((interpret (oracle Digest) ((view, ·) <$> avoidCont A h view)).run curCache).map
            fun out => (A, h, out.1)) =
      ((lyubashevskySignFullSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => false) (fun _ => [])).map fun (A, h, view, _) => (A, h, view)).bind
          fun r => (PMF.uniformOfFintype Digest).map fun d => (r.1, r.2.1, (r.2.2, d)) := by
    dsimp only [lyubashevskySignFullSim]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
      hsim_run]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind]
  rw [hprog, hsim, ← lyubashevskySignVisibleProg_eq_map_full,
    ← lyubashevskySignVisibleSim_eq_map_full,
    lyubashevskySignVisibleProg_eq_sim_of_pure 1 2 1 17 1 3 1 (by decide) (by decide)
      H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => false) (fun _ => [])
      (fun _ _ sig => sig)]

/-- Test 3: Actual final-verifier consumer client checking signature validity. -/
noncomputable def verifierCont (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (_ : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    OracleComp (fun _ : Query => Digest) Bool :=
  match sig with
  | none => pure false
  | some (t, z) => do
      let c ← OracleComp.query ((), t)
      pure (protocol.verify (A, key.2) t c (some z))

theorem verifier_bounded (A : Matrix (Fin 1) (Fin 2) (ZMod 17))
    (h : Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17))
    (sig : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
    IsQueryBounded (verifierCont A h sig) 1 := by
  dsimp only [verifierCont]
  cases sig with
  | none => exact IsCostBounded.pure false 1
  | some tz =>
    exact IsCostBounded.liftBind (spec := fun _ : Query => Digest) (cost := fun _ => 1)
      ((), tz.1) (fun c => pure (protocol.verify (A, key.2) tz.1 c (some tz.2))) 0
      (fun _ => .pure _ 0)

/-- Test 3: The final-verifier continuation satisfies simulation closeness with `R = 1`. -/
theorem verifier_closeTo :
    CloseTo
      (lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) verifierCont)
      (lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
        (fun _ => ()) (fun _ => []) verifierCont)
      ((Nat.cast 1 : ℝ≥0∞) / (Nat.cast 17 : ℝ≥0∞) ^ 1 +
        ENNReal.ofReal (Real.sqrt ((Nat.cast 17 : ℝ) ^ 1 / ((2 * 3 + 1 : ℕ) : ℝ) ^ 2) / 2)) :=
  closeTo_lyubashevskySign_simulate 1 2 1 17 1 3 1 1 (by decide) (by decide) (by decide)
    H_fixed (fun _ => 0) (fun _ _ => key.2) zero_relation (fun _ => ()) (fun _ => [])
    verifierCont (fun A h sig _ => verifier_bounded A h sig)

/-- Test 4: The mandatory counterexample for `q=17, n=1, m=2, γ=3, β=1, S=0`.
The honest prover abort mass is `1 - (5/7)^2 = 24/49`. -/
theorem counterexample_abort_mass (A : Matrix (Fin 1) (Fin 2) (ZMod 17)) (c : Digest) :
    (lyubashevsky 1 2 1 17 3 1).acceptedTranscript
        (0 : Matrix (Fin 2) (Fin 1) ℤ) (A, key.2) c none =
      1 - (5 / 7 : ℝ≥0∞) ^ 2 := by
  have habort := lyubashevsky_acceptedTranscript_none (n := 1) (m := 2) (k := 1) (q := 17)
    (γ := 3) (β := 1) (η := 1) (by decide) (by decide)
    (S := (0 : Matrix (Fin 2) (Fin 1) ℤ)) (by intro i j; simp) (A, key.2) c
  rw [habort]
  norm_num

noncomputable def progExp :=
  lyubashevskySignFullProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
    (fun _ => ()) (fun _ => [])

noncomputable def simExp :=
  lyubashevskySignFullSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
    (fun _ => ()) (fun _ => [])

/-- Test 4: Every supported outcome of `progExp` (`lyubashevskySignFullProg`) has final cache
length 1, even on abort. -/
theorem progExp_cache_length_eq_one
    (r : Matrix (Fin 1) (Fin 2) (ZMod 17) ×
      (Matrix (Fin 1) (Fin 2) (ZMod 17) × Matrix (Fin 1) (Fin 1) (ZMod 17)) ×
      Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ)) × Cache)
    (hr : r ∈ progExp.support) :
    r.2.2.2.length = 1 := by
  simp only [progExp, lyubashevskySignFullProg, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hr
  rfl

/-- Test 4: `lyubashevskySimCache` leaves an initially empty cache at length 0 on abort. -/
theorem simCache_length_zero_on_abort (c : Digest) :
    (lyubashevskySimCache () c ([] : Cache)
      (none : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ)))).length = 0 := rfl

/-- Exact full-run law: The probability that the programmed hybrid leaves an empty cache is 0. -/
theorem progExp_empty_cache_eq_zero :
    (progExp.map fun r => decide (r.2.2.2 = [])) true = 0 := by
  dsimp only [progExp, lyubashevskySignFullProg]
  simp only [H_fixed, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  have hfalse (t : Fin 1 → ZMod 17) :
      (fun (c : BitString 1) => PMF.pure (decide ([(((), t), c)] = []))) =
        fun _ => PMF.pure false := by
    funext c; rfl
  simp only [hfalse, PMF.bind_const, PMF.pure_apply]
  split_ifs with _ h <;> first | contradiction | rfl

theorem simulate_abort_prob (A : Matrix (Fin 1) (Fin 2) (ZMod 17)) (c : BitString 1) :
    ((lyubashevskySimulate 1 2 1 17 3 1 (A, key.2) c).bind fun view =>
      PMF.pure (decide (lyubashevskySimCache () c [] view = []))) true =
    1 - (5 / 7 : ℝ≥0∞) ^ 2 := by
  have hdecide (view : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ))) :
      decide (lyubashevskySimCache () c [] view = []) = decide (view = none) := by
    rw [decide_eq_decide, lyubashevskySimCache_eq_nil_iff]
    simp
  simp only [hdecide]
  change ((lyubashevskySimulate 1 2 1 17 3 1 (A, key.2) c).map
    (fun a_2 => decide (a_2 = none))) true = _
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  have hset : (fun a_2 : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ)) =>
      decide (a_2 = none)) ⁻¹' {true} =
    {(none : Option ((Fin 1 → ZMod 17) × (Fin 2 → ℤ)))} := by
    ext a_2; cases a_2 <;> simp
  rw [hset, PMF.toOuterMeasure_apply_singleton]
  have hhvzk := (lyubashevsky_nonAbortSpecialHVZK (n := 1) (m := 2) (k := 1) (q := 17)
    (γ := 3) (β := 1) (by decide) (by decide)).acceptedTranscript_eq
    (0 : Matrix (Fin 2) (Fin 1) ℤ) (A, key.2) (zero_relation A key (by simp [H_fixed])) c
  rw [hhvzk]
  exact counterexample_abort_mass A c

/-- Exact full-run law: The probability that the simulated experiment leaves an empty cache
is exactly the abort mass `1 - (5/7)^2 = 24/49`. -/
theorem simExp_empty_cache_eq_abort_mass :
    (simExp.map fun r => decide (r.2.2.2 = [])) true = 1 - (5 / 7 : ℝ≥0∞) ^ 2 := by
  dsimp only [simExp, lyubashevskySignFullSim]
  simp only [H_fixed, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.map_bind, PMF.pure_map, PMF.pure_bind]
  refine bind_apply_of_forall _ fun A => ?_
  refine bind_apply_of_forall _ fun c => ?_
  exact simulate_abort_prob A c

/-- Projection link: The visible programmed experiment is the marginal projection of the
full execution. -/
theorem progExp_proj_visible :
    progExp.map (fun (A, h, sig, _) => (A, h, sig)) =
    lyubashevskySignVisibleProg 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) (fun _ _ sig => pure sig) :=
  (lyubashevskySignVisibleProg_eq_map_full 1 2 1 17 3 1 H_fixed (fun _ => 0) (fun _ _ => key.2)
    (fun _ => ()) (fun _ => [])).symm

/-- Projection link: The visible simulated experiment is the marginal projection of the
full execution. -/
theorem simExp_proj_visible :
    simExp.map (fun (A, h, view, _) => (A, h, view)) =
    lyubashevskySignVisibleSim 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
      (fun _ => ()) (fun _ => []) (fun _ _ view => pure view) :=
  (lyubashevskySignVisibleSim_eq_map_full 1 2 1 17 3 1 H_fixed (fun _ _ => key.2)
    (fun _ => ()) (fun _ => [])).symm

/-- Counterexample separation: The visible marginal projections agree identically,
even though the full executions differ in empty-cache probability (0 vs 24/49). -/
theorem full_projections_agree :
    progExp.map (fun (A, h, sig, _) => (A, h, sig)) =
    simExp.map (fun (A, h, view, _) => (A, h, view)) := by
  rw [progExp_proj_visible, simExp_proj_visible]
  exact zero_reads_visible_eq

end LyubashevskySimulationTests

end
