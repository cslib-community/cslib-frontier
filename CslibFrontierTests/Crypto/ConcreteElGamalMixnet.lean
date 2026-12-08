/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ElGamalMixnet.Concrete

/-!
# Checked concrete and boundary tests for ElGamal re-encryption mix-nets

Exercises the adaptive `2`-query `shuffleChallengeOracle` distinguisher (`Game.WithinQueries`
advantage `0` and deterministic fallback evaluation via `OracleComp.evalWith`), a `1`-query
matched-input (`then`-branch) `shuffleOracleGame` witness achieving exact advantage `1` when
`g = 0`, plus arbitrary-`(Within, ε)` refutations (`not_of_lt`) of `reEncGame` when `g = 0` or
`dec sk ct₀ ≠ dec sk ct₁`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.ConcreteElGamalMixnet

open Cslib Cslib.Crypto Cslib.Probability
open Cslib.Crypto.Protocols.ElGamalMixnet
open scoped NNReal

/-! ### `ElGamalMixnet.Concrete` adaptive oracle and non-vacuity checks -/

/-- Adaptive `2`-query distinguisher for `shuffleOracleGame` over `ZMod 23` branching on the first
output ciphertext's `c₁` coordinate. -/
private def adaptiveShuffleDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
    if (out₁ 0).c₁ = 0 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 2, cts₀ := ![ct₀, ct₁], cts₁ := ![ct₁, ct₀] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Adaptive `2`-query malformed-pair distinguisher for `shuffleChallengeOracle` exercising the
deterministic fallback branch across both queries under `OracleComp.evalWith`. -/
private def adaptiveShuffleFallbackDist :
    ℕ → List Bool →
      ProbOracleComp (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
        Fin req.query.size → Ciphertext (ZMod 23)) Bool :=
  fun _ _ => do
    let ct₀ : Ciphertext (ZMod 23) := ⟨2, 5⟩
    let ct₁ : Ciphertext (ZMod 23) := ⟨11, 17⟩
    let out₁ ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
    if (out₁ 0).c₁ = 2 then do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₁], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 11))
    else do
      let r ← ProbOracleComp.query ⟨0, { size := 1, cts₀ := ![ct₀], cts₁ := ![⟨0, 0⟩] }⟩
      pure (decide ((r 0).c₁ = 0))

/-- Exact `0`-advantage adaptive `2`-query `shuffleOracleGame` unlinkability (`Game.WithinQueries`)
and deterministic `OracleComp.evalWith` evaluation of `adaptiveShuffleFallbackDist` over
`ZMod 23` (`g = 1`, `sk = 7`). -/
private theorem elgamalShuffle_adaptive_23_exact (n : ℕ) (b : Bool) :
    Game.advantage
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 false req.query)
          (adaptiveShuffleDist n []))
        (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
          fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 true req.query)
          (adaptiveShuffleDist n [])) = 0 ∧
      OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle
        fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
          shuffleChallengeOracle (q := 23) (1 : ZMod 23) 7 b req.query)
        (adaptiveShuffleFallbackDist n []) = PMF.pure true := by
  have hqb : ∀ k, Game.WithinQueries k 2 adaptiveShuffleDist := fun k => by
    change (adaptiveShuffleDist k []).IsQueryBounded 2
    rw [adaptiveShuffleDist]
    refine (OracleComp.IsCostBounded.bind (n := 1) (m := 1)
      (ProbOracleComp.IsQueryBounded.query _) fun _ => ?_).mono (by decide)
    split_ifs <;> exact (OracleComp.IsCostBounded.bind (n := 1) (m := 0)
      (ProbOracleComp.IsQueryBounded.query _) fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hsurj : ∀ (_ : ℕ), Function.Surjective fun c : ZMod 23 => c • (1 : ZMod 23) := fun _ y =>
    ⟨y, by simp⟩
  have hadv : Game.advantage
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) false
        adaptiveShuffleDist n)
      (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => 7) true
        adaptiveShuffleDist n) ≤ 0 :=
    shuffleOracle_indistinguishableWithin (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
      (fun _ => 7) hsurj Game.WithinQueries n 2 adaptiveShuffleDist (hqb n)
  have hne : ∀ c : Ciphertext (ZMod 23), dec (7 : ZMod 23) c ≠ dec (7 : ZMod 23) ⟨0, 0⟩ →
      ¬ ∃ σ : Equiv.Perm (Fin 1), ∀ i : Fin 1,
        dec (7 : ZMod 23) ((![c] : Fin 1 → Ciphertext (ZMod 23)) i) =
          dec (7 : ZMod 23) ((![⟨0, 0⟩] : Fin 1 → Ciphertext (ZMod 23)) (σ i)) := by
    rintro c hc ⟨σ, hσ⟩
    have h0 := hσ 0
    have hfin : σ 0 = 0 := Fin.ext (by omega)
    rw [hfin] at h0
    exact hc h0
  have hne₁ := hne ⟨2, 5⟩ (by decide)
  have hne₂ := hne ⟨11, 17⟩ (by decide)
  have hbranch : ((![⟨2, 5⟩] : Fin 1 → Ciphertext (ZMod 23)) 0).c₁ = 2 := rfl
  refine ⟨le_antisymm (by simpa [shuffleOracleGame] using hadv) bot_le, ?_⟩
  simp only [adaptiveShuffleFallbackDist, OracleComp.evalWith_bind, ProbOracleComp.query,
    OracleComp.evalWith_query, OracleComp.sumHandler, shuffleChallengeOracle, hne₁, ↓reduceIte,
    PMF.pure_bind, hbranch]
  simp only [hne₂, ↓reduceIte, PMF.pure_bind]
  rfl

/-- Arbitrary-`(Within, ε)` refutations of `reEncGame` when `g = 0` (`advantage = 1`) or when
`dec 7 ct₀ ≠ dec 7 ct₁` (`advantage = 1`) over `ZMod 23`. -/
private theorem elgamalReEnc_boundaries_refute {Resource : Type*}
    (Within : ℕ → Resource → Unit → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource) (hw : Within n r ()) (hε : ε n r < 1) :
    ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨0, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 0) (fun _ => 0) (fun _ => ⟨1, 0⟩)
          (fun (_ : Unit) _ ct => PMF.pure (decide (ct = ⟨0, 0⟩))))
        Within ε ∧
      ¬ Game.IndistinguishableWithin
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 2⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        (reEncGame (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1) (fun _ => (7 : ZMod 23) • 1)
          (fun _ => ⟨0, 3⟩)
          (fun (_ : Unit) _ ct =>
            PMF.pure (decide (dec (7 : ZMod 23) ct = dec (7 : ZMod 23) ⟨0, 2⟩))))
        Within ε := by
  have hzero := advantage_reEncGame_zeroGen (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (n := n) (by decide : (1 : ZMod 23) ≠ 0)
  have hdec := advantage_reEncGame_ne_dec (fun _ => 23) (fun _ => ZMod 23) (fun _ => 1)
    (fun _ => (7 : ZMod 23)) (fun _ => ⟨0, 2⟩) (fun _ => ⟨0, 3⟩) (n := n)
    (by decide : dec (7 : ZMod 23) (⟨0, 2⟩ : Ciphertext (ZMod 23)) ≠
      dec (7 : ZMod 23) (⟨0, 3⟩ : Ciphertext (ZMod 23)))
  exact ⟨Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hzero.symm),
    Game.IndistinguishableWithin.not_of_lt n r () hw (hε.trans_eq hdec.symm)⟩

/-- Matched-input `1`-query distinguisher exercising the `then` branch of
`shuffleChallengeOracle` inside `shuffleOracleGame` when `g = 0` and `sk = 0`. Both length-`2`
input vectors decrypt to `0` at every slot, while only `cts₀` has a nonzero `c₁` coordinate. -/
private def adaptiveShuffleZeroGenDist :
    ℕ → List Bool →
      ProbOracleComp
        (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
          Fin req.query.size → Ciphertext (ZMod 23))
        Bool :=
  fun _ _ => do
    let out ← ProbOracleComp.query ⟨0, {
      size := 2
      cts₀ := ![⟨0, 0⟩, ⟨1, 0⟩]
      cts₁ := ![⟨0, 0⟩, ⟨0, 0⟩] }⟩
    pure (decide ((out 0).c₁ = 0 ∧ (out 1).c₁ = 0))

/-- **Matched-input (`then`-branch) and `g = 0` refutation witness (`shuffleOracleGame`):**
on a pair of length-`2` ciphertexts both decrypting to `0` under `sk = 0`,
`adaptiveShuffleZeroGenDist` makes at most `1` oracle query (`Game.WithinQueries`), exercises the
`then` branch of `shuffleChallengeOracle`, separates `false` from `true` with exact advantage
`1`, and refutes `Game.IndistinguishableWithin` for any `(Within, ε)` with
`Within n r adaptiveShuffleZeroGenDist` and `ε n r < 1`. -/
private theorem elgamalShuffle_zeroGen_advantage_one_and_not_indistinguishable {Resource : Type*}
    (Within : ℕ → Resource →
      (ℕ → List Bool →
        ProbOracleComp
          (fun req : TaggedShuffleQuery (fun _ => ZMod 23) =>
            Fin req.query.size → Ciphertext (ZMod 23))
          Bool) →
      Prop)
    (ε : ℕ → Resource → ℝ≥0) (n : ℕ) (r : Resource)
    (hw : Within n r adaptiveShuffleZeroGenDist) (hε : ε n r < 1) :
    Game.WithinQueries n 1 adaptiveShuffleZeroGenDist ∧
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        false adaptiveShuffleZeroGenDist n = PMF.pure false ∧
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        true adaptiveShuffleZeroGenDist n = PMF.pure true ∧
      Game.advantage
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          false adaptiveShuffleZeroGenDist n)
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          true adaptiveShuffleZeroGenDist n) = 1 ∧
      ¬ Game.IndistinguishableWithin
          (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
            (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23)) false)
          (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
            (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23)) true)
          Within ε := by
  have hqb : Game.WithinQueries n 1 adaptiveShuffleZeroGenDist :=
    ((ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by decide)
  have hmatch :
      ∃ σ : Equiv.Perm (Fin 2), ∀ i : Fin 2,
        dec (0 : ZMod 23) ((![⟨0, 0⟩, ⟨1, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) i) =
          dec (0 : ZMod 23) ((![⟨0, 0⟩, ⟨0, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) (σ i)) := by
    refine ⟨Equiv.refl _, fun i => ?_⟩
    fin_cases i <;> simp [dec, ElGamal.decrypt, Ciphertext.equivProd]
  have hc₁ : ∀ (pk : ZMod 23) (cts : Fin 2 → Ciphertext (ZMod 23))
      (π : Equiv.Perm (Fin 2)) (r : Fin 2 → ZMod 23) (i : Fin 2),
      (shuffle (0 : ZMod 23) pk π r cts i).c₁ = (cts (π i)).c₁ := by
    intro pk cts π r i
    change (cts (π i)).c₁ + r i • (0 : ZMod 23) = (cts (π i)).c₁
    rw [smul_zero, add_zero]
  have hfalse :
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        false adaptiveShuffleZeroGenDist n = PMF.pure false := by
    rw [shuffleOracleGame, adaptiveShuffleZeroGenDist]
    simp only [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, OracleComp.evalWith_pure, shuffleChallengeOracle, hmatch, ↓reduceIte,
      Bool.false_eq_true]
    rw [← PMF.bind_const (shuffleDist 23 (0 : ZMod 23) (0 • (0 : ZMod 23))
      ![⟨0, 0⟩, ⟨1, 0⟩]) (PMF.pure false),
      ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    congr 1
    funext out hout
    rw [shuffleDist, PMF.mem_support_bind_iff] at hout
    obtain ⟨π, -, hout⟩ := hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨rvec, -, rfl⟩ := hout
    obtain ⟨j, hj⟩ := π.surjective 1
    refine congrArg PMF.pure (decide_eq_false ?_)
    fin_cases j
    · rintro ⟨h0, -⟩
      change π 0 = (1 : Fin 2) at hj
      rw [hc₁ _ _ _ _ _, hj] at h0
      exact absurd h0 (by decide)
    · rintro ⟨-, h1⟩
      change π 1 = (1 : Fin 2) at hj
      rw [hc₁ _ _ _ _ _, hj] at h1
      exact absurd h1 (by decide)
  have htrue :
      shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
        (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
        true adaptiveShuffleZeroGenDist n = PMF.pure true := by
    rw [shuffleOracleGame, adaptiveShuffleZeroGenDist]
    simp only [OracleComp.evalWith_bind, ProbOracleComp.query, OracleComp.evalWith_query,
      OracleComp.sumHandler, OracleComp.evalWith_pure, shuffleChallengeOracle, hmatch, ↓reduceIte]
    rw [← PMF.bind_const (shuffleDist 23 (0 : ZMod 23) (0 • (0 : ZMod 23))
      ![⟨0, 0⟩, ⟨0, 0⟩]) (PMF.pure true),
      ← PMF.bindOnSupport_eq_bind, ← PMF.bindOnSupport_eq_bind]
    have hc₁_zero :
        ∀ k : Fin 2, ((![⟨0, 0⟩, ⟨0, 0⟩] : Fin 2 → Ciphertext (ZMod 23)) k).c₁ = 0 := by
      intro k
      fin_cases k <;> rfl
    congr 1
    funext out hout
    rw [shuffleDist, PMF.mem_support_bind_iff] at hout
    obtain ⟨π, -, hout⟩ := hout
    rw [PMF.mem_support_map_iff] at hout
    obtain ⟨rvec, -, rfl⟩ := hout
    refine congrArg PMF.pure (decide_eq_true ?_)
    rw [hc₁ _ _ _ _ _, hc₁ _ _ _ _ _]
    exact ⟨hc₁_zero _, hc₁_zero _⟩
  have hadv :
      Game.advantage
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          false adaptiveShuffleZeroGenDist n)
        (shuffleOracleGame (fun _ => 23) (fun _ => ZMod 23)
          (fun _ => (0 : ZMod 23)) (fun _ => (0 : ZMod 23))
          true adaptiveShuffleZeroGenDist n) = 1 := by
    rw [hfalse, htrue, Game.advantage_comm, Game.advantage_pure_false]
    simp [Game.succProbability]
  exact ⟨hqb, hfalse, htrue, hadv,
    Game.IndistinguishableWithin.not_of_lt n r adaptiveShuffleZeroGenDist hw
      (hε.trans_eq hadv.symm)⟩

end CslibFrontierTests.Crypto.ConcreteElGamalMixnet
