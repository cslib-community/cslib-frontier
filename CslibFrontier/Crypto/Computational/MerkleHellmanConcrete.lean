/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MerkleHellman
public import CslibFrontier.Crypto.Game.Concrete
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concrete distinguishing and recovery games for Merkle–Hellman

Defines concrete two-message deterministic distinguishing (`merkleHellmanIndGame`, `IndAdversary`)
and uniform message-recovery (`merkleHellmanGuessGame`) games over
`CslibFrontier.Crypto.Computational.MerkleHellman` (`#4088`), together with explicit zero-coin
attacks:

* **Deterministic re-encryption distinguishing (`reencryptIndAdversary`,
  `advantage_reencryptIndAdversary`):** whenever any public weight satisfies `pubKey q r w i ≠ 0`
  (guaranteed for all valid parameter tuples with `0 < dim n` by `pubKey_pos_of_valid`), encrypting
  `0^d` vs `e_{i₀}` achieves distinguishing advantage `= 1` in `merkleHellmanIndGame`. Note that
  `merkleHellmanIndGame` models deterministic public-key encryption in a bespoke two-message game
  rather than randomized `Encryption.INDCPA`.
* **Greedy decoding of already-superincreasing public keys (`greedyDecodeAdversary`,
  `succProbability_greedyDecodeAdversary`):** when the published key `pubKey q r w` itself is
  superincreasing (e.g., an unmasked multiplier `r % q = 1` via `pubKey_eq_of_mod_eq_one`),
  running `greedyDecode` directly recovers every uniform plaintext with success probability `= 1`
  in `merkleHellmanGuessGame`. (Unlike Shamir's 1982 lattice attack, which recovers a trapdoor
  from a disguised non-superincreasing key, this applies directly to unmasked superincreasing
  public keys.)

Callers obtain `< 1` negative `Game.IndistinguishableWithin` and `Game.SuccWithin` bounds by
combining these `= 1` theorems directly with `Game.IndistinguishableWithin.not_of_lt` and
`Game.SuccWithin.not_of_lt`.

## Main definitions

* `Cslib.Crypto.MerkleHellman.IndAdversary`: two-stage chosen-plaintext distinguisher.
* `Cslib.Crypto.MerkleHellman.merkleHellmanIndGame`: bespoke two-message deterministic IND game.
* `Cslib.Crypto.MerkleHellman.merkleHellmanGuessGame`: uniform message-recovery game.
* `Cslib.Crypto.MerkleHellman.reencryptIndAdversary`: zero-coin re-encryption distinguisher.
* `Cslib.Crypto.MerkleHellman.greedyDecodeAdversary`: zero-coin greedy recovery adversary.

## Main results

* `Cslib.Crypto.MerkleHellman.advantage_reencryptIndAdversary`: exact `= 1` deterministic IND
  advantage whenever some coordinate satisfies `pubKey (q n) (r n) (w n) i ≠ 0`.
* `Cslib.Crypto.MerkleHellman.succProbability_greedyDecodeAdversary`: exact `= 1` message-recovery
  success probability whenever `Superincreasing (pubKey (q n) (r n) (w n))`.
-/

public section

namespace Cslib.Crypto.MerkleHellman

open Cslib.Crypto Cslib.Probability
open scoped ENNReal

/-- Two-stage distinguisher for the bespoke deterministic `merkleHellmanIndGame` against
`pubKey (q n) (r n) (w n)`. -/
structure IndAdversary (dim : ℕ → ℕ) where
  /-- Chooses a pair of challenge plaintexts `(m₀, m₁)` given `n` and `pk`. -/
  choose : (n : ℕ) → (Fin (dim n) → ℕ) →
    ProbComp ((Fin (dim n) → Bool) × (Fin (dim n) → Bool))
  /-- Guesses which plaintext was encrypted given `n`, `pk`, `(m₀, m₁)`, and ciphertext `c`. -/
  guess : (n : ℕ) → (Fin (dim n) → ℕ) →
    (Fin (dim n) → Bool) × (Fin (dim n) → Bool) → ℕ → ProbComp Bool

/-- Bespoke two-message deterministic IND game for Merkle–Hellman public-key encryption: samples
`(m₀, m₁) ← adversary.choose n pk` and evaluates `adversary.guess n pk (m₀, m₁)` on
`subsetSum pk (if b then m₁ else m₀)`. -/
@[expose] noncomputable def merkleHellmanIndGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (b : Bool) (adversary : IndAdversary dim) (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let msgs ← ProbComp.eval (adversary.choose n pk)
  let c := subsetSum pk (if b then msgs.2 else msgs.1)
  ProbComp.eval (adversary.guess n pk msgs c)

/-- Uniform message-recovery game: samples a uniform `dim n`-bit plaintext `m` and asks
the adversary to recover `m` from `(pk, subsetSum pk m)`. -/
@[expose] noncomputable def merkleHellmanGuessGame
    (dim q r : ℕ → ℕ) (w : ∀ n, Fin (dim n) → ℕ)
    (adversary : ∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool))
    (n : ℕ) : Game := do
  let pk := pubKey (q n) (r n) (w n)
  let m ← PMF.uniformOfFintype (Fin (dim n) → Bool)
  let g ← ProbComp.eval (adversary n pk (subsetSum pk m))
  PMF.pure (decide (g = m))

/-- Zero-coin re-encryption distinguisher: uses `Fin.find?` to locate a coordinate `i₀` with
`pk i₀ ≠ 0`, chooses `m₀ = 0^d` vs `m₁ = e_{i₀}`, and accepts iff `c = pk i₀`. -/
@[expose] def reencryptIndAdversary (dim : ℕ → ℕ) : IndAdversary dim where
  choose _ pk :=
    match Fin.find? (fun i => decide (pk i ≠ 0)) with
    | some i₀ => pure (fun _ => false, Function.update (fun _ => false) i₀ true)
    | none => pure (fun _ => false, fun _ => false)
  guess _ pk _ c :=
    match Fin.find? (fun i => decide (pk i ≠ 0)) with
    | some i₀ => pure (decide (c = pk i₀))
    | none => pure false

/-- Zero-coin greedy message-recovery adversary running `greedyDecode pk c`. -/
@[expose] def greedyDecodeAdversary (dim : ℕ → ℕ) :
    ∀ n, (Fin (dim n) → ℕ) → ℕ → ProbComp (Fin (dim n) → Bool) :=
  fun _ pk c => pure (greedyDecode pk c)

private theorem subsetSum_update_true {n : ℕ} (pk : Fin n → ℕ) (i₀ : Fin n) :
    subsetSum pk (Function.update (fun _ => false) i₀ true) = pk i₀ := by
  simp only [subsetSum]
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

/-- Exact `= 1` advantage in `merkleHellmanIndGame` whenever at least one public key weight is
nonzero (`pubKey (q n) (r n) (w n) i ≠ 0`). -/
theorem advantage_reencryptIndAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hpos : ∃ i : Fin (dim n), pubKey (q n) (r n) (w n) i ≠ 0) :
    Game.advantage
      (merkleHellmanIndGame dim q r w false (reencryptIndAdversary dim) n)
      (merkleHellmanIndGame dim q r w true (reencryptIndAdversary dim) n) = 1 := by
  have hex : ∃ i, decide (pubKey (q n) (r n) (w n) i ≠ 0) = true := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, decide_eq_true hi⟩
  let i₀ := Fin.find (fun i => decide (pubKey (q n) (r n) (w n) i ≠ 0) = true) hex
  have hfind :
      Fin.find? (fun i => decide (pubKey (q n) (r n) (w n) i ≠ 0)) = some i₀ :=
    Fin.find?_eq_some_find_of_exists hex
  have hne : pubKey (q n) (r n) (w n) i₀ ≠ 0 := of_decide_eq_true (Fin.find_spec hex)
  have hsum0 : subsetSum (pubKey (q n) (r n) (w n)) (fun _ => false) = 0 := by
    simp [subsetSum]
  have hsum1 := subsetSum_update_true (pubKey (q n) (r n) (w n)) i₀
  have h0 :
      merkleHellmanIndGame dim q r w false (reencryptIndAdversary dim) n = PMF.pure false := by
    dsimp only [merkleHellmanIndGame, reencryptIndAdversary]
    rw [hfind]
    simp [hsum0, hne.symm]
  have h1 : merkleHellmanIndGame dim q r w true (reencryptIndAdversary dim) n = PMF.pure true := by
    dsimp only [merkleHellmanIndGame, reencryptIndAdversary]
    rw [hfind]
    simp [hsum1]
  rw [h0, h1, Game.advantage_pure_false_left]
  simp [Game.succProbability]

/-- Exact `= 1` uniform message-recovery success probability via `greedyDecodeAdversary` whenever
the published key `pubKey (q n) (r n) (w n)` is itself superincreasing. -/
theorem succProbability_greedyDecodeAdversary {dim q r : ℕ → ℕ} {w : ∀ n, Fin (dim n) → ℕ}
    {n : ℕ} (hpk : Superincreasing (pubKey (q n) (r n) (w n))) :
    Game.succProbability (merkleHellmanGuessGame dim q r w (greedyDecodeAdversary dim) n) = 1 := by
  have htrue : merkleHellmanGuessGame dim q r w (greedyDecodeAdversary dim) n = PMF.pure true := by
    have hbody :
        (fun m : Fin (dim n) → Bool =>
          ProbComp.eval (greedyDecodeAdversary dim n (pubKey (q n) (r n) (w n))
            (subsetSum (pubKey (q n) (r n) (w n)) m)) >>= fun g => PMF.pure (decide (g = m))) =
          fun _ => PMF.pure true := by
      funext m
      dsimp only [greedyDecodeAdversary]
      simp [greedyDecode_subsetSum_eq hpk m]
    dsimp only [merkleHellmanGuessGame]
    rw [PMF.monad_bind_eq_bind, hbody, PMF.bind_const]
  rw [htrue]
  simp [Game.succProbability]

end Cslib.Crypto.MerkleHellman
