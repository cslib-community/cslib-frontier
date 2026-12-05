/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.DesignatedVerifierSig
public import CslibFrontier.Languages.Probabilistic.Oracle

/-!
# Game-level non-transferability for designated-verifier signatures

Perfect (`ε = 0`) game-level `Game.IndistinguishableWithin` adaptive non-transferability lift for
the compact Schnorr OR-proof designated-verifier signature
(`Cslib.Crypto.Protocols.DesignatedVerifierSig`), after Jakobsson–Sako–Impagliazzo (EUROCRYPT 1996).

Because `signDist` and `simSignDist` are pointwise identically distributed for every fixed
challenge hash `H` and message `m` (`signDist_eq_simSignDist`), the multi-query oracle games
`dvsOracleRealGame` and `dvsOracleSimGame` are equal as games (`dvsOracleRealGame_eq_sim`).
Consequently, any adaptive adversary making arbitrary queries against the signing oracle cannot
distinguish the real signer (`skS`) from the designated verifier simulator (`skV`) with any
nonzero advantage, under any resource predicate `Within : ℕ → Resource → Adversary → Prop`.

## Main definitions

* `Cslib.Crypto.Protocols.DesignatedVerifierSig.dvsOracleRealGame`,
  `Cslib.Crypto.Protocols.DesignatedVerifierSig.dvsOracleSimGame`: adaptive multi-query oracle
  games answering each chosen message query `m` with `signDist` or `simSignDist`.

## Main results

* `Cslib.Crypto.Protocols.DesignatedVerifierSig.dvsOracleRealGame_eq_sim`: exact game equality
  lifting `signDist_eq_simSignDist` to adaptive multi-query oracle adversaries.
* `Cslib.Crypto.Protocols.DesignatedVerifierSig.dvsOracle_indistinguishableWithin`: perfect
  (`ε = 0`) game-level adaptive non-transferability over arbitrary `{Resource, Within}`.
-/

public section

namespace Cslib.Crypto.Protocols.DesignatedVerifierSig

open Cslib.Crypto Cslib.Probability
open scoped NNReal

section Concrete

variable {q : ℕ → ℕ} [∀ n, NeZero (q n)] {G M : ℕ → Type}
  [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
  (g : ∀ n, G n) (H : ∀ n, G n → G n → G n → G n → M n → ZMod (q n))
  (skS skV : ∀ n, ZMod (q n))

/-- Adaptive multi-query game answering each chosen message `m : M n` with the real signer's
distribution `signDist (g n) (H n) (skS n) (skV n • g n) m`. -/
@[expose] noncomputable def dvsOracleRealGame
    (A : ∀ n, ProbOracleComp (fun _ : M n => DVSSig (q n)) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun m => signDist (g n) (H n) (skS n) (skV n • g n) m)
    (A n)

/-- Adaptive multi-query game answering each chosen message `m : M n` with the designated
verifier's simulator distribution `simSignDist (g n) (H n) (skS n • g n) (skV n) m`. -/
@[expose] noncomputable def dvsOracleSimGame
    (A : ∀ n, ProbOracleComp (fun _ : M n => DVSSig (q n)) Bool) (n : ℕ) : Game :=
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle
      fun m => simSignDist (g n) (H n) (skS n • g n) (skV n) m)
    (A n)

/-- Exact game equality between `dvsOracleRealGame` and `dvsOracleSimGame` by pointwise equality
of the real and simulated signing oracles (`signDist_eq_simSignDist`). -/
theorem dvsOracleRealGame_eq_sim :
    dvsOracleRealGame g H skS skV = dvsOracleSimGame g H skS skV := by
  funext A n
  have horacle :
      (fun m : M n => signDist (g n) (H n) (skS n) (skV n • g n) m) =
        fun m => simSignDist (g n) (H n) (skS n • g n) (skV n) m :=
    funext fun m => signDist_eq_simSignDist (g n) (H n) (skS n) (skV n) m
  simp [dvsOracleRealGame, dvsOracleSimGame, horacle]

/-- **Perfect (`ε = 0`) game-level adaptive non-transferability**: lift of `signDist_eq_simSignDist`
showing `dvsOracleRealGame` and `dvsOracleSimGame` are indistinguishable with advantage `0` under
arbitrary `{Resource, Within}`. -/
theorem dvsOracle_indistinguishableWithin {Resource : Type*}
    (Within : ℕ → Resource →
      (∀ n, ProbOracleComp (fun _ : M n => DVSSig (q n)) Bool) → Prop) :
    Game.IndistinguishableWithin
      (dvsOracleRealGame g H skS skV)
      (dvsOracleSimGame g H skS skV)
      Within (fun _ _ => 0) := by
  intro n _ A _
  simp [dvsOracleRealGame_eq_sim]

end Concrete

end Cslib.Crypto.Protocols.DesignatedVerifierSig
