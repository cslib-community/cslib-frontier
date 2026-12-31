/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.RealEquiv
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.ServerCoupling
import CslibFrontier.Crypto.Protocols.UC.Impossibility.APAKE.ClientCoupling

/-!
# Plain-Model UC Impossibility and Quantitative Trade-Off for Augmented PAKE (`fapake`)

This module proves an original plain-model UC impossibility and concrete quantitative trade-off
against the ideal augmented PAKE functionality `fapake`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/APAKE.lean`) without random oracle (ROM),
common reference string (CRS), or any other shared setup: no plain-model two-party protocol
`P : PlainAPAKEProtocol` with polynomial-call bounded client and honest network schedule `sched`
whose honest server acceptance probability over an injective password dictionary of size `n + 1`
exceeds `2 / (n + 1)` by a constant `c > 0` (in particular, any perfectly complete protocol on at
least `3` passwords) UC-realizes `fapake sampleKey keyDom` (or `fapakeUniform keyLen`) in
`cslib-frontier`'s call-bounded statistical static-corruption UC model (`UC.Realizes`,
`UC.RealizesWithin`, `UC.EmulatesDummyWithin`).

All definitions and theorems are original library results (no external theorem is claimed;
Canetti2020, CanettiFischlin2001, and JareckiKrawczykXu2018 are cited as background context only).

## Proof overview

Given any plain-model two-party protocol `P` (independent local server and client machines with no
shared setup), interactive schedule `sched`, corrupted-client simulator `S1` (`C = {1}`), and
arbitrary simulator `S0` at any `C0` with `1 notin C0` (including `C0 = {0}` and `C0 = empty`):

1. **Corrupted-client experiment (`C = {1}`, `corruptClientEnv`):** samples `pw := pwd idx`
   uniformly from an injective dictionary `pwd : Fin (n + 1) -> List Bool`, provisions honest
   server `0` via `storePwdFile uid pw` + `serverSession sid uid`, runs `P`'s honest client
   locally, relays server messages through the adversary, and checks whether server `0` outputs
   `some (.key _)`. In the real world with `dummyAdversary`, this matches the honest `C = empty`
   execution (`eval_exec_real_corruptClientEnv`) and accepts with probability `avgServerAcceptProb`.
   In the ideal world `(fapake, S1)`, because `clientCorrupt = true` and `uid` is uncompromised,
   server `0` can output a key only if `S1`'s first online `testPwd` guess against `(0, sid)`
   equals `pw`.
2. **Corrupted-server / honest-client extraction experiment (`1 notin C0`, `corruptServerEnv`):**
   samples `pw := pwd idx` uniformly, starts honest client `1` on `(sid, uid, pw)` without
   registering `uid`, runs `S1` internally against the password-independent deterministic spy
   machine `fapakeSpyMachine` (`IsBounded 0`), relays client messages through the adversary, and
   checks whether `S1`'s latched first `testPwd` guess equals `pw`. By `ServerCoupling.lean`,
   `Ideal(corruptClientEnv) <= Real(corruptServerEnv)`.
3. **Single-online-guess ideal bound (`ClientCoupling.lean`):** in `(fapake, S0)` at any `C0` with
   `1 notin C0`, `uid` is unregistered, so `offlineTestPwd` and `impersonate` are no-ops and `S0`
   gets at most one online `testPwd` against `(1, sid)`. Coupling against the password-independent
   `fapakeClientSpyMachine` yields `Ideal(corruptServerEnv) <= 2 / (n + 1)` unconditionally for
   every simulator `S0` (regardless of `S0`'s budget, `sampleKey`, or `keyDom`).

Combining the three links yields the concrete quantitative trade-off:
`avgServerAcceptProb P sched kappa uid sid pwd <= 2 / (n + 1) + adv_1 + adv_0`.

## Scope and model boundary

* **Security layer:** statistical, call-bounded, computationally unbounded static-corruption UC
  (`UC.Realizes`, `UC.RealizesWithin`, `UC.EmulatesDummyWithin`, and pointwise
  `Game.IndistinguishableWithin`). Impossibility here does not by itself imply impossibility for
  computational strict-PPT UC (`UC.Computational.EmulatesOn`) or Canetti's ITM UC model
  ([Canetti2020]); no ITM UC equivalence is claimed.
* **Protocol class (`PlainAPAKEProtocol`):** covers arbitrary multi-round, randomized, interactive
  two-party protocols with strictly isolated local server and client states and no shared setup
  (no CRS, no ROM, no shared secret state). Completeness is measured for the `storePwdFile` +
  `serverSession` + `clientSession` flow of `fapake`.
* **Simulator quantification:** `UC.Realizes` fixes the simulator family `S kappa C` before the
  environment is chosen (receiving the static corruption set `C`); environment-dependent simulators
  are not covered.

## Main definitions

* `Cslib.Crypto.Protocols.UC.APAKE.threePasswords`: canonical injective 3-password dictionary
  `[[], [false], [true]]` yielding `2 / 3 < 1`.

## Main results

* `Cslib.Crypto.Protocols.UC.APAKE.avgServerAcceptProb_le_two_div_add_advantage`: concrete
  quantitative trade-off bounding `avgServerAcceptProb` by `2 / (n + 1)` plus two dummy-adversary
  advantages (`C = {1}` and any `C0` with `1 notin C0`).
* `Cslib.Crypto.Protocols.UC.APAKE.avgServerAcceptProb_le_of_indistinguishableWithin`: concrete
  pointwise trade-off from `Game.IndistinguishableWithin` at `C = {1}` and `C0` (`1 notin C0`).
* `Cslib.Crypto.Protocols.UC.APAKE.not_emulatesDummyWithin_fapake`,
  `Cslib.Crypto.Protocols.UC.APAKE.not_realizesWithin_fapake`: concrete impossibility against
  `EmulatesDummyWithin` and `RealizesWithin`.
* `Cslib.Crypto.Protocols.UC.APAKE.not_realizes_fapake`,
  `Cslib.Crypto.Protocols.UC.APAKE.not_realizes_fapake_of_perfectlyComplete`,
  `Cslib.Crypto.Protocols.UC.APAKE.not_realizes_fapakeUniform_of_perfectlyComplete`: asymptotic
  plain-model UC impossibility for `fapake` and `fapakeUniform`.
* `Cslib.Crypto.Protocols.UC.APAKE.not_realizes_cleartextAPAKE_fapakeUniform`,
  `Cslib.Crypto.Protocols.UC.APAKE.not_realizesWithin_cleartextAPAKE_fapakeUniform`: closed
  non-vacuous asymptotic and concrete refutation witnesses on `cleartextAPAKE`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC model context only.
* [R. Canetti and M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]:
  plain-model UC impossibility background context only.
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*][JareckiKrawczykXu2018]: aPAKE background context only.
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Polynomial
open Cslib.Crypto
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open scoped NNReal

/-! ### Canonical 3-password dictionary -/

/-- Canonical injective 3-password dictionary `[[], [false], [true]]` (`n = 2`, giving ideal
bound `2 / 3 < 1`). -/
@[expose] def threePasswords : Fin 3 → List Bool
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [false]
  | ⟨2, _⟩ => [true]

/-- `threePasswords` is injective. -/
theorem threePasswords_injective : Function.Injective threePasswords := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [threePasswords] at hij ⊢

/-! ### Core quantitative trade-off -/

/-- **Plain-Model UC aPAKE Quantitative Trade-Off:** for every plain-model two-party protocol `P`,
interactive schedule `sched`, `fapake sampleKey keyDom`, corrupted-client simulator `S1`
(`C = {1}`), arbitrary simulator `S0` at any `C0` with `1 notin C0` (e.g. `C0 = {0}` or
`C0 = empty`), and injective dictionary `pwd : Fin (n + 1) -> List Bool`, the honest server
acceptance probability is bounded by `2 / (n + 1)` plus the two dummy-adversary distinguishing
advantages. -/
theorem avgServerAcceptProb_le_two_div_add_advantage {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    (P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1)
    (sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1)
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    (κ : ℕ) (z : List Bool) :
    avgServerAcceptProb P sched κ uid sid pwd ≤
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      advantage P.toProtocol (fapake sampleKey keyDom).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv P sched uid sid pwd) κ z +
      advantage P.toProtocol (fapake sampleKey keyDom).toProtocol
        (dummyAdversary 2 _ _) S₀ C₀ (corruptServerEnv S₁ sched uid sid pwd) κ z := by
  have hreal : avgServerAcceptProb P sched κ uid sid pwd =
      Game.succProbability (exec P.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv P sched uid sid pwd) κ z).eval := by
    rw [avgServerAcceptProb, eval_exec_real_corruptClientEnv P sched uid sid pwd κ z []]
  have h1 : Game.succProbability (exec P.toProtocol (dummyAdversary 2 _ _) {1}
        (corruptClientEnv P sched uid sid pwd) κ z).eval ≤
      Game.succProbability (exec (fapake sampleKey keyDom).toProtocol S₁ {1}
        (corruptClientEnv P sched uid sid pwd) κ z).eval +
      advantage P.toProtocol (fapake sampleKey keyDom).toProtocol
        (dummyAdversary 2 _ _) S₁ {1} (corruptClientEnv P sched uid sid pwd) κ z :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  have h2 := succProbability_ideal_corruptClientEnv_le_real_corruptServerEnv
    P sampleKey keyDom S₁ sched uid sid pwd hC₀ κ z z
  have h3 : Game.succProbability (exec P.toProtocol (dummyAdversary 2 _ _) C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval ≤
      Game.succProbability (exec (fapake sampleKey keyDom).toProtocol S₀ C₀
        (corruptServerEnv S₁ sched uid sid pwd) κ z).eval +
      advantage P.toProtocol (fapake sampleKey keyDom).toProtocol
        (dummyAdversary 2 _ _) S₀ C₀ (corruptServerEnv S₁ sched uid sid pwd) κ z :=
    Game.succProbability_le_add_of_advantage_le le_rfl
  have h4 := succProbability_ideal_corruptServerEnv_le
    sampleKey keyDom S₁ S₀ sched uid sid hpwd hC₀ κ z
  rw [hreal, ← NNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4 ⊢
  linarith

/-! ### Concrete `Game.IndistinguishableWithin`, `EmulatesDummyWithin`, and `RealizesWithin` -/

/-- **Concrete `Game.IndistinguishableWithin` Trade-Off:** at a single security parameter `kappa`
with pointwise query budgets `(bInit, bIn, bNet, bSched, tS)`, concrete
`Game.IndistinguishableWithin` bounds at `C = {1}` (error `eps1`) and `C0` (`1 notin C0`,
error `eps0`) imply
`avgServerAcceptProb <= 2 / (n + 1) + eps1 kappa (bInit + bIn + bSched * (bNet + 1) + 4) +
  eps0 kappa (tS + bSched * (tS + 1) + 2)`. -/
theorem avgServerAcceptProb_le_of_indistinguishableWithin {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    {S₁ S₀ : PlainAPAKESim Key NetQ0 NetR0 NetQ1 NetR1}
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd) {C₀ : Finset (Fin 2)} (hC₀ : (1 : Fin 2) ∉ C₀)
    {κ bInit bIn bNet bSched tS : ℕ} (z : List Bool)
    (hInit : OracleComp.IsQueryBounded (P.initClient κ) bInit)
    (hIn : ∀ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) bIn)
    (hNet : ∀ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) bNet)
    (hSched : OracleComp.IsQueryBounded (sched κ) bSched)
    (hS : (S₁ κ {1}).IsBounded tS)
    {ε₁ ε₀ : ℕ → ℕ → ℝ≥0}
    (h1 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) {1} Z κ' z).eval)
      (fun Z κ' => (exec (fapake sampleKey keyDom).toProtocol S₁ {1} Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₁)
    (h0 : Game.IndistinguishableWithin
      (fun (Z : Environment 2 APAKEInput (APAKEOutput Key)
        (PlainAPAKERoutedQ NetQ0 NetQ1) (PlainAPAKERoutedR Key NetR0 NetR1)) κ' =>
        (exec P.toProtocol (dummyAdversary 2 _ _) C₀ Z κ' z).eval)
      (fun Z κ' => (exec (fapake sampleKey keyDom).toProtocol S₀ C₀ Z κ' z).eval)
      (fun κ' q Z => OracleComp.IsQueryBounded (Z κ' z) q) ε₀) :
    avgServerAcceptProb P sched κ uid sid pwd ≤
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      ε₁ κ (bInit + bIn + bSched * (bNet + 1) + 4) +
      ε₀ κ (tS + bSched * (tS + 1) + 2) := by
  have htr := avgServerAcceptProb_le_two_div_add_advantage
    P sched sampleKey keyDom S₁ S₀ uid sid hpwd hC₀ κ z
  have ha1 := h1 κ (bInit + bIn + bSched * (bNet + 1) + 4)
    (corruptClientEnv P sched uid sid pwd)
    (isQueryBounded_corruptClientEnv hInit hIn hNet hSched z)
  have ha0 := h0 κ (tS + bSched * (tS + 1) + 2)
    (corruptServerEnv S₁ sched uid sid pwd)
    (isQueryBounded_corruptServerEnv hS hSched z)
  exact htr.trans (add_le_add (add_le_add le_rfl ha1) ha0)

/-- **Concrete Impossibility against `EmulatesDummyWithin`:** if `P`'s client and `sched` have
polynomial call budgets and at some `kappa` the error bound `eps` satisfies
`2 / (n + 1) + eps (pInit + pIn + pSched * (pNet + 1) + 4) kappa +
  eps (pD + pSched * (pD + 1) + 2) kappa < avgServerAcceptProb P sched kappa uid sid pwd`,
then `P.toProtocol` does not emulate `(fapake sampleKey keyDom).toProtocol` against the dummy
adversary within `(pD, eps)`. -/
theorem not_emulatesDummyWithin_fapake {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd)
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    (pD : Polynomial ℕ) (ε : Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      ε (pInit + pIn + pSched * (pNet + 1) + 4) κ +
      ε (pD + pSched * (pD + 1) + 2) κ <
      avgServerAcceptProb P sched κ uid sid pwd) :
    ¬ EmulatesDummyWithin P.toProtocol (fapake sampleKey keyDom).toProtocol pD ε := by
  rintro ⟨S, hS_poly, hadv⟩
  have hC0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  refine not_lt_of_ge ?_ hgap
  have htr := avgServerAcceptProb_le_two_div_add_advantage
    P sched sampleKey keyDom S S uid sid hpwd hC0 κ []
  have ha1 := hadv {1} (corruptClientEnv P sched uid sid pwd) _
    (corruptClientEnv_polyBounded hInit hIn hNet hSched) κ []
  have ha0 := hadv {0} (corruptServerEnv S sched uid sid pwd) _
    (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) hSched) κ []
  exact htr.trans (add_le_add (add_le_add le_rfl ha1) ha0)

/-- **Concrete Impossibility against `RealizesWithin`:** lifts `not_emulatesDummyWithin_fapake`
to `RealizesWithin P.toProtocol (fapake sampleKey keyDom) g eps`. -/
theorem not_realizesWithin_fapake {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd)
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    (g : Polynomial ℕ) (ε : Polynomial ℕ → Polynomial ℕ → ℕ → ℝ≥0) (κ : ℕ)
    (hgap : ∀ pD, SimPolyBound g 1 pD →
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) +
      ε 1 (pInit + pIn + pSched * (pNet + 1) + 4) κ +
      ε 1 (pD + pSched * (pD + 1) + 2) κ <
      avgServerAcceptProb P sched κ uid sid pwd) :
    ¬ RealizesWithin P.toProtocol (fapake sampleKey keyDom) g ε :=
  fun h => h.emulatesDummyWithin.elim fun pD ⟨hg, hd⟩ =>
    not_emulatesDummyWithin_fapake sampleKey keyDom uid sid hpwd hInit hIn hNet hSched
      pD (ε 1) κ (hgap pD hg) hd

/-! ### Asymptotic plain-model UC impossibility -/

/-- **Plain-Model UC Impossibility for `fapake`:** no plain-model two-party protocol `P` with
polynomial-call bounded client and schedule whose honest server acceptance probability over an
injective dictionary of size `n + 1` eventually exceeds `2 / (n + 1)` by a constant `c > 0`
UC-realizes `fapake sampleKey keyDom` in the call-bounded statistical sense of `UC.Realizes`. -/
theorem not_realizes_fapake {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (uid : APAKEUserId) (sid : PAKESessionId) {n : ℕ} {pwd : Fin (n + 1) → List Bool}
    (hpwd : Function.Injective pwd)
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    {c : ℝ≥0} (hc : 0 < c)
    (hcomplete : ∀ᶠ κ in Filter.atTop,
      (2 : ℝ≥0) / (n + 1 : ℝ≥0) + c ≤ avgServerAcceptProb P sched κ uid sid pwd) :
    ¬ Realizes P.toProtocol (fapake sampleKey keyDom) := by
  intro hreal
  obtain ⟨S, pD, hS_poly, hsim⟩ := (emulates_iff_emulatesDummy _ _).mp hreal
  obtain ⟨ε₁, hε₁_neg, hε₁⟩ := hsim (pInit + pIn + pSched * (pNet + 1) + 4)
  obtain ⟨ε₀, hε₀_neg, hε₀⟩ := hsim (pD + pSched * (pD + 1) + 2)
  have ht : Filter.Tendsto (fun κ => ε₁ κ + ε₀ κ) Filter.atTop (nhds 0) := by
    simpa using (hε₁_neg.add hε₀_neg) 0
  obtain ⟨κ, hκ_complete, hκ_lt⟩ := (hcomplete.and (ht.eventually_lt_const hc)).exists
  have hC0 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  refine not_lt_of_ge ?_ (add_lt_add_right hκ_lt ((2 : ℝ≥0) / (n + 1 : ℝ≥0)))
  have htr := avgServerAcceptProb_le_two_div_add_advantage
    P sched sampleKey keyDom S S uid sid hpwd hC0 κ []
  have ha1 := hε₁ {1} (corruptClientEnv P sched uid sid pwd)
    (corruptClientEnv_polyBounded hInit hIn hNet hSched) κ []
  have ha0 := hε₀ {0} (corruptServerEnv S sched uid sid pwd)
    (corruptServerEnv_polyBounded (fun κ' => hS_poly κ' {1}) hSched) κ []
  calc
    (2 : ℝ≥0) / (n + 1 : ℝ≥0) + c ≤ avgServerAcceptProb P sched κ uid sid pwd := hκ_complete
    _ ≤ (2 : ℝ≥0) / (n + 1 : ℝ≥0) + ε₁ κ + ε₀ κ :=
      htr.trans (add_le_add (add_le_add le_rfl ha1) ha0)
    _ = (2 : ℝ≥0) / (n + 1 : ℝ≥0) + (ε₁ κ + ε₀ κ) := add_assoc _ _ _

/-- **Plain-Model UC Impossibility for Perfectly Complete aPAKE Protocols:** any plain-model
protocol `P` with polynomial-call bounded client and schedule whose dictionary-averaged acceptance
probability on `threePasswords` is `1` for all `kappa` cannot UC-realize `fapake sampleKey keyDom`.
-/
theorem not_realizes_fapake_of_perfectlyComplete {Key NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol Key NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (uid : APAKEUserId) (sid : PAKESessionId)
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    (hcomplete : ∀ κ, avgServerAcceptProb P sched κ uid sid threePasswords = 1) :
    ¬ Realizes P.toProtocol (fapake sampleKey keyDom) := by
  refine not_realizes_fapake sampleKey keyDom uid sid threePasswords_injective
    hInit hIn hNet hSched (c := (1 : ℝ≥0) / 3) (by positivity)
    (Filter.Eventually.of_forall fun κ => ?_)
  rw [hcomplete κ]
  norm_num

/-- **Plain-Model UC Impossibility for `fapakeUniform`:** specialization of
`not_realizes_fapake_of_perfectlyComplete` to `fapakeUniform keyLen`. -/
theorem not_realizes_fapakeUniform_of_perfectlyComplete {NetQ0 NetR0 NetQ1 NetR1 : Type}
    {P : PlainAPAKEProtocol (List Bool) NetQ0 NetR0 NetQ1 NetR1}
    {sched : PlainAPAKESched NetQ0 NetR0 NetQ1 NetR1}
    (keyLen : ℕ → ℕ) (uid : APAKEUserId) (sid : PAKESessionId)
    {pInit pIn pNet pSched : Polynomial ℕ}
    (hInit : ∀ κ, OracleComp.IsQueryBounded (P.initClient κ) (pInit.eval κ))
    (hIn : ∀ κ x s, OracleComp.IsQueryBounded ((P.clientInput κ x).run s) (pIn.eval κ))
    (hNet : ∀ κ q1 s, OracleComp.IsQueryBounded ((P.clientNet κ q1).run s) (pNet.eval κ))
    (hSched : ∀ κ, OracleComp.IsQueryBounded (sched κ) (pSched.eval κ))
    (hcomplete : ∀ κ, avgServerAcceptProb P sched κ uid sid threePasswords = 1) :
    ¬ Realizes P.toProtocol (fapakeUniform keyLen) :=
  not_realizes_fapake_of_perfectlyComplete
    (fun κ => BitString.uniformBits (keyLen κ)) (fun κ k => decide (k.length = keyLen κ))
    uid sid hInit hIn hNet hSched hcomplete

/-! ### Closed non-vacuous witness examples -/

/-- Closed non-vacuous witness: `cleartextAPAKE` cannot UC-realize `fapakeUniform keyLen`. -/
theorem not_realizes_cleartextAPAKE_fapakeUniform (keyLen : ℕ → ℕ) :
    ¬ Realizes cleartextAPAKE.toProtocol (fapakeUniform keyLen) :=
  not_realizes_fapakeUniform_of_perfectlyComplete keyLen ⟨[]⟩ ⟨[]⟩
    (pInit := 0) (pIn := 0) (pNet := 0) (pSched := Polynomial.C 2)
    (fun _ => by
      rw [Polynomial.eval_zero]
      exact .pure _ 0)
    (fun _ x _ => by
      rw [Polynomial.eval_zero]
      cases x <;> exact .pure _ 0)
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact .pure _ 0)
    (fun κ => by simpa only [Polynomial.eval_C] using (cleartextSched_budgets ⟨[]⟩ κ).1)
    (fun κ => cleartextAPAKE_avgServerAcceptProb κ ⟨[]⟩ ⟨[]⟩ threePasswords)

/-- Closed non-vacuous concrete `RealizesWithin` refutation witness on `cleartextAPAKE` at error
bound `1 / 10` (`2 / 3 + 1 / 10 + 1 / 10 < 1`). -/
theorem not_realizesWithin_cleartextAPAKE_fapakeUniform (keyLen : ℕ → ℕ) (g : Polynomial ℕ) :
    ¬ RealizesWithin cleartextAPAKE.toProtocol (fapakeUniform keyLen) g
      (fun _ _ _ => (1 : ℝ≥0) / 10) := by
  refine not_realizesWithin_fapake
    (fun κ => BitString.uniformBits (keyLen κ)) (fun κ k => decide (k.length = keyLen κ))
    ⟨[]⟩ ⟨[]⟩ threePasswords_injective
    (pInit := 0) (pIn := 0) (pNet := 0) (pSched := Polynomial.C 2)
    (fun _ => by
      rw [Polynomial.eval_zero]
      exact .pure _ 0)
    (fun _ x _ => by
      rw [Polynomial.eval_zero]
      cases x <;> exact .pure _ 0)
    (fun _ _ _ => by
      rw [Polynomial.eval_zero]
      exact .pure _ 0)
    (fun κ => by simpa only [Polynomial.eval_C] using (cleartextSched_budgets ⟨[]⟩ κ).1)
    g (fun _ _ _ => (1 : ℝ≥0) / 10) 0 fun _ _ => ?_
  rw [cleartextAPAKE_avgServerAcceptProb]
  norm_num

end Cslib.Crypto.Protocols.UC.APAKE
