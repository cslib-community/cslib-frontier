/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AdaptorSig
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# Concrete security bounds and attacks for Schnorr adaptor signatures

This module connects `Cslib.Crypto.Protocols.AdaptorSig` to `Game.IndistinguishableWithin` and
`Game.SuccWithin` along four concrete security statements:

1. **Multi-session `Q`-query marginal unlinkability (`adaptMultiGame_indistinguishableWithin`):**
   against any adaptive `ProbOracleComp` distinguisher making at most `Q` oracle calls `(m, t)`
   (`Game.WithinQueries`), an oracle returning adapted signatures
   `adapt g (preSign g H sk m (t • g) r) t` with `δ₁ n`-close nonces `ν₁ n` is indistinguishable
   from a fresh standard-Schnorr oracle with `δ₂ n`-close nonces `ν₂ n` within advantage
   `(Q : ℝ≥0) * (δ₁ n + δ₂ n)` (and `0` when both use exact uniform nonces,
   `adaptMultiGame_uniform_indistinguishableWithin`).
2. **Asymptotic bridge (`adaptMultiGame_indistinguishable`):** when `δ₁` and `δ₂` are negligible,
   the multi-session concrete bound yields `Game.Indistinguishable` against all adversaries with a
   polynomially bounded query schedule.
3. **Joint `(ps, sig)` witness leakage (`advantage_jointPreAndAdaptGame_distinguisher`):** in sharp
   contrast to marginal signature unlinkability, observing a single pre-signature together with its
   adapted signature deterministically reveals `t = extract ps sig`, allowing
   `jointExtractDistinguisher` to distinguish any `t₀ ≠ t₁` with exact `Game.advantage = 1` for
   every nonce distribution.
4. **Conditional extraction reductions (`adaptComplete_succWithin_of_reduction_le`,
   `atomicSwap_succWithin_of_reduction_le`):** single-step `Game.SuccWithin.of_reduction` helpers
   showing that any `SuccWithin` bound on target-witness recovery (respectively Chain-1 completion)
   transfers cleanly to adaptor completion matching `ps.R + t • g` (respectively Chain-2 atomic-swap
   completion) without extra query or time overhead claims.
-/

public section

namespace Cslib.Crypto.Protocols.AdaptorSig

open Cslib.Crypto Cslib.Probability Cslib.Interactive
open scoped ENNReal NNReal

section MultiSessionUnlinkability

variable {q : ℕ} {G M : Type}

/-- Query signature `(m, t) ↦ SchnorrSig G q` for multi-session adaptor-signature unlinkability. -/
abbrev AdaptorQuerySpec (G M : Type) (q : ℕ) : OracleSpec (M × ZMod q) :=
  fun _ => SchnorrSig G q

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Stateful query handler returning adapted signatures `adapt g (preSign g H sk m (t • g) r) t`
with nonce `r` sampled from `ν n`. -/
@[expose] noncomputable def adaptQueryOracle (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (n : ℕ) :
    (M × ZMod q) → StateT Unit PMF (SchnorrSig G q) :=
  fun req s => (ν n).map fun r => (adapt g (preSign g H sk req.fst (req.snd • g) r) req.snd, s)

/-- Stateful query handler returning fresh standard Schnorr signatures `schnorrSign g H sk m r`
with nonce `r` sampled from `ν n`. -/
@[expose] noncomputable def schnorrQueryOracle (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (n : ℕ) :
    (M × ZMod q) → StateT Unit PMF (SchnorrSig G q) :=
  fun req s => (ν n).map fun r => (schnorrSign g H sk req.fst r, s)

/-- Adaptive multi-session game interacting with `adaptQueryOracle`. -/
@[expose] noncomputable def adaptMultiGame (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q)
    (adversary : ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec G M q) Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith (adaptQueryOracle ν g H sk n) (adversary n []) ()).map Prod.fst

/-- Adaptive multi-session game interacting with `schnorrQueryOracle`. -/
@[expose] noncomputable def schnorrMultiGame (ν : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q)
    (adversary : ℕ → List Bool → ProbOracleComp (AdaptorQuerySpec G M q) Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith (schnorrQueryOracle ν g H sk n) (adversary n []) ()).map Prod.fst

/-- Single-sample statistical closeness between adapted signatures under `ν₁` and fresh standard
Schnorr signatures under `ν₂`, mediated by `preSignAdaptProb_eq_schnorrSignProb`. -/
theorem closeTo_adaptWithNonce_schnorrWithNonce [NeZero q] (ν₁ ν₂ : PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (m : M) (t : ZMod q) {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : CloseTo ν₁ (PMF.uniformOfFintype (ZMod q)) δ₁)
    (h₂ : CloseTo ν₂ (PMF.uniformOfFintype (ZMod q)) δ₂) :
    CloseTo (ν₁.map fun r => adapt g (preSign g H sk m (t • g) r) t)
      (ν₂.map (schnorrSign g H sk m)) (δ₁ + δ₂) := by
  have ha : CloseTo (ν₁.map fun r => adapt g (preSign g H sk m (t • g) r) t)
      (preSignAdaptProb g H sk m t) δ₁ :=
    h₁.map fun r => adapt g (preSign g H sk m (t • g) r) t
  have hs : CloseTo (schnorrSignProb g H sk m) (ν₂.map (schnorrSign g H sk m)) δ₂ :=
    (h₂.map (schnorrSign g H sk m)).symm
  rw [preSignAdaptProb_eq_schnorrSignProb] at ha
  exact ha.trans hs

/-- **Concrete `Q`-query marginal unlinkability:** every adaptive `ProbOracleComp` adversary making
at most `Q` queries (`Game.WithinQueries`) has distinguishing advantage at most `Q * (δ₁ n + δ₂ n)`
between adapted signatures (with `δ₁`-close nonces) and fresh Schnorr signatures (with `δ₂`-close
nonces). -/
theorem adaptMultiGame_indistinguishableWithin [NeZero q] (ν₁ ν₂ : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (δ₁ δ₂ : ℕ → ℝ≥0)
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (h₂ : ∀ n, CloseTo (ν₂ n) (PMF.uniformOfFintype (ZMod q)) (δ₂ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (adaptMultiGame ν₁ g H sk) (schnorrMultiGame ν₂ g H sk)
      Game.WithinQueries (fun n Q => (Q : ℝ≥0) * (δ₁ n + δ₂ n)) := by
  intro n Q adversary hQ
  have hstep : ∀ qop (s : Unit),
      CloseTo
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (adaptQueryOracle ν₁ g H sk n) qop s)
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m))
          (schnorrQueryOracle ν₂ g H sk n) qop s)
        (((Sum.elim (fun _ => 0) (fun _ => 1) qop : ℕ) : ℝ≥0∞) *
          ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞)) := by
    rintro (k | req) s
    · simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    · simp only [OracleComp.sumHandler, Sum.elim_inr, Nat.cast_one, one_mul,
        adaptQueryOracle, schnorrQueryOracle, ENNReal.coe_add]
      have hsig := closeTo_adaptWithNonce_schnorrWithNonce (ν₁ n) (ν₂ n) g H sk req.fst req.snd
        (h₁ n) (h₂ n)
      simpa [PMF.map_comp, Function.comp_def] using hsig.map (fun sig => (sig, s))
  have hrun := hQ.closeTo_runWith hstep ()
  have hcast : (Q : ℝ≥0∞) * ((δ₁ n + δ₂ n : ℝ≥0) : ℝ≥0∞) =
      (((Q : ℝ≥0) * (δ₁ n + δ₂ n) : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hcast] at hrun
  exact Game.advantage_map_le_of_closeTo hrun Prod.fst

/-- With exact uniform nonces, multi-session adapted and fresh Schnorr signatures are concretely
indistinguishable with zero error against arbitrary `Q`-query adaptive adversaries. -/
theorem adaptMultiGame_uniform_indistinguishableWithin [NeZero q] (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) :
    Game.IndistinguishableWithin
      (adaptMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk)
      (schnorrMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g H sk)
      Game.WithinQueries (fun _ _ => 0) := by
  have h := adaptMultiGame_indistinguishableWithin
    (fun _ => PMF.uniformOfFintype (ZMod q)) (fun _ => PMF.uniformOfFintype (ZMod q))
    g H sk (fun _ => 0) (fun _ => 0)
    (fun _ => by simp)
    (fun _ => by simp)
  simpa using h

/-- **Asymptotic multi-session unlinkability bridge:** when the nonce statistical errors `δ₁` and
`δ₂` are negligible, every polynomially query-bounded `ProbOracleComp` distinguisher has negligible
advantage. -/
theorem adaptMultiGame_indistinguishable [NeZero q] (ν₁ ν₂ : ℕ → PMF (ZMod q)) (g : G)
    (H : G → G → M → ZMod q) (sk : ZMod q) (δ₁ δ₂ : ℕ → ℝ≥0)
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (h₂ : ∀ n, CloseTo (ν₂ n) (PMF.uniformOfFintype (ZMod q)) (δ₂ n : ℝ≥0∞))
    (hneg₁ : Negligible δ₁) (hneg₂ : Negligible δ₂) :
    Game.Indistinguishable (adaptMultiGame ν₁ g H sk) (schnorrMultiGame ν₂ g H sk)
      (fun adv => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, Game.WithinQueries n (Q n) adv) := by
  refine (adaptMultiGame_indistinguishableWithin ν₁ ν₂ g H sk δ₁ δ₂ h₁ h₂).indistinguishable
    PolynomiallyBounded (fun _ h => h) fun Q hQ => ?_
  simpa only [mul_comm, Pi.add_apply] using (hneg₁.add hneg₂).polynomiallyBounded_mul hQ

end MultiSessionUnlinkability

section JointWitnessLeakage

variable {q : ℕ} {G M : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Joint `(ps, sig)` experiment giving the adversary both a pre-signature under `t • g` and its
adapted signature `adapt g ps t`, with nonce sampled from `ν n`. -/
@[expose] noncomputable def jointPreAndAdaptGame (g : G) (H : G → G → M → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) (m : M) (t : ZMod q)
    (adv : (PreSig G q × SchnorrSig G q) → PMF Bool) (n : ℕ) : Game :=
  (ν n).bind fun r =>
    let ps := preSign g H sk m (t • g) r
    adv (ps, adapt g ps t)

/-- Explicit witness-extraction distinguisher checking `extract ps sig = t₀`. -/
@[expose] noncomputable def jointExtractDistinguisher (t₀ : ZMod q) :
    (PreSig G q × SchnorrSig G q) → PMF Bool :=
  fun pair => PMF.pure (decide (extract pair.fst pair.snd = t₀))

/-- Evaluating `jointPreAndAdaptGame` with `jointExtractDistinguisher t₀` returns `true` iff
`t = t₀`, for every nonce distribution `ν`. -/
theorem jointPreAndAdaptGame_distinguisher_eq (g : G) (H : G → G → M → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) (m : M) (t t₀ : ZMod q) (n : ℕ) :
    jointPreAndAdaptGame g H ν sk m t (jointExtractDistinguisher t₀) n =
      PMF.pure (decide (t = t₀)) := by
  simp [jointPreAndAdaptGame, jointExtractDistinguisher, extract_adapt]

/-- **Honest-game joint leakage attack (`advantage = 1`):** unlike marginal adapted signatures,
observing `(ps, adapt g ps t)` together lets `jointExtractDistinguisher t₀` distinguish `t₀ ≠ t₁`
with exact advantage `1` regardless of how `r` is distributed. -/
theorem advantage_jointPreAndAdaptGame_distinguisher (g : G) (H : G → G → M → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) (m : M) {t₀ t₁ : ZMod q} (hne : t₀ ≠ t₁) (n : ℕ) :
    Game.advantage (jointPreAndAdaptGame g H ν sk m t₀ (jointExtractDistinguisher t₀) n)
      (jointPreAndAdaptGame g H ν sk m t₁ (jointExtractDistinguisher t₀) n) = 1 := by
  rw [jointPreAndAdaptGame_distinguisher_eq, jointPreAndAdaptGame_distinguisher_eq,
    decide_eq_true rfl, decide_eq_false hne.symm, Game.advantage_pure_false]
  simp [Game.succProbability]

end JointWitnessLeakage

section ConditionalReductions

/-- Target experiment for completing a valid pre-signature `ps n` into a signature `sig` satisfying
`verify (g n) (H n) (pk n) (m n) sig` and `sig.R = (ps n).R + t n • g n`. -/
@[expose] noncomputable def adaptCompleteGame {q : ℕ → ℕ} {G M : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    (g pk : ∀ n, G n) (H : ∀ n, G n → G n → M n → ZMod (q n)) (m : ∀ n, M n)
    (t : ∀ n, ZMod (q n)) (ps : ∀ n, PreSig (G n) (q n))
    (adv : ∀ n, G n → PreSig (G n) (q n) → PMF (SchnorrSig (G n) (q n))) (n : ℕ) : Game :=
  (adv n (pk n) (ps n)).map fun sig =>
    decide (verify (g n) (H n) (pk n) (m n) sig ∧ sig.R = (ps n).R + t n • g n)

/-- Source witness-recovery experiment asking for `t' = t n` from `(g n, t n • g n)`. -/
@[expose] noncomputable def witnessRecoveryGame {q : ℕ → ℕ} {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    (g : ∀ n, G n) (t : ∀ n, ZMod (q n))
    (adv : ∀ n, G n → G n → PMF (ZMod (q n))) (n : ℕ) : Game :=
  (adv n (g n) (t n • g n)).map fun t' => decide (t' = t n)

/-- Deterministic extractor mapping an adaptor-completion adversary to a witness-recovery
adversary via `extract (ps n)`. -/
@[expose] noncomputable def adaptToWitnessAdv {q : ℕ → ℕ} {G : ℕ → Type*}
    (pk : ∀ n, G n) (ps : ∀ n, PreSig (G n) (q n))
    (adv : ∀ n, G n → PreSig (G n) (q n) → PMF (SchnorrSig (G n) (q n))) :
    ∀ n, G n → G n → PMF (ZMod (q n)) :=
  fun n _ _ => (adv n (pk n) (ps n)).map (extract (ps n))

/-- **Step helper (`Game.SuccWithin.of_reduction`, #5285 / #11120):** when `q n` is prime,
`g n ≠ 0`, and `ps n` is a valid pre-signature under `t n • g n`, any `SuccWithin` bound on
`witnessRecoveryGame` transfers through `adaptToWitnessAdv` to `adaptCompleteGame` with loss `1`
and error `0`. No asymptotic or time/query-bounded reduction claim is made here beyond the explicit
`Within` predicates. -/
theorem adaptComplete_succWithin_of_reduction_le {q : ℕ → ℕ} {G M : ℕ → Type*}
    {SourceResource TargetResource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, Fact (q n).Prime]
    {g pk : ∀ n, G n} (hg : ∀ n, g n ≠ 0)
    (H : ∀ n, G n → G n → M n → ZMod (q n)) (m : ∀ n, M n) (t : ∀ n, ZMod (q n))
    {ps : ∀ n, PreSig (G n) (q n)}
    (hpre : ∀ n, preVerify (g n) (H n) (pk n) (m n) (t n • g n) (ps n))
    {SourceWithin : ℕ → SourceResource → (∀ n, G n → G n → PMF (ZMod (q n))) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (∀ n, G n → PreSig (G n) (q n) → PMF (SchnorrSig (G n) (q n))) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (witnessRecoveryGame g t) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv →
      SourceWithin n (mapRes n r) (adaptToWitnessAdv pk ps adv)) :
    Game.SuccWithin (adaptCompleteGame g pk H m t ps) TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  have hred : Game.SuccWithin (adaptCompleteGame g pk H m t ps) TargetWithin
      (fun n r => 1 * ε n (mapRes n r) + 0) :=
    Game.SuccWithin.of_reduction hsource (adaptToWitnessAdv pk ps) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adv _ => by
        simp only [one_mul, add_zero, Game.succProbability, adaptCompleteGame, witnessRecoveryGame,
          adaptToWitnessAdv, PMF.map_comp, Function.comp_def]
        refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
        simp only [PMF.map_apply]
        refine tsum_le_tsum fun sig => ?_
        by_cases hsig : verify (g n) (H n) (pk n) (m n) sig ∧ sig.R = (ps n).R + t n • g n
        · have hext : extract (ps n) sig = t n :=
            extract_eq_of_verify (hg n) (hpre n) hsig.1 hsig.2
          simp [hsig, hext]
        · simp [hsig]
  simpa only [one_mul, add_zero] using hred

/-- Cross-chain atomic-swap reduction mapping a Chain-2 completion adversary to a Chain-1
completion adversary via `atomicSwap_extract_and_adapt`. -/
@[expose] noncomputable def swapChain2ToChain1Adv {q : ℕ → ℕ} {G₁ G₂ : ℕ → Type*}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)]
    (g₁ : ∀ n, G₁ n) (pkB : ∀ n, G₂ n) (psB : ∀ n, PreSig (G₂ n) (q n))
    (advB : ∀ n, G₂ n → PreSig (G₂ n) (q n) → PMF (SchnorrSig (G₂ n) (q n))) :
    ∀ n, G₁ n → PreSig (G₁ n) (q n) → PMF (SchnorrSig (G₁ n) (q n)) :=
  fun n _ ps1 => (advB n (pkB n) (psB n)).map fun sigB =>
    adapt (g₁ n) ps1 (extract (psB n) sigB)

/-- **Atomic-swap step helper (`Game.SuccWithin.of_reduction`, #5285 / #11120):** given valid
pre-signatures `psA` and `psB` locked to `t n`, concrete hardness (`Game.SuccWithin`) of Chain-1
completion transfers through `swapChain2ToChain1Adv` to Chain-2 completion. -/
theorem atomicSwap_succWithin_of_reduction_le {q : ℕ → ℕ} {G₁ G₂ M₁ M₂ : ℕ → Type*}
    {SourceResource TargetResource : Type*}
    [∀ n, AddCommGroup (G₁ n)] [∀ n, Module (ZMod (q n)) (G₁ n)] [∀ n, DecidableEq (G₁ n)]
    [∀ n, AddCommGroup (G₂ n)] [∀ n, Module (ZMod (q n)) (G₂ n)] [∀ n, DecidableEq (G₂ n)]
    [∀ n, Fact (q n).Prime]
    (g₁ : ∀ n, G₁ n) {g₂ : ∀ n, G₂ n} (hg₂ : ∀ n, g₂ n ≠ 0)
    (pkA : ∀ n, G₁ n) (pkB : ∀ n, G₂ n)
    (H₁ : ∀ n, G₁ n → G₁ n → M₁ n → ZMod (q n))
    (H₂ : ∀ n, G₂ n → G₂ n → M₂ n → ZMod (q n))
    (mA : ∀ n, M₁ n) (mB : ∀ n, M₂ n) (t : ∀ n, ZMod (q n))
    {psA : ∀ n, PreSig (G₁ n) (q n)} {psB : ∀ n, PreSig (G₂ n) (q n)}
    (hpsA : ∀ n, preVerify (g₁ n) (H₁ n) (pkA n) (mA n) (t n • g₁ n) (psA n))
    (hpsB : ∀ n, preVerify (g₂ n) (H₂ n) (pkB n) (mB n) (t n • g₂ n) (psB n))
    {SourceWithin : ℕ → SourceResource →
      (∀ n, G₁ n → PreSig (G₁ n) (q n) → PMF (SchnorrSig (G₁ n) (q n))) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (∀ n, G₂ n → PreSig (G₂ n) (q n) → PMF (SchnorrSig (G₂ n) (q n))) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (adaptCompleteGame g₁ pkA H₁ mA t psA) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r advB, TargetWithin n r advB →
      SourceWithin n (mapRes n r) (swapChain2ToChain1Adv g₁ pkB psB advB)) :
    Game.SuccWithin (adaptCompleteGame g₂ pkB H₂ mB t psB) TargetWithin
      (fun n r => ε n (mapRes n r)) := by
  have hred : Game.SuccWithin (adaptCompleteGame g₂ pkB H₂ mB t psB) TargetWithin
      (fun n r => 1 * ε n (mapRes n r) + 0) :=
    Game.SuccWithin.of_reduction hsource (swapChain2ToChain1Adv g₁ pkB psB) mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ advB _ => by
        simp only [one_mul, add_zero, Game.succProbability, adaptCompleteGame,
          swapChain2ToChain1Adv, PMF.map_comp, Function.comp_def]
        refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
        simp only [PMF.map_apply]
        refine tsum_le_tsum fun sigB => ?_
        by_cases hsigB : verify (g₂ n) (H₂ n) (pkB n) (mB n) sigB ∧
            sigB.R = (psB n).R + t n • g₂ n
        · have hswap := atomicSwap_extract_and_adapt (hg₂ n) (hpsA n) (hpsB n) hsigB.1 hsigB.2
          have hR1 : (adapt (g₁ n) (psA n) (extract (psB n) sigB)).R =
              (psA n).R + t n • g₁ n := by
            rw [adapt, hswap.1]
          simp [hsigB, hswap.2, hR1]
        · simp [hsigB]
  simpa only [one_mul, add_zero] using hred

end ConditionalReductions

end Cslib.Crypto.Protocols.AdaptorSig
