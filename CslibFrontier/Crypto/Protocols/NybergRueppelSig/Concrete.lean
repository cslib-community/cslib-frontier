/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.NybergRueppelSig
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete security bounds, attacks, and fork reductions for Nyberg–Rueppel signatures

This module connects `Cslib.Crypto.Protocols.NybergRueppelSig` to
`Cslib.Crypto.Game.IndistinguishableWithin` and `Cslib.Crypto.Game.SuccWithin`:

1. **Multi-query `r`-component message privacy (`nrPartRMultiGame_indistinguishableWithin`):**
   for prime `q`, `g ≠ 0`, and injective `f`, an oracle returning only `(sign g f sk m k).r` under
   fresh `δ₀`/`δ₁`-close nonces keeps any `Q`-query adaptive distinguisher (`Game.WithinQueries`)
   within advantage `(Q : ℝ≥0) * (δ₀ n + δ₁ n)` (`0` for uniform nonces,
   `nrPartRMultiGame_uniform_indistinguishableWithin`, and `Game.Indistinguishable` when `δ₀, δ₁`
   are negligible, `nrPartRMultiGame_indistinguishable`).
2. **Multi-query `s`-component nonce privacy under uniform messages
   (`nrPartSMultiGame_indistinguishableWithin`):** for prime `q` and `sk ≠ 0`, an oracle returning
   `(sign g f sk m k).s` under `δ₀`/`δ₁`-close message laws keeps `Q`-query nonce distinguishers
   within `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`.
3. **Full-signature message recovery (`advantage_nrFullSigGame_recoverDistinguisher`):** in
   contrast to `r`-only privacy, observing the full pair `(r, s)` together with `pk = sk • g`
   allows `nrRecoverDistinguisher` to distinguish any `m₀ ≠ m₁` with `Game.advantage = 1` for
   every nonce distribution.
4. **Single-signature key-guessing (`1 / q`) vs. nonce-reuse key recovery (`1`):** when `sk` and
   `(m, k)` are uniform without `pk`, every adversary given one signature recovers `sk` with
   probability at most `(q : ℝ≥0)⁻¹` (`nrSingleSigKeyGame_succWithin`); conversely, two signatures
   with the same nonce on distinct messages `m₁ ≠ m₂` reveal `sk` with probability `1`
   (`nrNonceReuseKeyGame_extractSK_succ`).
5. **Conditional two-fork key extraction (`nrFork_succWithin_of_reduction_le`):** single-step
   `Game.SuccWithin.of_reduction` transfer from `nrKeyRecoveryGame` to `nrForkGame` via
   `extractSK` with loss `1` and error `0`.
-/

public section

namespace Cslib.Crypto.Protocols.NybergRueppelSig

open Cslib.Crypto Cslib.Probability Cslib.Interactive
open scoped ENNReal NNReal

section MultiQueryPrivacy

variable {q : ℕ} {G : Type}

/-- Query signature `(x₀, x₁) ↦ ZMod q` for single-component Nyberg–Rueppel games. -/
abbrev NRComponentQuerySpec (q : ℕ) : OracleSpec (ZMod q × ZMod q) :=
  fun _ => ZMod q

variable [AddCommGroup G] [Module (ZMod q) G]

/-- Stateful oracle returning `(sign g f sk (if b then m₁ else m₀) k).r` with nonce `k ← ν n`. -/
@[expose] noncomputable def nrPartROracle (ν : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool) (n : ℕ) :
    (ZMod q × ZMod q) → StateT Unit PMF (ZMod q) :=
  fun req s => (ν n).map fun k => ((sign g f sk (if b then req.snd else req.fst) k).r, s)

/-- Adaptive multi-query `r`-component distinguishing game against `nrPartROracle`. -/
@[expose] noncomputable def nrPartRMultiGame (ν : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool)
    (adversary : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith (nrPartROracle ν g f sk b n) (adversary n []) ()).map Prod.fst

/-- Single-query statistical closeness of `(sign g f sk m k).r` under `ν₀` and `ν₁`. -/
theorem closeTo_nrPartR [Fact q.Prime] {g : G} (hg : g ≠ 0) (f : G → ZMod q)
    (hf : Function.Injective f) (ν₀ ν₁ : PMF (ZMod q)) (sk m₀ m₁ : ZMod q) {δ₀ δ₁ : ℝ≥0∞}
    (h₀ : CloseTo ν₀ (PMF.uniformOfFintype (ZMod q)) δ₀)
    (h₁ : CloseTo ν₁ (PMF.uniformOfFintype (ZMod q)) δ₁) :
    CloseTo (ν₀.map fun k => (sign g f sk m₀ k).r)
      (ν₁.map fun k => (sign g f sk m₁ k).r) (δ₀ + δ₁) := by
  have ha : CloseTo (ν₀.map fun k => (sign g f sk m₀ k).r)
      (PMF.uniformOfFintype (ZMod q)) δ₀ := by
    simpa only [map_sign_r_uniform hg f hf sk m₀] using h₀.map fun k => (sign g f sk m₀ k).r
  have hb : CloseTo (PMF.uniformOfFintype (ZMod q))
      (ν₁.map fun k => (sign g f sk m₁ k).r) δ₁ := by
    simpa only [map_sign_r_uniform hg f hf sk m₁] using
      (h₁.map fun k => (sign g f sk m₁ k).r).symm
  exact ha.trans hb

private theorem nrComponentOracle_indistinguishableWithin
    (o₁ o₂ : ℕ → (ZMod q × ZMod q) → StateT Unit PMF (ZMod q)) (δ : ℕ → ℝ≥0)
    (hreq : ∀ n (req : ZMod q × ZMod q) (s : Unit),
      CloseTo (o₁ n req s) (o₂ n req s) (δ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin
      (fun (adv : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) n =>
        (ProbOracleComp.runWith (o₁ n) (adv n []) ()).map Prod.fst)
      (fun (adv : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) n =>
        (ProbOracleComp.runWith (o₂ n) (adv n []) ()).map Prod.fst)
      Game.WithinQueries (fun n Q => (Q : ℝ≥0) * δ n) := by
  intro n Q adversary hQ
  have hstep : ∀ qop (s : Unit),
      CloseTo
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) (o₁ n) qop s)
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) (o₂ n) qop s)
        (((Sum.elim (fun _ => 0) (fun _ => 1) qop : ℕ) : ℝ≥0∞) * ((δ n : ℝ≥0) : ℝ≥0∞)) := by
    rintro (k | req) s
    · simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    · simpa only [OracleComp.sumHandler, Sum.elim_inr, Nat.cast_one, one_mul] using hreq n req s
  have hrun := hQ.closeTo_runWith hstep ()
  have hcast : (Q : ℝ≥0∞) * ((δ n : ℝ≥0) : ℝ≥0∞) = (((Q : ℝ≥0) * δ n : ℝ≥0) : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hcast] at hrun
  exact Game.advantage_map_le_of_closeTo hrun Prod.fst

/-- **Concrete `Q`-query `r`-component message privacy:** every `Q`-query adaptive distinguisher
(`Game.WithinQueries`) has advantage at most `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`. -/
theorem nrPartRMultiGame_indistinguishableWithin [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Function.Injective f) (ν₀ ν₁ : ℕ → PMF (ZMod q)) (sk : ZMod q)
    (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (ν₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (nrPartRMultiGame ν₀ g f sk false)
      (nrPartRMultiGame ν₁ g f sk true) Game.WithinQueries
      (fun n Q => (Q : ℝ≥0) * (δ₀ n + δ₁ n)) := by
  refine nrComponentOracle_indistinguishableWithin
    (nrPartROracle ν₀ g f sk false) (nrPartROracle ν₁ g f sk true) (fun n => δ₀ n + δ₁ n)
    fun n req s => ?_
  simp only [nrPartROracle, Bool.false_eq_true, ↓reduceIte, ENNReal.coe_add]
  have hr := closeTo_nrPartR hg f hf (ν₀ n) (ν₁ n) sk req.fst req.snd (h₀ n) (h₁ n)
  simpa [PMF.map_comp, Function.comp_def] using hr.map (fun r => (r, s))

/-- With exact uniform nonces, `nrPartRMultiGame` gives zero distinguishing advantage against every
`Q`-query adaptive distinguisher. -/
theorem nrPartRMultiGame_uniform_indistinguishableWithin [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Function.Injective f) (sk : ZMod q) :
    Game.IndistinguishableWithin
      (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk false)
      (nrPartRMultiGame (fun _ => PMF.uniformOfFintype (ZMod q)) g f sk true)
      Game.WithinQueries (fun _ _ => 0) := by
  have h := nrPartRMultiGame_indistinguishableWithin hg f hf
    (fun _ => PMF.uniformOfFintype (ZMod q)) (fun _ => PMF.uniformOfFintype (ZMod q))
    sk (fun _ => 0) (fun _ => 0)
    (fun _ => by simp)
    (fun _ => by simp)
  simpa using h

/-- **Asymptotic `r`-component privacy:** negligible nonce closeness gives `Game.Indistinguishable`
against all polynomially query-bounded `ProbOracleComp` distinguishers. -/
theorem nrPartRMultiGame_indistinguishable [Fact q.Prime] {g : G} (hg : g ≠ 0)
    (f : G → ZMod q) (hf : Function.Injective f) (ν₀ ν₁ : ℕ → PMF (ZMod q)) (sk : ZMod q)
    (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (ν₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (ν₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞))
    (hneg₀ : Negligible δ₀) (hneg₁ : Negligible δ₁) :
    Game.Indistinguishable (nrPartRMultiGame ν₀ g f sk false)
      (nrPartRMultiGame ν₁ g f sk true)
      (fun adv => ∃ Q : ℕ → ℕ, PolynomiallyBounded Q ∧ ∀ n, Game.WithinQueries n (Q n) adv) := by
  have hbase :=
    nrPartRMultiGame_indistinguishableWithin hg f hf ν₀ ν₁ sk δ₀ δ₁ h₀ h₁
  refine hbase.indistinguishable PolynomiallyBounded (fun _ h => h) fun Q hQ => ?_
  simpa only [mul_comm, Pi.add_apply] using (hneg₀.add hneg₁).polynomiallyBounded_mul hQ

/-- Stateful oracle returning `(sign g f sk m (if b then k₁ else k₀)).s` with `m ← μ n`. -/
@[expose] noncomputable def nrPartSOracle (μ : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool) (n : ℕ) :
    (ZMod q × ZMod q) → StateT Unit PMF (ZMod q) :=
  fun req st => (μ n).map fun m => ((sign g f sk m (if b then req.snd else req.fst)).s, st)

/-- Adaptive multi-query `s`-component nonce-privacy game against `nrPartSOracle`. -/
@[expose] noncomputable def nrPartSMultiGame (μ : ℕ → PMF (ZMod q)) (g : G) (f : G → ZMod q)
    (sk : ZMod q) (b : Bool)
    (adversary : ℕ → List Bool → ProbOracleComp (NRComponentQuerySpec q) Bool) (n : ℕ) : Game :=
  (ProbOracleComp.runWith (nrPartSOracle μ g f sk b n) (adversary n []) ()).map Prod.fst

/-- **Concrete `Q`-query `s`-component nonce privacy under uniform messages:** for prime `q` and
`sk ≠ 0`, `s` hides the nonce `(k₀, k₁)` within `(Q : ℝ≥0) * (δ₀ n + δ₁ n)`. -/
theorem nrPartSMultiGame_indistinguishableWithin [Fact q.Prime] (g : G) (f : G → ZMod q)
    (μ₀ μ₁ : ℕ → PMF (ZMod q)) {sk : ZMod q} (hsk : sk ≠ 0) (δ₀ δ₁ : ℕ → ℝ≥0)
    (h₀ : ∀ n, CloseTo (μ₀ n) (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞))
    (h₁ : ∀ n, CloseTo (μ₁ n) (PMF.uniformOfFintype (ZMod q)) (δ₁ n : ℝ≥0∞)) :
    Game.IndistinguishableWithin (nrPartSMultiGame μ₀ g f sk false)
      (nrPartSMultiGame μ₁ g f sk true) Game.WithinQueries
      (fun n Q => (Q : ℝ≥0) * (δ₀ n + δ₁ n)) := by
  refine nrComponentOracle_indistinguishableWithin
    (nrPartSOracle μ₀ g f sk false) (nrPartSOracle μ₁ g f sk true) (fun n => δ₀ n + δ₁ n)
    fun n req st => ?_
  simp only [nrPartSOracle, Bool.false_eq_true, ↓reduceIte, ENNReal.coe_add]
  have ha : CloseTo ((μ₀ n).map fun m => (sign g f sk m req.fst).s)
      (PMF.uniformOfFintype (ZMod q)) (δ₀ n : ℝ≥0∞) := by
    simpa only [map_sign_s_of_msg_uniform g f hsk req.fst] using
      (h₀ n).map fun m => (sign g f sk m req.fst).s
  have hb : CloseTo (PMF.uniformOfFintype (ZMod q))
      ((μ₁ n).map fun m => (sign g f sk m req.snd).s) (δ₁ n : ℝ≥0∞) := by
    simpa only [map_sign_s_of_msg_uniform g f hsk req.snd] using
      ((h₁ n).map fun m => (sign g f sk m req.snd).s).symm
  simpa [PMF.map_comp, Function.comp_def] using (ha.trans hb).map (fun sVal => (sVal, st))

end MultiQueryPrivacy

section HonestAttacksAndBounds

variable {q : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Single-signature experiment giving the adversary a full signature `sign g f sk m k` under
nonce law `ν n`. -/
@[expose] noncomputable def nrFullSigGame (g : G) (f : G → ZMod q) (ν : ℕ → PMF (ZMod q))
    (sk m : ZMod q) (adv : Signature q → PMF Bool) (n : ℕ) : Game :=
  (ν n).bind fun k => adv (sign g f sk m k)

/-- Message-recovery distinguisher running `recover g f pk` and checking equality with `m₀`. -/
@[expose] noncomputable def nrRecoverDistinguisher (g : G) (f : G → ZMod q) (pk : G)
    (m₀ : ZMod q) : Signature q → PMF Bool :=
  fun sig => PMF.pure (decide (recover g f pk sig = m₀))

/-- Evaluating `nrFullSigGame` with `nrRecoverDistinguisher` recovers `decide (m = m₀)` for every
nonce distribution `ν`. -/
theorem nrFullSigGame_recoverDistinguisher_eq (g : G) (f : G → ZMod q) (ν : ℕ → PMF (ZMod q))
    (sk m m₀ : ZMod q) (n : ℕ) :
    nrFullSigGame g f ν sk m (nrRecoverDistinguisher g f (sk • g) m₀) n =
      PMF.pure (decide (m = m₀)) := by
  simp [nrFullSigGame, nrRecoverDistinguisher, recover_sign, PMF.bind_const]

/-- **Message-recovery attack on full `(r, s)` signatures (`advantage = 1`):** unlike `r`-only
signatures, full signatures under public key `sk • g` distinguish any `m₀ ≠ m₁` with advantage `1`
regardless of the nonce distribution `ν`. -/
theorem advantage_nrFullSigGame_recoverDistinguisher (g : G) (f : G → ZMod q)
    (ν : ℕ → PMF (ZMod q)) (sk : ZMod q) {m₀ m₁ : ZMod q} (hne : m₀ ≠ m₁) (n : ℕ) :
    Game.advantage (nrFullSigGame g f ν sk m₀ (nrRecoverDistinguisher g f (sk • g) m₀) n)
      (nrFullSigGame g f ν sk m₁ (nrRecoverDistinguisher g f (sk • g) m₀) n) = 1 := by
  rw [nrFullSigGame_recoverDistinguisher_eq, nrFullSigGame_recoverDistinguisher_eq,
    decide_eq_true rfl, decide_eq_false hne.symm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- Single-signature secret-key guessing game with uniform key `sk` and uniform `(m, k)` (without
publishing `pk`). -/
@[expose] noncomputable def nrSingleSigKeyGame [NeZero q] (g : G) (f : G → ZMod q)
    (adv : Signature q → PMF (ZMod q)) : Game :=
  (PMF.uniformOfFintype (ZMod q)).bind fun sk =>
    (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun mk =>
      (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)

/-- Exact key-guessing probability `1 / q` for every adversary given one uniform-`(m, k)`
signature without `pk`. -/
theorem nrSingleSigKeyGame_apply_true [NeZero q] (g : G) (f : G → ZMod q)
    (adv : Signature q → PMF (ZMod q)) :
    nrSingleSigKeyGame g f adv true = (q : ℝ≥0∞)⁻¹ := by
  have hinner : ∀ sk : ZMod q,
      ((PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun mk =>
        (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)) true =
      ∑' (sig : Signature q), (Fintype.card (Signature q) : ℝ≥0∞)⁻¹ *
        ((adv sig).map fun sk' => decide (sk' = sk)) true := by
    intro sk
    have hfun : (fun mk : ZMod q × ZMod q =>
        (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)) =
        (fun sig : Signature q => (adv sig).map fun sk' => decide (sk' = sk)) ∘
          Function.uncurry (sign g f sk) := rfl
    have hmap := map_sign_eq_uniform g f sk
    calc ((PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun mk =>
            (adv (sign g f sk mk.fst mk.snd)).map fun sk' => decide (sk' = sk)) true
        = (((PMF.uniformOfFintype (ZMod q × ZMod q)).map (Function.uncurry (sign g f sk))).bind
            fun sig => (adv sig).map fun sk' => decide (sk' = sk)) true := by
            rw [PMF.bind_map, hfun]
      _ = ((PMF.uniformOfFintype (Signature q)).bind
            fun sig => (adv sig).map fun sk' => decide (sk' = sk)) true := by
            rw [hmap]
      _ = ∑' (sig : Signature q), (Fintype.card (Signature q) : ℝ≥0∞)⁻¹ *
            ((adv sig).map fun sk' => decide (sk' = sk)) true := by
            simp [PMF.bind_apply, PMF.uniformOfFintype_apply]
  have houter : nrSingleSigKeyGame g f adv true =
      ∑ sk : ZMod q, ∑ sig : Signature q,
        (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ * ((Fintype.card (Signature q) : ℝ≥0∞)⁻¹ *
          ((adv sig).map fun sk' => decide (sk' = sk)) true) := by
    simp only [nrSingleSigKeyGame, PMF.bind_apply, PMF.uniformOfFintype_apply, hinner,
      tsum_fintype, Finset.mul_sum]
  rw [houter, Finset.sum_comm]
  have hterm : ∀ sig : Signature q,
      (∑ sk : ZMod q, (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ *
        ((Fintype.card (Signature q) : ℝ≥0∞)⁻¹ *
          ((adv sig).map fun sk' => decide (sk' = sk)) true)) =
      (Fintype.card (Signature q) : ℝ≥0∞)⁻¹ * (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹ := by
    intro sig
    have hinnerSum : ∀ sk : ZMod q,
        ((adv sig).map fun sk' => decide (sk' = sk)) true = adv sig sk := fun sk => by
      simp [PMF.map_apply, eq_comm]
    simp_rw [hinnerSum, mul_left_comm (Fintype.card (ZMod q) : ℝ≥0∞)⁻¹
      (Fintype.card (Signature q) : ℝ≥0∞)⁻¹, ← Finset.mul_sum]
    have hsumOne : (∑ sk : ZMod q, adv sig sk) = 1 := by
      simpa [tsum_fintype] using (adv sig).tsum_coe
    rw [hsumOne, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hne0 : (Fintype.card (Signature q) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hnetop : (Fintype.card (Signature q) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv_cancel hne0 hnetop, one_mul, ZMod.card]

/-- **Concrete `1 / q` key-guessing security for a single uniform-`(m, k)` signature:** every
computationally unbounded adversary `adv : ℕ → Signature q → PMF (ZMod q)` has `Game.SuccWithin`
bound `(q : ℝ≥0)⁻¹`. -/
theorem nrSingleSigKeyGame_succWithin [NeZero q] (g : G) (f : G → ZMod q) :
    Game.SuccWithin (fun (adv : ℕ → Signature q → PMF (ZMod q)) n =>
      nrSingleSigKeyGame g f (adv n)) (fun _ (_ : Unit) _ => True) (fun _ _ => (q : ℝ≥0)⁻¹) := by
  intro n _ adv _
  rw [Game.succProbability, nrSingleSigKeyGame_apply_true]
  simp

/-- Two-signature nonce-reuse experiment feeding `(sign g f sk m₁ k, sign g f sk m₂ k)` under
arbitrary key distribution `κ` and nonce distribution `ν`, checking whether the adversary returns
`sk`. -/
@[expose] noncomputable def nrNonceReuseKeyGame (g : G) (f : G → ZMod q)
    (κ ν : ℕ → PMF (ZMod q)) (m₁ m₂ : ZMod q)
    (adv : (Signature q × Signature q) → PMF (ZMod q)) (n : ℕ) : Game :=
  (κ n).bind fun sk =>
    (ν n).bind fun k =>
      (adv (sign g f sk m₁ k, sign g f sk m₂ k)).map fun sk' => decide (sk' = sk)

/-- Explicit algebraic key-recovery attacker computing `extractSK sig₁ sig₂`. -/
@[expose] noncomputable def nrNonceReuseKeyAttack :
    (Signature q × Signature q) → PMF (ZMod q) :=
  fun pair => PMF.pure (extractSK pair.fst pair.snd)

/-- **Exact nonce-reuse key-recovery attack (`succProbability = 1`):** for prime `q` and `m₁ ≠ m₂`,
`nrNonceReuseKeyAttack` recovers `sk` with probability `1` for every `κ` and `ν`. -/
theorem nrNonceReuseKeyGame_extractSK_succ [Fact q.Prime] (g : G) (f : G → ZMod q)
    (κ ν : ℕ → PMF (ZMod q)) {m₁ m₂ : ZMod q} (hm : m₁ ≠ m₂) (n : ℕ) :
    Game.succProbability
      (nrNonceReuseKeyGame g f κ ν m₁ m₂ nrNonceReuseKeyAttack n) = 1 := by
  have hgame : nrNonceReuseKeyGame g f κ ν m₁ m₂ nrNonceReuseKeyAttack n = PMF.pure true := by
    simp [nrNonceReuseKeyGame, nrNonceReuseKeyAttack, extractSK_of_nonce_reuse, hm, PMF.bind_const]
  rw [hgame]
  simp [Game.succProbability]

end HonestAttacksAndBounds

section ForkReduction

/-- Target two-fork experiment: adversary receives `(g n, sk n • g n)` and outputs two signatures
`(sig₁, sig₂)` sharing the commitment point `s • g + r • pk` with distinct `r` components. -/
@[expose] noncomputable def nrForkGame {q : ℕ → ℕ} {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)] [∀ n, DecidableEq (G n)]
    (g : ∀ n, G n) (sk : ∀ n, ZMod (q n))
    (adv : ∀ n, G n → G n → PMF (Signature (q n) × Signature (q n))) (n : ℕ) : Game :=
  (adv n (g n) (sk n • g n)).map fun pair =>
    decide (pair.fst.s • g n + pair.fst.r • (sk n • g n) =
      pair.snd.s • g n + pair.snd.r • (sk n • g n) ∧ pair.fst.r ≠ pair.snd.r)

/-- Source secret-key recovery experiment asking for `sk' = sk n` from `(g n, sk n • g n)`. -/
@[expose] noncomputable def nrKeyRecoveryGame {q : ℕ → ℕ} {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    (g : ∀ n, G n) (sk : ∀ n, ZMod (q n))
    (adv : ∀ n, G n → G n → PMF (ZMod (q n))) (n : ℕ) : Game :=
  (adv n (g n) (sk n • g n)).map fun sk' => decide (sk' = sk n)

/-- Deterministic key-extraction wrapper `extractSK sig₁ sig₂` on a two-fork adversary. -/
@[expose] noncomputable def nrForkToKeyAdv {q : ℕ → ℕ} {G : ℕ → Type*}
    (adv : ∀ n, G n → G n → PMF (Signature (q n) × Signature (q n))) :
    ∀ n, G n → G n → PMF (ZMod (q n)) :=
  fun n g0 pk0 => (adv n g0 pk0).map fun pair => extractSK pair.fst pair.snd

/-- **Conditional two-fork step helper (`Game.SuccWithin.of_reduction`, #5285 / #11120):** when
`q n` is prime and `g n ≠ 0`, any `SuccWithin` bound on `nrKeyRecoveryGame` transfers through
`nrForkToKeyAdv` to `nrForkGame` with loss `1` and error `0`. No asymptotic or time/query-bounded
reduction claim is made here beyond the explicit `Within` predicates. -/
theorem nrFork_succWithin_of_reduction_le {q : ℕ → ℕ} {G : ℕ → Type*}
    {SourceResource TargetResource : Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module (ZMod (q n)) (G n)]
    [∀ n, DecidableEq (G n)] [∀ n, Fact (q n).Prime]
    {g : ∀ n, G n} (hg : ∀ n, g n ≠ 0) (sk : ∀ n, ZMod (q n))
    {SourceWithin : ℕ → SourceResource → (∀ n, G n → G n → PMF (ZMod (q n))) → Prop}
    {TargetWithin : ℕ → TargetResource →
      (∀ n, G n → G n → PMF (Signature (q n) × Signature (q n))) → Prop}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hsource : Game.SuccWithin (nrKeyRecoveryGame g sk) SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hwithin : ∀ n r adv, TargetWithin n r adv → SourceWithin n (mapRes n r) (nrForkToKeyAdv adv)) :
    Game.SuccWithin (nrForkGame g sk) TargetWithin (fun n r => ε n (mapRes n r)) := by
  have hred : Game.SuccWithin (nrForkGame g sk) TargetWithin
      (fun n r => 1 * ε n (mapRes n r) + 0) :=
    Game.SuccWithin.of_reduction hsource nrForkToKeyAdv mapRes
      (fun _ _ => 1) (fun _ _ => 0) hwithin fun n _ adv _ => by
        simp only [one_mul, add_zero, Game.succProbability, nrForkGame, nrKeyRecoveryGame,
          nrForkToKeyAdv, PMF.map_comp, Function.comp_def]
        refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
        simp only [PMF.map_apply]
        refine tsum_le_tsum fun pair => ?_
        by_cases hfork : pair.fst.s • g n + pair.fst.r • (sk n • g n) =
            pair.snd.s • g n + pair.snd.r • (sk n • g n) ∧ pair.fst.r ≠ pair.snd.r
        · have hext : extractSK pair.fst pair.snd = sk n :=
            extractSK_eq_of_fork (hg n) (sk n) hfork.1 hfork.2
          simp [hfork, hext]
        · simp [hfork]
  simpa only [one_mul, add_zero] using hred

end ForkReduction

end Cslib.Crypto.Protocols.NybergRueppelSig
