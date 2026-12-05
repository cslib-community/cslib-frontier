/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security and Attacks for BBS+ Signatures

Resource-indexed concrete security guarantees (`Game.IndistinguishableWithin`, `Game.SuccWithin`)
and tight sharpness / attack refutations for
`CslibFrontier/Crypto/Computational/BBSPlusSig.lean`:

1. **Message-commitment hiding & unblinded break**: `msgCommitGame` hides the message vector `m`
   with exact `0` error over any `Within` predicate (`indistinguishableWithin_msgCommitGame`), while
   omitting blinding (`s = 0` in `msgCommitZeroBlindingGame`) yields exact distinguishing advantage
   `1` via `msgCommitEqDistinguisher`, refuting `Game.IndistinguishableWithin` below `1` for any
   `Within` admitting it (`not_indistinguishableWithin_msgCommitZeroBlindingGame`).
2. **Nonce and full-signature guessing bounds**: valid signing nonces are uniform over
   `ValidNonce q x`, bounding any nonce guesser at `(q - 1 : ℝ≥0)⁻¹` (`succWithin_nonceGuessGame`)
   and any full-signature guesser at `((q - 1) * q : ℝ≥0)⁻¹` (`succWithin_signGuessGame`), with
   matching sharp constant-guesser witnesses (`not_succWithin_nonceGuessGame`,
   `not_succWithin_signGuessGame`).
3. **Uniqueness consistency & known-key forgery**: under left non-degeneracy, `eq_signVal_of_verify`
   gives `0`-probability collision on distinct valid signatures sharing `(m, e, s)`
   (`succWithin_bbsSameNonceDoubleForgeGame`), whereas knowing secret key `x` gives exact
   `1`-probability forgery (`bbsSignValForger`, `not_succWithin_bbsForgeGame_of_knownKey`).

## Main definitions

* `Cslib.Crypto.BBSPlusSig.msgCommitGame`,
  `Cslib.Crypto.BBSPlusSig.msgCommitZeroBlindingGame`,
  `Cslib.Crypto.BBSPlusSig.msgCommitEqDistinguisher`: message-commitment hiding experiments and
  deterministic `s = 0` distinguisher.
* `Cslib.Crypto.BBSPlusSig.nonceGuessGame`, `Cslib.Crypto.BBSPlusSig.signGuessGame`,
  `Cslib.Crypto.BBSPlusSig.nonceConstGuesser`, `Cslib.Crypto.BBSPlusSig.signConstGuesser`:
  valid-nonce and full-signature guessing games and sharp constant guessers.
* `Cslib.Crypto.BBSPlusSig.bbsSameNonceDoubleForgeGame`, `Cslib.Crypto.BBSPlusSig.bbsForgeGame`,
  `Cslib.Crypto.BBSPlusSig.bbsSignValForger`:
  uniqueness consistency game, forgery game, and known-key forger.

## Main results

* `Cslib.Crypto.BBSPlusSig.indistinguishableWithin_msgCommitGame`,
  `Cslib.Crypto.BBSPlusSig.not_indistinguishableWithin_msgCommitZeroBlindingGame`: exact `0`-error
  commitment hiding vs. unblinded `s = 0` advantage-`1` break.
* `Cslib.Crypto.BBSPlusSig.succWithin_nonceGuessGame`,
  `Cslib.Crypto.BBSPlusSig.not_succWithin_nonceGuessGame`,
  `Cslib.Crypto.BBSPlusSig.succWithin_signGuessGame`,
  `Cslib.Crypto.BBSPlusSig.not_succWithin_signGuessGame`: tight `(q - 1)⁻¹` and `((q - 1) * q)⁻¹`
  guessing bounds and matching lower-bound witnesses.
* `Cslib.Crypto.BBSPlusSig.succWithin_bbsSameNonceDoubleForgeGame`,
  `Cslib.Crypto.BBSPlusSig.succProbability_bbsForgeGame_signDist_eq_one`,
  `Cslib.Crypto.BBSPlusSig.not_succWithin_bbsForgeGame_of_knownKey`: `0`-error signature
  uniqueness consistency and exact `1`-probability known-key forgery.
-/

public section

namespace Cslib.Crypto.BBSPlusSig

open Cslib.Probability
open scoped ENNReal NNReal

section Helpers

private theorem succProbability_bind_eq_le {α : Type*} [DecidableEq α] (ν μ : PMF α)
    {c : ℝ≥0} (hc : ∀ a : α, ν a ≤ c) :
    Game.succProbability (ν.bind fun a => μ.bind fun b => PMF.pure (decide (b = a))) ≤ c := by
  have htrue :
      (ν.bind fun a => μ.bind fun b => PMF.pure (decide (b = a))) true ≤ (c : ℝ≥0∞) := by
    rw [PMF.bind_apply]
    calc
      ∑' a : α, ν a * (μ.bind fun b => PMF.pure (decide (b = a))) true
          = ∑' a : α, ν a * μ a := by
            refine tsum_congr fun a => ?_
            rw [PMF.bind_apply]
            have hite : (fun b : α => μ b * PMF.pure (decide (b = a)) true) =
                fun b => if b = a then μ b else 0 := by
              ext b
              by_cases h : b = a
              · subst h; simp only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
              · simp only [h, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
                  mul_zero]
            rw [hite, tsum_eq_single a (fun b hb => by simp only [hb, ↓reduceIte])]
            simp only [↓reduceIte]
      _ ≤ ∑' a : α, (c : ℝ≥0∞) * μ a :=
            tsum_le_tsum (fun a => mul_le_mul_of_nonneg_right (hc a) zero_le)
      _ = (c : ℝ≥0∞) * ∑' a : α, μ a := ENNReal.tsum_mul_left
      _ = (c : ℝ≥0∞) := by rw [μ.tsum_coe, mul_one]
  exact (ENNReal.toNNReal_mono ENNReal.coe_ne_top htrue).trans_eq (ENNReal.toNNReal_coe c)

end Helpers

section CommitmentHiding

variable {G₁ G₂ GT : Type} {q r : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Message-commitment hiding game sampling uniform blinding `s ← ProbComp.uniform (ZMod q)` and
invoking distinguisher `D` on `msgCommit params s m`. -/
@[expose] noncomputable def msgCommitGame [NeZero q] (params : Params G₁ G₂ GT q r)
    (m : Fin r → ZMod q) (D : G₁ → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (do
    let s ← ProbComp.uniform (ZMod q)
    D (msgCommit params s m))

/-- Under prime `q`, `h₀ ≠ 0`, and `Fintype.card G₁ = q`, `msgCommitGame` distributes the
commitment uniformly over `G₁`, independently of `m`. -/
theorem eval_msgCommitGame_eq_uniform [Fact q.Prime] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (hh₀ : params.h₀ ≠ 0) (hcard : Fintype.card G₁ = q)
    (m : Fin r → ZMod q) (D : G₁ → ProbComp Bool) (n : ℕ) :
    msgCommitGame params m D n =
      (PMF.uniformOfFintype G₁).bind (fun c => ProbComp.eval (D c)) := by
  simp only [msgCommitGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  change (PMF.uniformOfFintype (ZMod q)).bind
      ((fun c => ProbComp.eval (D c)) ∘ fun s => msgCommit params s m) = _
  rw [← PMF.bind_map, map_msgCommit_eq params hh₀ hcard m]

/-- **Exact `0`-error concrete commitment hiding**: for any resource predicate `Within`, `m₀` and
`m₁` induce identically distributed commitments with advantage `0`. -/
theorem indistinguishableWithin_msgCommitGame [Fact q.Prime] [Fintype G₁]
    (params : Params G₁ G₂ GT q r) (hh₀ : params.h₀ ≠ 0) (hcard : Fintype.card G₁ = q)
    (m₀ m₁ : Fin r → ZMod q)
    {Resource : Type*} (Within : ℕ → Resource → (G₁ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (msgCommitGame params m₀) (msgCommitGame params m₁) Within
      (fun _ _ => 0) := by
  intro n _ D _
  rw [eval_msgCommitGame_eq_uniform params hh₀ hcard m₀ D n,
    eval_msgCommitGame_eq_uniform params hh₀ hcard m₁ D n, Game.advantage_self]

/-- Deterministic unblinded variant of `msgCommitGame` with blinding scalar fixed to `s = 0`. -/
@[expose] noncomputable def msgCommitZeroBlindingGame (params : Params G₁ G₂ GT q r)
    (m : Fin r → ZMod q) (D : G₁ → ProbComp Bool) (_n : ℕ) : Game :=
  ProbComp.eval (D (msgCommit params 0 m))

/-- Deterministic equality distinguisher testing whether a commitment equals `target`. -/
@[expose] noncomputable def msgCommitEqDistinguisher [DecidableEq G₁] (target : G₁) :
    G₁ → ProbComp Bool :=
  fun c => pure (decide (c = target))

/-- Whenever unblinded commitments on `m₀` and `m₁` differ, `msgCommitEqDistinguisher` attains
exact distinguishing advantage `1`. -/
theorem advantage_msgCommitZeroBlindingGame_eq_one [DecidableEq G₁]
    (params : Params G₁ G₂ GT q r) {m₀ m₁ : Fin r → ZMod q}
    (hne : msgCommit params 0 m₀ ≠ msgCommit params 0 m₁) (n : ℕ) :
    Game.advantage
      (msgCommitZeroBlindingGame params m₀ (msgCommitEqDistinguisher (msgCommit params 0 m₀)) n)
      (msgCommitZeroBlindingGame params m₁ (msgCommitEqDistinguisher (msgCommit params 0 m₀)) n) =
      1 := by
  have h0 : msgCommitZeroBlindingGame params m₀
      (msgCommitEqDistinguisher (msgCommit params 0 m₀)) n = PMF.pure true := by
    simp [msgCommitZeroBlindingGame, msgCommitEqDistinguisher, ProbComp.eval_pure]
  have h1 : msgCommitZeroBlindingGame params m₁
      (msgCommitEqDistinguisher (msgCommit params 0 m₀)) n = PMF.pure false := by
    simp [msgCommitZeroBlindingGame, msgCommitEqDistinguisher, ProbComp.eval_pure, hne.symm]
  rw [h0, h1, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Concrete unblinded attack refutation**: over any `Within` admitting
`msgCommitEqDistinguisher (msgCommit params 0 m₀)` at `(n, res)`, no concrete error `< 1` holds
for `msgCommitZeroBlindingGame`. -/
theorem not_indistinguishableWithin_msgCommitZeroBlindingGame [DecidableEq G₁]
    (params : Params G₁ G₂ GT q r) {m₀ m₁ : Fin r → ZMod q}
    (hne : msgCommit params 0 m₀ ≠ msgCommit params 0 m₁)
    {Resource : Type*} {Within : ℕ → Resource → (G₁ → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hD : Within n res (msgCommitEqDistinguisher (msgCommit params 0 m₀)))
    (hε : ε n res < 1) :
    ¬ Game.IndistinguishableWithin (msgCommitZeroBlindingGame params m₀)
      (msgCommitZeroBlindingGame params m₁) Within ε := by
  intro hind
  have hadv := hind n res (msgCommitEqDistinguisher (msgCommit params 0 m₀)) hD
  rw [advantage_msgCommitZeroBlindingGame_eq_one params hne n] at hadv
  exact not_lt_of_ge hadv hε

end CommitmentHiding

section NonceAndSigGuessing

variable {G₁ G₂ GT : Type} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

private theorem map_e_signDist_eq {G₁ G₂ GT : Type} {q r : ℕ}
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] [Fact q.Prime]
    (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q) :
    (signDist params x m).map Sig.e =
      (PMF.uniformOfFintype (ValidNonce q x)).map Subtype.val := by
  rw [signDist, PMF.map_comp]
  have hcomp : Sig.e ∘ (fun ⟨⟨e, he⟩, s⟩ => signVal params x m e s) =
      fun p : ValidNonce q x × ZMod q => (p.1 : ZMod q) := by
    ext ⟨⟨e, he⟩, s⟩
    rfl
  rw [hcomp, show (fun p : ValidNonce q x × ZMod q => (p.1 : ZMod q)) =
    Subtype.val ∘ Prod.fst from rfl, ← PMF.map_comp, PMF.uniformOfFintype_prod_map_fst]

/-- Projected nonce `sig.e` from `signDist` puts exact mass `(q - 1)⁻¹` on every valid nonce
`e` with `x + e ≠ 0` and `0` on `e = -x`. -/
theorem map_e_signDist (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (e' : ZMod q) :
    ((signDist params x m).map Sig.e) e' ≤ ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [map_e_signDist_eq params x m, PMF.map_apply, tsum_fintype]
  by_cases hxe : x + e' = 0
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun v _ => ?_)) zero_le
    split_ifs with heq
    · exact False.elim (v.property (by rw [← heq]; exact hxe))
    · rfl
  · let v₀ : ValidNonce q x := ⟨e', hxe⟩
    rw [Finset.sum_eq_single v₀]
    · split_ifs with heq
      · rw [PMF.uniformOfFintype_apply, card_validNonce x]
      · exact False.elim (heq rfl)
    · intro v _ hne
      split_ifs with heq
      · exact False.elim (hne (Subtype.ext heq.symm))
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ v₀) hmem

/-- Valid-nonce prediction game: `sig` is drawn from `signDist params x m` and guesser `A n`
succeeds iff its output equals `sig.e`. -/
@[expose] noncomputable def nonceGuessGame (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (A : ℕ → ProbComp (ZMod q)) (n : ℕ) : Game :=
  (signDist params x m).map Sig.e |>.bind fun e =>
    (ProbComp.eval (A n)).bind fun e' => PMF.pure (decide (e' = e))

/-- **Concrete nonce guessing upper bound**: every adversary succeeds with probability at most
`((q - 1 : ℕ) : ℝ≥0)⁻¹`. -/
theorem succWithin_nonceGuessGame (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbComp (ZMod q)) → Prop) :
    Game.SuccWithin (nonceGuessGame params x m) Within
      (fun _ _ => ((q - 1 : ℕ) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hqm1 : q - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : q.Prime).one_lt
  have hc : ∀ e : ZMod q, ((signDist params x m).map Sig.e) e ≤
      (((q - 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) := by
    intro e
    rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr hqm1), ENNReal.coe_natCast]
    exact map_e_signDist params x m e
  exact succProbability_bind_eq_le ((signDist params x m).map Sig.e) (ProbComp.eval (A n)) hc

/-- Constant nonce guesser outputting `e₀ : ZMod q`. -/
@[expose] noncomputable def nonceConstGuesser (e₀ : ZMod q) : ℕ → ProbComp (ZMod q) :=
  fun _ => pure e₀

/-- For any valid nonce `e₀` (`x + e₀ ≠ 0`), `nonceConstGuesser e₀` achieves exact success
probability `((q - 1 : ℕ) : ℝ≥0)⁻¹`. -/
theorem succProbability_nonceGuessGame_const (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) {e₀ : ZMod q} (hxe : x + e₀ ≠ 0) (n : ℕ) :
    Game.succProbability (nonceGuessGame params x m (nonceConstGuesser e₀) n) =
      ((q - 1 : ℕ) : ℝ≥0)⁻¹ := by
  classical
  have hmap : ((signDist params x m).map Sig.e) e₀ = ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [map_e_signDist_eq params x m, PMF.map_apply_of_injective _ Subtype.coe_injective ⟨e₀, hxe⟩,
      PMF.uniformOfFintype_apply, card_validNonce x]
  have htrue :
      (nonceGuessGame params x m (nonceConstGuesser e₀) n) true = ((q - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [nonceGuessGame, nonceConstGuesser, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_apply, tsum_fintype]
    have hsum : ∑ e : ZMod q, ((signDist params x m).map Sig.e) e *
        PMF.pure (decide (e₀ = e)) true = ((signDist params x m).map Sig.e) e₀ := by
      rw [Finset.sum_eq_single e₀]
      · simp only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
      · intro e _ hne
        simp only [Ne.symm hne, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ e₀) hmem
    rw [hsum, hmap]
  rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

/-- **Sharpness witness for nonce guessing**: any `Within` admitting `nonceConstGuesser (1 - x)`
refutes `Game.SuccWithin` strictly below `((q - 1 : ℕ) : ℝ≥0)⁻¹`. -/
theorem not_succWithin_nonceGuessGame (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp (ZMod q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (nonceConstGuesser (1 - x)))
    (hε : ε n res < ((q - 1 : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (nonceGuessGame params x m) Within ε := by
  intro hsucc
  have hle := hsucc n res (nonceConstGuesser (1 - x)) hA
  have hne : x + (1 - x) ≠ 0 := by
    rw [add_sub_cancel]
    exact one_ne_zero
  rw [succProbability_nonceGuessGame_const params x m hne n] at hle
  exact not_lt_of_ge hle hε

/-- Full-signature prediction game: `sig ← signDist params x m`, adversary `A n` outputs `sig'`,
succeeding iff `sig' = sig`. -/
@[expose] noncomputable def signGuessGame [DecidableEq G₁] (params : Params G₁ G₂ GT q r)
    (x : ZMod q) (m : Fin r → ZMod q) (A : ℕ → ProbComp (Sig G₁ q)) (n : ℕ) : Game :=
  (signDist params x m).bind fun sig =>
    (ProbComp.eval (A n)).bind fun sig' => PMF.pure (decide (sig' = sig))

/-- **Concrete full-signature guessing upper bound**: every adversary predicts the full `(A, e, s)`
signature sampled from `signDist` with probability at most `(((q - 1) * q : ℕ) : ℝ≥0)⁻¹`. -/
theorem succWithin_signGuessGame [DecidableEq G₁]
    (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbComp (Sig G₁ q)) → Prop) :
    Game.SuccWithin (signGuessGame params x m) Within
      (fun _ _ => (((q - 1) * q : ℕ) : ℝ≥0)⁻¹) := by
  intro n _ A _
  have hq0 : (q - 1) * q ≠ 0 := by
    have hp := Fact.out (p := q.Prime)
    exact mul_ne_zero (Nat.sub_ne_zero_of_lt hp.one_lt) hp.ne_zero
  refine succProbability_bind_eq_le (signDist params x m) (ProbComp.eval (A n)) fun sig => ?_
  by_cases hmem : sig ∈ (signDist params x m).support
  · obtain ⟨e, s, hxe, rfl⟩ := (mem_support_signDist_iff params x m sig).mp hmem
    rw [signDist_apply_signVal params x m e s hxe, ENNReal.coe_inv (Nat.cast_ne_zero.mpr hq0),
      ENNReal.coe_natCast]
  · have h0 : signDist params x m sig = 0 := by simpa [PMF.mem_support_iff] using hmem
    simp only [h0, zero_le]

/-- Constant full-signature guesser outputting `sig₀ : Sig G₁ q`. -/
@[expose] noncomputable def signConstGuesser (sig₀ : Sig G₁ q) : ℕ → ProbComp (Sig G₁ q) :=
  fun _ => pure sig₀

/-- **Sharpness witness for full-signature guessing**: for any `x + e₀ ≠ 0`, any `Within` admitting
`signConstGuesser (signVal params x m e₀ s₀)` refutes `Game.SuccWithin` below
`(((q - 1) * q : ℕ) : ℝ≥0)⁻¹`. -/
theorem not_succWithin_signGuessGame [DecidableEq G₁] (params : Params G₁ G₂ GT q r)
    (x : ZMod q) (m : Fin r → ZMod q) {e₀ s₀ : ZMod q} (hxe : x + e₀ ≠ 0)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ProbComp (Sig G₁ q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (signConstGuesser (signVal params x m e₀ s₀)))
    (hε : ε n res < (((q - 1) * q : ℕ) : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (signGuessGame params x m) Within ε := by
  intro hsucc
  have hle := hsucc n res (signConstGuesser (signVal params x m e₀ s₀)) hA
  have htrue :
      (signGuessGame params x m (signConstGuesser (signVal params x m e₀ s₀)) n) true =
        (((q - 1) * q : ℕ) : ℝ≥0∞)⁻¹ := by
    simp only [signGuessGame, signConstGuesser, ProbComp.eval_pure, PMF.pure_bind,
      PMF.bind_apply]
    rw [tsum_eq_single (signVal params x m e₀ s₀)]
    · simp [signDist_apply_signVal params x m e₀ s₀ hxe]
    · intro sig hne
      simp [Ne.symm hne]
  have hprob : Game.succProbability
      (signGuessGame params x m (signConstGuesser (signVal params x m e₀ s₀)) n) =
      (((q - 1) * q : ℕ) : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, htrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  rw [hprob] at hle
  exact not_lt_of_ge hle hε

end NonceAndSigGuessing

section UniquenessAndForgery

variable {G₁ G₂ GT : Type} {q r : ℕ} [Fact q.Prime]
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Same-nonce double-signature consistency game: `A n` tries to output `(m, sig₁, sig₂)` with
two distinct valid signatures sharing `(m, e, s)` and satisfying `x + sig₁.e ≠ 0`. -/
@[expose] noncomputable def bbsSameNonceDoubleForgeGame [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (A : ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q × Sig G₁ q)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun ⟨m, sig₁, sig₂⟩ =>
    PMF.pure (decide (Verify params (x • params.g₂) m sig₁ ∧
      Verify params (x • params.g₂) m sig₂ ∧
      sig₁.e = sig₂.e ∧ sig₁.s = sig₂.s ∧ x + sig₁.e ≠ 0 ∧ sig₁ ≠ sig₂))

/-- **Concrete `0`-error signature uniqueness bound**: under left non-degeneracy `hnd`, no adversary
can produce two distinct valid signatures sharing `(m, e, s)` with `x + e ≠ 0`. -/
theorem succWithin_bbsSameNonceDoubleForgeGame [DecidableEq G₁] [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (hnd : ∀ a : G₁, params.pair a params.g₂ = 0 → a = 0)
    (x : ZMod q) {Resource : Type*}
    (Within : ℕ → Resource → (ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q × Sig G₁ q)) → Prop) :
    Game.SuccWithin (bbsSameNonceDoubleForgeGame params x) Within (fun _ _ => 0) := by
  intro n _ A _
  have hfalse : bbsSameNonceDoubleForgeGame params x A n = PMF.pure false := by
    rw [bbsSameNonceDoubleForgeGame]
    have hconst : (fun t : (Fin r → ZMod q) × Sig G₁ q × Sig G₁ q =>
        PMF.pure (decide (Verify params (x • params.g₂) t.1 t.2.1 ∧
          Verify params (x • params.g₂) t.1 t.2.2 ∧
          t.2.1.e = t.2.2.e ∧ t.2.1.s = t.2.2.s ∧ x + t.2.1.e ≠ 0 ∧ t.2.1 ≠ t.2.2))) =
        fun _ => PMF.pure false := by
      ext ⟨m, sig₁, sig₂⟩ b
      have hdec : decide (Verify params (x • params.g₂) m sig₁ ∧
          Verify params (x • params.g₂) m sig₂ ∧
          sig₁.e = sig₂.e ∧ sig₁.s = sig₂.s ∧ x + sig₁.e ≠ 0 ∧ sig₁ ≠ sig₂) = false := by
        rw [decide_eq_false_iff_not]
        rintro ⟨hv₁, hv₂, he, hs, hxe, hne⟩
        have h1 := eq_signVal_of_verify params hnd x m sig₁ hxe hv₁
        have h2 := eq_signVal_of_verify params hnd x m sig₂ (he ▸ hxe) hv₂
        exact hne (by rw [h1, h2, he, hs])
      rw [hdec]
    rw [hconst, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- Keyed BBS+ existential forgery game against verification key `pk : G₂`: `A n` outputs
`(m, sig)` and wins iff `Verify params pk m sig`. -/
@[expose] noncomputable def bbsForgeGame [DecidableEq GT] (params : Params G₁ G₂ GT q r)
    (pk : G₂) (A : ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun ⟨m, sig⟩ => PMF.pure (decide (Verify params pk m sig))

/-- Known-secret-key BBS+ forger outputting `(m, signVal params x m e s)`. -/
@[expose] noncomputable def bbsSignValForger (params : Params G₁ G₂ GT q r) (x : ZMod q)
    (m : Fin r → ZMod q) (e s : ZMod q) : ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q) :=
  fun _ => pure (m, signVal params x m e s)

/-- Known-secret-key randomized BBS+ forger returning pairs `(m, sig)` whose second component is
supported in `signDist params x m`. -/
theorem succProbability_bbsForgeGame_signDist_eq_one [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q)
    (A : ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q)) (n : ℕ)
    (hsupp : ∀ p ∈ (ProbComp.eval (A n)).support, p.1 = m ∧ p.2 ∈ (signDist params x m).support) :
    Game.succProbability (bbsForgeGame params (x • params.g₂) A n) = 1 := by
  have hpure : bbsForgeGame params (x • params.g₂) A n = PMF.pure true := by
    rw [bbsForgeGame, Cslib.Probability.PMF.bind_congr_on_support (ProbComp.eval (A n)) _
      (fun _ => PMF.pure true), PMF.bind_const]
    rintro ⟨m', sig⟩ hp
    obtain ⟨rfl, hsig⟩ := hsupp (m', sig) hp
    simp only [verify_of_mem_support_signDist params x m' sig hsig, decide_true]
  rw [hpure]
  simp [Game.succProbability]

/-- Known-secret-key forging attack: when `x + e ≠ 0`, `bbsSignValForger params x m e s` succeeds
with probability `1`, refuting `Game.SuccWithin` below `1` over any `Within` admitting it. -/
theorem not_succWithin_bbsForgeGame_of_knownKey [DecidableEq GT]
    (params : Params G₁ G₂ GT q r) (x : ZMod q) (m : Fin r → ZMod q) {e s : ZMod q}
    (hxe : x + e ≠ 0) {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → ProbComp ((Fin r → ZMod q) × Sig G₁ q)) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {n : ℕ} {res : Resource}
    (hA : Within n res (bbsSignValForger params x m e s)) (hε : ε n res < 1) :
    ¬ Game.SuccWithin (bbsForgeGame params (x • params.g₂)) Within ε := by
  intro hsucc
  have hle := hsucc n res (bbsSignValForger params x m e s) hA
  have hpure : bbsForgeGame params (x • params.g₂) (bbsSignValForger params x m e s) n =
      PMF.pure true := by
    simp [bbsForgeGame, bbsSignValForger, ProbComp.eval_pure, verify_signVal params x m e s hxe]
  have hprob : Game.succProbability
      (bbsForgeGame params (x • params.g₂) (bbsSignValForger params x m e s) n) = 1 := by
    rw [hpure]
    simp [Game.succProbability]
  rw [hprob] at hle
  exact not_lt_of_ge hle hε

end UniquenessAndForgery

end Cslib.Crypto.BBSPlusSig
