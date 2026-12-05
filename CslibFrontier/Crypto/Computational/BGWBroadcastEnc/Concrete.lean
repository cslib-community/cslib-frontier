/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Concrete Security and Recipient/Revoked-User Separations for BGW Broadcast Encryption

Resource-indexed concrete security guarantees (`Game.IndistinguishableWithin`, `Game.SuccWithin`)
and tight recipient / revoked-user attacks for
`CslibFrontier/Crypto/Computational/BGWBroadcastEnc.lean`:

1. **Session-key and header `c₀` marginal uniformity**: `sessionKeyRealGame` vs.
   `sessionKeyIdealGame` and `headerC0RealGame` vs. `headerC0IdealGame` achieve exact `0`-error
   `Game.IndistinguishableWithin` over any `Within` predicate
   (`indistinguishableWithin_sessionKeyGame`, `indistinguishableWithin_headerC0Game`).
2. **Concrete session-key guessing (`1 / |GT|`)**: any key guesser against `sampleSessionKey`
   succeeds with probability at most `(Fintype.card GT : ℝ≥0)⁻¹` (`succWithin_sessionKeyGuessGame`),
   refuted strictly below `(Fintype.card GT : ℝ≥0)⁻¹` by `bgwConstKeyGuesser`
   (`not_succWithin_sessionKeyGuessGame`).
3. **Authorized vs. revoked decapsulation (`decKey`)**: for nonzero encapsulation scalars `t ≠ 0`,
   an excluded user `i ∉ S` running honest `decKey` succeeds with exact probability `0`
   (`succWithin_bgwNonzeroKeyRecovery_notMem_zero`), while an authorized user `i ∈ S` recovers the
   session key with probability `1` (`succProbability_bgwNonzeroKeyRecovery_mem_eq_one`).
4. **Authorized KEM distinguisher attack (`1 - 1 / |GT|`)**: `bgwAuthorizedDistinguisher` for
   `i ∈ S` distinguishes real `(hdr, sessionKey)` pairs (`bgwKEMRealGame`) from `(hdr, k_rand)`
   pairs (`bgwKEMIdealGame`) with exact advantage `1 - (Fintype.card GT : ℝ≥0)⁻¹`, refuting
   `Game.IndistinguishableWithin` below `1 - (Fintype.card GT : ℝ≥0)⁻¹` over any `Within`
   admitting it (`not_indistinguishableWithin_bgwKEMGame`), while for `i ∉ S` the same honest
   decapsulation distinguisher has advantage `0` (`advantage_bgwKEMGame_notMem_eq_zero`).

## Main definitions

* `Cslib.Crypto.BGWBroadcastEnc.sessionKeyRealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.sessionKeyIdealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.headerC0RealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.headerC0IdealGame`: marginal uniformity distinguishing games.
* `Cslib.Crypto.BGWBroadcastEnc.sessionKeyGuessGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwConstKeyGuesser`: session-key prediction game and constant
  guesser.
* `Cslib.Crypto.BGWBroadcastEnc.ValidBGWScalar`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwNonzeroKeyRecoveryGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwHonestDecapsulator`: nonzero-scalar key recovery game and
  honest user decapsulator.
* `Cslib.Crypto.BGWBroadcastEnc.bgwKEMRealGame`, `Cslib.Crypto.BGWBroadcastEnc.bgwKEMIdealGame`,
  `Cslib.Crypto.BGWBroadcastEnc.bgwAuthorizedDistinguisher`: broadcast KEM real-vs-random games and
  decapsulation distinguisher.

## Main results

* `Cslib.Crypto.BGWBroadcastEnc.indistinguishableWithin_sessionKeyGame`,
  `Cslib.Crypto.BGWBroadcastEnc.indistinguishableWithin_headerC0Game`: `0`-error marginal hiding.
* `Cslib.Crypto.BGWBroadcastEnc.succWithin_sessionKeyGuessGame`,
  `Cslib.Crypto.BGWBroadcastEnc.not_succWithin_sessionKeyGuessGame`: tight `(Fintype.card GT)⁻¹`
  session-key guessing bound and refutation.
* `Cslib.Crypto.BGWBroadcastEnc.succWithin_bgwNonzeroKeyRecovery_notMem_zero`,
  `Cslib.Crypto.BGWBroadcastEnc.succProbability_bgwNonzeroKeyRecovery_mem_eq_one`: exact `0` vs.
  `1` recovery separation between excluded and authorized users.
* `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwKEMGame_mem_eq`,
  `Cslib.Crypto.BGWBroadcastEnc.not_indistinguishableWithin_bgwKEMGame`,
  `Cslib.Crypto.BGWBroadcastEnc.advantage_bgwKEMGame_notMem_eq_zero`: exact `1 - (Fintype.card
  GT)⁻¹` authorized distinguishing attack vs. `0`-advantage excluded decapsulator.
-/

public section

namespace Cslib.Crypto.BGWBroadcastEnc

open Cslib.Probability
open scoped ENNReal NNReal

section Helpers

private theorem toNNReal_natCast_inv_eq (k : ℕ) :
    (((k : ℝ≥0∞)⁻¹).toNNReal : ℝ≥0) = (k : ℝ≥0)⁻¹ := by
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]

end Helpers

section MarginalUniformity

variable {q : ℕ} {G₁ G₂ GT : Type}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Real session-key game invoking distinguisher `D` on `k ← sampleSessionKey`. -/
@[expose] noncomputable def sessionKeyRealGame [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) (α : ZMod q)
    (D : GT → ProbComp Bool) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let k ← sampleSessionKey pair g₁ g₂ n α
    D k)

/-- Ideal session-key game invoking distinguisher `D` on a uniform element of `GT`. -/
@[expose] noncomputable def sessionKeyIdealGame [Fintype GT] [Nonempty GT]
    (D : GT → ProbComp Bool) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let k ← ProbComp.uniform GT
    D k)

/-- Under prime `q`, `α ≠ 0`, `pair g₁ g₂ ≠ 0`, and `Fintype.card GT = q`, `sessionKeyRealGame`
equals `sessionKeyIdealGame` identically. -/
theorem eval_sessionKeyRealGame_eq_ideal [Fact q.Prime] [Fintype GT] [Nonempty GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) {α : ZMod q}
    (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q)
    (D : GT → ProbComp Bool) (secParam : ℕ) :
    sessionKeyRealGame pair g₁ g₂ n α D secParam = sessionKeyIdealGame D secParam := by
  simp only [sessionKeyRealGame, sessionKeyIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [eval_sampleSessionKey_uniform pair g₁ g₂ n hα hpair hcard]

/-- **Exact `0`-error session-key marginal uniformity**: over any resource predicate `Within`,
`sessionKeyRealGame` is `0`-indistinguishable from `sessionKeyIdealGame`. -/
theorem indistinguishableWithin_sessionKeyGame [Fact q.Prime] [Fintype GT] [Nonempty GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) {α : ZMod q}
    (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q)
    {Resource : Type*} (Within : ℕ → Resource → (GT → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (sessionKeyRealGame pair g₁ g₂ n α)
      (sessionKeyIdealGame (GT := GT)) Within (fun _ _ => 0) := by
  intro secParam _ D _
  rw [eval_sessionKeyRealGame_eq_ideal pair g₁ g₂ n hα hpair hcard D secParam, Game.advantage_self]

/-- Real header-`c₀` game invoking distinguisher `D` on `hdr.c₀` from `sampleEncHeader`. -/
@[expose] noncomputable def headerC0RealGame [NeZero q] (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) (D : G₂ → ProbComp Bool) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let hdr ← sampleEncHeader g₂ α γ S
    D hdr.c₀)

/-- Ideal header-`c₀` game invoking distinguisher `D` on a uniform element of `G₂`. -/
@[expose] noncomputable def headerC0IdealGame [Fintype G₂] [Nonempty G₂]
    (D : G₂ → ProbComp Bool) (_secParam : ℕ) : Game :=
  ProbComp.eval (do
    let c₀ ← ProbComp.uniform G₂
    D c₀)

/-- Under prime `q`, `g₂ ≠ 0`, and `Fintype.card G₂ = q`, `headerC0RealGame` equals
`headerC0IdealGame` identically. -/
theorem eval_headerC0RealGame_eq_ideal [Fact q.Prime] [Fintype G₂] [Nonempty G₂]
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (hg₂ : g₂ ≠ 0)
    (hcard : Fintype.card G₂ = q) (D : G₂ → ProbComp Bool) (secParam : ℕ) :
    headerC0RealGame g₂ α γ S D secParam = headerC0IdealGame D secParam := by
  have hmap : (ProbComp.eval (sampleEncHeader g₂ α γ S)).map Header.c₀ =
      PMF.uniformOfFintype G₂ := by
    have h := eval_sampleHeaderC0_uniform g₂ α γ S hg₂ hcard
    rw [ProbComp.eval_bind] at h
    simp_rw [ProbComp.eval_pure] at h
    change ((ProbComp.eval (sampleEncHeader g₂ α γ S)).bind fun a => PMF.pure a.c₀) = _
    exact h
  simp only [headerC0RealGame, headerC0IdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  change (ProbComp.eval (sampleEncHeader g₂ α γ S)).bind
      ((fun c => ProbComp.eval (D c)) ∘ Header.c₀) = _
  rw [← PMF.bind_map, hmap]

/-- **Exact `0`-error header-`c₀` marginal uniformity**: over any `Within` predicate,
`headerC0RealGame` is `0`-indistinguishable from `headerC0IdealGame`. -/
theorem indistinguishableWithin_headerC0Game [Fact q.Prime] [Fintype G₂] [Nonempty G₂]
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (hg₂ : g₂ ≠ 0)
    (hcard : Fintype.card G₂ = q)
    {Resource : Type*} (Within : ℕ → Resource → (G₂ → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin (headerC0RealGame g₂ α γ S) (headerC0IdealGame (G₂ := G₂))
      Within (fun _ _ => 0) := by
  intro secParam _ D _
  rw [eval_headerC0RealGame_eq_ideal g₂ α γ S hg₂ hcard D secParam, Game.advantage_self]

/-- Session-key prediction game: `k ← sampleSessionKey`, guesser `A secParam` outputs `k'`,
succeeding iff `k' = k`. -/
@[expose] noncomputable def sessionKeyGuessGame [NeZero q] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) (α : ZMod q)
    (A : ℕ → ProbComp GT) (secParam : ℕ) : Game :=
  (ProbComp.eval (sampleSessionKey pair g₁ g₂ n α)).bind fun k =>
    (ProbComp.eval (A secParam)).bind fun k' => PMF.pure (decide (k' = k))

/-- **Concrete `1 / |GT|` session-key guessing bound**: every adversary predicts `sampleSessionKey`
with probability at most `(Fintype.card GT : ℝ≥0)⁻¹`. -/
theorem succWithin_sessionKeyGuessGame [Fact q.Prime] [Fintype GT] [Nonempty GT] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ) {α : ZMod q}
    (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → ProbComp GT) → Prop) :
    Game.SuccWithin (sessionKeyGuessGame pair g₁ g₂ n α) Within
      (fun _ _ => (Fintype.card GT : ℝ≥0)⁻¹) := by
  intro secParam _ A _
  have htrue :
      (sessionKeyGuessGame pair g₁ g₂ n α A secParam) true ≤
        ((Fintype.card GT : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [sessionKeyGuessGame, eval_sampleSessionKey_uniform pair g₁ g₂ n hα hpair hcard,
      PMF.bind_apply, tsum_fintype]
    refine le_of_eq ?_
    calc
      ∑ k : GT, (PMF.uniformOfFintype GT k) *
          ((ProbComp.eval (A secParam)).bind fun k' => PMF.pure (decide (k' = k))) true
          = ∑ k : GT, (Fintype.card GT : ℝ≥0∞)⁻¹ * (ProbComp.eval (A secParam) k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [PMF.uniformOfFintype_apply, PMF.bind_apply, tsum_fintype]
            congr 1
            rw [Finset.sum_eq_single k]
            · simp only [decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
            · intro k' _ hne
              simp only [hne, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
                mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ k) hmem
      _ = (Fintype.card GT : ℝ≥0∞)⁻¹ * ∑ k : GT, ProbComp.eval (A secParam) k := by
            rw [← Finset.mul_sum]
      _ = (Fintype.card GT : ℝ≥0∞)⁻¹ := by
            have hsum : ∑ k : GT, ProbComp.eval (A secParam) k = 1 := by
              simpa [tsum_fintype] using (ProbComp.eval (A secParam)).tsum_coe
            rw [hsum, mul_one]
  have hne : (Fintype.card GT : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [Game.succProbability, toNNReal_natCast_inv_eq] using ENNReal.toNNReal_mono hne htrue

/-- Constant session-key guesser outputting `k₀ : GT`. -/
@[expose] noncomputable def bgwConstKeyGuesser (k₀ : GT) : ℕ → ProbComp GT :=
  fun _ => pure k₀

/-- **Sharpness witness for session-key guessing**: any `Within` admitting `bgwConstKeyGuesser k₀`
refutes `Game.SuccWithin` strictly below `(Fintype.card GT : ℝ≥0)⁻¹`. -/
theorem not_succWithin_sessionKeyGuessGame [Fact q.Prime] [Fintype GT]
    [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) (n : ℕ)
    {α : ZMod q} (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q) (k₀ : GT)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → ProbComp GT) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {secParam : ℕ} {res : Resource}
    (hA : Within secParam res (bgwConstKeyGuesser k₀))
    (hε : ε secParam res < (Fintype.card GT : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin (sessionKeyGuessGame pair g₁ g₂ n α) Within ε := by
  intro hsucc
  have hle := hsucc secParam res (bgwConstKeyGuesser k₀) hA
  have htrue :
      (sessionKeyGuessGame pair g₁ g₂ n α (bgwConstKeyGuesser k₀) secParam) true =
        (Fintype.card GT : ℝ≥0∞)⁻¹ := by
    rw [sessionKeyGuessGame, eval_sampleSessionKey_uniform pair g₁ g₂ n hα hpair hcard]
    simp only [bgwConstKeyGuesser, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
    rw [tsum_eq_single k₀]
    · simp [PMF.uniformOfFintype_apply]
    · intro k hne; simp [Ne.symm hne]
  have hprob : Game.succProbability
      (sessionKeyGuessGame pair g₁ g₂ n α (bgwConstKeyGuesser k₀) secParam) =
      (Fintype.card GT : ℝ≥0)⁻¹ := by
    rw [Game.succProbability, htrue, toNNReal_natCast_inv_eq]
  rw [hprob] at hle
  exact not_lt_of_ge hle hε

end MarginalUniformity

section RecipientAndRevokedSeparations

variable {q : ℕ} {G₁ G₂ GT : Type}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Nonzero encapsulation scalars `t : ZMod q` with `t ≠ 0`. -/
abbrev ValidBGWScalar (q : ℕ) : Type := { t : ZMod q // t ≠ 0 }

instance instNonemptyValidBGWScalar [Fact q.Prime] : Nonempty (ValidBGWScalar q) :=
  ⟨⟨1, one_ne_zero⟩⟩

/-- Nonzero-scalar broadcast key-recovery game: challenger draws `t ← uniform (ValidBGWScalar q)`,
constructs `hdr = encHeader g₂ α γ S t` and `k = sessionKey pair g₁ g₂ n α t`, and succeeds iff
`A secParam hdr = k`. -/
@[expose] noncomputable def bgwNonzeroKeyRecoveryGame [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) (A : ℕ → Header G₂ → ProbComp GT) (_secParam : ℕ) : Game :=
  (PMF.uniformOfFintype (ValidBGWScalar q)).bind fun t =>
    (ProbComp.eval (A _secParam (encHeader g₂ α γ S t.val))).bind fun k' =>
      PMF.pure (decide (k' = sessionKey pair g₁ g₂ n α t.val))

/-- Honest user decapsulator computing `decKey pair g₁ α (userKey g₁ α γ i) S i hdr`. -/
@[expose] noncomputable def bgwHonestDecapsulator (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (g₁ : G₁) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n)) (i : Fin n) :
    ℕ → Header G₂ → ProbComp GT :=
  fun _ hdr => pure (decKey pair g₁ α (userKey g₁ α γ i) S i hdr)

/-- **Revoked user nonzero-scalar failure**: for `i ∉ S`, `α ≠ 0`, and `pair g₁ g₂ ≠ 0`, a
revoked user running honest `decKey` succeeds with exact probability `0` (`Game.SuccWithin` with
bound `0` over the honest-decapsulator class). -/
theorem succWithin_bgwNonzeroKeyRecovery_notMem_zero [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ} {α γ : ZMod q}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (hα : α ≠ 0) (hpair : pair g₁ g₂ ≠ 0)
    {Resource : Type*} (Within : ℕ → Resource → (ℕ → Header G₂ → ProbComp GT) → Prop)
    (hWithin : ∀ secParam res A, Within secParam res A →
      A = bgwHonestDecapsulator pair g₁ α γ S i) :
    Game.SuccWithin (bgwNonzeroKeyRecoveryGame pair g₁ g₂ α γ S) Within (fun _ _ => 0) := by
  intro secParam res A hA
  obtain rfl := hWithin secParam res A hA
  have hfalse : bgwNonzeroKeyRecoveryGame pair g₁ g₂ α γ S
      (bgwHonestDecapsulator pair g₁ α γ S i) secParam = PMF.pure false := by
    rw [bgwNonzeroKeyRecoveryGame]
    have hconst : (fun t : ValidBGWScalar q =>
        (ProbComp.eval (bgwHonestDecapsulator pair g₁ α γ S i secParam
          (encHeader g₂ α γ S t.val))).bind fun k' =>
          PMF.pure (decide (k' = sessionKey pair g₁ g₂ n α t.val))) =
        fun _ => PMF.pure false := by
      ext ⟨t, ht⟩ b
      simp only [bgwHonestDecapsulator, ProbComp.eval_pure, PMF.pure_bind]
      rw [decide_eq_false (decKey_encHeader_of_notMem_ne_sessionKey pair g₁ g₂ hi ht hα hpair)]
    rw [hconst, PMF.bind_const]
  rw [hfalse]
  simp [Game.succProbability]

/-- **Authorized user key recovery (`= 1`)**: any authorized user `i ∈ S` running `decKey` recovers
the session key with exact probability `1`. -/
theorem succProbability_bgwNonzeroKeyRecovery_mem_eq_one [Fact q.Prime] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (secParam : ℕ) :
    Game.succProbability (bgwNonzeroKeyRecoveryGame pair g₁ g₂ α γ S
      (bgwHonestDecapsulator pair g₁ α γ S i) secParam) = 1 := by
  have hpure : bgwNonzeroKeyRecoveryGame pair g₁ g₂ α γ S
      (bgwHonestDecapsulator pair g₁ α γ S i) secParam = PMF.pure true := by
    rw [bgwNonzeroKeyRecoveryGame]
    have hconst : (fun t : ValidBGWScalar q =>
        (ProbComp.eval (bgwHonestDecapsulator pair g₁ α γ S i secParam
          (encHeader g₂ α γ S t.val))).bind fun k' =>
          PMF.pure (decide (k' = sessionKey pair g₁ g₂ n α t.val))) =
        fun _ => PMF.pure true := by
      ext ⟨t, _⟩ b
      simp only [bgwHonestDecapsulator, ProbComp.eval_pure, PMF.pure_bind,
        decKey_encHeader pair g₁ g₂ α γ hi t, decide_true]
    rw [hconst, PMF.bind_const]
  rw [hpure]
  simp [Game.succProbability]

/-- Real BGW KEM game passing `(encHeader ... t, sessionKey ... t)` to `D`. -/
@[expose] noncomputable def bgwKEMRealGame [NeZero q]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) (D : ℕ → Header G₂ × GT → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (do
    let t ← ProbComp.uniform (ZMod q)
    D secParam (encHeader g₂ α γ S t, sessionKey pair g₁ g₂ n α t))

/-- Ideal BGW KEM game passing `(encHeader ... t, k)` for independent `k ← uniform GT`. -/
@[expose] noncomputable def bgwKEMIdealGame [NeZero q] [Fintype GT] [Nonempty GT]
    (g₂ : G₂) {n : ℕ} (α γ : ZMod q) (S : Finset (Fin n))
    (D : ℕ → Header G₂ × GT → ProbComp Bool) (secParam : ℕ) : Game :=
  ProbComp.eval (do
    let t ← ProbComp.uniform (ZMod q)
    let k ← ProbComp.uniform GT
    D secParam (encHeader g₂ α γ S t, k))

/-- Honest decapsulation distinguisher for user `i`: tests `decKey ... hdr = k`. -/
@[expose] noncomputable def bgwAuthorizedDistinguisher [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) {n : ℕ} (α γ : ZMod q)
    (S : Finset (Fin n)) (i : Fin n) : ℕ → Header G₂ × GT → ProbComp Bool :=
  fun _ ⟨hdr, k⟩ => pure (decide (decKey pair g₁ α (userKey g₁ α γ i) S i hdr = k))

/-- **Authorized recipient KEM advantage (`1 - 1 / |GT|`)**: for any `i ∈ S`,
`bgwAuthorizedDistinguisher` achieves exact advantage `1 - (Fintype.card GT : ℝ≥0)⁻¹`. -/
theorem advantage_bgwKEMGame_mem_eq [NeZero q] [Fintype GT] [Nonempty GT] [DecidableEq GT]
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ} (α γ : ZMod q)
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (secParam : ℕ) :
    Game.advantage
      (bgwKEMRealGame pair g₁ g₂ α γ S
        (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam)
      (bgwKEMIdealGame g₂ α γ S
        (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam) =
      1 - (Fintype.card GT : ℝ≥0)⁻¹ := by
  classical
  have hreal : bgwKEMRealGame pair g₁ g₂ α γ S
      (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam = PMF.pure true := by
    simp only [bgwKEMRealGame, bgwAuthorizedDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    have hconst : (fun t : ZMod q =>
        PMF.pure (decide (decKey pair g₁ α (userKey g₁ α γ i) S i
          (encHeader g₂ α γ S t) = sessionKey pair g₁ g₂ n α t))) =
        fun _ => PMF.pure true := by
      ext t
      simp [decKey_encHeader pair g₁ g₂ α γ hi t]
    rw [hconst, PMF.bind_const]
  have hideal :
      (bgwKEMIdealGame g₂ α γ S
        (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam) true =
        (Fintype.card GT : ℝ≥0∞)⁻¹ := by
    simp only [bgwKEMIdealGame, bgwAuthorizedDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    rw [PMF.bind_apply, tsum_fintype]
    have hinner : ∀ t : ZMod q,
        ((PMF.uniformOfFintype GT).bind fun k =>
          PMF.pure (decide (decKey pair g₁ α (userKey g₁ α γ i) S i
            (encHeader g₂ α γ S t) = k))) true = (Fintype.card GT : ℝ≥0∞)⁻¹ := fun t => by
      rw [PMF.bind_apply, tsum_fintype]
      rw [Finset.sum_eq_single (decKey pair g₁ α (userKey g₁ α γ i) S i (encHeader g₂ α γ S t))]
      · simp only [PMF.uniformOfFintype_apply, decide_true, PMF.pure_apply, ↓reduceIte, mul_one]
      · intro k _ hne
        simp only [hne.symm, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
          mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner, ← Finset.sum_mul]
    have hsum : ∑ t : ZMod q, PMF.uniformOfFintype (ZMod q) t = 1 := by
      simpa [tsum_fintype] using (PMF.uniformOfFintype (ZMod q)).tsum_coe
    rw [hsum, one_mul]
  rw [hreal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    hideal, toNNReal_natCast_inv_eq]

/-- **Authorized recipient concrete KEM break**: over any `Within` admitting
`bgwAuthorizedDistinguisher` for `i ∈ S`, no concrete error `< 1 - (Fintype.card GT : ℝ≥0)⁻¹`
holds for `bgwKEMRealGame` vs. `bgwKEMIdealGame`. -/
theorem not_indistinguishableWithin_bgwKEMGame [NeZero q] [Fintype GT] [Nonempty GT]
    [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ}
    (α γ : ZMod q) {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S)
    {Resource : Type*} {Within : ℕ → Resource → (ℕ → Header G₂ × GT → ProbComp Bool) → Prop}
    {ε : ℕ → Resource → ℝ≥0} {secParam : ℕ} {res : Resource}
    (hD : Within secParam res (bgwAuthorizedDistinguisher pair g₁ α γ S i))
    (hε : ε secParam res < 1 - (Fintype.card GT : ℝ≥0)⁻¹) :
    ¬ Game.IndistinguishableWithin (bgwKEMRealGame pair g₁ g₂ α γ S)
      (bgwKEMIdealGame g₂ α γ S) Within ε := by
  intro hind
  have hadv := hind secParam res (bgwAuthorizedDistinguisher pair g₁ α γ S i) hD
  rw [advantage_bgwKEMGame_mem_eq pair g₁ g₂ α γ hi secParam] at hadv
  exact not_lt_of_ge hadv hε

/-- **Revoked user KEM zero-advantage**: when `i ∉ S`, `q` is prime, `α ≠ 0`, `pair g₁ g₂ ≠ 0`, and
`Fintype.card GT = q`, running `bgwAuthorizedDistinguisher` yields exact advantage `0` between
`bgwKEMRealGame` and `bgwKEMIdealGame`. -/
theorem advantage_bgwKEMGame_notMem_eq_zero [Fact q.Prime] [Fintype GT] [Nonempty GT]
    [DecidableEq GT] (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (g₁ : G₁) (g₂ : G₂) {n : ℕ}
    {α γ : ZMod q} {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (hα : α ≠ 0)
    (hpair : pair g₁ g₂ ≠ 0) (hcard : Fintype.card GT = q) (secParam : ℕ) :
    Game.advantage
      (bgwKEMRealGame pair g₁ g₂ α γ S
        (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam)
      (bgwKEMIdealGame g₂ α γ S
        (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam) = 0 := by
  have hreal : bgwKEMRealGame pair g₁ g₂ α γ S
      (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam =
      (ProbComp.eval (sampleSessionKey pair g₁ g₂ n α)).bind
        (fun k => PMF.pure (decide ((0 : GT) = k))) := by
    simp only [bgwKEMRealGame, bgwAuthorizedDistinguisher, sampleSessionKey, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    congr 1 with t
    rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
  have hideal : bgwKEMIdealGame g₂ α γ S
      (bgwAuthorizedDistinguisher pair g₁ α γ S i) secParam =
      (PMF.uniformOfFintype GT).bind (fun k => PMF.pure (decide ((0 : GT) = k))) := by
    simp only [bgwKEMIdealGame, bgwAuthorizedDistinguisher, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    have hconst : (fun t : ZMod q => (PMF.uniformOfFintype GT).bind fun k =>
        PMF.pure (decide (decKey pair g₁ α (userKey g₁ α γ i) S i
          (encHeader g₂ α γ S t) = k))) =
        fun _ => (PMF.uniformOfFintype GT).bind fun k => PMF.pure (decide ((0 : GT) = k)) := by
      ext t
      congr 1 with k
      rw [decKey_encHeader_of_notMem pair g₁ g₂ α γ hi t]
    rw [hconst, PMF.bind_const]
  rw [hreal, hideal, eval_sampleSessionKey_uniform pair g₁ g₂ n hα hpair hcard,
    Game.advantage_self]

end RecipientAndRevokedSeparations

end Cslib.Crypto.BGWBroadcastEnc
