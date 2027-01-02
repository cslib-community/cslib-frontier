/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.Hashed
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedHitZeroAux
import Mathlib.Algebra.Field.ZMod

/-!
# Internal Zero-Hash and Key-Hit Bounds for Hashed-Output Salted Key-Homomorphic PRFs

Internal helper lemmas used by `CslibFrontier.Crypto.Models.AIROM.SaltedKeyHomPRF.HashedPatchH2`
to bound the two failure events when comparing `patchH2 α h₁ h₂ f` against `h₂`:

1. **Zero-hash event (`avg_hitZeroProb_le`):** resamples `h₁` via `maskZero g h₁'`
   (`uniform_bind_maskZero`), applies `identicalUntilBad_latchHandler.bad_eq` to move the run
   onto the nonzero oracle `h₁'`, and bounds the hitting probability of `g x = 0` via
   `uniform_exists_zero_log_le`.
2. **Nonzero-hash event (`avg_hitAlpha_le`):** holds `h₁` fixed and averages over `α : ZMod q`,
   using injectivity of `α ↦ α • y` for `y ≠ 0` over prime-order `ZMod q`.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal

open Cslib.Probability Cslib.ProbOracleComp

section Helpers

variable {Salt X G : Type}

/-- Query predicate detecting a salt-`a` query whose `h₁` hash is `0`. -/
@[expose] public def hitZeroPred [DecidableEq Salt] [DecidableEq G] [Zero G]
    (a : Salt) (h₁ : X → G) : SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, _) => decide (a' = a ∧ h₁ x = 0)

/-- Query predicate detecting a salt-`a` query at the secret-keyed image `some (α • h₁ x)`. -/
@[expose] public def hitAlphaPred {q : ℕ} [DecidableEq Salt] [DecidableEq G] [SMul (ZMod q) G]
    (a : Salt) (h₁ : X → G) (α : ZMod q) : SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, opt) => decide (a' = a ∧ opt = some (α • h₁ x))

/-- Query predicate detecting a salt-`a` query at `some (α • h₁ x)` with `h₁ x ≠ 0`. -/
@[expose] public def hitAlphaNZPred {q : ℕ} [DecidableEq Salt] [DecidableEq G] [Zero G]
    [SMul (ZMod q) G] (a : Salt) (h₁ : X → G) (α : ZMod q) :
    SaltedKhPrfHashedDomain Salt X G → Bool
  | (a', x, opt) => decide (a' = a ∧ h₁ x ≠ 0 ∧ opt = some (α • h₁ x))

/-- Averaging the zero-hash hitting probability `h₁ x = 0` on salt `a` over uniform `h₁ : X → G`
is bounded by `Q / |G|` for any `Q`-query-bounded program `p`. -/
public theorem avg_hitZeroProb_le [DecidableEq Salt] [Fintype X] [DecidableEq X]
    [Fintype G] [DecidableEq G] [Zero G] (hG : 1 < Fintype.card G) {Q : ℕ}
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G)
    {p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool}
    (hp : p.IsQueryBounded Q) :
    haveI : Nonempty G := ⟨0⟩
    ∑ h₁ : X → G, (uniformOracle X G h₁).toReal *
      predHitProb (mkHashedOracle a H0 h₁ h₂) (hitZeroPred a h₁) p ≤
      (Q : ℝ) / (Fintype.card G : ℝ) := by
  have : Nonempty G := ⟨0⟩
  have : Nonempty {u : G // u ≠ 0} := Fintype.card_pos_iff.mp (card_nonzero_pos hG)
  have hpt (g : X → G) (h₁' : X → {u : G // u ≠ 0}) :
      predHitProb (mkHashedOracle a H0 (maskZero g h₁') h₂) (hitZeroPred a (maskZero g h₁')) p =
      predHitProb (mkHashedOracle a H0 (fun x => (h₁' x).val) h₂) (hitZeroPred a g) p := by
    rw [show hitZeroPred a (maskZero g h₁') = hitZeroPred a g from funext fun ⟨_, x, _⟩ => by
      by_cases hg : g x = 0 <;> simp [hitZeroPred, maskZero, hg, (h₁' x).property]]
    exact congrArg ENNReal.toReal ((identicalUntilBad_latchHandler _ _ _ fun ⟨a', x, opt⟩ _ hb => by
      cases opt with
      | some _ => simp [mkHashedOracle]
      | none =>
        by_cases ha' : a' = a
        · have hgn : g x ≠ 0 := fun hg => by simp [hitZeroPred, ha', hg] at hb
          simp [mkHashedOracle, maskZero, ha', hgn]
        · simp [mkHashedOracle, ha']).bad_eq p false)
  have hsum := congrArg (fun ν : PMF Bool => (ν true).toReal)
    (uniform_bind_maskZero (X := X) hG fun h₁ =>
      (runWith (OracleComp.latchHandler (fun d => PMF.pure (mkHashedOracle a H0 h₁ h₂ d))
        (fun d _ => hitZeroPred a h₁ d)) p false).map Prod.snd)
  simp only [Probability.PMF.bind_apply_toReal, eval_map_snd_latchHandler] at hsum
  change ∑ h₁ : X → G, (PMF.uniformOfFintype (X → G) h₁).toReal * _ ≤ _
  rw [← hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlog : ∀ log : List (SaltedKhPrfHashedDomain Salt X G × G), log.length ≤ Q →
      ∑ g : X → G, PMF.uniformOfFintype (X → G) g *
        (if log.any (fun e => hitZeroPred a g e.1) = true then (1 : ENNReal) else 0) ≤
        (Q : ENNReal) / (Fintype.card G : ENNReal) := fun log hlen => by
    simpa only [show ∀ (g : X → G) (e : SaltedKhPrfHashedDomain Salt X G × G),
      hitZeroPred a g e.1 = ((if e.1.1 = a then some e.1.2.1 else none).any fun x =>
        decide (g x = 0)) from fun g ⟨⟨a', _, _⟩, _⟩ => by
          by_cases ha' : a' = a <;> simp [hitZeroPred, ha']] using
      uniform_exists_zero_log_le
        (fun d : SaltedKhPrfHashedDomain Salt X G => if d.1 = a then some d.2.1 else none) log hlen
  simp_rw [hpt, mul_left_comm ((PMF.uniformOfFintype (X → G) _).toReal), ← Finset.mul_sum]
  exact (Finset.sum_le_sum fun h₁' _ => mul_le_mul_of_nonneg_left
    (avg_predHitProb_le_of_log _ (hitZeroPred a) p hp
      (c := (Q : ENNReal) / (Fintype.card G : ENNReal)) (r := (Q : ℝ) / (Fintype.card G : ℝ))
      (by simp [ENNReal.toReal_div])
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      hlog) ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])

private theorem card_alpha_hit_le {q : ℕ} [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G] (a : Salt) (h₁ : X → G) :
    ∀ (log : List (SaltedKhPrfHashedDomain Salt X G × G)),
      (Finset.univ.filter fun α : ZMod q =>
        log.any (fun e => hitAlphaNZPred a h₁ α e.1) = true).card ≤ log.length
  | [] => by simp
  | ((a', x, opt), _) :: rest => by
    have hhead : (Finset.univ.filter fun α : ZMod q =>
        hitAlphaNZPred a h₁ α (a', x, opt) = true).card ≤ 1 :=
      Finset.card_le_one.mpr fun α₁ h₁m α₂ h₂m => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hitAlphaNZPred,
          decide_eq_true_eq] at h₁m h₂m
        obtain ⟨_, hnz, hopt₁⟩ := h₁m
        obtain ⟨_, _, hopt₂⟩ := h₂m
        by_contra hne
        have h0 : (α₁ - α₂) • h₁ x = 0 := by
          rw [sub_smul, Option.some.inj (hopt₁.symm.trans hopt₂), sub_self]
        exact hnz (by
          simpa [← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)] using
            congrArg (fun v => (α₁ - α₂)⁻¹ • v) h0)
    calc _ ≤ ((Finset.univ.filter fun α : ZMod q =>
            hitAlphaNZPred a h₁ α (a', x, opt) = true) ∪
          (Finset.univ.filter fun α : ZMod q =>
            rest.any (fun e => hitAlphaNZPred a h₁ α e.1) = true)).card :=
          Finset.card_le_card fun α hα => by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              List.any_cons, Bool.or_eq_true] using hα
      _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ 1 + rest.length := add_le_add hhead (card_alpha_hit_le a h₁ rest)
      _ = rest.length + 1 := Nat.add_comm _ _

/-- For fixed `h₁ : X → G`, averaging the nonzero-hash key-hit probability `some (α • h₁ x)`
over uniform `α : ZMod q` is bounded by `Q / q`. -/
public theorem avg_hitAlpha_le {q : ℕ} [Fact q.Prime] [DecidableEq Salt] [DecidableEq G]
    [AddCommGroup G] [Module (ZMod q) G] {Q : ℕ}
    (a : Salt) (H0 : SaltedKhPrfHashedDomain Salt X G → G) (h₂ : X × G → G) (h₁ : X → G)
    {p : ProbOracleComp (fun _ : SaltedKhPrfHashedDomain Salt X G => G) Bool}
    (hp : p.IsQueryBounded Q) :
    ∑ α : ZMod q, (PMF.uniformOfFintype (ZMod q) α).toReal *
      predHitProb (mkHashedOracle a H0 h₁ h₂) (hitAlphaNZPred a h₁ α) p ≤
      (Q : ℝ) / (q : ℝ) :=
  avg_predHitProb_le_of_log _ (hitAlphaNZPred a h₁) p hp
    (c := (Q : ENNReal) / (q : ENNReal)) (r := (Q : ℝ) / (q : ℝ))
    (by simp [ENNReal.toReal_div])
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (NeZero.ne q)))
    fun log hlen => by
      simp_rw [PMF.uniformOfFintype_apply, ZMod.card q, ← Finset.mul_sum, Finset.sum_boole,
        mul_comm ((q : ENNReal)⁻¹), ← div_eq_mul_inv]
      have hle : ((Finset.univ.filter fun α : ZMod q =>
          log.any (fun e => hitAlphaNZPred a h₁ α e.1) = true).card : ENNReal) ≤ (Q : ENNReal) := by
        exact_mod_cast (card_alpha_hit_le a h₁ log).trans hlen
      gcongr

end Helpers

end Cslib.Crypto.AIROM.SaltedKeyHomPRF.Internal
