/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.Defs
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-RO-Query (`T = 0`) Unconditional Bound for Salted Blind Schnorr

Proves the unconditional `(P, 0)`-`BF-ROM` one-more unforgeability bound `P / |Salt| + 1 / |F|` for
adaptive concurrent `q`-session salted Blind Schnorr forgers making zero random-oracle queries per
round, valid for every `P`, `q`, and `|Salt|` whenever `g != 0` (no One-More Schnorr premise and no
surjectivity hypothesis on `k |-> k * g`).

Because signer commitments `k * g` and blind responses `k + c' * sk` do not depend on the fresh
salt-`a` slice `h : (G x G x M) -> F`, a zero-RO-query forger's forgery list is independent of `h`.
Since `sk : F^*` and `g != 0` imply `pk = sk * g != 0`, at most one challenge `c : F` satisfies the
verification equation of the first forged signature, so verification succeeds with probability at
most `1 / |F|`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_zero_le`: unconditional
  `(P, 0)`-`BF-ROM` bound `P / |Salt| + 1 / |F|` for all `q`.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability Cslib.ProbOracleComp

section ZeroQueries

variable {F G Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private def plantSlice (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F)
    (h : (G × G × M) → F) : BlindSchnorrDomain Salt G M → F :=
  fun (a', x) => if a' = a then h x else H0 (a', x)

omit [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G] [Fintype G]
  [DecidableEq G] [Fintype Salt] [Nonempty Salt] [Fintype M] [DecidableEq M] in
private theorem extend_eq_plantSlice (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F)
    (h : (G × G × M) → F) :
    Function.extend (fun x : G × G × M => (a, x)) h H0 = plantSlice a H0 h := by
  funext ⟨a', x'⟩
  by_cases ha : a' = a
  · subst ha
    simp only [plantSlice, ↓reduceIte]
    exact (Prod.mk_right_injective a').extend_apply h H0 x'
  · have hnot : ¬ ∃ x : G × G × M, (a, x) = (a', x') := by
      rintro ⟨_, hx⟩
      cases hx
      exact ha rfl
    simp [plantSlice, ha, Function.extend_apply' _ _ _ hnot]

omit [DecidableEq F] [Fintype Salt] [Nonempty Salt] in
private theorem uniformOracle_verifyAll_le (g : G) (hg : g ≠ 0) (sk : Fˣ)
    (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F) (closed : ℕ)
    (out : List (M × Sig G F)) :
    ((uniformOracle (G × G × M) F).bind fun h =>
      ProbComp.eval ((if out.length = closed + 1 ∧ (out.map Prod.fst).Nodup then
          blindSchnorrVerifyAll g ((sk : F) • g) a out else return false).run
        fun x => pure (plantSlice a H0 h x))) true ≤ (Fintype.card F : ENNReal)⁻¹ := by
  classical
  cases out with
  | nil => simp
  | cons p rest =>
    obtain ⟨m₀, sig₀⟩ := p
    let idx : G × G × M := ((sk : F) • g, sig₀.R, m₀)
    have hpk : (sk : F) • g ≠ 0 := smul_ne_zero sk.ne_zero hg
    by_cases hex : ∃ c : F, sig₀.s • g = sig₀.R + c • ((sk : F) • g)
    · obtain ⟨cStar, hcStar⟩ := hex
      refine (Probability.PMF.bind_apply_mono_on_support _ true fun h _ => ?_).trans_eq
        (Probability.PMF.eval_uniformOfFintype_pi_eq_const idx cStar)
      by_cases hc : cStar = h idx
      · simp [hc, PMF.coe_le_one]
      · by_cases hw : ((m₀, sig₀) :: rest).length = closed + 1 ∧
            (((m₀, sig₀) :: rest).map Prod.fst).Nodup
        · have hne : sig₀.s • g ≠ sig₀.R + h idx • ((sk : F) • g) := fun heq => hc (by
            have hsmul : cStar • ((sk : F) • g) = h idx • ((sk : F) • g) :=
              add_left_cancel (hcStar.symm.trans heq)
            exact sub_eq_zero.mp
              ((smul_eq_zero.mp (by rw [sub_smul, hsmul, sub_self])).resolve_right hpk))
          rw [ite_eq_left hw, run_blindSchnorrVerifyAll, ProbComp.eval_pure]
          have hfalse : decide (∀ i : Fin (((m₀, sig₀) :: rest).length),
              (((m₀, sig₀) :: rest).get i).2.s • g =
                (((m₀, sig₀) :: rest).get i).2.R +
                  plantSlice a H0 h (a, (((sk : F) • g), (((m₀, sig₀) :: rest).get i).2.R,
                    (((m₀, sig₀) :: rest).get i).1)) • ((sk : F) • g)) = false := by
            refine decide_eq_false fun hall => ?_
            have h0 := hall ⟨0, Nat.zero_lt_succ _⟩
            simp only [List.get_eq_getElem, List.getElem_cons_zero, plantSlice, ↓reduceIte] at h0
            exact hne h0
          rw [hfalse]
          simp [hc]
        · rw [ite_eq_right hw]
          simp [hc]
    · push Not at hex
      have hle : ((uniformOracle (G × G × M) F).bind fun h =>
          ProbComp.eval ((if ((m₀, sig₀) :: rest).length = closed + 1 ∧
              (((m₀, sig₀) :: rest).map Prod.fst).Nodup then
            blindSchnorrVerifyAll g ((sk : F) • g) a ((m₀, sig₀) :: rest) else return false).run
          fun x => pure (plantSlice a H0 h x))) true ≤ 0 := by
        refine Probability.PMF.bind_apply_le_on_support _ fun h _ => ?_
        by_cases hw : ((m₀, sig₀) :: rest).length = closed + 1 ∧
            (((m₀, sig₀) :: rest).map Prod.fst).Nodup
        · rw [ite_eq_left hw, run_blindSchnorrVerifyAll, ProbComp.eval_pure]
          have hfalse : decide (∀ i : Fin (((m₀, sig₀) :: rest).length),
              (((m₀, sig₀) :: rest).get i).2.s • g =
                (((m₀, sig₀) :: rest).get i).2.R +
                  plantSlice a H0 h (a, (((sk : F) • g), (((m₀, sig₀) :: rest).get i).2.R,
                    (((m₀, sig₀) :: rest).get i).1)) • ((sk : F) • g)) = false := by
            refine decide_eq_false fun hall => ?_
            have h0 := hall ⟨0, Nat.zero_lt_succ _⟩
            simp only [List.get_eq_getElem, List.getElem_cons_zero, plantSlice, ↓reduceIte] at h0
            exact hex _ h0
          rw [hfalse]
          simp
        · rw [ite_eq_right hw]
          simp
      exact hle.trans bot_le

omit [DecidableEq F] [Fintype Salt] [Nonempty Salt] in
private theorem prob_blindSchnorrLoop_zero_le (g : G) (hg : g ≠ 0) (sk : Fˣ)
    (a : Salt) (H0 : BlindSchnorrDomain Salt G M → F)
    {B : BlindSchnorrOnline G Salt M F State} (hB : ∀ c, (B c).IsQueryBounded 0)
    (remOpen nextSid closed : ℕ) (sessions : List (ℕ × F))
    (st : Option (State × BlindSchnorrReply G F)) :
    ((uniformOracle (G × G × M) F).bind fun h =>
      ProbComp.eval ((blindSchnorrLoop g sk a B remOpen nextSid closed sessions st).run
        fun x => pure (plantSlice a H0 h x))) true ≤ (Fintype.card F : ENNReal)⁻¹ := by
  have hstep (h : (G × G × M) → F) :
      ProbComp.eval ((B ⟨(sk : F) • g, a, st⟩).run fun x => pure (plantSlice a H0 h x)) =
      ProbComp.eval ((B ⟨(sk : F) • g, a, st⟩).run fun x => pure (H0 x)) :=
    eval_run_eq_of_isQueryBounded_zero (hB _) (plantSlice a H0 h) H0
  rw [blindSchnorrLoop]
  simp only [run_bind, ProbComp.eval_bind, hstep]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_le_on_support _ fun resp _ => ?_
  cases resp with
  | forge out => exact uniformOracle_verifyAll_le g hg sk a H0 closed out
  | openSession st' =>
    dsimp only
    cases remOpen with
    | zero => simp
    | succ rem' =>
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      rw [PMF.bind_comm]
      exact Probability.PMF.bind_apply_le_on_support _ fun k _ =>
        prob_blindSchnorrLoop_zero_le g hg sk a H0 hB rem' (nextSid + 1) closed
          ((nextSid, k) :: sessions) (some (st', .opened nextSid (k • g)))
  | closeSession sid c' st' =>
    dsimp only
    split
    · simp
    · rename_i k sessions' h
      have _hlen : sessions'.length + 1 = sessions.length := length_of_lookupRemove_eq_some h
      exact prob_blindSchnorrLoop_zero_le g hg sk a H0 hB remOpen nextSid (closed + 1)
        sessions' (some (st', .closed (blindSchnorrSign sk k c')))
termination_by 2 * remOpen + sessions.length

/-- **Unconditional Zero-RO-Query (`T = 0`) `BF-ROM` Bound for Salted Blind Schnorr.**
For every `q`, every `P`-bit-fixing oracle `O`, every generator `g != 0`, and every concurrent
blind-signing forger `B` making zero random-oracle queries per round, `B` wins `blindSchnorrExp`
with probability at most `P / |Salt| + 1 / |F|` (no One-More Schnorr premise). -/
public theorem bfrom_blindSchnorr_zero_le {P q : ℕ}
    (g : G) (hg : g ≠ 0) (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    {B : BlindSchnorrOnline G Salt M F State} (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.succProbability (bfromGame O (blindSchnorrExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card F : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hterm (sk : Fˣ) (a : Salt) :
      ((O.toPMF.bind fun H =>
        ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run
          fun x => pure (H x))) true).toReal ≤
        (if a ∈ badSalts then (1 : ℝ) else 0) + 1 / (Fintype.card F : ℝ) := by
    by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      linarith [Probability.PMF.toReal_apply_le_one
        (O.toPMF.bind fun H => ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run
          fun x => pure (H x))) true,
        show (0 : ℝ) ≤ 1 / (Fintype.card F : ℝ) by positivity]
    · rw [ite_eq_right ha, zero_add]
      have hres := congrArg (fun ν : PMF Bool => ν true)
        (O.toPMF_bind_bind_extend (e := fun x : G × G × M => (a, x))
          (Prod.mk_right_injective a)
          (fun x hx => ha (Finset.mem_image.mpr ⟨(a, x), hx, rfl⟩))
          fun H => ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run
            fun x => pure (H x))).symm
      rw [hres]
      have hle : (O.toPMF.bind fun H0 => (uniformOracle (G × G × M) F).bind fun h =>
          ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run
            fun x => pure (Function.extend (fun y : G × G × M => (a, y)) h H0 x))) true ≤
          (Fintype.card F : ENNReal)⁻¹ :=
        Probability.PMF.bind_apply_le_on_support _ fun H0 _ => by
          simp_rw [extend_eq_plantSlice]
          exact prob_blindSchnorrLoop_zero_le g hg sk a H0 hB q 0 0 [] none
      exact (ENNReal.toReal_mono (by simp) hle).trans_eq (by
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div])
  have hbad : (badSalts.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast le_trans (Finset.card_image_le (f := Prod.fst)) O.card_le
  have hsplit : (Game.succProbability (bfromGame O (blindSchnorrExp g q) B) : ℝ) =
      (Fintype.card Fˣ : ℝ)⁻¹ * ∑ sk : Fˣ, (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt,
        ((O.toPMF.bind fun H =>
          ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run
            fun x => pure (H x))) true).toReal := by
    rw [Game.coe_succProbability, bfromGame, evalAgainstOracle, Probability.PMF.bind_apply_toReal]
    simp_rw [blindSchnorrExp, run_bind, run_sample, ProbComp.probability_bind,
      ProbComp.eval_uniform, PMF.uniformOfFintype_apply_toReal,
      Probability.PMF.bind_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun sk _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun H _ => by ring)
  have hSne : (Fintype.card Salt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hFne : (Fintype.card Fˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun sk _ =>
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hterm sk a) (by positivity)).trans_eq
      (by rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
        inv_mul_eq_div, ← mul_assoc, inv_mul_cancel₀ hSne, one_mul])) (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hFne, one_mul]
  gcongr

end ZeroQueries

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
