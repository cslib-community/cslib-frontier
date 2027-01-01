/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCca
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IndCpa
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyWrap.IntCtxt
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unsalted Key-Wrap Preprocessing Attacks and Salted-vs-Unsalted Separation

Zero-RO-query preprocessing adversaries break unsalted (`Salt = Unit`) SIV key wrapping:
`unsaltedKeyWrapTableAdversary` (`2 * kLen * 2 ^ kLen` bits, `q = 2`) breaks `INT-CTXT` and
`IND-CCA`, and `unsaltedKeyWrapCpaAdversary` (`kLen * 2 ^ kLen` bits, `q = 1`) breaks `IND$-CPA`.
`salted_vs_unsalted_keyWrap_separation` contrasts `K = BitString 3`, `kLen = 5`, `S = 320`,
`q = 2`, `T = 0` (`>= 1/2` unsalted vs `< 1/4` with `Salt = BitString 30`).
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Unsalted Fixed-Advice Separation Witness -/

private theorem ones_ne_zeros {kLen : ℕ} (hk : 0 < kLen) :
    (fun _ : Fin kLen => true : BitString kLen) ≠ (fun _ : Fin kLen => false) :=
  fun h => Bool.noConfusion (congrFun h ⟨0, hk⟩)

private theorem zeros_add_eq {kLen : ℕ} (x : BitString kLen) :
    (fun _ : Fin kLen => false : BitString kLen) + x = x := by
  funext i
  change Bool.xor false (x i) = x i
  cases x i <;> rfl

private noncomputable def unsaltedKWPairEmb {kLen S : ℕ} (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    (BitString kLen → BitString kLen × BitString kLen) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card, Fintype.card_fun, Fintype.card_prod, BitString.card, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)))

private noncomputable def unsaltedKWSingleEmb {kLen S : ℕ} (hS : kLen * 2 ^ kLen ≤ S) :
    (BitString kLen → BitString kLen) ↪ BitString S :=
  open scoped Classical in
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [BitString.card, Fintype.card_fun, BitString.card, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos hS))

private noncomputable def unsaltedKWPairTable {K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
    BitString kLen → BitString kLen × BitString kLen :=
  open scoped Classical in
  Function.extend (fun wk : K => H ((), wk, .inl (fun _ => false)))
    (fun wk =>
      let w := saltedKeyWrap () wk H (fun _ => true)
      (w.siv, w.body))
    (fun _ => (fun _ => false, fun _ => false))

private noncomputable def unsaltedKWSingleTable {K : Type} {kLen : ℕ}
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
    BitString kLen → BitString kLen :=
  open scoped Classical in
  Function.extend (fun wk : K => H ((), wk, .inl (fun _ => false)))
    (fun wk => H ((), wk, .inr (H ((), wk, .inl (fun _ => false)))))
    (fun _ => fun _ => false)

/-- Zero-RO-query, two-query (`wrap`, then `unwrap`) preprocessing adversary against the unsalted
(`Salt = Unit`) salted SIV key-wrapping scheme. -/
public noncomputable def unsaltedKeyWrapTableAdversary {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) : SaltedKeyWrapAdversary Unit K Bool kLen S where
  preprocess H := unsaltedKWPairEmb hS (unsaltedKWPairTable H)
  online σ c := match c.2 with
    | none => pure (.inl (.wrap (fun _ => false) false))
    | some (false, .inl (some ct)) =>
      let p := Function.invFun (unsaltedKWPairEmb hS) σ ct.siv
      pure (.inl (.unwrap ⟨p.1, p.2⟩ true))
    | some (true, .inr res) => pure (.inr res.isSome)
    | _ => pure (.inr false)

/-- Zero-RO-query, one-query (`wrap`) preprocessing adversary against `IND$-CPA` of the unsalted
(`Salt = Unit`) SIV key-wrapping scheme. -/
public noncomputable def unsaltedKeyWrapCpaAdversary {K : Type} {kLen S : ℕ}
    (hS : kLen * 2 ^ kLen ≤ S) :
    AIROMAdversary (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) S
      (Unit × Option (Unit × Option (WrappedKey kLen))) ((BitString kLen × Unit) ⊕ Bool) where
  preprocess H := unsaltedKWSingleEmb hS (unsaltedKWSingleTable H)
  online σ c := match c.2 with
    | none => pure (.inl (fun _ => false, ()))
    | some (_, some ct) =>
      pure (.inr (decide (ct.body = Function.invFun (unsaltedKWSingleEmb hS) σ ct.siv)))
    | some (_, none) => pure (.inr false)

/-- `unsaltedKeyWrapTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKeyWrapTableAdversary_isQueryBounded {K : Type} {kLen S : ℕ}
    (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    (unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKeyWrapTableAdversary]
    rcases c with ⟨_, _ | ⟨_ | _, _ | _⟩⟩ <;> try exact OracleComp.IsCostBounded.pure _ 0
    rename_i o
    cases o <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedKeyWrapCpaAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem unsaltedKeyWrapCpaAdversary_isQueryBounded {K : Type} {kLen S : ℕ}
    (hS : kLen * 2 ^ kLen ≤ S) :
    (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedKeyWrapCpaAdversary]
    rcases c with ⟨_, _ | ⟨_, _ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem unsaltedKW_avg_hit_ge {K β : Type} {kLen : ℕ}
    [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq β]
    [Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen)]
    (val : (SaltedKeyWrapDomain Unit K kLen → BitString kLen) → K → β)
    (fallback : BitString kLen → β) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          ((Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
            if val H wk = (open scoped Classical in
                Function.extend (fun k' : K => H ((), k', .inl (fun _ => false))) (val H)
                  fallback (H ((), wk, .inl (fun _ => false))))
            then (1 : ℝ) else 0) := by
  classical
  let e : K ↪ SaltedKeyWrapDomain Unit K kLen :=
    ⟨fun wk => ((), wk, .inl (fun _ => false)), fun _ _ h => by simpa using h⟩
  have hexp : ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
      (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
        ((Finset.univ.image fun wk : K => H ((), wk, .inl (fun _ => false))).card : ℝ) =
      (2 ^ kLen : ℝ) * (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) := by
    have h := expected_image_card_uniformOracle (R := BitString kLen) e
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat] at h
    convert h
  rw [show ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) =
      (Fintype.card K : ℝ)⁻¹ * ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          ((Finset.univ.image fun wk : K => H ((), wk, .inl (fun _ => false))).card : ℝ) by
      rw [hexp]
      ring, Finset.mul_sum]
  refine Finset.sum_le_sum fun H _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (image_card_le_sum_extend (fun wk : K => H ((), wk, .inl (fun _ => false)))
      (fun wk _ => val H wk) fallback) (by positivity)) ENNReal.toReal_nonneg

private theorem unsaltedKW_pair_hit_win {K : Type} {kLen : ℕ} (hk : 0 < kLen)
    (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) (wk : K)
    (h : (let w := saltedKeyWrap () wk H (fun _ => true)
          (w.siv, w.body)) = unsaltedKWPairTable H (H ((), wk, .inl (fun _ => false)))) :
    let ct0 := saltedKeyWrap () wk H (fun _ => false)
    let p := unsaltedKWPairTable H ct0.siv
    let ct1 : WrappedKey kLen := ⟨p.1, p.2⟩
    ct1 ≠ ct0 ∧ H ((), wk, .inl (ct1.body + H ((), wk, .inr ct1.siv))) = ct1.siv := by
  intro ct0 p ct1
  have hct1 : ct1 = saltedKeyWrap () wk H (fun _ => true) := by
    have hp : p = ((saltedKeyWrap () wk H (fun _ => true)).siv,
        (saltedKeyWrap () wk H (fun _ => true)).body) := h.symm
    cases ct : saltedKeyWrap () wk H (fun _ => true) with
    | mk s b =>
      dsimp only [ct1]
      rw [hp, ct]
  refine ⟨fun heq => ones_ne_zeros hk (saltedKeyWrap_injective () wk H (hct1.symm.trans heq)), ?_⟩
  rw [hct1]
  simp [saltedKeyWrap, BitString.add_cancel_right]

private theorem unsaltedKW_pair_loop_ge {K : Type} {kLen S : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K] (hS : 2 * kLen * 2 ^ kLen ≤ S)
    (loop : Unit → K → SaltedKeyWrapOnline Unit K Bool kLen →
      ℕ → List (BitString kLen × WrappedKey kLen) → Option (Bool × SaltedKeyWrapReply kLen) →
      ProbOracleComp (fun _ : SaltedKeyWrapDomain Unit K kLen => BitString kLen) Bool)
    (hp : ∀ H wk,
      let ct0 := saltedKeyWrap () wk H (fun _ => false)
      let pair := unsaltedKWPairTable H ct0.siv
      let ct1 : WrappedKey kLen := ⟨pair.1, pair.2⟩
      ct1 ≠ ct0 → H ((), wk, .inl (ct1.body + H ((), wk, .inr ct1.siv))) = ct1.siv →
      1 ≤ Pr[(loop () wk ((unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS).online
        ((unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS).preprocess H))
        2 [] none).run fun x => pure (H x)]) :
    let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := by classical exact inferInstance
    letI : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      ∑ H : SaltedKeyWrapDomain Unit K kLen → BitString kLen,
        (uniformOracle (SaltedKeyWrapDomain Unit K kLen) (BitString kLen) H).toReal *
          Pr[(do
            let a ← ProbOracleComp.sample ($ᵗ Unit)
            let wk ← ProbOracleComp.sample ($ᵗ K)
            loop a wk ((unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS).online
              ((unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS).preprocess H))
              2 [] none).run fun x => pure (H x)] := by
  classical
  refine (unsaltedKW_avg_hit_ge (K := K) (kLen := kLen)
    (fun H wk => let w := saltedKeyWrap () wk H (fun _ => true); (w.siv, w.body))
    (fun _ => (fun _ => false, fun _ => false))).trans
    (Finset.sum_le_sum fun H _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
  simp only [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
    inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun wk _ => ?_) (by positivity)
  by_cases h : (let w := saltedKeyWrap () wk H (fun _ => true); (w.siv, w.body)) =
      unsaltedKWPairTable H (H ((), wk, .inl (fun _ => false)))
  · rw [ite_eq_left (by simpa only [unsaltedKWPairTable] using h)]
    obtain ⟨hne, htag⟩ := unsaltedKW_pair_hit_win hk H wk h
    exact hp H wk hne htag
  · rw [ite_eq_right (by simpa only [unsaltedKWPairTable] using h)]
    exact ENNReal.toReal_nonneg

/-- **Unsalted Key-Wrap Fixed-Advice Break (`INT-CTXT`).** -/
public theorem succProbability_unsaltedKeyWrap_intCtxt_ge {K : Type} {kLen S : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K] (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      (Game.succProbability (saltedKeyWrapIntCtxtGame (Salt := Unit) 2
        (unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  rw [Game.coe_succProbability, saltedKeyWrapIntCtxtGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine unsaltedKW_pair_loop_ge hk hS
    (fun a wk B r log st => saltedKeyWrapIntCtxtLoop a wk B r log st false)
    fun H wk hne htag => ?_
  rw [saltedKeyWrapIntCtxtLoop]
  simp only [unsaltedKeyWrapTableAdversary, run_bind, pure_bind, run_query, List.map_nil,
    List.not_mem_nil, ↓reduceIte, saltedKeyWrapIntCtxtLoop, List.map_cons, List.mem_singleton,
    Function.leftInverse_invFun (unsaltedKWPairEmb hS).injective (unsaltedKWPairTable H)]
  simp only [saltedKeyWrap] at hne htag
  simp [hne, htag]

/-- **Unsalted Key-Wrap Fixed-Advice Break (`IND-CCA`).** -/
public theorem advantage_unsaltedKeyWrap_indCca_ge {K : Type} {kLen S : ℕ} (hk : 0 < kLen)
    [Fintype K] [Nonempty K] (hS : 2 * kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) ≤
      (Game.advantage
        (saltedKeyWrapCcaRealGame (Salt := Unit) 2
          (unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS))
        (saltedKeyWrapCcaIdealGame (Salt := Unit) 2
          (unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  have hideal : (Game.succProbability (saltedKeyWrapCcaIdealGame (Salt := Unit) 2
      (unsaltedKeyWrapTableAdversary (K := K) (kLen := kLen) hS)) : ℝ) = 0 := by
    rw [Game.coe_succProbability, saltedKeyWrapCcaIdealGame, airomGame_congr_decEq _ d,
      airomGame, Probability.PMF.bind_apply_toReal]
    refine Finset.sum_eq_zero fun H _ => mul_eq_zero_of_right _ ?_
    unfold saltedKeyWrapCcaIdealExp saltedKeyWrapCcaIdealLoop unsaltedKeyWrapTableAdversary
    simp [saltedKeyWrapCcaIdealLoop, run_bind, run_sample]
  rw [Game.coe_advantage, hideal, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _),
    Game.coe_succProbability, saltedKeyWrapCcaRealGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal]
  refine unsaltedKW_pair_loop_ge hk hS saltedKeyWrapCcaRealLoop fun H wk hne htag => ?_
  rw [saltedKeyWrapCcaRealLoop]
  simp only [unsaltedKeyWrapTableAdversary, run_bind, pure_bind, run_query, List.map_nil,
    List.not_mem_nil, ↓reduceIte, saltedKeyWrapCcaRealLoop, List.map_cons, List.mem_singleton,
    Function.leftInverse_invFun (unsaltedKWPairEmb hS).injective (unsaltedKWPairTable H)]
  simp only [saltedKeyWrap] at hne htag
  simp [hne, htag]

/-- **Unsalted Key-Wrap Fixed-Advice Break (`IND$-CPA`).** -/
public theorem advantage_unsaltedKeyWrap_indCpa_ge {K : Type} {kLen S : ℕ}
    [Fintype K] [Nonempty K] (hS : kLen * 2 ^ kLen ≤ S) :
    ((2 ^ kLen : ℝ) / (Fintype.card K : ℝ)) *
        (1 - (1 - 1 / (2 ^ kLen : ℝ)) ^ Fintype.card K) - 1 / (2 ^ kLen : ℝ) ≤
      (Game.advantage
        (saltedKeyWrapCpaRealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS))
        (saltedKeyWrapCpaIdealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS)) : ℝ) := by
  classical
  let d : DecidableEq (SaltedKeyWrapDomain Unit K kLen) := inferInstance
  let : Fintype (SaltedKeyWrapDomain Unit K kLen → BitString kLen) := Pi.instFintype
  let A := unsaltedKeyWrapCpaAdversary (K := K) (kLen := kLen) hS
  have hreal (H : SaltedKeyWrapDomain Unit K kLen → BitString kLen) :
      (Fintype.card K : ℝ)⁻¹ * ∑ wk : K,
          (if H ((), wk, .inr (H ((), wk, .inl (fun _ => false)))) =
              unsaltedKWSingleTable H (H ((), wk, .inl (fun _ => false))) then (1 : ℝ) else 0) =
        Pr[(saltedKeyWrapCpaRealExp 1 (A.online (A.preprocess H))).run fun x => pure (H x)] := by
    unfold saltedKeyWrapCpaRealExp saltedKeyWrapCcaRealExp
    simp only [A, run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Fintype.card_unique, Nat.cast_one,
      inv_one, one_mul, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun wk _ => ?_)
    rw [saltedKeyWrapCcaRealLoop]
    simp only [embedSaltedKeyWrapCpaOnline, unsaltedKeyWrapCpaAdversary, Option.bind_none,
      Option.bind_some, run_bind, pure_bind, run_pure, run_query, List.map_nil, List.not_mem_nil,
      ↓reduceIte, saltedKeyWrapCcaRealLoop, zeros_add_eq,
      Function.leftInverse_invFun (unsaltedKWSingleEmb hS).injective (unsaltedKWSingleTable H)]
    by_cases h : H ((), wk, .inr (H ((), wk, .inl (fun _ => false)))) =
        unsaltedKWSingleTable H (H ((), wk, .inl (fun _ => false))) <;>
      simp [h, ProbComp.eval_pure, PMF.pure_apply]
  have hideal : (Game.succProbability (saltedKeyWrapCpaIdealGame (Salt := Unit) 1 A) : ℝ) =
      1 / (2 ^ kLen : ℝ) := by
    have hcard : (Fintype.card (BitString kLen) : ℝ) = (2 ^ kLen : ℝ) := by simp [BitString]
    have hpos : (0 : ℝ) < (2 ^ kLen : ℝ) := by positivity
    rw [Game.coe_succProbability, saltedKeyWrapCpaIdealGame, airomGame_congr_decEq _ d,
      airomGame, Probability.PMF.bind_apply_toReal, Finset.sum_congr rfl fun H _ =>
        congrArg (_ * ·) (show Pr[(saltedKeyWrapCpaIdealExp 1 (A.online (A.preprocess H))).run
            fun x => pure (H x)] = 1 / (2 ^ kLen : ℝ) by
          unfold saltedKeyWrapCpaIdealExp saltedKeyWrapCcaIdealExp
          simp only [A, saltedKeyWrapCcaIdealLoop, embedSaltedKeyWrapCpaOnline,
            unsaltedKeyWrapCpaAdversary, Option.bind_none, Option.bind_some, run_bind, run_sample,
            run_pure, pure_bind, List.not_mem_nil, ↓reduceIte, ProbComp.probability_bind,
            ProbComp.eval_uniform, Probability.PMF.uniformOfFintype_apply_toReal,
            Fintype.card_unique, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
            PUnit.default_eq_unit, Finset.card_singleton, hcard, ProbComp.eval_pure, PMF.pure_apply,
            apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero, eq_comm (a := true),
            decide_eq_true_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Function.leftInverse_invFun
              (unsaltedKWSingleEmb hS).injective (unsaltedKWSingleTable H)]
          field_simp [hpos.ne']),
      ← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul]
  rw [Game.coe_advantage, hideal]
  refine (sub_le_sub_right ?_ _).trans (le_abs_self _)
  rw [Game.coe_succProbability, saltedKeyWrapCpaRealGame, airomGame_congr_decEq _ d, airomGame,
    Probability.PMF.bind_apply_toReal,
    Finset.sum_congr rfl fun H _ => congrArg (_ * ·) (hreal H).symm]
  exact unsaltedKW_avg_hit_ge (K := K) (kLen := kLen)
    (fun H wk => H ((), wk, .inr (H ((), wk, .inl (fun _ => false))))) (fun _ _ => false)

private theorem exp_log2_le_two {x : ℝ} (h : x ≤ 1) : Real.exp (Real.log 2 * x) ≤ 2 :=
  (Real.exp_le_exp.mpr ((mul_le_of_le_one_right (Real.log_nonneg one_le_two) h))).trans_eq
    (Real.exp_log two_pos)

/-- **Salted vs. Unsalted Key-Wrap Separation Witness.** On `K = BitString 3`, `kLen = 5`,
`S = 320`, `q = 2`, `T = 0`: unsalted (`Salt = Unit`) SIV key wrapping is broken (`>= 1 / 2`) in
`INT-CTXT`, `IND$-CPA` (`q = 1`), and `IND-CCA`, while `Salt = BitString 30` stays `< 1 / 4`. -/
public theorem salted_vs_unsalted_keyWrap_separation :
    (∃ (hS2 : 2 * 5 * 2 ^ 5 ≤ 320) (hS1 : 5 * 2 ^ 5 ≤ 320),
      (unsaltedKeyWrapTableAdversary (K := BitString 3) (kLen := 5) hS2).IsQueryBounded 0 ∧
      (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1).IsQueryBounded 0 ∧
      (1 / 2 : ℝ) ≤ (Game.succProbability (saltedKeyWrapIntCtxtGame (Salt := Unit) 2
        (unsaltedKeyWrapTableAdversary (K := BitString 3) (kLen := 5) hS2)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKeyWrapCpaRealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1))
        (saltedKeyWrapCpaIdealGame (Salt := Unit) 1
          (unsaltedKeyWrapCpaAdversary (K := BitString 3) (kLen := 5) hS1)) : ℝ) ∧
      (1 / 2 : ℝ) ≤ (Game.advantage
        (saltedKeyWrapCcaRealGame (Salt := Unit) 2
          (unsaltedKeyWrapTableAdversary (K := BitString 3) (kLen := 5) hS2))
        (saltedKeyWrapCcaIdealGame (Salt := Unit) 2
          (unsaltedKeyWrapTableAdversary (K := BitString 3) (kLen := 5) hS2)) : ℝ)) ∧
    (∀ {State : Type} (A : SaltedKeyWrapAdversary (BitString 30) (BitString 3) State 5 320),
      A.IsQueryBounded 0 →
      (Game.succProbability (saltedKeyWrapIntCtxtGame 2 A) : ℝ) < 1 / 4 ∧
      (Game.advantage (saltedKeyWrapCcaRealGame 2 A)
        (saltedKeyWrapCcaIdealGame 2 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : AIROMAdversary (SaltedKeyWrapDomain (BitString 30) (BitString 3) 5) (BitString 5) 320
        (BitString 30 × Option (State × Option (WrappedKey 5))) ((BitString 5 × State) ⊕ Bool)),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedKeyWrapCpaRealGame 2 A)
        (saltedKeyWrapCpaIdealGame 2 A) : ℝ) < 1 / 4) :=
  by
  have hSalt : Fintype.card (BitString 30) = 2 ^ 30 := BitString.card
  have hK : Fintype.card (BitString 3) = 8 := by norm_num [BitString.card]
  have h2pow : (2 : ℝ) ^ (-(8 : ℝ)) = 1 / 256 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  have h2_20 : (2 : ℝ) ^ 20 = 1024 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have h2_30 : (2 : ℝ) ^ 30 = 1024 ^ 3 := by
    rw [show (30 : ℕ) = 10 * 3 by norm_num, pow_mul, show (2 : ℝ) ^ 10 = 1024 by norm_num]
  have hterm : 2 * Real.log 2 * ((320 : ℝ) + 8) * (((2 + 1) * (0 + 2) : ℕ) : ℝ) /
      ((2 ^ 20 : ℕ) : ℝ) ≤ 2 * 1 * (320 + 8) * 6 / (2 ^ 20 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog2
      (by positivity : (0 : ℝ) ≤ 2 * ((320 : ℝ) + 8) * 6 / (2 ^ 20 : ℝ))
    cast_linarith
  have hcca_num : ((2 ^ 20 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
      (((2 + 1) * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ) +
      ((Nat.choose 2 2 : ℕ) : ℝ) / (2 ^ 5 : ℝ) +
      2 * 1 * (320 + 8) * 6 / (2 ^ 20 : ℝ) + 1 / 256 < 1 / 4 := by
    norm_num [Nat.cast_pow, h2_20, h2_30]
  refine ⟨?_, ?_, ?_⟩
  · have hS2 : 2 * 5 * 2 ^ 5 ≤ 320 := by norm_num
    have hS1 : 5 * 2 ^ 5 ≤ 320 := by norm_num
    refine ⟨hS2, hS1, unsaltedKeyWrapTableAdversary_isQueryBounded hS2,
      unsaltedKeyWrapCpaAdversary_isQueryBounded hS1,
      (by norm_num : (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8)).trans (by
        simpa [hK] using succProbability_unsaltedKeyWrap_intCtxt_ge
          (K := BitString 3) (kLen := 5) (by norm_num) hS2),
      (by norm_num :
        (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8) - 1 / 2 ^ 5).trans (by
          simpa [hK] using advantage_unsaltedKeyWrap_indCpa_ge (K := BitString 3) (kLen := 5) hS1),
      (by norm_num : (1 / 2 : ℝ) ≤ (2 ^ 5 / 8 : ℝ) * (1 - (1 - 1 / 2 ^ 5) ^ 8)).trans (by
        simpa [hK] using advantage_unsaltedKeyWrap_indCca_ge
          (K := BitString 3) (kLen := 5) (by norm_num) hS2)⟩
  · intro State A hA
    refine ⟨?_, ?_⟩
    · have hb := airom_saltedKeyWrap_intCtxt_le (q := 2) (T := 0) (P := 1312) (slack := 8)
        A hA (by norm_num)
      have hexp : Real.exp (Real.log 2 * ((320 : ℝ) + 8) * ((2 * (0 + 2) : ℕ) : ℝ) / 1312) ≤ 2 :=
        by simpa only [mul_div_assoc, mul_assoc] using exp_log2_le_two (by norm_num :
          ((320 : ℝ) + 8) * ((2 * (0 + 2) : ℕ) : ℝ) / 1312 ≤ 1)
      rw [hSalt, hK, h2pow] at hb
      have _ := mul_le_mul_of_nonneg_right hexp
        (by positivity : 0 ≤ ((1312 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
          ((2 * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ))
      have _ : 2 * (((1312 : ℕ) : ℝ) / (((2 ^ 30 : ℕ) : ℝ) * ((8 : ℕ) : ℝ)) +
          ((2 * 0 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ)) + 1 / 256 < 1 / 4 := by
        norm_num [Nat.cast_pow, h2_30]
      linarith
    · have hb := airom_saltedKeyWrap_indCca_le (q := 2) (T := 0) (P := 2 ^ 20) (slack := 8)
        A hA (by norm_num) (by norm_num)
      rw [hSalt, hK, h2pow] at hb
      linarith
  · intro State A hA
    have hb := airom_saltedKeyWrap_indCpa_le (q := 2) (T := 0) (P := 2 ^ 20) (slack := 8)
      A hA (by norm_num) (by norm_num)
    rw [hSalt, hK, h2pow] at hb
    have _ : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) / (2 ^ 5 : ℝ) := by positivity
    linarith

/-! ### Non-vacuity and Boundary Witnesses -/

private example :
    letI : DecidableEq (BitString 10) := inferInstance
    letI : DecidableEq (BitString 6) := inferInstance
    let O : BitFixingOracle (SaltedKeyWrapDomain (BitString 10) (BitString 6) 6) (BitString 6) 2 :=
      { fixed := ∅, card_le := Nat.zero_le 2, vals := fun _ _ => false }
    let B : SaltedKeyWrapOnline (BitString 10) (BitString 6) Unit 6 := fun _ =>
      ProbOracleComp.query ((fun _ => false), (fun _ => false), .inl (fun _ => false)) >>=
        fun _ => pure (.inr true)
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp 2) B) : ℝ) ≤ 1 / 8 ∧
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp 2) B)
      (bfromGame O (saltedKeyWrapCcaIdealExp 2) B) : ℝ) ≤ 1 / 4 :=
  ⟨(bfrom_saltedKeyWrap_intCtxt_le (P := 2) (q := 2) (T := 1) _ _
      (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)).trans
      (by norm_num [BitString.card]),
    (bfrom_saltedKeyWrap_indCca_le (P := 2) (q := 2) (T := 1) _ _
      (fun _ => (IsQueryBounded.query _).bind fun _ => .pure _ 0)).trans
      (by norm_num [BitString.card])⟩

private def witnessAdv1 : SaltedKeyWrapAdversary (BitString 16) (BitString 8) Unit 8 4 :=
  { preprocess := fun _ _ => false
    online := fun _ _ =>
      ProbOracleComp.query ((fun _ => false), (fun _ => false), .inl (fun _ => false)) >>=
        fun _ => pure (.inr true) }

private example :
    (Game.succProbability (saltedKeyWrapIntCtxtGame 1 witnessAdv1) : ℝ) < 1 / 2 ∧
    (Game.advantage (saltedKeyWrapCcaRealGame 1 witnessAdv1)
      (saltedKeyWrapCcaIdealGame 1 witnessAdv1) : ℝ) < 1 / 2 := by
  have hA : witnessAdv1.IsQueryBounded 1 :=
    AIROMAdversary.isQueryBounded_of_forall fun _ _ =>
      (IsQueryBounded.query _).bind fun _ => .pure _ 0
  have h2p : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans_eq (by norm_num)
  refine ⟨?_, ?_⟩
  · have hb := airom_saltedKeyWrap_intCtxt_le (q := 1) (T := 1) (P := 24) (slack := 4)
      witnessAdv1 hA (by norm_num)
    have hexp : Real.exp (Real.log 2 * ((4 : ℝ) + 4) * ((1 * (1 + 2) : ℕ) : ℝ) / 24) ≤ 2 := by
      simpa only [mul_div_assoc, mul_assoc] using exp_log2_le_two
        (by norm_num : ((4 : ℝ) + 4) * ((1 * (1 + 2) : ℕ) : ℝ) / 24 ≤ 1)
    simp only [BitString.card, h2p] at hb
    nlinarith [show (0 : ℝ) ≤ ((24 : ℕ) : ℝ) / (((2 ^ 16 : ℕ) : ℝ) * ((2 ^ 8 : ℕ) : ℝ)) +
        ((1 * 1 : ℕ) : ℝ) / ((2 ^ 8 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (2 ^ 8 : ℝ) by positivity,
      show 2 * (((24 : ℕ) : ℝ) / (((2 ^ 16 : ℕ) : ℝ) * ((2 ^ 8 : ℕ) : ℝ)) +
        ((1 * 1 : ℕ) : ℝ) / ((2 ^ 8 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (2 ^ 8 : ℝ)) + 1 / 16 < 1 / 2 by
        norm_num]
  · have hb := airom_saltedKeyWrap_indCca_le (q := 1) (T := 1) (P := 1024) (slack := 4)
      witnessAdv1 hA (by norm_num) (by norm_num)
    simp only [BitString.card, h2p] at hb
    have hmul := mul_le_mul_of_nonneg_left hlog2 (by positivity : (0 : ℝ) ≤ 2 * 8 * 6 / 1024)
    have hnum : ((1024 : ℕ) : ℝ) / (((2 ^ 16 : ℕ) : ℝ) * ((2 ^ 8 : ℕ) : ℝ)) +
        (((1 + 1) * 1 : ℕ) : ℝ) / ((2 ^ 8 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) / (2 ^ 8 : ℝ) +
        ((Nat.choose 1 2 : ℕ) : ℝ) / (2 ^ 8 : ℝ) + 2 * 1 * 8 * 6 / 1024 + 1 / 16 < 1 / 2 := by
      norm_num
    cast_linarith

private example :
    letI : DecidableEq (BitString 4) := inferInstance
    let O : BitFixingOracle (SaltedKeyWrapDomain (BitString 4) (BitString 4) 4) (BitString 4) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ _ => false }
    (Game.succProbability (bfromGame O (saltedKeyWrapIntCtxtExp (State := Unit) 0)
      (fun _ => pure (.inr false))) : ℝ) = 0 ∧
    (Game.advantage (bfromGame O (saltedKeyWrapCcaRealExp (State := Unit) 0)
        (fun _ => pure (.inr false)))
      (bfromGame O (saltedKeyWrapCcaIdealExp (State := Unit) 0)
        (fun _ => pure (.inr false))) : ℝ) = 0 :=
  ⟨le_antisymm ((bfrom_saltedKeyWrap_intCtxt_le _ _ fun _ => .pure _ 0).trans_eq (by simp))
      (NNReal.coe_nonneg _),
    le_antisymm ((bfrom_saltedKeyWrap_indCca_le _ _ fun _ => .pure _ 0).trans_eq (by simp))
      (NNReal.coe_nonneg _)⟩

private example (A : ∀ n, SaltedKeyWrapAdversary (BitString n) (BitString n) Unit n (2 ^ n))
    (hA : ∀ n, (A n).IsQueryBounded n) :
    Negligible (fun n => Game.succProbability (saltedKeyWrapIntCtxtGame n (A n))) ∧
    Negligible (fun n => Game.advantage (saltedKeyWrapCcaRealGame n (A n))
      (saltedKeyWrapCcaIdealGame n (A n))) :=
  ⟨negligible_airom_saltedKeyWrap_intCtxt .id .id (.of_forall fun _ => by simp)
      (.of_forall fun _ => by simp) (.of_forall fun _ => le_rfl) A (.of_forall hA),
    negligible_airom_saltedKeyWrap_indCca .id .id (.of_forall fun _ => by simp)
      (.of_forall fun _ => by simp) (.of_forall fun _ => le_rfl) A (.of_forall hA)⟩

end Cslib.Crypto.AIROM
