/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedChouOrlandiOT.Helpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both-Key Recovery Reduction for Salted Chou-Orlandi OT in `BF-ROM` and Pure ROM

Proves concrete `(P, T)`-`BF-ROM` and junk-free `S = 0` pure-ROM bounds on simultaneous both-key
recovery (`saltedCoOtBothKeysExp`) for salted Chou-Orlandi 1-out-of-2 OT, explicitly reducing
simultaneous queries to both sender keys `(q0, q1)` to the Square-DH challenge `(a * a) smul g` via
`coOtBothKeysToSqDH` (query budget `T`, extraction loss `T ^ 2`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.coOtBothKeysToSqDH`: black-box `T`-query Square-DH
  extractor from a both-key recovery adversary.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.saltedCoOtBothKeysSqDHGame`: exposed `BF-ROM` Square-DH
  target game for `coOtBothKeysToSqDH`.

## Main results

* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.isQueryBounded_coOtBothKeysToSqDH`: `T`-query bound.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.bfrom_saltedCoOtBothKeys_le`: `(P, T)`-`BF-ROM` bound
  `P / (|Salt| * q) + 1 / 2 ^ mLen + T ^ 2 * Pr[saltedCoOtBothKeysSqDHGame]`.
* `Cslib.Crypto.AIROM.SaltedChouOrlandiOT.rom_saltedCoOtBothKeys_le`: junk-free `S = 0` pure-ROM
  bound `1 / 2 ^ mLen + T ^ 2 * Pr[saltedCoOtBothKeysSqDHGame]` without `hg`, `P`, or `slack`.
-/

namespace Cslib.Crypto.AIROM.SaltedChouOrlandiOT

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal Probability

/-! ### Square-DH Extractor for Both-Key Recovery -/

section Extractor

variable {Salt G : Type} {q mLen P T : ℕ}

/-- Black-box `T`-query Square-DH extractor from a simultaneous both-key recovery adversary:
runs `B (s, A)` while logging queries via `coOtTrace`, picks uniform `(i, j) <- Fin T x Fin T`,
and returns `dh[i] - dh[j]` (defaulting to `0` at `T = 0` or out-of-range indices). -/
@[expose] public noncomputable def coOtBothKeysToSqDH [Zero G] [Sub G] (T : ℕ)
    (B : SaltedCoOtBothKeysOnline Salt G mLen) :
    Salt × G → ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) G :=
  fun (s, A) =>
    match T with
    | 0 => pure 0
    | t + 1 => do
      let (_, log) ← (ProbOracleComp.simulateState coOtTrace (B (s, A))).run []
      let i ← ProbOracleComp.sample ($ᵗ Fin (t + 1))
      let j ← ProbOracleComp.sample ($ᵗ Fin (t + 1))
      let dhs := log.map fun (_, tag) => tag.dhElem
      return dhs.getD i.val 0 - dhs.getD j.val 0

/-- `coOtBothKeysToSqDH T B` makes at most `T` random-oracle queries. -/
public theorem isQueryBounded_coOtBothKeysToSqDH [Zero G] [Sub G]
    {B : SaltedCoOtBothKeysOnline Salt G mLen} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : Salt × G) :
    (coOtBothKeysToSqDH T B c).IsQueryBounded T := by
  rcases c with ⟨s, A⟩
  cases T with
  | zero => exact .pure 0 0
  | succ t =>
    unfold coOtBothKeysToSqDH
    have h1 := (simulateState_isQueryBounded coOtTrace isQueryBounded_coOtTrace (hB (s, A))
      []).mono (m := t + 1) (by omega)
    refine (h1.bind (m := 0) fun (_, _) =>
      ((IsQueryBounded.sample _).bind (m := 0) fun _ =>
        ((IsQueryBounded.sample _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
      ).mono (by omega)).mono (by omega)

/-- Exposed `BF-ROM` Square-DH target game for `coOtBothKeysToSqDH`. -/
@[expose] public noncomputable def saltedCoOtBothKeysSqDHGame (q : ℕ) [NeZero q]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Zero G] [Sub G] [SMul (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (T : ℕ)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtBothKeysOnline Salt G mLen) : Game :=
  bfromGame O (saltedCoOtSqDHExperiment q g) (coOtBothKeysToSqDH T B)

end Extractor

/-! ### Cylinder-Based Reduction and Concrete `BF-ROM` / Pure-ROM Bounds -/

section Bounds

variable {Salt G : Type} {q mLen P T : ℕ}

private def coOtBothKeysHitLoop [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (s : Salt) (a : ZMod q) (B : SaltedCoOtBothKeysOnline Salt G mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool := do
  let A := saltedCoOtSenderMsg g a
  let (out, log) ← (ProbOracleComp.simulateState coOtTrace (B (s, A))).run []
  return decide (saltedCoOtKey0Input s a A out.recvMsg ∈ log ∧
    saltedCoOtKey1Input s a A out.recvMsg ∈ log)

private theorem cylinderAcc_single_key_le [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    {J : Finset (SaltedCoOtDomain Salt G)} (hJI : Disjoint J O.fixed)
    (z : SaltedCoOtDomain Salt G → BitString mLen)
    {x : SaltedCoOtDomain Salt G} (hxF : x ∉ O.fixed) (hxJ : x ∉ J)
    (target : BitString mLen) :
    cylinderAcc O.toPMF J z
      (ProbOracleComp.query x >>= fun k => pure (decide (target = k))) ≤
      ((1 : ℝ) / (2 : ℝ) ^ mLen) * Pr[O.toPMF, {H | ∀ u ∈ J, H u = z u}] := by
  change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr x) >>= _) ≤ _
  rw [cylinderAcc_split_coord O.toPMF z hxJ, Finset.sum_eq_single target]
  · simp only [decide_true, cylinderAcc_pure_true,
      O.toPMF_cylinder_toReal (Finset.disjoint_insert_left.mpr ⟨hxF, hJI⟩),
      O.toPMF_cylinder_toReal hJI, Finset.card_insert_of_notMem hxJ, BitString.card,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ mLen := by positivity
    exact le_of_eq (by field_simp [hpos.ne'])
  · intro r _ hne
    have hne' : target ≠ r := hne.symm
    simp only [hne', decide_false, cylinderAcc_pure_false]
  · intro h
    exact absurd (Finset.mem_univ target) h

private theorem cylinderAcc_and_le_single [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (J : Finset (SaltedCoOtDomain Salt G)) (z : SaltedCoOtDomain Salt G → BitString mLen)
    (q0 q1 : SaltedCoOtDomain Salt G) (k0 k1 : BitString mLen) (pickSecond : Bool) :
    cylinderAcc O.toPMF J z (ProbOracleComp.query q0 >>= fun r0 =>
      ProbOracleComp.query q1 >>= fun r1 => pure (decide (k0 = r0 ∧ k1 = r1))) ≤
      cylinderAcc O.toPMF J z (ProbOracleComp.query (if pickSecond then q1 else q0) >>= fun r =>
        pure (decide ((if pickSecond then k1 else k0) = r))) := by
  refine Finset.sum_le_sum fun H _ => ?_
  by_cases hJ : ∀ u ∈ J, H u = z u
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    simp only [run_bind, run_query, pure_bind, run_pure, ProbComp.eval_pure, PMF.pure_apply]
    cases pickSecond with
    | false =>
      by_cases h0 : k0 = H q0
      · by_cases h1 : k1 = H q1
        · simp [h0, h1]
        · simp [h0, h1]
      · simp [h0]
    | true =>
      by_cases h1 : k1 = H q1
      · by_cases h0 : k0 = H q0
        · simp [h0, h1]
        · simp [h0, h1]
      · simp [h1]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

private def coOtBothKeysLeaf [Sub G] [SMul (ZMod q) G] (g : G) (s : Salt) (a : ZMod q)
    (out : SaltedCoOtBothKeysOut G mLen) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  let A := saltedCoOtSenderMsg g a
  ProbOracleComp.query (saltedCoOtKey0Input s a A out.recvMsg) >>= fun k0 =>
    ProbOracleComp.query (saltedCoOtKey1Input s a A out.recvMsg) >>= fun k1 =>
      pure (decide (out.key0 = k0 ∧ out.key1 = k1))

private def coOtBothKeysHitLeaf [DecidableEq Salt] [Sub G] [SMul (ZMod q) G] [DecidableEq G]
    (g : G) (s : Salt) (a : ZMod q) (out : SaltedCoOtBothKeysOut G mLen)
    (log : List (SaltedCoOtDomain Salt G)) :
    ProbOracleComp (fun _ : SaltedCoOtDomain Salt G => BitString mLen) Bool :=
  pure (decide (saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out.recvMsg ∈ log ∧
    saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out.recvMsg ∈ log))

private theorem cylinderAcc_bothKeys_leaf_le [Fintype Salt] [DecidableEq Salt] [Fintype G]
    [DecidableEq G] [Sub G] [SMul (ZMod q) G]
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    {J : Finset (SaltedCoOtDomain Salt G)} (hJI : Disjoint J O.fixed)
    (z : SaltedCoOtDomain Salt G → BitString mLen) (log : List (SaltedCoOtDomain Salt G))
    (hlog : ∀ x, x ∉ O.fixed → (x ∈ log ↔ x ∈ J)) (s : Salt) (a : ZMod q) (g : G)
    (hgood : ¬ ∃ t : SaltedCoOtTag G, (s, t) ∈ O.fixed ∧ t.senderMsg = a • g)
    (out : SaltedCoOtBothKeysOut G mLen) :
    cylinderAcc O.toPMF J z (coOtBothKeysLeaf g s a out) ≤
      ((1 : ℝ) / (2 : ℝ) ^ mLen) * Pr[O.toPMF, {H | ∀ u ∈ J, H u = z u}] +
        cylinderAcc O.toPMF J z (coOtBothKeysHitLeaf g s a out log) := by
  let q0 := saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out.recvMsg
  let q1 := saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out.recvMsg
  have hq0F : q0 ∉ O.fixed := fun h => hgood ⟨⟨_, out.recvMsg, a • out.recvMsg⟩, h, rfl⟩
  have hq1F : q1 ∉ O.fixed := fun h => hgood ⟨⟨_, out.recvMsg, a • (out.recvMsg - _)⟩, h, rfl⟩
  have hnn := cylinderAcc_nonneg O.toPMF J z (coOtBothKeysHitLeaf g s a out log)
  by_cases h01 : q0 ∈ J ∧ q1 ∈ J
  · have hmem : q0 ∈ log ∧ q1 ∈ log := ⟨(hlog _ hq0F).mpr h01.1, (hlog _ hq1F).mpr h01.2⟩
    rw [coOtBothKeysHitLeaf, decide_eq_true hmem, cylinderAcc_pure_true]
    exact (zero_add _).symm.trans_le (add_le_add (by positivity) (cylinderAcc_le_cylinder _ _ _ _))
  · rcases not_and_or.mp h01 with h0 | h1
    · exact ((cylinderAcc_and_le_single O J z q0 q1 out.key0 out.key1 false).trans
        (cylinderAcc_single_key_le O hJI z hq0F h0 out.key0)).trans (le_add_of_nonneg_right hnn)
    · exact ((cylinderAcc_and_le_single O J z q0 q1 out.key0 out.key1 true).trans
        (cylinderAcc_single_key_le O hJI z hq1F h1 out.key1)).trans (le_add_of_nonneg_right hnn)

private theorem bothKeys_hit_term_ennreal_le [AddCommGroup G] [Module (ZMod q) G]
    [DecidableEq G] {t : ℕ} (g : G) (s : Salt) (a : ZMod q)
    (out : SaltedCoOtBothKeysOut G mLen) (log : List (SaltedCoOtDomain Salt G))
    (hlen : log.length ≤ t + 1)
    (hhit : saltedCoOtKey0Input s a (saltedCoOtSenderMsg g a) out.recvMsg ∈ log ∧
      saltedCoOtKey1Input s a (saltedCoOtSenderMsg g a) out.recvMsg ∈ log) :
    (1 : ℝ≥0∞) ≤ ((t + 1 : ℕ) : ℝ≥0∞) ^ 2 *
      ((PMF.uniformOfFintype (Fin (t + 1))).bind fun i =>
        (PMF.uniformOfFintype (Fin (t + 1))).bind fun j =>
          PMF.pure (decide ((log.map fun (_, tag) => tag.dhElem).getD i.val 0 -
            (log.map fun (_, tag) => tag.dhElem).getD j.val 0 = (a * a) • g))) true := by
  obtain ⟨⟨i, hi, hgi⟩, ⟨j, hj, hgj⟩⟩ := And.imp List.getElem_of_mem List.getElem_of_mem hhit
  have hne : ((t + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero t)
  refine (ENNReal.mul_inv_cancel (pow_ne_zero 2 hne) (ENNReal.pow_ne_top (by simp))).symm.trans_le
    (mul_le_mul_right ?_ _)
  rw [PMF.bind_apply]
  refine le_trans ?_ (le_tsum _ (⟨i, hi.trans_le hlen⟩ : Fin (t + 1)))
  rw [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin]
  refine le_trans ?_ (mul_le_mul_right (le_tsum _ (⟨j, hj.trans_le hlen⟩ : Fin (t + 1))) _)
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.map_some,
    Option.getD_some, hgi, hgj, saltedCoOtKey0Input, saltedCoOtKey1Input, saltedCoOtSenderMsg,
    saltedCoOt_dhElem_sub, decide_true, PMF.pure_apply_self, mul_one, sq,
    ENNReal.mul_inv (Or.inl hne) (Or.inl (by simp)), le_rfl]

private theorem bothKeys_hit_le_sqDH [AddCommGroup G] [Module (ZMod q) G] [DecidableEq Salt]
    [DecidableEq G] (g : G) (s : Salt) (a : ZMod q)
    (H : SaltedCoOtDomain Salt G → BitString mLen)
    {B : SaltedCoOtBothKeysOnline Salt G mLen} (hB : ∀ c, (B c).IsQueryBounded T) :
    Pr[(coOtBothKeysHitLoop g s a B).run fun x => pure (H x)] ≤
      (T : ℝ) ^ 2 *
        Pr[(coOtBothKeysToSqDH T B (s, a • g) >>= fun out =>
          pure (decide (out = (a * a) • g))).run fun x => pure (H x)] := by
  let A := saltedCoOtSenderMsg g a
  let μ := ProbComp.eval
    (((ProbOracleComp.simulateState coOtTrace (B (s, A))).run []).run fun x => pure (H x))
  have henn : ProbComp.eval ((coOtBothKeysHitLoop g s a B).run fun x => pure (H x)) true ≤
      ((T : ℝ≥0∞) ^ 2) * ProbComp.eval ((coOtBothKeysToSqDH T B (s, a • g) >>= fun out =>
        pure (decide (out = (a * a) • g))).run fun x => pure (H x)) true := by
    cases T with
    | zero =>
      rw [coOtBothKeysHitLoop, run_bind, ProbComp.eval_bind, PMF.bind_apply]
      refine (le_of_eq (tsum_eq_zero_iff.mpr fun ⟨out, log⟩ => ?_)).trans zero_le
      by_cases hmem : (out, log) ∈ μ.support
      · simp only [List.eq_nil_of_length_eq_zero
            (Nat.le_zero.mp (support_len_coOtTrace_le H (hB (s, A)) out log hmem)),
          List.not_mem_nil, and_self, decide_false, run_pure, ProbComp.eval_pure, PMF.pure_apply,
          Bool.true_eq_false, ↓reduceIte, mul_zero]
      · rw [(μ.apply_eq_zero_iff _).mpr hmem, zero_mul]
    | succ t =>
      simp only [coOtBothKeysHitLoop, coOtBothKeysToSqDH, bind_assoc, run_bind, run_sample,
        run_pure, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind,
        PMF.bind_apply]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun ⟨out, log⟩ => ?_
      rw [← mul_assoc, mul_comm (((t + 1 : ℕ) : ℝ≥0∞) ^ 2), mul_assoc]
      by_cases hmem : (out, log) ∈ μ.support
      · refine mul_le_mul_right ?_ _
        by_cases hhit : saltedCoOtKey0Input s a A out.recvMsg ∈ log ∧
            saltedCoOtKey1Input s a A out.recvMsg ∈ log
        · rw [decide_eq_true hhit, PMF.pure_apply_self]
          simpa only [PMF.bind_apply] using bothKeys_hit_term_ennreal_le g s a out log
            (support_len_coOtTrace_le H (hB (s, A)) out log hmem) hhit
        · simp [A, hhit]
      · change μ (out, log) * _ ≤ μ (out, log) * _
        rw [(μ.apply_eq_zero_iff _).mpr hmem, zero_mul, zero_mul]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top T))
      (PMF.apply_ne_top _ _)) henn

private theorem bothKeys_good_slice_le [Fintype Salt] [DecidableEq Salt] [AddCommGroup G]
    [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtBothKeysOnline Salt G mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    (s : Salt) (a : ZMod q)
    (hgood : ¬ ∃ t : SaltedCoOtTag G, (s, t) ∈ O.fixed ∧ t.senderMsg = a • g) :
    Pr[evalAgainstOracle O.toPMF (saltedCoOtBothKeysLoop g s a B)] ≤
      (1 : ℝ) / (2 : ℝ) ^ mLen +
        (T : ℝ) ^ 2 * Pr[evalAgainstOracle O.toPMF
          (coOtBothKeysToSqDH T B (s, a • g) >>= fun out =>
            pure (decide (out = (a * a) • g)))] := by
  have hind := cylinderAcc_coOtTrace_abs_sub_le O ((1 : ℝ) / (2 : ℝ) ^ mLen)
    (coOtBothKeysLeaf g s a) (fun _ _ => pure false) (coOtBothKeysHitLeaf g s a)
    (fun J z log hJI hlog out => by
      rw [cylinderAcc_pure_false, sub_zero, abs_of_nonneg (cylinderAcc_nonneg _ _ _ _)]
      exact cylinderAcc_bothKeys_leaf_le O hJI z log hlog s a g hgood out)
    (B (s, saltedCoOtSenderMsg g a)) ∅ (fun _ => 0) [] (Finset.disjoint_empty_left _) (by simp)
  have hzero : Pr[evalAgainstOracle O.toPMF
      ((ProbOracleComp.simulateState coOtTrace (B (s, saltedCoOtSenderMsg g a))).run [] >>=
        fun (_, _) => pure false)] = 0 := by simp [evalAgainstOracle]
  rw [cylinderAcc_empty, cylinderAcc_empty, cylinderAcc_empty, hzero, sub_zero,
    abs_of_nonneg ENNReal.toReal_nonneg, O.toPMF_cylinder_toReal (Finset.disjoint_empty_left _),
    Finset.card_empty, pow_zero, div_one, mul_one] at hind
  refine hind.trans (add_le_add le_rfl ?_)
  change Pr[evalAgainstOracle O.toPMF (coOtBothKeysHitLoop g s a B)] ≤ _
  simp only [evalAgainstOracle, Probability.PMF.bind_apply_toReal, Finset.mul_sum]
  exact Finset.sum_le_sum fun H _ =>
    by nlinarith [bothKeys_hit_le_sqDH g s a H hB, ENNReal.toReal_nonneg (a := O.toPMF H)]

private theorem bfrom_saltedCoOtBothKeys_core [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtBothKeysOnline Salt G mLen) (hB : ∀ c, (B c).IsQueryBounded T)
    {badCard : ℕ}
    (hbad : open scoped Classical in
      (Finset.univ.filter fun p : Salt × ZMod q =>
        ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g).card ≤ badCard) :
    (Game.succProbability (bfromGame O (saltedCoOtBothKeysExp q g) B) : ℝ) ≤
      (badCard : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (1 : ℝ) / (2 : ℝ) ^ mLen +
        (T : ℝ) ^ 2 * (Game.succProbability (saltedCoOtBothKeysSqDHGame q g T O B) : ℝ) := by
  classical
  have hden_pos : (0 : ℝ) < (Fintype.card Salt : ℝ) * (q : ℝ) :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos q))
  let isBad : Salt × ZMod q → Prop := fun p =>
    ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O.fixed ∧ t.senderMsg = p.2 • g
  have hsum : ∑ p : Salt × ZMod q,
        Pr[evalAgainstOracle O.toPMF (saltedCoOtBothKeysLoop g p.1 p.2 B)] ≤
      ∑ p : Salt × ZMod q, ((if isBad p then (1 : ℝ) else 0) + (1 : ℝ) / (2 : ℝ) ^ mLen +
        (T : ℝ) ^ 2 * Pr[evalAgainstOracle O.toPMF (coOtBothKeysToSqDH T B (p.1, p.2 • g) >>=
          fun out => pure (decide (out = (p.2 * p.2) • g)))]) :=
    Finset.sum_le_sum fun p _ => by
      by_cases hp : isBad p
      · rw [ite_eq_left hp]
        have h1 := Probability.PMF.toReal_apply_le_one
          (evalAgainstOracle O.toPMF (saltedCoOtBothKeysLoop g p.1 p.2 B)) true
        have hpos : (0 : ℝ) ≤ (1 : ℝ) / (2 : ℝ) ^ mLen + (T : ℝ) ^ 2 *
            Pr[evalAgainstOracle O.toPMF (coOtBothKeysToSqDH T B (p.1, p.2 • g) >>= fun out =>
              pure (decide (out = (p.2 * p.2) • g)))] := by positivity
        linarith
      · rw [ite_eq_right hp, zero_add]
        exact bothKeys_good_slice_le g O B hB p.1 p.2 hp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card q, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  rw [Game.coe_succProbability, Game.coe_succProbability, saltedCoOtBothKeysSqDHGame, bfromGame,
    bfromGame, saltedCoOtBothKeysExp, saltedCoOtSqDHExperiment,
    evalAgainstOracle_sample_salt_scalar, evalAgainstOracle_sample_salt_scalar]
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hden_pos.le)
  have ht1 : ((Fintype.card Salt : ℝ) * (q : ℝ))⁻¹ * ((Finset.univ.filter isBad).card : ℝ) ≤
      (badCard : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbad) (inv_nonneg.mpr hden_pos.le)
  rw [mul_add, mul_add, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀ hden_pos.ne', one_mul] at hmul
  linarith

/-- **Concrete `(P, T)`-`BF-ROM` Both-Key Recovery Reduction.** Under injective `k |-> k smul g`,
every `T`-query corrupt receiver against any `P`-bit-fixing oracle succeeds in recovering both
Chou-Orlandi OT keys simultaneously with probability at most
`P / (|Salt| * q) + 1 / 2 ^ mLen + T ^ 2 * Pr[saltedCoOtBothKeysSqDHGame]`. -/
public theorem bfrom_saltedCoOtBothKeys_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (hg : Function.Injective fun k : ZMod q => k • g)
    (O : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) P)
    (B : SaltedCoOtBothKeysOnline Salt G mLen) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedCoOtBothKeysExp q g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (1 : ℝ) / (2 : ℝ) ^ mLen +
        (T : ℝ) ^ 2 * (Game.succProbability (saltedCoOtBothKeysSqDHGame q g T O B) : ℝ) :=
  bfrom_saltedCoOtBothKeys_core g O B hB (by convert card_saltedCoOt_fixed_le g hg O)

/-- **Junk-Free `S = 0` Pure-ROM Both-Key Recovery Reduction.** With zero offline advice (`S = 0`),
no presampling budget `P`, failure slack `slack`, or injectivity assumption on `k |-> k smul g` is
needed. -/
public theorem rom_saltedCoOtBothKeys_le [NeZero q] [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [AddCommGroup G] [Module (ZMod q) G] [Fintype G] [DecidableEq G]
    (g : G) (A : SaltedCoOtBothKeysAdversary Salt G mLen 0) (hA : A.IsQueryBounded T) :
    (Game.succProbability (saltedCoOtBothKeysGame q g A) : ℝ) ≤
      (1 : ℝ) / (2 : ℝ) ^ mLen +
        (T : ℝ) ^ 2 * (Game.succProbability
          (saltedCoOtBothKeysSqDHGame q g T
            (⟨∅, Nat.zero_le 0, fun _ => 0⟩ :
              BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) 0)
            (A.online fun _ => false)) : ℝ) := by
  let O0 : BitFixingOracle (SaltedCoOtDomain Salt G) (BitString mLen) 0 :=
    ⟨∅, Nat.zero_le 0, fun _ => 0⟩
  have hbad0 : open scoped Classical in
      (Finset.univ.filter fun p : Salt × ZMod q =>
        ∃ t : SaltedCoOtTag G, (p.1, t) ∈ O0.fixed ∧ t.senderMsg = p.2 • g).card ≤ 0 := by
    simp only [O0, Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, le_rfl]
  have hcore := bfrom_saltedCoOtBothKeys_core g O0 (A.online fun _ => false)
    (hA.online_bounded fun _ => false) hbad0
  rw [saltedCoOtBothKeysGame,
    airomGame_zero_advice_eq_bfromGame (P := 0) (saltedCoOtBothKeysExp q g) A (fun _ => 0)
      (fun _ => false)]
  simpa only [Nat.cast_zero, zero_div, zero_add] using hcore

end Bounds

end Cslib.Crypto.AIROM.SaltedChouOrlandiOT
