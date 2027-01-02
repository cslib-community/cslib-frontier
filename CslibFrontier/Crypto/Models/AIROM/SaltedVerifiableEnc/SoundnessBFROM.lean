/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessSlice
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Concrete `BF-ROM` Unconditional Soundness and Extractability Bounds

This module proves unconditional concrete `(P, T)`-`BF-ROM` bounds for the salted verifiable
encryption scheme defined in `CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Defs`,
assuming the generator `g` has order `q` (`hg : Function.Injective (fun k : ZMod q => k * g)`)
when `0 < P`:

* **Decryption extractability (`bfrom_saltedVEncSound_le`)**: for every `P`-bit-fixing oracle `O`
  and every `T`-query adversary `B`, the probability of outputting a verifying `(ct, proof)` whose
  checked trustee decryption `saltedVEncDecrypt` fails to recover a discrete logarithm of `stmt` is
  at most `P / (|Salt| * q) + (T + 1) / 2 ^ kappa`. This holds unconditionally for every `q >= 1`
  and every `kappa : Nat` (no primality or computational assumption required).
* **False-statement soundness (`bfrom_saltedVEncFalseStmt_le`)**: when `q` is prime, the joint
  Schnorr and cut-and-choose check pins the full challenge `(cS, ch)` to at most one value per
  commitment on any false statement `not exists w, w * g = stmt`, sharpening the online term to
  `(T + 1) / (q * 2 ^ kappa)`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncSound_le`: unconditional `(P, T)`-`BF-ROM`
  decryption-extractability bound `P / (|Salt| * q) + (T + 1) / 2 ^ kappa`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.bfrom_saltedVEncFalseStmt_le`: unconditional
  `(P, T)`-`BF-ROM` false-statement soundness bound `P / (|Salt| * q) + (T + 1) / (q * 2 ^ kappa)`.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Exact Tail Bridges and Challenge Cardinality Bounds -/

section Bridges

variable {Salt G Lbl : Type} {q κ : ℕ} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

private def soundExpTail (g : G) (a : Salt) (skT : ZMod q) (out : VEncSoundOutput G Lbl q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let pkT := skT • g
  let ct := out.ct
  let left := ct.left
  let right := ct.right
  let prf := out.proof
  let resp := prf.resp
  let com : VEncCommit G q κ := ⟨prf.schnorrCom, prf.shareImg, ct⟩
  let chal ← ProbOracleComp.query (a, VEncTag.proof pkT out.lbl out.stmt com)
  let m0 ← OracleComp.pi fun i : Fin κ =>
    ProbOracleComp.query (a, VEncTag.enc pkT (left i).eph (skT • (left i).eph) out.lbl i false)
  let m1 ← OracleComp.pi fun i : Fin κ =>
    ProbOracleComp.query (a, VEncTag.enc pkT (right i).eph (skT • (right i).eph) out.lbl i true)
  let verified :=
    decide (resp.schnorrResp • g = com.schnorrCom + chal.1 • out.stmt) &&
      (List.finRange κ).all fun i =>
        let b := chal.2 i
        let target := if b then out.stmt - com.shareImg i else com.shareImg i
        let br := if b then right i else left i
        let mask := if b then (m1 i).1 else (m0 i).1
        decide (resp.openShare i • g = target ∧
          resp.openRand i • g = br.eph ∧
          br.body = resp.openShare i + mask)
  let decNone := (List.finRange κ).all fun i =>
    let w' := ((left i).body - (m0 i).1) + ((right i).body - (m1 i).1)
    decide (w' • g ≠ out.stmt)
  pure (verified && decNone)

private noncomputable def falseStmtExpTail (g : G) (a : Salt) (skT : ZMod q)
    (out : VEncSoundOutput G Lbl q κ) :
    ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool := do
  let pkT := skT • g
  let ct := out.ct
  let left := ct.left
  let right := ct.right
  let prf := out.proof
  let resp := prf.resp
  let com : VEncCommit G q κ := ⟨prf.schnorrCom, prf.shareImg, ct⟩
  let chal ← ProbOracleComp.query (a, VEncTag.proof pkT out.lbl out.stmt com)
  let masks ← OracleComp.pi fun i : Fin κ =>
    let b := chal.2 i
    let br := if b then right i else left i
    ProbOracleComp.query (a, VEncTag.enc pkT br.eph (resp.openRand i • pkT) out.lbl i b)
  let verified :=
    decide (resp.schnorrResp • g = com.schnorrCom + chal.1 • out.stmt) &&
      (List.finRange κ).all fun i =>
        let b := chal.2 i
        let target := if b then out.stmt - com.shareImg i else com.shareImg i
        let br := if b then right i else left i
        decide (resp.openShare i • g = target ∧
          resp.openRand i • g = br.eph ∧
          br.body = resp.openShare i + (masks i).1)
  let falseStmt := @decide (¬ ∃ w : ZMod q, w • g = out.stmt) (Classical.propDecidable _)
  pure (verified && falseStmt)

private theorem run_soundExp_tail_eq (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (skT : ZMod q) (out : VEncSoundOutput G Lbl q κ) :
    (soundExpTail g a skT out).run (fun d => pure (H d)) =
    pure (saltedVEncVerify g H a (skT • g) out.lbl out.stmt out.ct out.proof &&
      (saltedVEncDecrypt g H a skT out.lbl out.stmt out.ct).isNone) := by
  let prf := out.proof
  simp only [soundExpTail, run_bind, run_query, run_pi_query, run_pure, pure_bind]
  refine congrArg pure (congrArg₂ (· && ·) ?_ ?_)
  · simp only [saltedVEncVerify, saltedVEncVerifyWith]
    refine congrArg (_ && ·) (Bool.eq_iff_iff.mpr ?_)
    simp only [List.all_eq_true, decide_eq_true_eq]
    refine forall_congr' fun i => imp_congr_right fun _ => ?_
    have hdh (r : ZMod q) (eph : G) (hr : r • g = eph) : r • (skT • g) = skT • eph := by
      rw [← hr, ← mul_smul, mul_comm, mul_smul]
    cases (H (a, .proof (skT • g) out.lbl out.stmt
        ⟨prf.schnorrCom, prf.shareImg, out.ct⟩)).2 i <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rwa [hdh _ _ h2]⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rwa [← hdh _ _ h2]⟩⟩
  · rw [Bool.eq_iff_iff, List.all_eq_true, saltedVEncDecrypt, Option.isNone_iff_eq_none,
      List.findSome?_eq_none_iff]
    refine ⟨fun h i hi => ite_eq_right (of_decide_eq_true (h i hi)), fun h i hi => ?_⟩
    have hnone := h i hi
    dsimp only at hnone
    by_cases heq : saltedVEncDecryptSlot g H a skT out.lbl out.ct i • g = out.stmt
    · simp [heq] at hnone
    · exact decide_eq_true heq

private theorem run_falseStmtExp_tail_eq (g : G) (H : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (a : Salt) (skT : ZMod q) (out : VEncSoundOutput G Lbl q κ) :
    (falseStmtExpTail g a skT out).run (fun d => pure (H d)) =
    pure (saltedVEncVerify g H a (skT • g) out.lbl out.stmt out.ct out.proof &&
      @decide (¬ ∃ w : ZMod q, w • g = out.stmt) (Classical.propDecidable _)) := by
  simp only [falseStmtExpTail, run_bind, run_query, run_pi_query, run_pure, pure_bind,
    saltedVEncVerify, saltedVEncVerifyWith]

private theorem card_badChal_sound_le [NeZero q] (g : G)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (skT : ZMod q)
    (key : ProofKey G Lbl q κ) :
    let hit (chal : VEncRange q κ) : Prop :=
      let com := key.com
      (saltedVEncDecrypt g H0 a skT key.lbl key.stmt com.ct).isNone = true ∧
        ∃ resp : VEncResp q κ,
          saltedVEncVerifyWith g H0 a (skT • g) key.lbl key.stmt com chal resp = true
    open scoped Classical in
    ((Finset.univ.filter fun chal : VEncRange q κ => hit chal).card : ℝ) ≤ (q : ℝ) := by
  classical
  intro hit
  by_cases hne : (Finset.univ.filter fun chal : VEncRange q κ => hit chal).Nonempty
  · obtain ⟨c0, hc0⟩ := hne
    obtain ⟨hnone, resp0, hv0⟩ := (Finset.mem_filter.mp hc0).2
    have hsub : (Finset.univ.filter fun chal : VEncRange q κ => hit chal) ⊆
        Finset.univ.image fun cS : ZMod q => (cS, c0.2) := by
      intro c hc
      obtain ⟨-, resp, hv⟩ := (Finset.mem_filter.mp hc).2
      have hch : c.2 = c0.2 := by
        by_contra hdiff
        have hsome := saltedVEncSigma_extract_eq_decrypt g H0 a skT key.lbl hv hv0 hdiff
        rw [Option.isNone_iff_eq_none] at hnone
        simp [hnone] at hsome
      exact Finset.mem_image.mpr ⟨c.1, Finset.mem_univ _, Prod.ext rfl hch.symm⟩
    have hcard_le : (Finset.univ.filter fun chal : VEncRange q κ => hit chal).card ≤ q := by
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      simp [ZMod.card]
    exact_mod_cast hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

private theorem card_badChal_falseStmt_le [Fact q.Prime] (g : G)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ) (a : Salt) (pkT : G)
    (key : ProofKey G Lbl q κ) :
    let hit (chal : VEncRange q κ) : Prop :=
      (¬ ∃ w : ZMod q, w • g = key.stmt) ∧
        ∃ resp : VEncResp q κ,
          saltedVEncVerifyWith g H0 a pkT key.lbl key.stmt key.com chal resp = true
    open scoped Classical in
    ((Finset.univ.filter fun chal : VEncRange q κ => hit chal).card : ℝ) ≤ 1 := by
  classical
  intro hit
  have hle : (Finset.univ.filter fun chal : VEncRange q κ => hit chal).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun c1 hc1 c2 hc2 => ?_
    obtain ⟨hfalse, resp1, hv1⟩ := (Finset.mem_filter.mp hc1).2
    obtain ⟨-, resp2, hv2⟩ := (Finset.mem_filter.mp hc2).2
    by_contra hdiff
    have hex := saltedVEncSigma_specialSoundness g H0 a pkT key.lbl key.stmt key.com c1 resp1 c2
      resp2 hdiff hv1 hv2
    exact hfalse ⟨_, hex⟩
  exact_mod_cast hle

private theorem bfrom_sound_generic_le [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype G] [Fintype Lbl] [DecidableEq Lbl] [NeZero q] {P T : ℕ} (g : G)
    (hg : 0 < P → Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    {B : VEncSoundOnline Salt G Lbl q κ} (hB : ∀ c, (B c).IsQueryBounded T)
    (cond : (VEncDomain Salt G Lbl q κ → VEncRange q κ) → Salt → ZMod q →
      ProofKey G Lbl q κ → Bool)
    (hcond_ext : ∀ H0 f a skT key,
      cond (Function.extend (proofEmb a (skT • g)) f H0) a skT key = cond H0 a skT key)
    (tail : Salt → ZMod q → VEncSoundOutput G Lbl q κ →
      ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) Bool)
    (htail : ∀ H a skT out,
      (tail a skT out).run (fun d => pure (H d)) =
        let prf := out.proof
        pure (saltedVEncVerify g H a (skT • g) out.lbl out.stmt out.ct prf &&
          cond H a skT ⟨out.lbl, out.stmt, ⟨prf.schnorrCom, prf.shareImg, out.ct⟩⟩))
    {M : ℝ} (hM : 0 ≤ M)
    (hcard : ∀ H0 a skT key, open scoped Classical in
      ((Finset.univ.filter fun chal : VEncRange q κ =>
        cond H0 a skT key = true ∧ ∃ resp : VEncResp q κ,
          saltedVEncVerifyWith g H0 a (skT • g) key.lbl key.stmt key.com chal resp = true).card :
        ℝ) ≤ M) :
    (Game.succProbability (evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
      let out ← B ⟨a, skT • g⟩
      tail a skT out)) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        (((T + 1 : ℕ) : ℝ) * M) / ((q : ℝ) * (2 : ℝ) ^ κ) := by
  classical
  let badPairs : Finset (Salt × G) := O.fixed.image fun ⟨a, tag⟩ => (a, tag.pkOf)
  have hS_pos : (0 : ℝ) < Fintype.card Salt := by exact_mod_cast Fintype.card_pos (α := Salt)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hrew : evalAgainstOracle O.toPMF (do
      let a ← ProbOracleComp.sample ($ᵗ Salt)
      let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
      let out ← B ⟨a, skT • g⟩
      tail a skT out) =
      (PMF.uniformOfFintype (Salt × ZMod q)).bind fun p =>
        evalAgainstOracle O.toPMF (B ⟨p.1, p.2 • g⟩ >>= tail p.1 p.2) := by
    simp only [evalAgainstOracle]
    have hstep (H : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
        ProbComp.eval ((do
          let a ← ProbOracleComp.sample ($ᵗ Salt)
          let skT ← ProbOracleComp.sample ($ᵗ ZMod q)
          let out ← B ⟨a, skT • g⟩
          tail a skT out).run fun d => pure (H d)) =
        (PMF.uniformOfFintype Salt).bind fun a => (PMF.uniformOfFintype (ZMod q)).bind fun skT =>
          ProbComp.eval ((B ⟨a, skT • g⟩ >>= tail a skT).run fun d => pure (H d)) := by
      rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      exact congrArg (PMF.bind _) (funext fun a => by
        rw [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform])
    simp_rw [hstep]
    rw [PMF.bind_comm]
    refine (congrArg (PMF.bind _) (funext fun a => PMF.bind_comm ..)).trans ?_
    exact Probability.PMF.uniformOfFintype_bind_bind_equiv (Equiv.refl (Salt × ZMod q))
      fun p => O.toPMF.bind fun H =>
        ProbComp.eval ((B ⟨p.1, p.2 • g⟩ >>= tail p.1 p.2).run fun d => pure (H d))
  rw [Game.coe_succProbability, hrew, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    Fintype.card_prod, ZMod.card, Nat.cast_mul]
  set online : ℝ := (((T + 1 : ℕ) : ℝ) * M) / ((q : ℝ) * (2 : ℝ) ^ κ)
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum
      (g := fun p : Salt × ZMod q => (if (p.1, p.2 • g) ∈ badPairs then (1 : ℝ) else 0) + online)
      fun p _ => by
        by_cases hp : (p.1, p.2 • g) ∈ badPairs
        · rw [ite_eq_left hp]
          exact le_add_of_le_of_nonneg (Probability.PMF.toReal_apply_le_one _ _) (by positivity)
        · rw [ite_eq_right hp, zero_add]
          exact prob_unfixed_sound_pair_le g O hB cond hcond_ext tail htail hM hcard p.1 p.2
            fun key hmem => hp (Finset.mem_image.mpr ⟨proofEmb p.1 (p.2 • g) key, hmem, rfl⟩))
      (by positivity)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, add_div,
    mul_div_cancel_left₀ online (by positivity)]
  refine add_le_add (div_le_div_of_nonneg_right ?_ (by positivity)) le_rfl
  have hcard_le : (Finset.univ.filter fun p : Salt × ZMod q => (p.1, p.2 • g) ∈ badPairs).card ≤
      P := by
    by_cases hP : 0 < P
    · refine (Finset.card_le_card_of_injOn (fun p : Salt × ZMod q => (p.1, p.2 • g))
        (t := badPairs) (fun _ hp => (Finset.mem_filter.mp hp).2) fun ⟨a1, k1⟩ _ ⟨a2, k2⟩ _ h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (hg hP h.2)).trans ?_
      exact Finset.card_image_le.trans O.card_le
    · have hP0 : P = 0 := Nat.eq_zero_of_not_pos hP
      have hempty : O.fixed = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hP0 ▸ O.card_le))
      simp [badPairs, hempty, hP0]
  exact_mod_cast hcard_le

end Bridges

/-! ### Public Unconditional `(P, T)`-`BF-ROM` Soundness Theorems -/

section MainSoundness

variable {Salt G Lbl : Type} {q κ : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G]
  [Fintype Lbl] [DecidableEq Lbl]

/-- **BF-ROM Unconditional Decryption-Extractability / Soundness Bound.**
Assuming `g` has order `q` when `0 < P`, for every
`P`-bit-fixing oracle `O` and every `T`-query adversary `B`, the probability of producing a
verifying `(ct, proof)` for which checked trustee decryption `saltedVEncDecrypt` fails to recover a
valid discrete logarithm of `stmt` is at most `P / (|Salt| * q) + (T + 1) / 2 ^ kappa`. -/
public theorem bfrom_saltedVEncSound_le [NeZero q] {P T : ℕ} (g : G)
    (hg : 0 < P → Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    {B : VEncSoundOnline Salt G Lbl q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVEncSoundExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have h := bfrom_sound_generic_le g hg O hB
    (cond := fun H a skT key =>
      let com := key.com
      (saltedVEncDecrypt g H a skT key.lbl key.stmt com.ct).isNone)
    (hcond_ext := fun H0 f a skT key => by
      dsimp only
      rw [saltedVEncDecrypt_extend_proof])
    (tail := soundExpTail g) (htail := fun H a skT out => run_soundExp_tail_eq g H a skT out)
    (M := (q : ℝ)) (by positivity)
    (hcard := fun H0 a skT key => card_badChal_sound_le g H0 a skT key)
  have hsimp : (((T + 1 : ℕ) : ℝ) * (q : ℝ)) / ((q : ℝ) * (2 : ℝ) ^ κ) =
      ((T + 1 : ℕ) : ℝ) / (2 : ℝ) ^ κ := by
    field_simp [hq_pos.ne']
  rw [hsimp] at h
  simpa only [bfromGame_eq, saltedVEncSoundExp, soundExpTail] using h

/-- **BF-ROM Unconditional False-Statement Soundness Bound (Prime `q`).**
Assuming `q` is prime, and `g` has order `q` when `0 < P`,
the joint Schnorr and cut-and-choose check sharpens the online soundness error on false statements
`not exists w, w * g = stmt` to `(T + 1) / (q * 2 ^ kappa)`. -/
public theorem bfrom_saltedVEncFalseStmt_le [Fact q.Prime] {P T : ℕ} (g : G)
    (hg : 0 < P → Function.Injective (fun k : ZMod q => k • g))
    (O : BitFixingOracle (VEncDomain Salt G Lbl q κ) (VEncRange q κ) P)
    {B : VEncSoundOnline Salt G Lbl q κ} (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (saltedVEncFalseStmtExp g) B) : ℝ) ≤
      (P : ℝ) / ((Fintype.card Salt : ℝ) * (q : ℝ)) +
        ((T + 1 : ℕ) : ℝ) / ((q : ℝ) * (2 : ℝ) ^ κ) := by
  have h := bfrom_sound_generic_le g hg O hB
    (cond := fun _ _ _ key =>
      @decide (¬ ∃ w : ZMod q, w • g = key.stmt) (Classical.propDecidable _))
    (hcond_ext := fun _ _ _ _ _ => rfl)
    (tail := falseStmtExpTail g)
    (htail := fun H a skT out => run_falseStmtExp_tail_eq g H a skT out)
    (M := 1) zero_le_one
    (hcard := fun H0 a skT key => by
      have hc := card_badChal_falseStmt_le g H0 a (skT • g) key
      convert hc using 3
      ext chal
      simp)
  simpa only [mul_one, bfromGame_eq, saltedVEncFalseStmtExp, falseStmtExpTail] using h

end MainSoundness

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
