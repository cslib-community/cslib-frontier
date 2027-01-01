/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.Games
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.RunProb
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Proof-Slice Resampling and Cylinder Hitting Engine for Salted Verifiable Encryption

This internal support module provides the proof-slice resampling bridge used by
`CslibFrontier.Crypto.Models.AIROM.SaltedVerifiableEnc.SoundnessBFROM`: on any unfixed
`(salt, pkT)` pair, the `.proof` slice of the random oracle is independent of `.enc` queries and
can be resampled via `BitFixingOracle.toPMF_bind_bind_extend`, yielding an adaptive
`(T + 1) * M / (q * 2 ^ kappa)` hitting bound for any proof predicate with at most `M` bad
challenges per commitment.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.ProofKey`: proof-oracle key `(lbl, stmt, com)`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.proofEmb`: injective embedding of `ProofKey` into
  `VEncDomain`.

## Main results

* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.saltedVEncDecrypt_extend_proof`: proof-slice resampling
  does not alter `saltedVEncDecrypt`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEnc.prob_unfixed_sound_pair_le`: adaptive `(T + 1) * M`
  hitting bound on any unfixed `(salt, pkT)` pair.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEnc

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Proof-Slice Embedding and Resampling Invariance -/

/-- Proof-oracle query key `(lbl, stmt, com)` on a fixed `(salt, pkT)` slice. -/
public structure ProofKey (G Lbl : Type) (q κ : ℕ) where
  /-- Associated-data label. -/
  lbl : Lbl
  /-- Target discrete-logarithm statement `stmt`. -/
  stmt : G
  /-- Sigma commitment `(schnorrCom, shareImg, ct)`. -/
  com : VEncCommit G q κ

public instance {G Lbl : Type} {q κ : ℕ} [DecidableEq G] [DecidableEq Lbl] :
    DecidableEq (ProofKey G Lbl q κ) :=
  Equiv.decidableEq ⟨fun k => (k.lbl, k.stmt, k.com), fun | (l, s, c) => ⟨l, s, c⟩,
    fun _ => rfl, fun _ => rfl⟩

public instance {G Lbl : Type} {q κ : ℕ} [Fintype G] [Fintype Lbl] [NeZero q] :
    Fintype (ProofKey G Lbl q κ) :=
  Fintype.ofEquiv (Lbl × G × VEncCommit G q κ)
    ⟨fun | (l, s, c) => ⟨l, s, c⟩, fun k => (k.lbl, k.stmt, k.com), fun _ => rfl, fun _ => rfl⟩

/-- Inject `ProofKey` into the `.proof` slice of `VEncDomain` at `(a, pkT)`. -/
@[expose] public def proofEmb {Salt G Lbl : Type} {q κ : ℕ} (a : Salt) (pkT : G)
    (key : ProofKey G Lbl q κ) : VEncDomain Salt G Lbl q κ :=
  (a, .proof pkT key.lbl key.stmt key.com)

private theorem proofEmb_injective {Salt G Lbl : Type} {q κ : ℕ} (a : Salt) (pkT : G) :
    Function.Injective (proofEmb (Salt := Salt) (G := G) (Lbl := Lbl) (q := q) (κ := κ) a pkT) := by
  intro ⟨l1, s1, c1⟩ ⟨l2, s2, c2⟩ h
  simp only [proofEmb, Prod.mk.injEq, VEncTag.proof.injEq] at h
  obtain ⟨-, -, rfl, rfl, rfl⟩ := h
  rfl

/-- Replacing the `(a, skT * g)` `.proof` slice leaves `saltedVEncDecrypt` unchanged. -/
public theorem saltedVEncDecrypt_extend_proof {Salt G Lbl : Type} {q κ : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (a : Salt) (skT : ZMod q)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (f : ProofKey G Lbl q κ → VEncRange q κ) (lbl : Lbl) (stmt : G) (ct : VEncCiphertext G q κ) :
    saltedVEncDecrypt g (Function.extend (proofEmb a (skT • g)) f H0) a skT lbl stmt ct =
      saltedVEncDecrypt g H0 a skT lbl stmt ct := by
  have henc (pk' eph dh : G) (l : Lbl) (i : Fin κ) (b : Bool) :
      Function.extend (proofEmb a (skT • g)) f H0 (a, .enc pk' eph dh l i b) =
        H0 (a, .enc pk' eph dh l i b) :=
    Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp [proofEmb] at h
  simp only [saltedVEncDecrypt, saltedVEncDecryptSlot, henc]
  rfl

private theorem saltedVEncVerifyWith_extend_proof {Salt G Lbl : Type} {q κ : ℕ}
    [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (g : G) (a : Salt) (pkT : G)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (f : ProofKey G Lbl q κ → VEncRange q κ) (lbl : Lbl) (stmt : G) (com : VEncCommit G q κ)
    (chal : VEncRange q κ) (resp : VEncResp q κ) :
    saltedVEncVerifyWith g (Function.extend (proofEmb a pkT) f H0) a pkT lbl stmt com chal resp =
      saltedVEncVerifyWith g H0 a pkT lbl stmt com chal resp := by
  have henc (eph dh : G) (i : Fin κ) (b : Bool) :
      Function.extend (proofEmb a pkT) f H0 (a, .enc pkT eph dh lbl i b) =
        H0 (a, .enc pkT eph dh lbl i b) :=
    Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp [proofEmb] at h
  simp only [saltedVEncVerifyWith, henc]

private def proofSliceHandler {Salt G Lbl : Type} {q κ : ℕ} [DecidableEq Salt] [DecidableEq G]
    (a : Salt) (pkT : G) (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ) :
    VEncDomain Salt G Lbl q κ →
      ProbOracleComp (fun _ : ProofKey G Lbl q κ => VEncRange q κ) (VEncRange q κ)
  | (a', .proof pk' lbl stmt com) =>
    if a' = a ∧ pk' = pkT then ProbOracleComp.query ⟨lbl, stmt, com⟩
    else pure (H0 (a', .proof pk' lbl stmt com))
  | (a', .enc pk' eph dh lbl i b) => pure (H0 (a', .enc pk' eph dh lbl i b))

private theorem run_simulate_proofSliceHandler {Salt G Lbl α : Type} {q κ : ℕ}
    [DecidableEq Salt] [DecidableEq G] (a : Salt) (pkT : G)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    (f : ProofKey G Lbl q κ → VEncRange q κ)
    (p : ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) α) :
    (p.simulate (proofSliceHandler a pkT H0)).run (fun k => pure (f k)) =
      p.run (fun d => pure (Function.extend (proofEmb a pkT) f H0 d)) := by
  rw [run_simulate]
  exact congrArg (p.run ·) (funext fun
    | (a', .enc _ _ _ _ _ _) =>
      congrArg pure (Function.extend_apply' _ _ _ fun ⟨_, h⟩ => by simp [proofEmb] at h).symm
    | (a', .proof pk' lbl stmt com) => by
      by_cases h : a' = a ∧ pk' = pkT
      · have he := proofEmb_injective (Salt := Salt) (G := G) (Lbl := Lbl) (q := q) (κ := κ) a pkT
        obtain ⟨rfl, rfl⟩ := h
        simpa only [proofSliceHandler, and_self, ↓reduceIte, run_query, proofEmb] using
          congrArg pure (he.extend_apply f H0 ⟨lbl, stmt, com⟩).symm
      · simpa [proofSliceHandler, h, run_pure] using (Function.extend_apply' _ _ _ fun ⟨_, hk⟩ => by
          simp only [proofEmb, Prod.mk.injEq, VEncTag.proof.injEq] at hk
          obtain ⟨h1, h2, -, -, -⟩ := hk
          exact h ⟨h1.symm, h2.symm⟩).symm)

private theorem isQueryBounded_simulate_proofSliceHandler {Salt G Lbl α : Type} {q κ T : ℕ}
    [DecidableEq Salt] [DecidableEq G] (a : Salt) (pkT : G)
    (H0 : VEncDomain Salt G Lbl q κ → VEncRange q κ)
    {p : ProbOracleComp (fun _ : VEncDomain Salt G Lbl q κ => VEncRange q κ) α}
    (hp : p.IsQueryBounded T) :
    (p.simulate (proofSliceHandler a pkT H0)).IsQueryBounded T :=
  hp.simulate fun ⟨a', tag⟩ => by
    cases tag with
    | enc _ _ _ _ _ _ => exact OracleComp.IsCostBounded.pure _ 1
    | proof pk' lbl stmt com =>
      by_cases h : a' = a ∧ pk' = pkT
      · simpa [proofSliceHandler, h] using
          IsQueryBounded.query (spec := fun _ : ProofKey G Lbl q κ => VEncRange q κ)
            ⟨lbl, stmt, com⟩
      · simpa [proofSliceHandler, h] using
          (OracleComp.IsCostBounded.pure _ 1 :
            (pure (H0 (a', .proof pk' lbl stmt com)) :
              ProbOracleComp (fun _ : ProofKey G Lbl q κ => VEncRange q κ) (VEncRange q κ)
            ).IsQueryBounded 1)

private theorem cylinderAcc_hit_final_le {K R α : Type} [Fintype K] [DecidableEq K]
    [Fintype R] [Nonempty R] [DecidableEq R]
    (keyOf : α → K) (hit : K → R → Prop) [∀ k r, Decidable (hit k r)] {M : ℝ} (hM : 0 ≤ M)
    (hcard : ∀ k : K, ((Finset.univ.filter fun r : R => hit k r).card : ℝ) ≤ M) :
    ∀ {n : ℕ} {p : ProbOracleComp (fun _ : K => R) α}, p.IsQueryBounded n →
      ∀ (J : Finset K) (z : K → R), (∀ k ∈ J, ¬ hit k (z k)) →
        cylinderAcc (uniformOracle K R) J z
          (p >>= fun x => ProbOracleComp.query (keyOf x) >>= fun r =>
            pure (decide (hit (keyOf x) r))) ≤
        (((n + 1 : ℕ) : ℝ) * M / (Fintype.card R : ℝ)) *
          (1 / (Fintype.card R : ℝ) ^ J.card)
  | n, p, hp, J, z, hJ => by
    have hR_pos : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos (α := R)
    induction hp generalizing J z with
    | pure x m =>
      simp only [pure_bind]
      change cylinderAcc _ _ _ (OracleComp.query (Sum.inr (keyOf x)) >>= _) ≤ _
      by_cases hk : keyOf x ∈ J
      · rw [cylinderAcc_query_inr_mem _ z hk, decide_eq_false (hJ _ hk), cylinderAcc_pure_false]
        positivity
      · rw [cylinderAcc_split_coord _ z hk, Finset.sum_congr rfl (g := fun r =>
            if hit (keyOf x) r then 1 / (Fintype.card R : ℝ) ^ (J.card + 1) else 0) fun r _ => by
          by_cases hr : hit (keyOf x) r
          · simp only [hr, decide_true, ↓reduceIte, cylinderAcc_pure_true,
              uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hk]
          · simp only [hr, decide_false, ↓reduceIte, cylinderAcc_pure_false],
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, pow_succ]
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        exact (mul_le_mul_of_nonneg_right ((hcard (keyOf x)).trans
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hM))
            (by positivity)).trans_eq (by field_simp [hR_pos.ne'])
    | liftBind q cont m _ ih =>
      cases q with
      | inl d =>
        simp only [Sum.elim_inl, add_zero]
        exact cylinderAcc_query_inl_le _ _ _ d _ fun c => ih c J z hJ
      | inr k =>
        simp only [Sum.elim_inr]
        change cylinderAcc _ _ _ (OracleComp.query (Sum.inr k) >>= _) ≤ _
        by_cases hk : k ∈ J
        · rw [cylinderAcc_query_inr_mem _ z hk]
          have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
          exact (ih (z k) J z hJ).trans (by gcongr)
        · rw [cylinderAcc_split_coord _ z hk]
          set base : ℝ := 1 / (Fintype.card R : ℝ) ^ (J.card + 1)
          refine (Finset.sum_le_sum (g := fun r => (if hit k r then base else 0) +
              (((m + 1 : ℕ) : ℝ) * M / (Fintype.card R : ℝ)) * base) fun r _ => by
            by_cases hr : hit k r
            · rw [ite_eq_left hr]
              refine le_add_of_le_of_nonneg ((cylinderAcc_le_cylinder _ _ _ _).trans_eq ?_)
                (by positivity)
              rw [uniformOracle_cylinder_toReal, Finset.card_insert_of_notMem hk]
            · rw [ite_eq_right hr, zero_add]
              refine (ih r (insert k J) (Function.update z k r) fun k' hk' => ?_).trans_eq (by
                simp only [Finset.card_insert_of_notMem hk, base])
              rcases Finset.mem_insert.mp hk' with rfl | hk'J
              · simpa using hr
              · simpa [show k' ≠ k from fun h => hk (h ▸ hk'J)] using hJ k' hk'J).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
          refine (add_le_add (mul_le_mul_of_nonneg_right (hcard k) (by positivity)) le_rfl).trans_eq
            ?_
          simp only [base, pow_succ, Nat.cast_add, Nat.cast_one]
          field_simp [hR_pos.ne']
          ring

private theorem summable_prob_mul {α : Type} (μ : PMF α) (f : α → ProbComp Bool) :
    Summable fun x => (μ x).toReal * Pr[f x] :=
  Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (fun _ => mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Probability.PMF.toReal_apply_le_one _ _)) (Probability.PMF.summable_toReal μ)

/-- Per-pair adaptive soundness bound on any unfixed `(a, skT * g)` proof slice. -/
public theorem prob_unfixed_sound_pair_le {Salt G Lbl : Type} {q κ P T : ℕ}
    [Fintype Salt] [DecidableEq Salt]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Module (ZMod q) G] [NeZero q]
    [Fintype Lbl] [DecidableEq Lbl] (g : G)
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
        pure (saltedVEncVerify g H a (skT • g) out.lbl out.stmt out.ct out.proof &&
          cond H a skT ⟨out.lbl, out.stmt, ⟨out.proof.schnorrCom, out.proof.shareImg, out.ct⟩⟩))
    {M : ℝ} (hM : 0 ≤ M)
    (hcard : ∀ H0 a skT key, open scoped Classical in
      ((Finset.univ.filter fun chal : VEncRange q κ =>
        cond H0 a skT key = true ∧ ∃ resp : VEncResp q κ,
          saltedVEncVerifyWith g H0 a (skT • g) key.lbl key.stmt key.com chal resp = true).card :
        ℝ) ≤ M)
    (a : Salt) (skT : ZMod q)
    (hfree : ∀ key : ProofKey G Lbl q κ, proofEmb a (skT • g) key ∉ O.fixed) :
    Pr[evalAgainstOracle O.toPMF (B ⟨a, skT • g⟩ >>= tail a skT)] ≤
      (((T + 1 : ℕ) : ℝ) * M) / ((q : ℝ) * (2 : ℝ) ^ κ) := by
  classical
  have hRcard : (Fintype.card (VEncRange q κ) : ℝ) = (q : ℝ) * (2 : ℝ) ^ κ := by
    simp [VEncRange, BitString, Fintype.card_prod, ZMod.card]
  rw [evalAgainstOracle, ← O.toPMF_bind_bind_extend (proofEmb_injective a (skT • g)) hfree,
    Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun H0 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal, one_mul])
  let hit (key : ProofKey G Lbl q κ) (chal : VEncRange q κ) : Prop :=
    cond H0 a skT key = true ∧ ∃ resp : VEncResp q κ,
      saltedVEncVerifyWith g H0 a (skT • g) key.lbl key.stmt key.com chal resp = true
  let outToKey (out : VEncSoundOutput G Lbl q κ) : ProofKey G Lbl q κ :=
    ⟨out.lbl, out.stmt, ⟨out.proof.schnorrCom, out.proof.shareImg, out.ct⟩⟩
  rw [Probability.PMF.bind_apply_toReal]
  refine (Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg).trans
    (by simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
      Finset.card_empty, pow_zero, div_one, mul_one, hRcard] using
        cylinderAcc_hit_final_le outToKey hit hM (hcard H0 a skT)
          (isQueryBounded_simulate_proofSliceHandler a (skT • g) H0 (hB ⟨a, skT • g⟩)) ∅
          (fun _ => (0, fun _ => false)) (fun _ hk => absurd hk (Finset.notMem_empty _)))
  rw [run_bind, run_bind, ← run_simulate_proofSliceHandler a (skT • g) H0 f (B ⟨a, skT • g⟩),
    ProbComp.probability_bind_tsum, ProbComp.probability_bind_tsum]
  refine Summable.tsum_le_tsum (fun out => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
    (summable_prob_mul _ _) (summable_prob_mul _ _)
  rcases out with ⟨lbl, stmt, ct, ⟨sc, si, resp⟩⟩
  rw [htail, run_bind, run_query, pure_bind, run_pure]
  by_cases hwin : (saltedVEncVerify g (Function.extend (proofEmb a (skT • g)) f H0) a (skT • g)
      lbl stmt ct ⟨sc, si, resp⟩ &&
    cond (Function.extend (proofEmb a (skT • g)) f H0) a skT ⟨lbl, stmt, ⟨sc, si, ct⟩⟩) = true
  · obtain ⟨hver, hcond⟩ := Bool.and_eq_true_iff.mp hwin
    rw [hcond_ext] at hcond
    rw [saltedVEncVerify, saltedVEncVerifyWith_extend_proof] at hver
    have hval := (proofEmb_injective (Salt := Salt) a (skT • g)).extend_apply f H0
      ⟨lbl, stmt, ⟨sc, si, ct⟩⟩
    rw [proofEmb] at hval
    rw [hval] at hver
    dsimp only [outToKey]
    rw [hwin, decide_eq_true ⟨hcond, resp, hver⟩]
  · rw [Bool.eq_false_iff.mpr hwin]
    simp [ProbComp.eval_pure, PMF.pure_apply]

end Cslib.Crypto.AIROM.SaltedVerifiableEnc
