/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedSigncryption.Planting
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blind Information-Theoretic Bounds for Salted Dual-DH Signcryption

This module establishes the information-theoretic core of the outsider `INT-CTXT`, `IND$-CPA`, and
`IND-CCA` bounds once the static+ephemeral `(a, pkS, pkR, skR)` slice is replaced by an independent
uniform function `f : G x SigncryptOp n -> BitString n`:

* Blind `INT-CTXT` forgery bound `qOps / 2 ^ n` (`signcrypt_blindIntCtxt_avg_le`).
* Blind `IND-CCA` to blind null-decryption coupling (`abs_signcryptBlindCca_sub_nullDec_le`) and
  exact equality for signcrypt-only (`IND$-CPA`) adversaries (`signcryptBlindCca_embedCpa_eq`).
* Blind null-decryption to ideal ephemeral-collision bound `qOps.choose 2 / q`
  (`signcrypt_blindNullDec_avg_le`) under injectivity of `e |-> e • g`.
* Combined blind `IND-CCA` to ideal bound `qOps / 2 ^ n + qOps.choose 2 / q`
  (`signcrypt_blindCca_avg_le`).

All cylinder calculations reuse `CslibFrontier.Crypto.Models.AIROM.SaltedSlice` directly.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

private local instance (priority := low) instFintypeArrow {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] : Fintype (α → β) :=
  @Pi.instFintype α (fun _ => β) _ _ (fun _ => inferInstance)

/-! ### Blind `INT-CTXT` Bound (`qOps / 2 ^ n`) -/

section BlindIntCtxt

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

private def sliceFun {G : Type} {n : ℕ} (fPad : G → BitString n)
    (fTag : G × BitString n → BitString n) : G × SigncryptOp n → BitString n
  | (eph, .pad) => fPad eph
  | (eph, .tag b) => fTag (eph, b)

private def sliceFunEquiv (G : Type) (n : ℕ) :
    (G × SigncryptOp n → BitString n) ≃ (G → BitString n) × (G × BitString n → BitString n) where
  toFun f := (fun eph => f (eph, .pad), fun p => f (p.1, .tag p.2))
  invFun p := sliceFun p.1 p.2
  left_inv _ := funext fun
    | (_, .pad) => rfl
    | (_, .tag _) => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private noncomputable def blindTagIntCtxtLoop [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ℕ → List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : G × BitString n => BitString n) Bool
  | 0, _, _ => pure false
  | r' + 1, log, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr _ => pure false
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let c := m + fPad eph
      let t ← ProbOracleComp.query (eph, c)
      blindTagIntCtxtLoop g H fPad a pkS pkR B r' (⟨eph, c, t⟩ :: log)
        (some (st', .inl ⟨eph, c, t⟩))
    | .inl (.unsigncrypt ct st') =>
      (ProbOracleComp.query (ct.ephPK, ct.body) >>= fun t' =>
        pure (decide (ct ∉ log ∧ t' = ct.tag))) >>= fun b₁ =>
          blindTagIntCtxtLoop g H fPad a pkS pkR B r' log (some (st', .inr none)) >>= fun b₂ =>
            pure (b₁ || b₂)

private theorem blindIntCtxtProg_le_tagLoop [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (fTag : G × BitString n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (won : Bool),
      Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR (sliceFun fPad fTag)
            B r log st won).run fun x => pure (H x)] ≤
        (if won then (1 : ℝ) else 0) +
          Pr[(blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B r log st).run
            fun x => pure (fTag x)]
  | 0, _, _, won => by cases won <;> simp [signcryptBlindIntCtxtProg, blindTagIntCtxtLoop]
  | r' + 1, log, st, true => by
    simp only [↓reduceIte]
    linarith [Probability.PMF.toReal_apply_le_one
        (ProbComp.eval ((signcryptBlindIntCtxtProg (q := q) g a pkS pkR (sliceFun fPad fTag)
          B (r' + 1) log st true).run fun x => pure (H x))) true,
      ENNReal.toReal_nonneg (a := ProbComp.eval
        ((blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B (r' + 1) log st).run
          fun x => pure (fTag x)) true)]
  | r' + 1, log, st, false => by
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    rw [signcryptBlindIntCtxtProg, blindTagIntCtxtLoop, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (Probability.PMF.bind_apply_mono_on_support _ true fun resp _ =>
        (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_)
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | signcrypt m st' =>
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp_rw [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => by
          simpa only [sliceFun, Bool.false_eq_true, ↓reduceIte, zero_add] using
            blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B r' _ _ false) (by positivity)
      | unsigncrypt ct st' =>
        simp only [Bool.false_or, run_bind, run_query, pure_bind, bind_assoc]
        by_cases hb : ct ∉ log ∧ fTag (ct.ephPK, ct.body) = ct.tag
        · simp only [sliceFun, hb]
          have h1 : Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR (sliceFun fPad fTag)
              B r' log (some (st', .inr none)) true).run fun x => pure (H x)] ≤ 1 :=
            Probability.PMF.toReal_apply_le_one _ _
          have h2 : Pr[(blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B r' log
              (some (st', .inr none))).run (fun x => pure (fTag x)) >>= fun _ => pure true] =
              1 := by
            rw [ProbComp.eval_bind,
              Probability.PMF.bind_apply_of_forall (b := true) (c := 1) _ fun _ => by
                simp [ProbComp.eval_pure]]
            simp
          exact h1.trans_eq h2.symm
        · have hsf : sliceFun fPad fTag (ct.ephPK, .tag ct.body) = fTag (ct.ephPK, ct.body) := rfl
          rw [hsf, decide_eq_false hb]
          simpa only [Bool.false_or, run_pure, bind_pure, Bool.false_eq_true, ↓reduceIte,
            zero_add] using blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B r' log _ false

omit [AddCommGroup G] in
private theorem cylinderAcc_tagDec_head_le [Fintype G] [DecidableEq G]
    (log : List (SigncryptCiphertext G n)) (J : Finset (G × BitString n))
    (z : G × BitString n → BitString n) (ct : SigncryptCiphertext G n)
    (hinv : ∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SigncryptCiphertext G n) ∈ log) :
    cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J z
      (ProbOracleComp.query (ct.ephPK, ct.body) >>= fun t' =>
        pure (decide (ct ∉ log ∧ t' = ct.tag))) ≤
      (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr (ct.ephPK, ct.body)) >>= _) ≤ _
  by_cases hp : (ct.ephPK, ct.body) ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hp]
    have hf : ¬ (ct ∉ log ∧ z (ct.ephPK, ct.body) = ct.tag) := fun ⟨hn, he⟩ =>
      hn (by simpa [he] using hinv _ hp)
    simp [hf, cylinderAcc_pure_false]
  · rw [cylinderAcc_split_coord _ z hp, Finset.sum_eq_single_of_mem ct.tag (Finset.mem_univ _)]
    · by_cases hnot : ct ∉ log
      · simp only [hnot, not_false_eq_true, true_and, decide_true, cylinderAcc_pure_true,
          uniformOracle_cylinder_toReal, hcardR, Finset.card_insert_of_notMem hp, pow_succ]
        rw [div_mul_div_comm, one_mul, mul_comm ((2 ^ n : ℝ) ^ J.card)]
      · simp [hnot, cylinderAcc_pure_false]
    · intro y _ hne
      simp [hne, cylinderAcc_pure_false]

omit [AddCommGroup G] in
private theorem cylinderAcc_tagSigncrypt_step_le [Fintype G] [DecidableEq G]
    {r' : ℕ} {log : List (SigncryptCiphertext G n)} {m : BitString n} {st' : State}
    {fPad : G → BitString n} {J : Finset (G × BitString n)} {z : G × BitString n → BitString n}
    {cont : List (SigncryptCiphertext G n) → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : G × BitString n => BitString n) Bool}
    (hinv : ∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SigncryptCiphertext G n) ∈ log)
    (ih : ∀ l s J1 z1, (∀ p ∈ J1, (⟨p.1, p.2, z1 p⟩ : SigncryptCiphertext G n) ∈ l) →
      cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J1 z1 (cont l s) ≤
        ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J1.card)) (eph : G) :
    cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J z
      (ProbOracleComp.query (eph, m + fPad eph) >>= fun t =>
        cont (⟨eph, m + fPad eph, t⟩ :: log) (some (st', .inl ⟨eph, m + fPad eph, t⟩))) ≤
      (((r' + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) := by
  have hcardR : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  have hRpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let p : G × BitString n := (eph, m + fPad eph)
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr p) >>= _) ≤ _
  by_cases hp : p ∈ J
  · rw [cylinderAcc_query_inr_mem _ z hp]
    exact (ih _ _ J z fun x hx => List.mem_cons_of_mem _ (hinv x hx)).trans (by
      gcongr
      exact_mod_cast Nat.le_succ r')
  · rw [cylinderAcc_split_coord _ z hp]
    refine (Finset.sum_le_sum (g := fun _ =>
        ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ (J.card + 1))) fun t _ => ?_).trans ?_
    · have hs := ih (⟨eph, m + fPad eph, t⟩ :: log) (some (st', .inl ⟨eph, m + fPad eph, t⟩))
        (insert p J) (Function.update z p t) fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hxJ
          · simp [p]
          · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxJ hp)]
            exact List.mem_cons_of_mem _ (hinv x hxJ)
      rwa [Finset.card_insert_of_notMem hp] at hs
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardR, pow_succ,
        show (2 ^ n : ℝ) * (((r' : ℝ) / (2 ^ n : ℝ)) *
          (1 / ((2 ^ n : ℝ) ^ J.card * (2 ^ n : ℝ)))) =
          ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) by field_simp [hRpos.ne']]
      gcongr
      exact_mod_cast Nat.le_succ r'

private theorem cylinderAcc_blindTagIntCtxtLoop_le [Fintype G] [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (fPad : G → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n))
      (J : Finset (G × BitString n)) (z : G × BitString n → BitString n),
      (∀ p ∈ J, (⟨p.1, p.2, z p⟩ : SigncryptCiphertext G n) ∈ log) →
      cylinderAcc (uniformOracle (G × BitString n) (BitString n)) J z
        (blindTagIntCtxtLoop (q := q) g H fPad a pkS pkR B r log st) ≤
        ((r : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card)
  | 0, _, _, _, _, _ => by simp [blindTagIntCtxtLoop, cylinderAcc_pure_false]
  | r' + 1, log, st, J, z, hinv => by
    unfold blindTagIntCtxtLoop
    refine cylinderAcc_sample_le _ _ _ _ _ fun resp => ?_
    cases resp with
    | inr _ =>
      rw [cylinderAcc_pure_false]
      positivity
    | inl qry => cases qry with
      | signcrypt m st' =>
        rw [cylinderAcc_sample_unif_eq]
        have hqne : (Fintype.card (ZMod q) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ =>
          cylinderAcc_tagSigncrypt_step_le hinv
            (cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B r') (e • g))
          (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hqne]
      | unsigncrypt ct st' =>
        refine (cylinderAcc_or_le (uniformOracle (G × BitString n) (BitString n)) J z
          _ _).trans ?_
        linarith [cylinderAcc_tagDec_head_le log J z ct hinv,
          cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B r' log (some (st', .inr none))
            J z hinv,
          show (1 / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) +
            ((r' : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) =
            (((r' + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) * (1 / (2 ^ n : ℝ) ^ J.card) by
            push_cast
            ring]

/-- **Blind `INT-CTXT` Average Bound.** Averaged over an independent uniform slice `f`, the blind
`INT-CTXT` loop accepts with probability at most `qOps / 2 ^ n`. -/
public theorem signcrypt_blindIntCtxt_avg_le [Fintype G] [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    ∑ f : G × SigncryptOp n → BitString n,
      (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
        Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B qOps [] none false).run
          fun x => pure (H x)] ≤ (qOps : ℝ) / (2 ^ n : ℝ) := by
  let e := sliceFunEquiv G n
  have hcard : Fintype.card (G × SigncryptOp n → BitString n) =
      Fintype.card (G → BitString n) * Fintype.card (G × BitString n → BitString n) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have hsplit : ∑ f : G × SigncryptOp n → BitString n,
      (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
        Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B qOps [] none false).run
          fun x => pure (H x)] =
      ∑ fPad : G → BitString n, (uniformOracle G (BitString n) fPad).toReal *
        ∑ fTag : G × BitString n → BitString n,
          (uniformOracle (G × BitString n) (BitString n) fTag).toReal *
            Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR (e.symm (fPad, fTag))
              B qOps [] none false).run fun x => pure (H x)] := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun fPad _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun fTag _ => ?_
    simp only [uniformOracle, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, hcard, Nat.cast_mul,
      ENNReal.toReal_mul, mul_inv, mul_assoc]
  rw [hsplit]
  refine (Finset.sum_le_sum fun fPad _ => mul_le_mul_of_nonneg_left ?_
    ENNReal.toReal_nonneg).trans_eq (by
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal (uniformOracle G (BitString n)), one_mul])
  refine (Finset.sum_le_sum fun fTag _ => mul_le_mul_of_nonneg_left
    (by simpa only [e, sliceFunEquiv, Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte,
      zero_add] using blindIntCtxtProg_le_tagLoop g H fPad fTag a pkS pkR B qOps [] none false)
    ENNReal.toReal_nonneg).trans ?_
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, pow_zero, div_one, mul_one] using
    cylinderAcc_blindTagIntCtxtLoop_le g H fPad a pkS pkR B qOps [] none ∅ (fun _ => fun _ => false)
      (fun _ hp => absurd hp (Finset.notMem_empty _))

end BlindIntCtxt

/-! ### Blind `IND-CCA` to Blind Null-Decryption and Ideal Ephemeral-Collision Bounds -/

section BlindCca

variable {Salt G State : Type} {q n : ℕ}
  [AddCommGroup G] [Module (ZMod q) G] [NeZero q]

/-- Intermediate blind `IND-CCA` loop answering `signcrypt` via oracle `f` and returning `none`
on all `unsigncrypt` queries. -/
@[expose] public noncomputable def signcryptBlindNullDecLoop
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ℕ → Option (State × SigncryptReply G n) →
      ProbOracleComp (fun _ : G × SigncryptOp n => BitString n) Bool
  | 0, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, st => do
    match ← ProbOracleComp.sample ((B ⟨a, pkS, pkR, st⟩).run fun x => pure (H x)) with
    | .inr b => pure b
    | .inl (.signcrypt m st') =>
      let e ← ProbOracleComp.sample ($ᵗ ZMod q)
      let eph := e • g
      let pad ← ProbOracleComp.query (eph, .pad)
      let t ← ProbOracleComp.query (eph, .tag (m + pad))
      signcryptBlindNullDecLoop g H a pkS pkR B r' (some (st', .inl ⟨eph, m + pad, t⟩))
    | .inl (.unsigncrypt _ st') =>
      signcryptBlindNullDecLoop g H a pkS pkR B r' (some (st', .inr none))

private theorem eval_true_eq_one_of_prob_eq_one {p : ProbComp Bool} (h : Pr[p] = 1) :
    ProbComp.eval p true = 1 :=
  (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)).symm.trans (by rw [h, ENNReal.ofReal_one])

private theorem blindIntCtxtProg_true [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B r log st true).run
        fun x => pure (H x)] = 1
  | 0, _, _ => by simp [signcryptBlindIntCtxtProg]
  | r' + 1, log, st => by
    rw [signcryptBlindIntCtxtProg, run_bind, ProbComp.eval_bind,
      Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
    · simp
    · intro resp
      cases resp with
      | inr _ => simp [ProbComp.eval_pure]
      | inl qry => cases qry with
        | unsigncrypt _ _ =>
          simpa [Bool.true_or] using
            eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' log _)
        | signcrypt _ _ =>
          rw [run_bind, run_sample, ProbComp.eval_bind,
            Probability.PMF.bind_apply_of_forall (b := true) (c := 1)]
          intro _
          exact eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' _ _)

/-- Blind `IND-CCA` and blind null-decryption differ by at most the blind `INT-CTXT` win
probability. -/
public theorem abs_signcryptBlindCca_sub_nullDec_le [DecidableEq G]
    (g : G) (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      |Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B r log st).run fun x => pure (H x)] -
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B r st).run fun x => pure (f x)]| ≤
        Pr[(signcryptBlindIntCtxtProg (q := q) g a pkS pkR f B r log st false).run
          fun x => pure (H x)]
  | 0, log, st => by
    have heq : Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B 0 log st).run
          fun x => pure (H x)] =
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B 0 st).run fun x => pure (f x)] := by
      rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample]
      exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
    rw [heq, sub_self, abs_zero]
    positivity
  | r' + 1, log, st => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, signcryptBlindIntCtxtProg,
      run_bind, run_bind, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_bind,
      ProbComp.eval_bind, ← Game.coe_succProbability ((ProbComp.eval _).bind _),
      ← Game.coe_succProbability ((ProbComp.eval _).bind _), ← Game.coe_advantage,
      ← Game.coe_succProbability ((ProbComp.eval _).bind _)]
    refine NNReal.coe_le_coe.mpr
      (Game.advantage_bind_le_succProbability_bind _ _ _ _ fun resp => ?_)
    have of_abs {p1 p2 p3 : ProbComp Bool} (h : |Pr[p1] - Pr[p2]| ≤ Pr[p3]) :
        ProbComp.eval p1 true ≤ ProbComp.eval p2 true + ProbComp.eval p3 true ∧
          ProbComp.eval p2 true ≤ ProbComp.eval p1 true + ProbComp.eval p3 true := by
      have h12 := abs_sub_le_iff.mp h
      constructor
      · ennreal_to_real
        linarith [h12.1]
      · ennreal_to_real
        linarith [h12.2]
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | signcrypt m st' =>
        refine of_abs ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul, ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Fintype.card (ZMod q) : ℝ)⁻¹),
          ← Finset.sum_sub_distrib]
        exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B
            r' _ _)) (by positivity)
      | unsigncrypt ct st' =>
        dsimp only
        by_cases hmem : ct ∈ log
        · simpa [hmem] using
            of_abs (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B r' log _)
        · by_cases htag : f (ct.ephPK, .tag ct.body) = ct.tag
          · simp only [hmem, htag, ↓reduceIte, not_false_eq_true, and_self, decide_true,
              Bool.false_or,
              eval_true_eq_one_of_prob_eq_one (blindIntCtxtProg_true g H f a pkS pkR B r' log _)]
            exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
          · simpa [hmem, htag] using
              of_abs (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B r' log _)

/-- For signcrypt-only (`IND$-CPA`) adversaries embedded via `embedSigncryptCpaOnline`, blind
`IND-CCA` coincides identically with blind null-decryption (no decryption queries ever occur). -/
public theorem signcryptBlindCca_embedCpa_eq [DecidableEq G]
    (g : G) (B : Salt × G × G × Option (State × SigncryptCiphertext G n) →
      ProbOracleComp (fun _ : SigncryptDomain Salt G n => BitString n)
        ((BitString n × State) ⊕ Bool))
    (H : SigncryptDomain Salt G n → BitString n) (f : G × SigncryptOp n → BitString n)
    (a : Salt) (pkS pkR : G) :
    ∀ (r : ℕ) (log : List (SigncryptCiphertext G n)) (st : Option (State × SigncryptReply G n)),
      Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f (embedSigncryptCpaOnline B) r log st).run
          fun x => pure (H x)] =
        Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR (embedSigncryptCpaOnline B) r st).run
          fun x => pure (f x)]
  | 0, _, _ => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample]
    exact congrArg (Pr[·]) (congrArg (_ >>= ·) (funext fun resp => by cases resp <;> simp))
  | r' + 1, log, st => by
    rw [signcryptBlindCcaProg, signcryptBlindNullDecLoop, run_bind, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_bind]
    refine congrArg (fun ν : PMF Bool => (ν true).toReal)
      (Probability.PMF.bind_congr_on_support _ _ _ fun resp hsup => ?_)
    have of_prob_eq {p1 p2 : ProbComp Bool} (h : Pr[p1] = Pr[p2]) :
        ProbComp.eval p1 = ProbComp.eval p2 := by
      have ht : ProbComp.eval p1 true = ProbComp.eval p2 true :=
        (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp h
      have hf : ProbComp.eval p1 false = ProbComp.eval p2 false := by
        have h1 := (ProbComp.eval p1).tsum_coe
        have h2 := (ProbComp.eval p2).tsum_coe
        rw [tsum_bool] at h1 h2
        exact (ENNReal.add_left_inj (PMF.apply_ne_top (ProbComp.eval p1) true)).mp
          (ht ▸ h1.trans h2.symm)
      ext b
      cases b <;> assumption
    cases resp with
    | inr _ => simp
    | inl qry => cases qry with
      | signcrypt _ _ =>
        refine of_prob_eq ?_
        simp only [run_bind, run_sample, run_query, pure_bind]
        simp only [ProbComp.probability_bind, ProbComp.eval_uniform,
          Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, div_eq_inv_mul]
        congr 1
        exact Finset.sum_congr rfl fun e _ => signcryptBlindCca_embedCpa_eq g B H f a pkS pkR r' _ _
      | unsigncrypt _ _ =>
        simp only [embedSigncryptCpaOnline, run_bind, ProbComp.eval_bind,
          PMF.mem_support_bind_iff] at hsup
        obtain ⟨r0, _, hr0⟩ := hsup
        cases r0 <;> simp [ProbComp.eval_pure] at hr0

omit [AddCommGroup G] in
private theorem abs_cylinderAcc_used_le [Fintype G] [DecidableEq G]
    (J : Finset (G × SigncryptOp n)) (z : G × SigncryptOp n → BitString n)
    (p : ProbOracleComp (fun _ : G × SigncryptOp n => BitString n) Bool) (q0 : ProbComp Bool) :
    |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z p -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0]| ≤ 1 / (2 ^ n : ℝ) ^ J.card := by
  have h1 : cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z p ≤
      1 / (2 ^ n : ℝ) ^ J.card :=
    (cylinderAcc_le_cylinder (uniformOracle (G × SigncryptOp n) (BitString n)) J z p).trans_eq (by
      rw [uniformOracle_cylinder_toReal]
      simp [BitString])
  have h2 : (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] ≤ 1 / (2 ^ n : ℝ) ^ J.card :=
    mul_le_of_le_one_right (by positivity) (Probability.PMF.toReal_apply_le_one _ _)
  exact abs_sub_le_iff.mpr
    ⟨by linarith [show 0 ≤ (1 / (2 ^ n : ℝ) ^ J.card) * Pr[q0] by positivity],
     by linarith [cylinderAcc_nonneg (uniformOracle (G × SigncryptOp n) (BitString n)) J z p]⟩

omit [AddCommGroup G] in
private theorem abs_cylinderAcc_query_unif_le [Fintype G] [DecidableEq G]
    (eqv : BitString n ≃ BitString n) (J : Finset (G × SigncryptOp n))
    (z : G × SigncryptOp n → BitString n) {x : G × SigncryptOp n} (hx : x ∉ J)
    (p : BitString n → ProbOracleComp (fun _ : G × SigncryptOp n => BitString n) Bool)
    (q0 : BitString n → ProbComp Bool) {B0 : ℝ}
    (h : ∀ u, |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) (insert x J)
        (Function.update z x u) (p u) - (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q0 (eqv u)]| ≤
        B0 / (2 ^ n : ℝ) ^ (J.card + 1)) :
    |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z
        (ProbOracleComp.query x >>= p) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[($ᵗ BitString n) >>= q0]| ≤ B0 / (2 ^ n : ℝ) ^ J.card := by
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 ^ n : ℝ) := by simp [BitString]
  change |cylinderAcc _ J z (OracleComp.query (Sum.inr x) >>= p) - _| ≤ _
  rw [cylinderAcc_split_coord _ z hx, ProbComp.probability_bind, ProbComp.eval_uniform,
    Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hcard,
    ← Equiv.sum_comp eqv (fun c => Pr[q0 c]), Finset.sum_div, Finset.mul_sum,
    show ∑ u, (1 / (2 ^ n : ℝ) ^ J.card) * (Pr[q0 (eqv u)] / (2 ^ n : ℝ)) =
      ∑ u, (1 / (2 ^ n : ℝ) ^ (J.card + 1)) * Pr[q0 (eqv u)] from
      Finset.sum_congr rfl fun u _ => by
        rw [pow_succ, one_div, one_div, div_eq_mul_inv, mul_inv]
        ring, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ => h u).trans_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul, hcard, pow_succ]
  field_simp [(by positivity : (0 : ℝ) < (2 ^ n : ℝ)).ne']

omit [AddCommGroup G] in
private theorem abs_cylinderAcc_pure_bool [Fintype G] [DecidableEq G]
    (J : Finset (G × SigncryptOp n)) (z : G × SigncryptOp n → BitString n) (b : Bool) :
    |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z (pure b) -
      (1 / (2 ^ n : ℝ) ^ J.card) * Pr[pure b]| = 0 := by
  cases b <;> simp only [cylinderAcc_pure_false, cylinderAcc_pure_true,
    uniformOracle_cylinder_toReal, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, one_div, ProbComp.eval_pure, PMF.pure_apply,
    Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero,
    mul_one, sub_self, abs_zero]

private theorem abs_cylinderAcc_blindNullDec_sub_ideal_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) :
    ∀ (r : ℕ) (used : Finset (ZMod q)) (st : Option (State × SigncryptReply G n))
      (J : Finset (G × SigncryptOp n)) (z : G × SigncryptOp n → BitString n),
      (∀ x ∈ J, ∃ e₀ ∈ used, x.1 = e₀ • g) →
      |cylinderAcc (uniformOracle (G × SigncryptOp n) (BitString n)) J z
          (signcryptBlindNullDecLoop (q := q) g H a pkS pkR B r st) -
        (1 / (2 ^ n : ℝ) ^ J.card) *
          Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B r st).run fun x => pure (H x)]| ≤
        ((used.card * r + r.choose 2 : ℕ) : ℝ) / ((q : ℝ) * (2 ^ n : ℝ) ^ J.card)
  | 0, _, st, J, z, _ => by
    rw [signcryptBlindNullDecLoop, signcryptCcaIdealLoop, run_bind]
    refine (abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_).trans (by positivity)
    cases resp with
    | inl _ => simp [cylinderAcc_pure_false]
    | inr b => simpa [run_pure] using (abs_cylinderAcc_pure_bool J z b).le
  | r' + 1, used, st, J, z, hinv => by
    have hqcard : (Fintype.card (ZMod q) : ℝ) = (q : ℝ) := by simp [ZMod.card]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
    rw [signcryptBlindNullDecLoop, signcryptCcaIdealLoop, run_bind]
    refine abs_cylinderAcc_sample_sub_le _ J z _ _ _ fun resp => ?_
    cases resp with
    | inr b => simpa [run_pure] using (abs_cylinderAcc_pure_bool J z b).trans_le (by positivity)
    | inl qry => cases qry with
      | unsigncrypt _ _ =>
        exact (abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B r' used _ J z
          hinv).trans (by gcongr <;> exact Nat.le_succ r')
      | signcrypt m st' =>
        let B0 : ℝ := (((used.card + 1) * r' + r'.choose 2 : ℕ) : ℝ) / (q : ℝ)
        rw [cylinderAcc_sample_unif_eq, run_bind, run_sample, ProbComp.probability_bind,
          ProbComp.eval_uniform, Probability.PMF.sum_uniformOfFintype_toReal_mul_eq_div, hqcard,
          div_eq_inv_mul (∑ _, _), mul_left_comm (1 / (2 ^ n : ℝ) ^ J.card),
          Finset.mul_sum (s := Finset.univ) (a := 1 / (2 ^ n : ℝ) ^ J.card), ← mul_sub,
          abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
        have hite : ∑ e : ZMod q, ((if e ∈ used then (1 : ℝ) else B0) / (2 ^ n : ℝ) ^ J.card) ≤
            (used.card : ℝ) / (2 ^ n : ℝ) ^ J.card + (q : ℝ) * (B0 / (2 ^ n : ℝ) ^ J.card) := by
          rw [← Finset.sum_div, Fintype.sum_ite_mem_const, hqcard, mul_one, add_div, mul_div_assoc]
          gcongr
          exact sub_le_self _ (Nat.cast_nonneg (α := ℝ) used.card)
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun e _ => ?_).trans hite) (by positivity)).trans_eq ?_
        · by_cases he : e ∈ used
          · exact (ite_eq_left he).symm ▸ abs_cylinderAcc_used_le ..
          · rw [ite_eq_right he, run_bind, run_sample]
            have hnot (op : SigncryptOp n) : (e • g, op) ∉ J := fun hm =>
              match hinv _ hm with | ⟨e₀, he₀, heq⟩ => he (hgen heq ▸ he₀)
            have h1J := hnot .pad
            refine abs_cylinderAcc_query_unif_le (.addLeft m) J z h1J _ _ (B0 := B0) fun pad => ?_
            have h2J : (e • g, SigncryptOp.tag (m + pad)) ∉ insert (e • g, .pad) J := fun hm =>
              (Finset.mem_insert.mp hm).elim (by simp) (hnot _)
            rw [← Finset.card_insert_of_notMem h1J, run_bind, run_sample]
            refine abs_cylinderAcc_query_unif_le (.refl _) _ _ h2J _ _ (B0 := B0) fun t => ?_
            simpa [Finset.card_insert_of_notMem h1J, Finset.card_insert_of_notMem h2J,
              Finset.card_insert_of_notMem he, B0, div_div, mul_comm (q : ℝ)] using
              abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B r' (insert e used)
                (some (st', .inl ⟨e • g, m + pad, t⟩))
                (insert (e • g, .tag (m + pad)) (insert (e • g, .pad) J))
                (Function.update (Function.update z (e • g, .pad) pad) (e • g, .tag (m + pad)) t)
                fun x hx => (Finset.mem_insert.mp hx).elim
                  (fun h => ⟨e, Finset.mem_insert_self _ _, congrArg Prod.fst h⟩) fun hx1 =>
                  (Finset.mem_insert.mp hx1).elim
                    (fun h => ⟨e, Finset.mem_insert_self _ _, congrArg Prod.fst h⟩) fun hm =>
                    match hinv _ hm with | ⟨e₀, he₀, heq⟩ => ⟨e₀, Finset.mem_insert_of_mem he₀, heq⟩
        · have hchoose : used.card + ((used.card + 1) * r' + r'.choose 2) =
              used.card * (r' + 1) + (r' + 1).choose 2 := by
            nlinarith [Nat.choose_succ_succ r' 1, Nat.choose_one_right r']
          simp only [B0, ← hchoose, Nat.cast_add, Nat.cast_mul]
          field_simp [hqpos.ne', pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- **Blind Null-Decryption to Ideal Ephemeral-Collision Bound (`qOps.choose 2 / q`).** -/
public theorem signcrypt_blindNullDec_avg_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    |(∑ f : G × SigncryptOp n → BitString n,
        (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
          Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B qOps none).run
            fun x => pure (f x)]) -
      Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B qOps none).run fun x => pure (H x)]| ≤
      ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  simpa only [cylinderAcc_empty, evalAgainstOracle, Probability.PMF.bind_apply_toReal,
    Finset.card_empty, zero_mul, zero_add, pow_zero, div_one, one_mul, mul_one] using
    abs_cylinderAcc_blindNullDec_sub_ideal_le hgen H a pkS pkR B qOps ∅ none ∅
      (fun _ => fun _ => false) (fun _ hx => absurd hx (Finset.notMem_empty _))

/-- **Blind `IND-CCA` to Ideal Combined Bound (`qOps / 2 ^ n + qOps.choose 2 / q`).** -/
public theorem signcrypt_blindCca_avg_le [Fintype G] [DecidableEq G]
    {g : G} (hgen : Function.Injective (fun x : ZMod q => x • g))
    (H : SigncryptDomain Salt G n → BitString n) (a : Salt) (pkS pkR : G)
    (B : SigncryptOnline Salt G State n) (qOps : ℕ) :
    |(∑ f : G × SigncryptOp n → BitString n,
        (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
          Pr[(signcryptBlindCcaProg (q := q) g a pkS pkR f B qOps [] none).run
            fun x => pure (H x)]) -
      Pr[(signcryptCcaIdealLoop (q := q) g a pkS pkR B qOps none).run fun x => pure (H x)]| ≤
      (qOps : ℝ) / (2 ^ n : ℝ) + ((qOps.choose 2 : ℕ) : ℝ) / (q : ℝ) := by
  refine (abs_sub_le _ (∑ f, (uniformOracle (G × SigncryptOp n) (BitString n) f).toReal *
    Pr[(signcryptBlindNullDecLoop (q := q) g H a pkS pkR B qOps none).run
      fun x => pure (f x)]) _).trans (add_le_add ?_
        (signcrypt_blindNullDec_avg_le hgen H a pkS pkR B qOps))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun f _ => ?_).trans
    (signcrypt_blindIntCtxt_avg_le (q := q) g H a pkS pkR B qOps)
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left
    (abs_signcryptBlindCca_sub_nullDec_le g H f a pkS pkR B qOps [] none) ENNReal.toReal_nonneg

end BlindCca

end Cslib.Crypto.AIROM
