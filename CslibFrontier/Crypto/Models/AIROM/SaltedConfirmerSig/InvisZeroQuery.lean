/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDefs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Unconditional Zero-Query (`T = 0`) `BF-ROM` Invisibility / Opacity Bounds

Proves unconditional `(P, 0)`-`BF-ROM` invisibility / opacity bounds against zero-RO-query adaptive
`q`-signing-query distinguishers without the confirmer secret key `skC` (no DDH term and no
generator-bijectivity hypothesis):

* `bfrom_saltedConfirmerInvisRealIdeal_zero_le`: real-vs-random advantage `<= P / |Salt|`.
* `bfrom_saltedConfirmerInvisLR_zero_le`: left-vs-right advantage `<= P / |Salt|` (factor `1`, via
  exact per-salt indistinguishability on every unfixed salt).

For general `T >= 1` conditional DDH reduction steps, see
`CslibFrontier.Crypto.Models.AIROM.SaltedConfirmerSig.InvisDDH`.

## Main results

* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisRealIdeal_zero_le`:
  unconditional `(P, 0)`-`BF-ROM` real-vs-random invisibility bound.
* `Cslib.Crypto.AIROM.SaltedConfirmerSig.bfrom_saltedConfirmerInvisLR_zero_le`: unconditional
  `(P, 0)`-`BF-ROM` left-vs-right invisibility bound.
-/

namespace Cslib.Crypto.AIROM.SaltedConfirmerSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

section ZeroQueryInvis

variable {F G₀ G₁ Gₜ Salt M State Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]

private noncomputable def invisMsgLoop [Fintype G₀] (ideal : Bool) (g₀ : G₀) (g₁ : G₁)
    (sel : Req → M) (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ℕ → List M → ConfirmerInvisReply Salt G₀ State →
      ProbOracleComp (fun _ : M => ConfirmerRoOut G₀ F) Bool
  | rem, log, reply => do
    match ← ProbOracleComp.sample ((B ⟨(skS : F) • g₁, skC • g₀, a, reply⟩).run
        fun q => pure (H0 q)) with
    | .finish b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.sample ($ᵗ F)
        let hOut ← ProbOracleComp.query m
        let sig : ConfirmerSig Salt G₀ := ⟨a, r • g₀, (skS : F) • hOut.1 + r • (skC • g₀)⟩
        invisMsgLoop ideal g₀ g₁ sel fresh skS skC a H0 B rem' (m :: log) (.signReply st' sig)
    | .challenge req st' =>
      if fresh req log then
        let r ← ProbOracleComp.sample ($ᵗ F)
        let cont (v : G₀) : ProbOracleComp (fun _ : M => ConfirmerRoOut G₀ F) Bool :=
          ProbOracleComp.sample (((B ⟨(skS : F) • g₁, skC • g₀, a,
              .challengeReply st' ⟨a, r • g₀, v⟩⟩).run fun q => pure (H0 q)) >>= fun
                | .finish b => pure b
                | _ => pure false)
        if ideal then ProbOracleComp.sample ($ᵗ G₀) >>= cont
        else ProbOracleComp.query (sel req) >>= fun hOut =>
          cont ((skS : F) • hOut.1 + r • (skC • g₀))
      else return false

private theorem eval_invisLoop_zero [Fintype G₀] (ideal : Bool) (g₀ : G₀) (g₁ : G₁)
    (sel : Req → M) (fresh : Req → List M → Bool) (skS : Fˣ) (skC : F) (a : Salt)
    (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (f : M → ConfirmerRoOut G₀ F) {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req}
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    let e : M → ConfirmerRoDomain Salt G₀ G₁ Gₜ M := fun m => (a, ConfirmerRoTag.msg m)
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State),
      ProbComp.eval ((if ideal then saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B rem
          log reply else saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B rem log
          reply).run fun q => pure (Function.extend e f H0 q)) =
        ProbComp.eval ((invisMsgLoop ideal g₀ g₁ sel fresh skS skC a H0 B rem log reply).run
          fun m => pure (f m))
  | rem, log, reply => by
    have he : Function.Injective (fun m : M => (a, ConfirmerRoTag.msg (G₀ := G₀) (G₁ := G₁)
        (Gₜ := Gₜ) m)) := fun _ _ h => by
      have := (Prod.mk.inj h).2
      cases this
      rfl
    have hhead (r : ConfirmerInvisReply Salt G₀ State) :
        ProbComp.eval ((B ⟨(skS : F) • g₁, skC • g₀, a, r⟩).run fun q =>
          pure (Function.extend (fun m => (a, ConfirmerRoTag.msg m)) f H0 q)) =
          ProbComp.eval ((B ⟨(skS : F) • g₁, skC • g₀, a, r⟩).run fun q => pure (H0 q)) :=
      eval_run_eq_of_isQueryBounded_zero (hB _) _ H0
    have hpost (st' : State) (r : F) (v : G₀) :
        ((B ⟨(skS : F) • g₁, skC • g₀, a, .challengeReply st' ⟨a, r • g₀, v⟩⟩).run fun q =>
          pure (Function.extend (fun m => (a, ConfirmerRoTag.msg m)) f H0 q)).eval.bind (fun a2 =>
            ((match a2 with
              | .finish b => pure b
              | _ => pure false : ProbOracleComp
                  (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool).run
              fun q => pure (Function.extend (fun m => (a, ConfirmerRoTag.msg m)) f H0 q)).eval) =
        ((B ⟨(skS : F) • g₁, skC • g₀, a, .challengeReply st' ⟨a, r • g₀, v⟩⟩).run fun q =>
          pure (H0 q)).eval.bind (fun a2 =>
            (match a2 with | .finish b => pure b | _ => pure false : ProbComp Bool).eval) := by
      rw [hhead]
      exact congrArg (PMF.bind _) (funext fun a2 => by cases a2 <;> simp [run_pure])
    rw [invisMsgLoop, run_bind, run_sample, ProbComp.eval_bind]
    cases ideal <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      first | rw [saltedConfirmerInvisRealLoop] | rw [saltedConfirmerInvisIdealLoop]
      rw [run_bind, ProbComp.eval_bind, hhead]
      refine congrArg (PMF.bind _) (funext fun act => ?_)
      cases act with
      | finish _ => simp [run_pure, ProbComp.eval_pure]
      | sign m st' =>
        cases rem with
        | zero => simp [run_pure, ProbComp.eval_pure]
        | succ rem' =>
          simp only [run_bind, run_sample, run_query, pure_bind, he.extend_apply,
            ProbComp.eval_bind, ProbComp.eval_uniform]
          first
          | exact congrArg (PMF.bind _) (funext fun _ =>
              eval_invisLoop_zero false g₀ g₁ sel fresh skS skC a H0 f hB rem' (m :: log) _)
          | exact congrArg (PMF.bind _) (funext fun _ =>
              eval_invisLoop_zero true g₀ g₁ sel fresh skS skC a H0 f hB rem' (m :: log) _)
      | challenge req st' =>
        by_cases hf : fresh req log = true
        · simp only [hf, ↓reduceIte, run_bind, run_sample, run_query, pure_bind, he.extend_apply,
            ProbComp.eval_bind, ProbComp.eval_uniform]
          first
          | exact congrArg (PMF.bind _) (funext fun r =>
              congrArg (PMF.bind _) (funext fun v => hpost st' r v))
          | exact congrArg (PMF.bind _) (funext fun r => hpost st' r _)
        · simp [hf, run_pure, ProbComp.eval_pure])

private theorem cylinderAcc_sample_eq {D R α : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [DecidableEq R] (μ : PMF (D → R)) (J : Finset D) (z : D → R) (p : ProbComp α)
    (f g : α → ProbOracleComp (fun _ : D => R) Bool)
    (h : ∀ v, cylinderAcc μ J z (f v) = cylinderAcc μ J z (g v)) :
    cylinderAcc μ J z (ProbOracleComp.sample p >>= f) =
      cylinderAcc μ J z (ProbOracleComp.sample p >>= g) := by
  induction p using OracleComp.induction with
  | pure v => simpa using h v
  | query_bind m cont ih =>
    have hrew (k : α → ProbOracleComp (fun _ : D => R) Bool) :
        ProbOracleComp.sample (PFunctor.FreeM.bind (OracleComp.query m) cont) >>= k =
          OracleComp.query (Sum.inl m) >>= fun a => ProbOracleComp.sample (cont a) >>= k :=
      (congrArg (· >>= k) (OracleComp.substitute_bind _ _ _)).trans
        (bind_assoc (m := ProbOracleComp (fun _ : D => R)) _ _ _)
    rw [hrew f, hrew g, cylinderAcc_query_inl, cylinderAcc_query_inl]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => ih a)

private theorem cylinderAcc_sample_pure {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] [DecidableEq R] (J : Finset D) (z : D → R) (p : ProbComp Bool) :
    cylinderAcc (uniformOracle D R) J z (ProbOracleComp.sample p) =
      Pr[p] * (1 / (Fintype.card R : ℝ) ^ J.card) := by
  rw [← uniformOracle_cylinder_toReal J z, ← cylinderAcc_pure_true]
  simp only [cylinderAcc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => by
    by_cases hJ : ∀ x ∈ J, H x = z x <;> simp [hJ, run_sample, run_pure, mul_comm]

private theorem cylinderAcc_challenge_real_eq_ideal [Fintype G₀] [DecidableEq G₀] [Fintype M]
    [DecidableEq M] [DecidableEq F] (g₀ : G₀) (skS : Fˣ) (skC r : F) (J : Finset M)
    (z : M → ConfirmerRoOut G₀ F) {m : M} (hm : m ∉ J) (post : G₀ → ProbComp Bool) :
    cylinderAcc (uniformOracle M (ConfirmerRoOut G₀ F)) J z (ProbOracleComp.query m >>=
        fun hOut => ProbOracleComp.sample (post ((skS : F) • hOut.1 + r • (skC • g₀)))) =
      cylinderAcc (uniformOracle M (ConfirmerRoOut G₀ F)) J z
        (ProbOracleComp.sample ($ᵗ G₀) >>= fun v => ProbOracleComp.sample (post v)) := by
  change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) = _
  rw [cylinderAcc_split_coord _ z hm, cylinderAcc_sample_unif_eq]
  simp_rw [cylinderAcc_sample_pure, Finset.card_insert_of_notMem hm, pow_succ]
  let eShift : ConfirmerRoOut G₀ F ≃ ConfirmerRoOut G₀ F :=
    { toFun := fun (g, c) => ((skS : F) • g + r • (skC • g₀), c)
      invFun := fun (v, c) => ((skS : F)⁻¹ • (v - r • (skC • g₀)), c)
      left_inv := fun (_, _) => by simp [add_sub_cancel_right, ← mul_smul]
      right_inv := fun (_, _) => by simp [← mul_smul] }
  let c : ℝ := 1 / ((Fintype.card (ConfirmerRoOut G₀ F) : ℝ) ^ J.card *
    (Fintype.card (ConfirmerRoOut G₀ F) : ℝ))
  rw [Fintype.sum_equiv eShift (fun p => Pr[post ((skS : F) • p.1 + r • (skC • g₀))] * c)
      (fun p => Pr[post p.1] * c) (fun ⟨_, _⟩ => rfl), Fintype.sum_prod_type_right]
  dsimp only [c]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hG0 : (Fintype.card G₀ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := G₀)
  have hF : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [show (Fintype.card (ConfirmerRoOut G₀ F) : ℝ) =
      (Fintype.card G₀ : ℝ) * (Fintype.card F : ℝ) by exact_mod_cast Fintype.card_prod G₀ F]
  field_simp [hG0, hF]

private theorem cylinderAcc_invisMsgLoop_eq_ideal [Fintype G₀] [DecidableEq G₀] [Fintype M]
    [DecidableEq M] [DecidableEq F] (g₀ : G₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (hfresh : ∀ req log, fresh req log = true → sel req ∉ log)
    (skS : Fˣ) (skC : F) (a : Salt) (H0 : ConfirmerRoDomain Salt G₀ G₁ Gₜ M → ConfirmerRoOut G₀ F)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req) :
    ∀ (rem : ℕ) (log : List M) (reply : ConfirmerInvisReply Salt G₀ State)
      (z : M → ConfirmerRoOut G₀ F),
      cylinderAcc (uniformOracle M (ConfirmerRoOut G₀ F)) log.toFinset z
          (invisMsgLoop false g₀ g₁ sel fresh skS skC a H0 B rem log reply) =
        cylinderAcc (uniformOracle M (ConfirmerRoOut G₀ F)) log.toFinset z
          (invisMsgLoop true g₀ g₁ sel fresh skS skC a H0 B rem log reply)
  | rem, log, reply, z => by
    rw [invisMsgLoop, invisMsgLoop]
    refine cylinderAcc_sample_eq _ _ z _ _ _ fun act => ?_
    cases act with
    | finish _ => rfl
    | sign m st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        rw [cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq]
        refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
        change cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _) =
          cylinderAcc _ _ _ (OracleComp.query (Sum.inr m) >>= _)
        by_cases hm : m ∈ log.toFinset
        · rw [cylinderAcc_query_inr_mem _ z hm, cylinderAcc_query_inr_mem _ z hm]
          simpa only [List.toFinset_cons, Finset.insert_eq_of_mem hm] using
            cylinderAcc_invisMsgLoop_eq_ideal g₀ g₁ sel fresh hfresh skS skC a H0 B rem'
              (m :: log) _ z
        · rw [cylinderAcc_split_coord _ z hm, cylinderAcc_split_coord _ z hm]
          refine Finset.sum_congr rfl fun y _ => by
            simpa only [List.toFinset_cons] using cylinderAcc_invisMsgLoop_eq_ideal g₀ g₁ sel
              fresh hfresh skS skC a H0 B rem' (m :: log) _ (Function.update z m y)
    | challenge req st' =>
      by_cases hf : fresh req log = true
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hm : sel req ∉ log.toFinset := fun h => hfresh req log hf (List.mem_toFinset.mp h)
        rw [cylinderAcc_sample_unif_eq, cylinderAcc_sample_unif_eq]
        refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
        exact cylinderAcc_challenge_real_eq_ideal g₀ skS skC r log.toFinset z hm fun v =>
          ((B ⟨(skS : F) • g₁, skC • g₀, a, .challengeReply st' ⟨a, r • g₀, v⟩⟩).run
            fun q => pure (H0 q)) >>= fun | .finish b => pure b | _ => pure false
      · simp [hf]

private theorem good_salt_invis_zero_eq [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
    [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    {P : ℕ} (g₀ : G₀) (g₁ : G₁) (sel : Req → M)
    (fresh : Req → List M → Bool) (hfresh : ∀ req log, fresh req log = true → sel req ∉ log)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (skS : Fˣ) (skC : F) (a : Salt) (ha : a ∉ O.fixed.image Prod.fst) (q : ℕ)
    {B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State Req} (hB : ∀ c, (B c).IsQueryBounded 0) :
    ∑ H, (O.toPMF H).toReal *
        Pr[(saltedConfirmerInvisRealLoop g₀ g₁ sel fresh skS skC a B q [] .start).run
          fun x => pure (H x)] =
      ∑ H, (O.toPMF H).toReal *
        Pr[(saltedConfirmerInvisIdealLoop g₀ g₁ fresh skS skC a B q [] .start).run
          fun x => pure (H x)] := by
  classical
  let e : M → ConfirmerRoDomain Salt G₀ G₁ Gₜ M := fun m => (a, ConfirmerRoTag.msg m)
  have he : Function.Injective e := fun _ _ h => by
    have := (Prod.mk.inj h).2
    cases this
    rfl
  have hfree : ∀ m : M, e m ∉ O.fixed := fun m hm =>
    ha (Finset.mem_image.mpr ⟨(a, .msg m), hm, rfl⟩)
  have hres (p : ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F)
      Bool) :
      ∑ H, (O.toPMF H).toReal * Pr[p.run fun x => pure (H x)] =
        ∑ H0, (O.toPMF H0).toReal * ∑ f : M → ConfirmerRoOut G₀ F,
          (uniformOracle M (ConfirmerRoOut G₀ F) f).toReal *
            Pr[p.run fun x => pure (Function.extend e f H0 x)] := by
    have h1 := O.toPMF_bind_bind_extend he hfree PMF.pure
    simp only [PMF.bind_pure] at h1
    conv_lhs => rw [← h1]
    rw [Probability.PMF.sum_bind_mul]
    refine Finset.sum_congr rfl fun H0 _ => congrArg _ ?_
    simp_rw [Probability.PMF.sum_bind_mul, Probability.PMF.sum_pure_toReal_mul (Finset.mem_univ _)]
  rw [hres, hres]
  refine Finset.sum_congr rfl fun H0 _ => congrArg _ ?_
  have hcyl := cylinderAcc_invisMsgLoop_eq_ideal g₀ g₁ sel fresh hfresh skS skC a H0 B q []
    .start (fun _ => (0, 0))
  simp only [List.toFinset_nil, cylinderAcc_empty, evalAgainstOracle,
    Probability.PMF.bind_apply_toReal] at hcyl
  refine (Finset.sum_congr rfl fun f _ => congrArg _ (congrArg (fun ν : PMF Bool => (ν true).toReal)
    (eval_invisLoop_zero false g₀ g₁ sel fresh skS skC a H0 f hB q [] .start))).trans
    (hcyl.trans (Finset.sum_congr rfl fun f _ => congrArg _
      (congrArg (fun ν : PMF Bool => (ν true).toReal)
        (eval_invisLoop_zero true g₀ g₁ sel fresh skS skC a H0 f hB q [] .start).symm)))

private noncomputable def invisSaltProb [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (loop : Fˣ → F → Salt →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool)
    (a : Salt) : ℝ :=
  (Fintype.card Fˣ : ℝ)⁻¹ * ∑ skS : Fˣ, (Fintype.card F : ℝ)⁻¹ * ∑ skC : F,
    ∑ H, (O.toPMF H).toReal * Pr[(loop skS skC a).run fun x => pure (H x)]

omit [Module F G₀] [AddCommGroup G₁] [Module F G₁] in
private theorem bfrom_invis_zero_salt_diff_le [DecidableEq F] [Fintype G₀] [DecidableEq G₀]
    [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (loop₁ loop₂ : Fˣ → F → Salt →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool)
    (heq : ∀ a, a ∉ O.fixed.image Prod.fst → ∀ skS skC,
      ∑ H, (O.toPMF H).toReal * Pr[(loop₁ skS skC a).run fun x => pure (H x)] =
        ∑ H, (O.toPMF H).toReal * Pr[(loop₂ skS skC a).run fun x => pure (H x)]) :
    (Game.advantage
      (O.toPMF.bind fun H => ProbComp.eval ((do
        let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
        let skC ← ProbOracleComp.sample ($ᵗ F)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        loop₁ skS skC a).run fun x => pure (H x)))
      (O.toPMF.bind fun H => ProbComp.eval ((do
        let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
        let skC ← ProbOracleComp.sample ($ᵗ F)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        loop₂ skS skC a).run fun x => pure (H x))) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  let badSalts : Finset Salt := O.fixed.image Prod.fst
  have hFne : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  have hU : (Fintype.card Fˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := Fˣ)
  have havg (loop : Fˣ → F → Salt →
      ProbOracleComp (fun _ : ConfirmerRoDomain Salt G₀ G₁ Gₜ M => ConfirmerRoOut G₀ F) Bool) :
      ((O.toPMF.bind fun H => ProbComp.eval ((do
        let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
        let skC ← ProbOracleComp.sample ($ᵗ F)
        let a ← ProbOracleComp.sample ($ᵗ Salt)
        loop skS skC a).run fun x => pure (H x))) true).toReal =
      (Fintype.card Salt : ℝ)⁻¹ * ∑ a : Salt, invisSaltProb O loop a := by
    simp only [invisSaltProb, Probability.PMF.bind_apply_toReal]
    simp_rw [run_bind, run_sample, ProbComp.probability_bind, ProbComp.eval_uniform,
      Probability.PMF.uniformOfFintype_apply_toReal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun skS _ => Finset.sum_comm.trans
      ((Finset.sum_congr rfl fun skC _ => Finset.sum_comm).trans Finset.sum_comm)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun skS _ =>
      Finset.sum_congr rfl fun skC _ => Finset.sum_congr rfl fun H _ => by ring
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability, havg, havg,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (g := fun a => if a ∈ badSalts then (1 : ℝ) else 0) fun a _ => ?_))
    (by positivity)).trans ?_
  · by_cases ha : a ∈ badSalts
    · rw [ite_eq_left ha]
      have h01 (loop) : 0 ≤ invisSaltProb O loop a ∧ invisSaltProb O loop a ≤ 1 := by
        unfold invisSaltProb
        refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)), ?_⟩
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ =>
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ =>
            (Finset.sum_le_sum (g := fun H => (O.toPMF H).toReal) fun _ _ =>
              mul_le_of_le_one_right ENNReal.toReal_nonneg
                (Probability.PMF.toReal_apply_le_one _ _)).trans_eq (Probability.PMF.sum_toReal _))
            (by positivity)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_one, inv_mul_cancel₀ hFne])) (by positivity)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hU]
      exact abs_sub_le_iff.mpr ⟨by linarith [(h01 loop₁).2, (h01 loop₂).1],
        by linarith [(h01 loop₁).1, (h01 loop₂).2]⟩
    · rw [ite_eq_right ha]
      have hsub : invisSaltProb O loop₁ a - invisSaltProb O loop₂ a = 0 := by
        unfold invisSaltProb
        exact sub_eq_zero.mpr (congrArg _ (Finset.sum_congr rfl fun skS _ =>
          congrArg _ (Finset.sum_congr rfl fun skC _ => heq a ha skS skC)))
      rw [hsub, abs_zero]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      inv_mul_eq_div]
    gcongr
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le

/-- **Unconditional Zero-Query (`T = 0`) `BF-ROM` Real-vs-Random Invisibility.** Against any
`P`-bit-fixing oracle `O`, any `0`-RO-query adaptive `q`-signing-query distinguisher without `skC`
has real-vs-random invisibility advantage at most `P / |Salt|` (no DDH term and no
generator-bijectivity hypothesis). -/
public theorem bfrom_saltedConfirmerInvisRealIdeal_zero_le [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State M) (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedConfirmerInvisRealExp g₀ g₁ q) B)
      (bfromGame O (saltedConfirmerInvisIdealExp g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  unfold bfromGame evalAgainstOracle saltedConfirmerInvisRealExp saltedConfirmerInvisIdealExp
    saltedConfirmerInvisSelExp saltedConfirmerInvisIdealSelExp
  exact bfrom_invis_zero_salt_diff_le O _ _ fun a ha skS skC =>
    good_salt_invis_zero_eq g₀ g₁ id (fun m log => decide (m ∉ log))
      (fun _ _ h => decide_eq_true_eq.mp h) O skS skC a ha q hB

/-- **Unconditional Zero-Query (`T = 0`) `BF-ROM` Left-vs-Right Invisibility.** Against any
`P`-bit-fixing oracle `O`, any `0`-RO-query adaptive `q`-signing-query distinguisher without `skC`
has left-vs-right invisibility advantage at most `P / |Salt|` (factor `1`, via exact per-salt
indistinguishability on every unfixed salt). -/
public theorem bfrom_saltedConfirmerInvisLR_zero_le [DecidableEq F] [Fintype G₀]
    [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁] [Fintype Gₜ] [DecidableEq Gₜ]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M] {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (q : ℕ)
    (O : BitFixingOracle (ConfirmerRoDomain Salt G₀ G₁ Gₜ M) (ConfirmerRoOut G₀ F) P)
    (B : ConfirmerInvisOnline F G₀ G₁ Gₜ Salt M State (ConfirmerMsgPair M))
    (hB : ∀ c, (B c).IsQueryBounded 0) :
    (Game.advantage (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ false q) B)
      (bfromGame O (saltedConfirmerInvisLRExp g₀ g₁ true q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
  unfold bfromGame evalAgainstOracle saltedConfirmerInvisLRExp saltedConfirmerInvisSelExp
  exact bfrom_invis_zero_salt_diff_le O _ _ fun a ha skS skC =>
    (good_salt_invis_zero_eq g₀ g₁ (fun p : ConfirmerMsgPair M => p.left)
      (fun p log => decide (p.left ∉ log ∧ p.right ∉ log))
      (fun _ _ h => (decide_eq_true_eq.mp h).1) O skS skC a ha q hB).trans
    (good_salt_invis_zero_eq g₀ g₁ (fun p : ConfirmerMsgPair M => p.right)
      (fun p log => decide (p.left ∉ log ∧ p.right ∉ log))
      (fun _ _ h => (decide_eq_true_eq.mp h).2) O skS skC a ha q hB).symm

end ZeroQueryInvis

end Cslib.Crypto.AIROM.SaltedConfirmerSig
