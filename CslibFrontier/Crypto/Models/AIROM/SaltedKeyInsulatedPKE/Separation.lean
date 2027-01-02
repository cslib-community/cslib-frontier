/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.AIROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.BFROM
import CslibFrontier.Crypto.Models.AIROM.SaltedKeyInsulatedPKE.HitOWF
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Data.BitString.FiniteEncoding
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break, Separation, and Non-Vacuity Witnesses

Without salt (`Salt = Unit`), an offline preprocessing adversary storing the one-bit mask table
`(pk_t, c) |-> H (Sum.inr ((), t0, pk_t, invFun (f pk_t) c)) 0` for a single fixed period `t0` in
`S >= |PKt| * |C|` bits (encoded via `BitString.fintypeEncodingOfCardLe`) breaks the scheme with
zero online random-oracle queries and zero corruption queries, achieving exact advantage `1 / 2`
in real-vs-ideal (and IND$-CPA for bijective `f`) and `1` in left-vs-right IND-CPA.

In contrast, for `Period = Fin 2`, `PKt = Bool`, `R = C = BitString 2`, `K = BitString 8`,
`kLen = 2`, `mLen = 1`, `S = 8`, `q = 1`, and `T = 0`, every `(8, 0)`-`AI-ROM` adversary against
`Salt = BitString 20` achieves advantage strictly below `1 / 4` in both games.

Closed `private example` witnesses at the bottom of the file exercise every public security game
and `T = 1` execution path.
-/

namespace Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Unsalted Zero-RO-Query Preprocessing Attack -/

section UnsaltedAttack

variable {K Period PKt R C Req : Type} {kLen mLen S : ℕ}

private theorem card_table_le [Fintype PKt] [DecidableEq PKt] [Fintype C] [DecidableEq C]
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    Fintype.card (PKt × C → Bool) ≤ 2 ^ S := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool]
  exact Nat.pow_le_pow_right two_pos hS

private noncomputable def unsaltedKITable [Nonempty R]
    (f : PKt → R → C) (t0 : Period)
    (H : KIDomain Unit K Period PKt R → BitString kLen) (hk : 0 < kLen) : PKt × C → Bool :=
  open scoped Classical in
  fun p => H (Sum.inr ((), t0, p.1, Function.invFun (f p.1) p.2)) ⟨0, hk⟩

/-- Zero-RO-query preprocessing adversary against the unsalted (`Salt = Unit`) key-insulated PKE
scheme using `S >= |PKt| * |C|` advice bits. -/
public noncomputable def unsaltedKITableAdversary
    [Fintype PKt] [DecidableEq PKt] [Nonempty R] [Fintype C] [DecidableEq C]
    (f : PKt → R → C) (t0 : Period) (req : Req)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    KIAdversary Unit K Period PKt R C Unit Req kLen (mLen + 1) S where
  preprocess H :=
    if hk : 0 < kLen then
      BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)
        (unsaltedKITable f t0 H hk)
    else fun _ => false
  online σ obs :=
    open scoped Classical in
    match obs with
    | (_, _, none) => pure (.challenge t0 req ())
    | (_, pk, some ((), Sum.inr ct)) =>
      let tbl := Function.invFun
        (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
      pure (.guess (ct.body 0 == tbl (pk t0, ct.head)))
    | (_, _, some ((), Sum.inl _)) => pure (.guess false)

/-- `unsaltedKITableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedKITableAdversary
    [Fintype PKt] [DecidableEq PKt] [Nonempty R] [Fintype C] [DecidableEq C]
    (f : PKt → R → C) (t0 : Period) (req : Req)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS).IsQueryBounded
      0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ obs => by
    rcases obs with ⟨_, _, none | ⟨⟨⟩, _ | _⟩⟩ <;>
      dsimp only [unsaltedKITableAdversary] <;> exact .pure _ 0

private theorem succProb_unsalted_realSel_eq
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Period] [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (derivePK : BitString kLen → PKt) {f : PKt → R → C} (hm : mLen + 1 ≤ kLen)
    (hinj : ∀ pk' : PKt, Function.Injective (f pk'))
    (sel : Req → BitString (mLen + 1)) (q : ℕ) (t0 : Period) (req : Req)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (Game.succProbability (airomGame (kiRealSelExp derivePK f hm sel q)
      (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  have hk : 0 < kLen := Nat.lt_of_lt_of_le (Nat.succ_pos mLen) hm
  have hgame : airomGame (kiRealSelExp derivePK f hm sel q)
      (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS) =
      PMF.pure (!sel req 0) := by
    unfold airomGame kiRealSelExp kiRealBody unsaltedKITableAdversary
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
      fun H _ => ?_).trans (PMF.bind_const _ _)
    simp only [hk, ↓reduceDIte, run_bind, run_sample, run_kiPublicKeyM,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.pure_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
      fun () _ => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
        fun sk _ => (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure (!sel req 0))
          fun r _ => ?_).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
        (PMF.bind_const _ _)
    let pk := kiPublicKey derivePK H () sk
    let tbl := Function.invFun
      (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS))
      (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)
        (unsaltedKITable f t0 H hk))
    rw [kiPreLoop]
    simp only [pure_bind, Finset.notMem_empty, ↓reduceIte, run_pure, ProbComp.eval_pure,
      PMF.pure_bind, run_bind, run_query]
    rw [kiPostLoop]
    have hinv : tbl = unsaltedKITable f t0 H hk :=
      Function.leftInverse_invFun
        (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)).injective _
    have htbl : unsaltedKITable f t0 H hk (pk t0, f (pk t0) r) =
        H (Sum.inr ((), t0, pk t0, r)) ⟨0, hk⟩ := by
      simp [unsaltedKITable, Function.leftInverse_invFun (hinj _) r]
    have hbit : (sel req + truncBits hm (H (Sum.inr ((), t0, pk t0, r)))) 0 =
        xor (sel req 0) (H (Sum.inr ((), t0, pk t0, r)) ⟨0, hk⟩) := rfl
    dsimp only [pk, tbl] at hinv htbl hbit
    simp only [pure_bind, run_pure, ProbComp.eval_pure]
    rw [hinv, htbl, hbit]
    cases sel req 0 <;>
      cases H (Sum.inr ((), t0, kiPublicKey derivePK H () sk t0, r)) ⟨0, hk⟩ <;> rfl
  rw [hgame, Game.coe_succProbability]
  cases sel req 0 <;> simp

private theorem eval_unsalted_blind_body
    [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Nonempty R] [Fintype C] [DecidableEq C]
    (H : KIDomain Unit K Period PKt R → BitString kLen)
    (g : Period → BitString kLen) (derivePK : BitString kLen → PKt)
    (f : PKt → R → C) (t0 : Period) (req : Req)
    (hS : Fintype.card PKt * Fintype.card C ≤ S)
    (σ : BitString S) (q : ℕ) (a : Unit) (head : Period → C) (u : BitString (mLen + 1))
    (cont : Bool ⊕ (ℕ × Period × Req × Unit) →
      ProbOracleComp (fun _ : KIDomain Unit K Period PKt R => BitString kLen) Bool)
    (hcont : ∀ qRem tStar req' st, cont (Sum.inr (qRem, tStar, req', st)) =
      kiPostLoop (fun t => pure (g t))
        ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS).online σ)
        a (fun t => derivePK (g t)) tStar qRem
        (some (st, Sum.inr ⟨tStar, head tStar, u⟩))) :
    ((ProbComp.eval ((kiPreLoop (fun t => pure (g t))
      ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS).online σ)
      a (fun t => derivePK (g t)) q ∅ none).run fun x => pure (H x))).bind fun res =>
      ProbComp.eval ((cont res).run fun x => pure (H x))) =
    PMF.pure (u 0 == Function.invFun
      (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
      (derivePK (g t0), head t0)) := by
  rw [kiPreLoop]
  simp only [unsaltedKITableAdversary, pure_bind, Finset.notMem_empty, ↓reduceIte,
    run_pure, ProbComp.eval_pure, PMF.pure_bind, hcont]
  rw [kiPostLoop]
  simp only [pure_bind, run_pure, ProbComp.eval_pure]

private theorem succProb_unsalted_ideal_eq
    [Fintype K] [DecidableEq K]
    [Fintype Period] [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (derivePK : BitString kLen → PKt) (f : PKt → R → C)
    (q : ℕ) (t0 : Period) (req : Req)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (Game.succProbability (kiIdealGame derivePK f q
      (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS)) : ℝ) =
      1 / 2 := by
  have hrun (H : KIDomain Unit K Period PKt R → BitString kLen) :
      ProbComp.eval ((kiIdealExp derivePK f q
        ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS).online
          ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS).preprocess
            H))).run fun x => pure (H x)) true = 2⁻¹ := by
    simp only [kiIdealExp, kiBlindBody, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    let σ := (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req
      hS).preprocess H
    have hinner (g : Period → BitString kLen) (r : R) :
        ((PMF.uniformOfFintype (BitString (mLen + 1))).bind fun u =>
          PMF.pure (u 0 == Function.invFun
            (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
            (derivePK (g t0), f (derivePK (g t0)) r))) true = 2⁻¹ :=
      pmf_uniform_first_bit_beq (mLen := mLen) _
    have h1 (g : Period → BitString kLen) :
        ((PMF.uniformOfFintype R).bind fun r =>
          (PMF.uniformOfFintype (BitString (mLen + 1))).bind fun u =>
            PMF.pure (u 0 == Function.invFun
              (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
              (derivePK (g t0), f (derivePK (g t0)) r))) true = 2⁻¹ := by
      rw [PMF.bind_apply]
      simp_rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hreduce :
        ((PMF.uniformOfFintype Unit).bind fun a =>
          (PMF.uniformOfFintype (Period → BitString kLen)).bind fun g =>
            (PMF.uniformOfFintype R).bind fun r =>
              (PMF.uniformOfFintype (BitString (mLen + 1))).bind fun u =>
                PMF.pure (u 0 == Function.invFun
                  (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
                  (derivePK (g t0), f (derivePK (g t0)) r))) true = 2⁻¹ := by
      have h2 :
          ((PMF.uniformOfFintype (Period → BitString kLen)).bind fun g =>
            (PMF.uniformOfFintype R).bind fun r =>
              (PMF.uniformOfFintype (BitString (mLen + 1))).bind fun u =>
                PMF.pure (u 0 == Function.invFun
                  (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
                  (derivePK (g t0), f (derivePK (g t0)) r))) true = 2⁻¹ := by
        rw [PMF.bind_apply]
        simp_rw [h1, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [PMF.bind_apply]
      simp_rw [h2, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    refine (congrArg (fun ν : Game => ν true) ?_).trans hreduce
    refine congrArg (PMF.bind (PMF.uniformOfFintype Unit)) (funext fun a =>
      congrArg (PMF.bind (PMF.uniformOfFintype (Period → BitString kLen))) (funext fun g =>
        congrArg (PMF.bind (PMF.uniformOfFintype R)) (funext fun r =>
          congrArg (PMF.bind (PMF.uniformOfFintype (BitString (mLen + 1)))) (funext fun u =>
            eval_unsalted_blind_body H g derivePK f t0 req hS
              ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req
                hS).preprocess H) q a (fun t => f (derivePK (g t)) r) u _
              fun _ _ _ _ => rfl))))
  rw [Game.coe_succProbability, kiIdealGame, airomGame, PMF.bind_apply]
  simp_rw [hrun, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  norm_num

/-- **Unsalted Real-vs-Ideal Break.** Exact advantage `1 / 2` with `S >= |PKt| * |C|` bits and zero
online RO queries. -/
public theorem advantage_unsaltedKITableAdversary_realIdeal_eq
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Period] [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (derivePK : BitString kLen → PKt) {f : PKt → R → C} (hm : mLen + 1 ≤ kLen)
    (hinj : ∀ pk' : PKt, Function.Injective (f pk')) (q : ℕ) (t0 : Period)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (Game.advantage
      (kiRealGame derivePK f hm q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false) hS))
      (kiIdealGame derivePK f q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false) hS)) : ℝ) = 1 / 2 := by
  let req : BitString (mLen + 1) := fun _ => false
  have hR := succProb_unsalted_realSel_eq (K := K) (kLen := kLen) (mLen := mLen) derivePK hm hinj
    id q t0 req hS
  have hI := succProb_unsalted_ideal_eq (K := K) (kLen := kLen) (mLen := mLen) derivePK f q t0
    req hS
  rw [Game.coe_advantage, show (Game.succProbability (kiRealGame derivePK f hm q _) : ℝ) = 1
    from by
      have hreal : (kiRealExp derivePK f hm q :
          KIOnline Unit K Period PKt R C Unit (BitString (mLen + 1)) kLen (mLen + 1) → _) =
          kiRealSelExp derivePK f hm id q := rfl
      simpa only [kiRealGame, hreal, id_eq, req, Bool.false_eq_true, ↓reduceIte] using hR,
    hI]
  norm_num

/-- **Unsalted IND$-CPA Break.** Exact advantage `1 / 2` against `kiUniformGame` for bijective
`f (derivePK s)`. -/
public theorem advantage_unsaltedKITableAdversary_realUniform_eq
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Period] [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C] [DecidableEq C] [Nonempty C]
    (derivePK : BitString kLen → PKt) {f : PKt → R → C} (hm : mLen + 1 ≤ kLen)
    (hbij : ∀ s : BitString kLen, Function.Bijective (f (derivePK s)))
    (hinj : ∀ pk' : PKt, Function.Injective (f pk')) (q : ℕ) (t0 : Period)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (Game.advantage
      (kiRealGame derivePK f hm q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false) hS))
      (kiUniformGame derivePK q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false) hS)) : ℝ) = 1 / 2 := by
  let req : BitString (mLen + 1) := fun _ => false
  have hunif : kiUniformGame derivePK q
      (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS) =
      kiIdealGame derivePK f q
      (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req hS) := by
    refine congrArg (PMF.bind _) (funext fun H => ?_)
    simp only [kiUniformExp, kiIdealExp, kiBlindBody, run_bind,
      run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind (PMF.uniformOfFintype Unit)) (funext fun () =>
      congrArg (PMF.bind (PMF.uniformOfFintype (Period → BitString kLen))) (funext fun g => ?_))
    have hm_eq := Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.ofBijective (f (derivePK (g t0))) (hbij (g t0)))
    let σ := (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req
      hS).preprocess H
    let k (y : C) : Game := (PMF.uniformOfFintype (BitString (mLen + 1))).bind fun u =>
      PMF.pure (u 0 == Function.invFun
        (BitString.fintypeEncodingOfCardLe (PKt × C → Bool) (card_table_le hS)) σ
        (derivePK (g t0), y))
    have hmid : (PMF.uniformOfFintype C).bind k =
        (PMF.uniformOfFintype R).bind fun r => k (f (derivePK (g t0)) r) := by
      simpa only [PMF.bind_map, Function.comp_def, Equiv.ofBijective_apply] using
        congrArg (fun ν => ν.bind k) hm_eq.symm
    refine (congrArg (PMF.bind (PMF.uniformOfFintype C)) (funext fun y =>
      congrArg (PMF.bind (PMF.uniformOfFintype (BitString (mLen + 1)))) (funext fun u =>
        eval_unsalted_blind_body H g derivePK f t0 req hS
          ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req
            hS).preprocess H) q () (fun _ => y) u _ fun _ _ _ _ => rfl))).trans
      (hmid.trans (congrArg (PMF.bind (PMF.uniformOfFintype R)) (funext fun r =>
        congrArg (PMF.bind (PMF.uniformOfFintype (BitString (mLen + 1)))) (funext fun u =>
          (eval_unsalted_blind_body H g derivePK f t0 req hS
            ((unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0 req
              hS).preprocess H) q () (fun t => f (derivePK (g t)) r) u _
            fun _ _ _ _ => rfl).symm))))
  rw [hunif]
  exact advantage_unsaltedKITableAdversary_realIdeal_eq derivePK hm hinj q t0 hS

/-- **Unsalted Left-vs-Right IND-CPA Break.** Exact advantage `1` with `S >= |PKt| * |C|` bits and
zero online RO queries. -/
public theorem advantage_unsaltedKITableAdversary_lr_eq
    [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype Period] [DecidableEq Period] [Fintype PKt] [DecidableEq PKt]
    [Fintype R] [Nonempty R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (derivePK : BitString kLen → PKt) {f : PKt → R → C} (hm : mLen + 1 ≤ kLen)
    (hinj : ∀ pk' : PKt, Function.Injective (f pk')) (q : ℕ) (t0 : Period)
    (hS : Fintype.card PKt * Fintype.card C ≤ S) :
    (Game.advantage
      (kiLRGame derivePK f hm false q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS))
      (kiLRGame derivePK f hm true q
        (unsaltedKITableAdversary (K := K) (kLen := kLen) (mLen := mLen) f t0
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS)) : ℝ) = 1 := by
  let req : BitString (mLen + 1) × BitString (mLen + 1) := (fun _ => false, fun _ => true)
  have hL := succProb_unsalted_realSel_eq (K := K) (kLen := kLen) (mLen := mLen) derivePK hm hinj
    Prod.fst q t0 req hS
  have hR := succProb_unsalted_realSel_eq (K := K) (kLen := kLen) (mLen := mLen) derivePK hm hinj
    Prod.snd q t0 req hS
  rw [Game.coe_advantage,
    show (Game.succProbability (kiLRGame derivePK f hm false q _) : ℝ) = 1 from by
      have hl : (kiLRExp derivePK f hm false q :
          KIOnline Unit K Period PKt R C Unit (BitString (mLen + 1) × BitString (mLen + 1))
            kLen (mLen + 1) → _) = kiRealSelExp derivePK f hm Prod.fst q := rfl
      simpa only [kiLRGame, hl, req, Bool.false_eq_true, ↓reduceIte] using hL,
    show (Game.succProbability (kiLRGame derivePK f hm true q _) : ℝ) = 0 from by
      have hr : (kiLRExp derivePK f hm true q :
          KIOnline Unit K Period PKt R C Unit (BitString (mLen + 1) × BitString (mLen + 1))
            kLen (mLen + 1) → _) = kiRealSelExp derivePK f hm Prod.snd q := rfl
      simpa only [kiLRGame, hr, req, ↓reduceIte] using hR]
  norm_num

end UnsaltedAttack

/-! ### Concrete Salted-vs-Unsalted Separation and Non-Vacuity Witnesses -/

private def sepFlip (pk' : Bool) (r : BitString 2) : BitString 2 :=
  if pk' then r + (fun _ => true) else r

private theorem sepFlip_bijective (pk' : Bool) : Function.Bijective (sepFlip pk') := by
  cases pk'
  · exact Function.bijective_id
  · refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun r₁ r₂ h => ?_, rfl⟩
    funext i
    have hi := congrFun h i
    change xor (r₁ i) true = xor (r₂ i) true at hi
    cases hr₁ : r₁ i <;> cases hr₂ : r₂ i <;> simp_all

private theorem sep_arith {adv : ℝ}
    (h : adv ≤ (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (BitString 8) : ℝ)) +
      (4096 : ℝ) / ((Fintype.card (BitString 20) : ℝ) * (Fintype.card (BitString 2) : ℝ)) +
      2 * Real.log 2 * ((8 : ℝ) + 4) * ((Fintype.card (Fin 2) + 1 + 1 : ℕ) : ℝ) / (4096 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
  have hSalt : Fintype.card (BitString 20) = 2 ^ 20 := BitString.card
  have hK : Fintype.card (BitString 8) = 256 := by norm_num [BitString.card]
  have hR : Fintype.card (BitString 2) = 4 := by norm_num [BitString.card]
  have hP : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by norm_num [Real.rpow_neg zero_le_two]
  rw [hSalt, hK, hR, hP, h2pow] at h
  linarith

/-- **Salted vs. Unsalted Key-Insulated PKE Separation Witness.** On `Period = Fin 2`,
`PKt = Bool`, `R = C = BitString 2`, `K = BitString 8`, `kLen = 2`, `mLen = 1`, `derivePK s = s 0`,
`f pk' r = if pk' then r + 1 else r`, `S = 8`, `q = 1`, and `T = 0`:
unsalted (`Salt = Unit`) achieves exact advantage `1 / 2` (real-vs-ideal and IND$-CPA) and `1`
(left-vs-right), whereas every `(8, 0)`-`AI-ROM` adversary against `Salt = BitString 20` achieves
advantage strictly below `1 / 4` in both games. -/
public theorem salted_vs_unsalted_key_insulated_pke_separation :
    let derivePK : BitString 2 → Bool := fun s => s 0
    let flip : Bool → BitString 2 → BitString 2 :=
      fun pk' r => if pk' then r + (fun _ => true) else r
    (∃ (hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8),
      (unsaltedKITableAdversary (K := BitString 8) (kLen := 2) (mLen := 0) flip (0 : Fin 2)
        (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (kiRealGame derivePK flip (by decide : 1 ≤ 2) 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false) hS))
        (kiIdealGame derivePK flip 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (kiRealGame derivePK flip (by decide : 1 ≤ 2) 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false) hS))
        (kiUniformGame derivePK 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (kiLRGame derivePK flip (by decide : 1 ≤ 2) false 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS))
        (kiLRGame derivePK flip (by decide : 1 ≤ 2) true 1
          (unsaltedKITableAdversary (K := BitString 8) (mLen := 0) flip (0 : Fin 2)
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : KIAdversary (BitString 20) (BitString 8) (Fin 2) Bool (BitString 2) (BitString 2)
        State (BitString 1) 2 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (kiRealGame derivePK flip (by decide : 1 ≤ 2) 1 A)
        (kiIdealGame derivePK flip 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : KIAdversary (BitString 20) (BitString 8) (Fin 2) Bool (BitString 2) (BitString 2)
        State (BitString 1 × BitString 1) 2 1 8),
      A.IsQueryBounded 0 →
      (Game.advantage (kiLRGame derivePK flip (by decide : 1 ≤ 2) false 1 A)
        (kiLRGame derivePK flip (by decide : 1 ≤ 2) true 1 A) : ℝ) < 1 / 4) := by
  intro derivePK flip
  have hS : Fintype.card Bool * Fintype.card (BitString 2) ≤ 8 := by norm_num [BitString.card]
  have hinj : ∀ pk' : Bool, Function.Injective (flip pk') := fun pk' =>
    (sepFlip_bijective pk').injective
  have hbij : ∀ s : BitString 2, Function.Bijective (flip (derivePK s)) := fun s =>
    sepFlip_bijective (derivePK s)
  exact ⟨⟨hS, isQueryBounded_unsaltedKITableAdversary flip 0 _ hS,
    advantage_unsaltedKITableAdversary_realIdeal_eq derivePK (by decide : 1 ≤ 2) hinj 1 0 hS,
    advantage_unsaltedKITableAdversary_realUniform_eq derivePK (by decide : 1 ≤ 2) hbij hinj 1 0
      hS,
    advantage_unsaltedKITableAdversary_lr_eq derivePK (by decide : 1 ≤ 2) hinj 1 0 hS⟩,
    fun A hA => sep_arith <| by
      simpa only [Nat.cast_ofNat] using airom_kiRealIdeal_zero_le (P := 4096) derivePK flip
        (by decide : 1 ≤ 2) A hA (by norm_num) (slack := 4) (by norm_num),
    fun A hA => sep_arith <| by
      simpa only [Nat.cast_ofNat] using airom_kiLR_zero_le (P := 4096) derivePK flip
        (by decide : 1 ≤ 2) A hA (by norm_num) (slack := 4) (by norm_num)⟩

/-! ### Closed Non-Vacuity and `T = 1` Winning Witnesses -/

/-- Non-vacuity witness: key-update correctness, epoch independence, and exact period decryption
correctness on `sepFlip`. -/
private example (H : KIDomain (BitString 4) (BitString 8) (Fin 2) Bool (BitString 2) → BitString 2)
    (a : BitString 4) (sk : BitString 8) (r : BitString 2) (m : BitString 1) :
    let derivePK : BitString 2 → Bool := fun s => s 0
    let inv : BitString 2 → BitString 2 → BitString 2 := fun s c => sepFlip (s 0) c
    kiApplyUpdate (kiEpochKey H a sk 0) (kiKeyUpdate H a sk 0 1) = kiEpochKey H a sk 1 ∧
      kiApplyUpdate (kiEpochKey H a sk 0) (kiKeyUpdate H a sk 0 1) =
        kiApplyUpdate (kiEpochKey H a sk 1) (kiKeyUpdate H a sk 1 1) ∧
      kiDecrypt derivePK inv (by decide : 1 ≤ 2) H a (kiEpochKey H a sk 0) 0
        (kiEncrypt sepFlip (by decide : 1 ≤ 2) H a (kiPublicKey derivePK H a sk) 0 r m) = some m ∧
      kiDecrypt derivePK inv (by decide : 1 ≤ 2) H a (kiEpochKey H a sk 1) 1
        (kiEncrypt sepFlip (by decide : 1 ≤ 2) H a (kiPublicKey derivePK H a sk) 0 r m) = none := by
  intro derivePK inv
  refine ⟨kiApplyUpdate_keyUpdate H a sk 0 1, kiKeyUpdate_epoch_indep H a sk 0 1 1,
    kiDecrypt_encrypt_self derivePK sepFlip inv _ H a sk 0 r m ?_,
    kiDecrypt_encrypt_ne derivePK sepFlip inv _ H a sk (by decide) r m⟩
  change sepFlip (kiEpochKey H a sk 0 0) (sepFlip (kiEpochKey H a sk 0 0) r) = r
  cases h : kiEpochKey H a sk 0 0
  · rfl
  · funext i
    change xor (xor (r i) true) true = r i
    cases r i <;> rfl

private theorem eval_log_query_then_true {Salt K Period PKt R : Type} {kLen : ℕ}
    (H : KIDomain Salt K Period PKt R → BitString kLen)
    (q : KIDomain Salt K Period PKt R) :
    ProbComp.eval
      (((simulateState logHandler
        (ProbOracleComp.query q >>= fun _ => pure true)).run []).run fun x => pure (H x)) =
    PMF.pure (true, [(q, H q)]) := by
  have hrun :
      ((simulateState logHandler (ProbOracleComp.query q >>= fun _ => pure true)).run []).run
        (fun x => pure (H x)) =
      (runLog (ProbOracleComp.query q >>= fun _ => pure true) fun x => pure (H x)) :=
    run_simulateState_log _ _
  rw [hrun]
  simp only [runLog, runState_bind, runState_query, runState_pure, StateT.run_bind,
    StateT.run_pure, map_eq_pure_bind, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  change (ProbComp.eval (pure (H q, [(q, H q)]))).bind (fun a => PMF.pure (true, a.2)) = _
  simp only [ProbComp.eval_pure, PMF.pure_bind]

/-- Closed `T = 1` non-vacuity and winning witness for `kiSeedHitExp`, `kiPostHitExp`,
`kiInvertExp`, `kiPostInvertExp`, and `kiSinglePeriodOWFExp`. -/
private example :
    let O : BitFixingOracle (KIDomain Unit Unit (Fin 2) Bool Unit) (BitString 1) 0 :=
      { fixed := ∅, card_le := le_rfl, vals := fun _ => fun _ => false }
    let B : KIOnline Unit Unit (Fin 2) Bool Unit Unit Unit Unit 1 1 := fun obs =>
      match obs.2.2 with
      | none => pure (.challenge 0 () ())
      | some ((), Sum.inr _) =>
        ProbOracleComp.query (Sum.inr ((), 0, false, ())) >>= fun _ => pure (.guess true)
      | some ((), Sum.inl _) => pure (.guess false)
    (∀ obs, (B obs).IsQueryBounded 1) ∧
      Game.succProbability (bfromGame O (kiSeedHitExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 ∧
      Game.succProbability (bfromGame O (kiPostHitExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 ∧
      Game.succProbability (bfromGame O (kiInvertExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 ∧
      Game.succProbability (bfromGame O (kiPostInvertExp (fun _ => false) (fun _ _ => ()) 1) B) =
        1 ∧
      (Game.succProbability
        (bfromGame O (kiSinglePeriodOWFExp (fun _ => false) (fun _ _ => ()) 1) B) : ℝ) = 1 / 2 := by
  intro O B
  have hB : ∀ obs, (B obs).IsQueryBounded 1 := fun obs => by
    rcases obs with ⟨_, _, none | ⟨⟨⟩, _ | _⟩⟩
    · exact .pure _ 1
    · exact .pure _ 1
    · exact ((IsQueryBounded.query _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  have hpost_eq : Game.succProbability
      (bfromGame O (kiPostInvertExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 := by
    have hgm : bfromGame O (kiPostInvertExp (fun _ => false) (fun _ _ => ()) 1) B =
        PMF.pure true := by
      rw [bfromGame, evalAgainstOracle, kiPostInvertExp]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
              (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_)
                |>.trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
      rw [kiPreLoop]; simp only [B, run_bind, run_pure, pure_bind, Finset.notMem_empty, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      rw [kiPostLoop]
      simp only [bind_assoc, pure_bind]
      rw [eval_log_query_then_true]
      simp only [PMF.pure_bind, List.findSome?_cons, and_self, ↓reduceIte,
        run_pure, ProbComp.eval_pure, decide_true]
    simp [hgm, Game.succProbability]
  have hpostHit : Game.succProbability
      (bfromGame O (kiPostHitExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 := by
    have hgm : bfromGame O (kiPostHitExp (fun _ => false) (fun _ _ => ()) 1) B = PMF.pure true := by
      rw [bfromGame, evalAgainstOracle, kiPostHitExp]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
              (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_)
                |>.trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
      rw [kiPreLoop]; simp only [B, run_bind, run_pure, pure_bind, Finset.notMem_empty, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      rw [kiPostLoop]
      simp only [bind_assoc, pure_bind]
      rw [eval_log_query_then_true]
      simp only [PMF.pure_bind, List.any_cons, and_self, decide_true, Bool.true_or]
    simp [hgm, Game.succProbability]
  have hseed : Game.succProbability
      (bfromGame O (kiSeedHitExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 := by
    have hgm : bfromGame O (kiSeedHitExp (fun _ => false) (fun _ _ => ()) 1) B = PMF.pure true := by
      rw [bfromGame, evalAgainstOracle, kiSeedHitExp]
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
          (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
            (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun () _ =>
              (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_)
                |>.trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
      rw [kiBlindBody, kiPreLoop]
      simp only [B, Finset.notMem_empty, ↓reduceIte, pure_bind]
      rw [kiPostLoop]
      simp only [bind_assoc, pure_bind]
      rw [eval_log_query_then_true]
      simp only [PMF.pure_bind, List.any_cons, and_self, decide_true, Bool.true_or,
        run_pure, ProbComp.eval_pure]
    simp [hgm, Game.succProbability]
  have hinv : Game.succProbability
      (bfromGame O (kiInvertExp (fun _ => false) (fun _ _ => ()) 1) B) = 1 :=
    le_antisymm (Game.succProbability_le_one _)
      (hpost_eq ▸ succProbability_kiPostInvert_le_invert O _ _ 1 B)
  have howf : (Game.succProbability
      (bfromGame O (kiSinglePeriodOWFExp (fun _ => false) (fun _ _ => ()) 1) B) : ℝ) = 1 / 2 := by
    have h := succProbability_kiPostInvert_eq_card_mul_owf O (fun _ => false) (fun _ _ => ()) 1 B
    rw [hpost_eq, NNReal.coe_one, Fintype.card_fin, Nat.cast_ofNat] at h
    linarith
  exact ⟨hB, hseed, hpostHit, hinv, hpost_eq, howf⟩

end Cslib.Crypto.AIROM.SaltedKeyInsulatedPKE
