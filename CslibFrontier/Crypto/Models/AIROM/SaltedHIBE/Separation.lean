/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Adaptive
public import Mathlib.FieldTheory.Finite.Basic
import CslibFrontier.Crypto.Models.AIROM.SaltedHIBE.Bounds
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith

/-!
# Unsalted Preprocessing Break, Concrete Separation, and Negative Witnesses for Salted HIBE

Constructs zero-random-oracle-query preprocessing adversaries against unsalted (`Salt = Unit`)
Gentry-Silverberg HIBE using only `S >= |F|` advice bits (storing the first bit of
`H2((), z * pair g1 P0)` for all `z : F`, without any injectivity hypothesis on `g1` or `pair`).

Both the selective-ID (`unsaltedHibeTableAdversary`) and adaptive-ID
(`unsaltedHibeAdaptTableAdversary`) adversaries make zero online RO queries (`T = 0`) and zero
key-extraction queries, yet achieve exact advantage `1 / 2` in `IND$-CPA` and `1` in left-vs-right
`IND-CPA` for every hierarchy depth `L` and extraction budget `q`.

Combined with the `AI-ROM` bounds in `Bounds`, this yields the concrete depth-`2` separation
witness `salted_vs_unsalted_hibe_separation` over `ZMod 3` with `S = 3`, `q = 1`, `T = 0`, and
`Salt = BitString 14`: exact advantage `1 / 2` and `1` unsalted versus `< 1 / 4` salted across all
four selective and adaptive games. Also provides closed positive-success negative witnesses (`> 0`)
for all four `BDH` target games (`saltedHibeBDHGameAt`, `saltedHibeBDHGame`,
`saltedHibeAdaptBDHGameAt`, `saltedHibeAdaptBDHGame`).
-/

namespace Cslib.Crypto.AIROM.SaltedHIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Unsalted `|F|`-Bit Preprocessing Distinguishers (No Injectivity Hypothesis) -/

private noncomputable def recoverDlog (F : Type) {G₁ : Type} [Zero F] [SMul F G₁] (g₁ pk : G₁) :
    F :=
  @Function.invFun F G₁ ⟨0⟩ (fun k : F => k • g₁) pk

private theorem recoverDlog_smul {F G₁ : Type} [Zero F] [SMul F G₁] (g₁ : G₁) (k : F) :
    recoverDlog F g₁ (k • g₁) • g₁ = k • g₁ :=
  @Function.invFun_eq F G₁ ⟨0⟩ (fun x : F => x • g₁) (k • g₁) ⟨k, rfl⟩

private theorem recoverDlog_pairing_eq {F G₁ G₂ Gₜ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (p0 : G₂)
    (msk r : F) :
    (recoverDlog F g₁ (msk • g₁) * recoverDlog F g₁ (r • g₁)) • pair g₁ p0 =
      r • pair (msk • g₁) p0 := by
  let msk' := recoverDlog F g₁ (msk • g₁)
  let r' := recoverDlog F g₁ (r • g₁)
  have h1 : msk' • g₁ = msk • g₁ := recoverDlog_smul g₁ msk
  have h2 : r' • g₁ = r • g₁ := recoverDlog_smul g₁ r
  calc (msk' * r') • pair g₁ p0
      = r' • (msk' • pair g₁ p0) := by rw [mul_comm, mul_smul]
    _ = r' • pair (msk' • g₁) p0 := by rw [map_smul, LinearMap.smul_apply]
    _ = r' • pair (msk • g₁) p0 := by rw [h1]
    _ = pair (r' • (msk • g₁)) p0 := by rw [← LinearMap.smul_apply, ← map_smul]
    _ = pair (msk • (r' • g₁)) p0 := by rw [← mul_smul, mul_comm r' msk, mul_smul]
    _ = pair (msk • (r • g₁)) p0 := by rw [h2]
    _ = pair (r • (msk • g₁)) p0 := by rw [← mul_smul, mul_comm msk r, mul_smul]
    _ = r • pair (msk • g₁) p0 := by rw [map_smul, LinearMap.smul_apply]

private noncomputable def hibePadTableAdvice {L mLen S : ℕ} {F G₁ G₂ Gₜ Id : Type}
    [Field F] [Fintype F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (root₀ : Id)
    (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card F then
      let z : F := (Fintype.equivFin F).symm ⟨i.val, h⟩
      let p0 : G₂ := (H ((), Sum.inl (⟨0, Nat.zero_lt_succ L⟩, root₀))).1
      (H ((), Sum.inr (z • pair g₁ p0))).2 0
    else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) selective-ID HIBE using
`S >= |F|` advice bits to store the first bit of `H2((), z * pair g1 P0)` for all `z : F`. -/
public noncomputable def unsaltedHibeTableAdversary {L mLen S : ℕ} {F G₁ G₂ Gₜ Id Req : Type}
    [Field F] [Fintype F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (root₀ : Id) (req : Req)
    (hS : Fintype.card F ≤ S) :
    SaltedHibeAdversary L Unit G₁ G₂ Gₜ Id Unit Req (mLen + 1) S where
  preprocess H := hibePadTableAdvice pair g₁ root₀ H
  online σ c :=
    match c.prev with
    | none => pure (.challenge req ())
    | some (_, .challengeCT ct) =>
      let z : F := recoverDlog F g₁ c.mpk * recoverDlog F g₁ ct.u0
      let idx := Fintype.equivFin F z
      pure (.halt (ct.v 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩))
    | some (_, .extractKey _) => pure (.halt false)

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) adaptive-ID HIBE using
`S >= |F|` advice bits. -/
public noncomputable def unsaltedHibeAdaptTableAdversary {L mLen S : ℕ} {F G₁ G₂ Gₜ Id Req : Type}
    [Field F] [Fintype F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (target : HibeId L Id) (req : Req)
    (hS : Fintype.card F ≤ S) :
    SaltedHibeAdaptAdversary L Unit G₁ G₂ Gₜ Id Unit Req (mLen + 1) S where
  preprocess H := hibePadTableAdvice pair g₁ target.root H
  online σ c :=
    match c.prev with
    | none => pure (.challenge target req ())
    | some (_, .challengeCT ct) =>
      let z : F := recoverDlog F g₁ c.mpk * recoverDlog F g₁ ct.u0
      let idx := Fintype.equivFin F z
      pure (.halt (ct.v 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩))
    | some (_, .extractKey _) => pure (.halt false)

/-- `unsaltedHibeTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHibeTableAdversary {L mLen S : ℕ}
    {F G₁ G₂ Gₜ Id Req : Type} [Field F] [Fintype F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (root₀ : Id) (req : Req)
    (hS : Fintype.card F ≤ S) :
    (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ root₀ req hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedHibeTableAdversary]
    rcases c with ⟨_, _, _ | ⟨_, _ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `unsaltedHibeAdaptTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedHibeAdaptTableAdversary {L mLen S : ℕ}
    {F G₁ G₂ Gₜ Id Req : Type} [Field F] [Fintype F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (target : HibeId L Id) (req : Req)
    (hS : Fintype.card F ≤ S) :
    (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req hS).IsQueryBounded
      0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ c => by
    dsimp only [unsaltedHibeAdaptTableAdversary]
    rcases c with ⟨_, _, _ | ⟨_, _ | _⟩⟩ <;> exact OracleComp.IsCostBounded.pure _ 0

section UnsaltedBreaks

variable {L mLen S : ℕ} {F G₁ G₂ Gₜ Id Req : Type}
  [Field F] [Fintype F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

private theorem hibePadTableAdvice_lookup (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (root₀ : Id)
    (hS : Fintype.card F ≤ S) (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1))
    (msk r : F) :
    let z : F := recoverDlog F g₁ (msk • g₁) * recoverDlog F g₁ (r • g₁)
    let idx := Fintype.equivFin F z
    hibePadTableAdvice (S := S) pair g₁ root₀ H ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩ =
      (H ((), Sum.inr (r • pair (msk • g₁)
        (H ((), Sum.inl (⟨0, Nat.zero_lt_succ L⟩, root₀))).1))).2 0 := by
  intro z idx
  dsimp only [hibePadTableAdvice, idx, z]
  simp only [dite_eq_left (Fintype.equivFin F _).isLt, Fin.eta, Equiv.symm_apply_apply,
    recoverDlog_pairing_eq]

private theorem eval_hibe_challenge_real_bit (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString (mLen + 1)) (idStar : HibeId L Id) (req : Req)
    (hS : Fintype.card F ≤ S) (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1))
    (msk r : F) :
    let σ := hibePadTableAdvice (S := S) pair g₁ idStar.root H
    ProbComp.eval ((hibeOracleChallenge pair g₁ (some sel) () msk r idStar req).run
        fun d => pure (H d)) >>= (fun ct =>
      let z : F := recoverDlog F g₁ (msk • g₁) * recoverDlog F g₁ ct.u0
      let idx := Fintype.equivFin F z
      PMF.pure (ct.v 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩)) =
      PMF.pure (!sel req 0) := by
  intro σ
  simp only [hibeOracleChallenge, run_bind, run_query, run_pure, pure_bind, ProbComp.eval_bind,
    ProbComp.eval_pure, eval_hibeQueryExtList_run, PMF.pure_bind, PMF.monad_bind_eq_bind]
  dsimp only [σ]
  rw [hibePadTableAdvice_lookup (hS := hS)]
  have hbit : (sel req + (H ((), Sum.inr (r • pair (msk • g₁)
      (H ((), Sum.inl (⟨0, Nat.zero_lt_succ L⟩, idStar.root))).1))).2) 0 =
      xor (sel req 0) ((H ((), Sum.inr (r • pair (msk • g₁)
        (H ((), Sum.inl (⟨0, Nat.zero_lt_succ L⟩, idStar.root))).1))).2 0) := rfl
  rw [hbit]
  cases sel req 0 <;>
    cases (H ((), Sum.inr (r • pair (msk • g₁)
      (H ((), Sum.inl (⟨0, Nat.zero_lt_succ L⟩, idStar.root))).1))).2 0 <;> rfl

private theorem eval_hibe_challenge_rand_bit (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (idStar : HibeId L Id) (req : Req) (hS : Fintype.card F ≤ S)
    (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) (msk r : F) :
    let σ := hibePadTableAdvice (S := S) pair g₁ idStar.root H
    ((ProbComp.eval ((hibeOracleChallenge pair g₁ none () msk r idStar req).run
        fun d => pure (H d))).bind fun ct =>
      let z : F := recoverDlog F g₁ (msk • g₁) * recoverDlog F g₁ ct.u0
      let idx := Fintype.equivFin F z
      PMF.pure (ct.v 0 == σ ⟨idx.val, lt_of_lt_of_le idx.isLt hS⟩)) true = 2⁻¹ := by
  intro σ
  simp only [hibeOracleChallenge, run_bind, run_query, run_sample, run_pure, pure_bind,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, eval_hibeQueryExtList_run,
    PMF.pure_bind, PMF.bind_bind]
  convert Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (mLen + 1)) (α := Bool) 0
    (σ ⟨(Fintype.equivFin F (recoverDlog F g₁ (msk • g₁) *
      recoverDlog F g₁ (r • g₁))).val, lt_of_lt_of_le (Fintype.equivFin F _).isLt hS⟩) using 1
  · refine congrArg (fun p : PMF Bool => p true) (congrArg (PMF.bind _) (funext fun v =>
      congrArg PMF.pure ?_))
    cases v 0 <;> cases σ _ <;> rfl
  · simp [Fintype.card_bool]

variable [Fintype G₂] [Fintype Gₜ] [DecidableEq Gₜ] [Fintype Id] [DecidableEq Id]

private theorem succProb_eq_ite_of_pure {G : Game} {b : Bool} (hG : G = PMF.pure (!b)) :
    (Game.succProbability G : ℝ) = if b then 0 else 1 := by
  rw [Game.coe_succProbability, hG]
  cases b <;> simp

private theorem advantage_eq_one_of_succProb {G₀ G₁ : Game}
    (h0 : (Game.succProbability G₀ : ℝ) = 1) (h1 : (Game.succProbability G₁ : ℝ) = 0) :
    (Game.advantage G₀ G₁ : ℝ) = 1 := by
  rw [Game.coe_advantage, h0, h1]
  norm_num

private theorem succProb_hibe_table_real_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString (mLen + 1)) (idStar : HibeId L Id) (q : ℕ) (req : Req)
    (hS : Fintype.card F ≤ S) :
    (Game.succProbability (airomGame (saltedHibeRealExp pair g₁ sel idStar q)
      (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  have hstep (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) (a : Unit)
      (msk r : F) :
      ProbComp.eval ((hibePreLoop pair g₁ (some sel) idStar a msk r
        ((unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req hS).online
          ((unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req
            hS).preprocess H)) q none).run fun d => pure (H d)) =
        PMF.pure (!sel req 0) := by
    cases a
    cases q <;>
      simpa only [hibePreLoop, hibePostLoop, unsaltedHibeTableAdversary, run_bind, run_pure,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
        PMF.monad_bind_eq_bind] using
        eval_hibe_challenge_real_bit pair g₁ sel idStar req hS H msk r
  refine succProb_eq_ite_of_pure ?_
  simp only [airomGame, saltedHibeRealExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, hstep, PMF.bind_const]

private theorem succProb_hibe_table_rand_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (idStar : HibeId L Id) (q : ℕ) (req : Req) (hS : Fintype.card F ≤ S) :
    (Game.succProbability (airomGame (saltedHibeRandExp pair g₁ idStar q)
      (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req hS)) : ℝ) =
      1 / 2 := by
  have hstep (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) (a : Unit)
      (msk r : F) :
      ProbComp.eval ((hibePreLoop pair g₁ none idStar a msk r
        ((unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req hS).online
          ((unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root req
            hS).preprocess H)) q none).run fun d => pure (H d)) true =
        2⁻¹ := by
    cases a
    cases q <;>
      simpa only [hibePreLoop, hibePostLoop, unsaltedHibeTableAdversary, run_bind, run_pure,
        pure_bind, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
        eval_hibe_challenge_rand_bit pair g₁ idStar req hS H msk r
  rw [Game.coe_succProbability]
  simp only [airomGame, saltedHibeRandExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_apply, hstep, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Unsalted Selective-ID `IND$-CPA` Break.** Exact advantage `1 / 2` with zero RO queries and
`S >= |F|` advice bits. -/
public theorem advantage_unsaltedHibeTableAdversary_realRand_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (idStar : HibeId L Id) (q : ℕ) (hS : Fintype.card F ≤ S) :
    (Game.advantage
      (saltedHibeRealGame (Salt := Unit) pair g₁ idStar q
        (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root
          (fun _ => false) hS))
      (saltedHibeRandGame (Salt := Unit) pair g₁ idStar q
        (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root
          (fun _ => false) hS)) : ℝ) = 1 / 2 := by
  have hreal := succProb_hibe_table_real_eq pair g₁ id idStar q (fun _ : Fin (mLen + 1) => false) hS
  have hrand := succProb_hibe_table_rand_eq (mLen := mLen) pair g₁ idStar q
    (fun _ : Fin (mLen + 1) => false) hS
  rw [Game.coe_advantage, saltedHibeRealGame, saltedHibeRandGame, hreal, hrand]
  norm_num

/-- **Unsalted Selective-ID Left-vs-Right `IND-CPA` Break.** Exact advantage `1` with zero RO
queries and `S >= |F|` advice bits. -/
public theorem advantage_unsaltedHibeTableAdversary_lr_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (idStar : HibeId L Id) (q : ℕ) (hS : Fintype.card F ≤ S) :
    (Game.advantage
      (saltedHibeLRGame (Salt := Unit) pair g₁ false idStar q
        (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root
          (fun _ => false, fun _ => true) hS))
      (saltedHibeLRGame (Salt := Unit) pair g₁ true idStar q
        (unsaltedHibeTableAdversary (L := L) (mLen := mLen) pair g₁ idStar.root
          (fun _ => false, fun _ => true) hS)) : ℝ) = 1 :=
  advantage_eq_one_of_succProb
    (by
      change (Game.succProbability (airomGame (saltedHibeRealExp pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1)
        idStar q) _) : ℝ) = 1
      simpa using succProb_hibe_table_real_eq pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1)
        idStar q (fun _ => false, fun _ => true) hS)
    (by
      change (Game.succProbability (airomGame (saltedHibeRealExp pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1)
        idStar q) _) : ℝ) = 0
      simpa using succProb_hibe_table_real_eq pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1)
        idStar q (fun _ => false, fun _ => true) hS)

private theorem succProb_hibe_adapt_table_real_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (sel : Req → BitString (mLen + 1)) (target : HibeId L Id) (q : ℕ) (req : Req)
    (hS : Fintype.card F ≤ S) :
    (Game.succProbability (airomGame (saltedHibeAdaptRealExp pair g₁ sel q)
      (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req hS)) : ℝ) =
      if sel req 0 then 0 else 1 := by
  have hstep (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) (a : Unit)
      (msk r : F) :
      ProbComp.eval ((hibeAdaptPreLoop pair g₁ (some sel) a msk r
        ((unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req hS).online
          ((unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req
            hS).preprocess H)) q none []).run fun d => pure (H d)) =
        PMF.pure (!sel req 0) := by
    cases a
    cases q <;>
      simpa only [hibeAdaptPreLoop, hibeAdaptPostLoop, unsaltedHibeAdaptTableAdversary,
        List.any_nil, Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.monad_bind_eq_bind] using
        eval_hibe_challenge_real_bit pair g₁ sel target req hS H msk r
  refine succProb_eq_ite_of_pure ?_
  simp only [airomGame, saltedHibeAdaptRealExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, hstep, PMF.bind_const]

private theorem succProb_hibe_adapt_table_rand_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁)
    (target : HibeId L Id) (q : ℕ) (req : Req) (hS : Fintype.card F ≤ S) :
    (Game.succProbability (airomGame (saltedHibeAdaptRandExp pair g₁ q)
      (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req hS)) : ℝ) =
      1 / 2 := by
  have hstep (H : SaltedHibeDomain L Unit Id Gₜ → SaltedHibeRange G₂ (mLen + 1)) (a : Unit)
      (msk r : F) :
      ProbComp.eval ((hibeAdaptPreLoop pair g₁ none a msk r
        ((unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req hS).online
          ((unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target req
            hS).preprocess H)) q none []).run fun d => pure (H d)) true =
        2⁻¹ := by
    cases a
    cases q <;>
      simpa only [hibeAdaptPreLoop, hibeAdaptPostLoop, unsaltedHibeAdaptTableAdversary,
        List.any_nil, Bool.false_eq_true, ↓reduceIte, run_bind, run_pure, pure_bind,
        ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind] using
        eval_hibe_challenge_rand_bit pair g₁ target req hS H msk r
  rw [Game.coe_succProbability]
  simp only [airomGame, saltedHibeAdaptRandExp, run_bind, run_sample, ProbComp.eval_bind,
    ProbComp.eval_uniform, PMF.bind_apply, hstep, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- **Unsalted Adaptive-ID `IND$-CPA` Break.** Exact advantage `1 / 2` with zero RO queries and
`S >= |F|` advice bits. -/
public theorem advantage_unsaltedHibeAdaptTableAdversary_realRand_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (target : HibeId L Id) (q : ℕ) (hS : Fintype.card F ≤ S) :
    (Game.advantage
      (saltedHibeAdaptRealGame (Salt := Unit) pair g₁ q
        (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target
          (fun _ => false) hS))
      (saltedHibeAdaptRandGame (Salt := Unit) pair g₁ q
        (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target
          (fun _ => false) hS)) : ℝ) = 1 / 2 := by
  have hreal := succProb_hibe_adapt_table_real_eq pair g₁ id target q
    (fun _ : Fin (mLen + 1) => false) hS
  have hrand := succProb_hibe_adapt_table_rand_eq (mLen := mLen) pair g₁ target q
    (fun _ : Fin (mLen + 1) => false) hS
  rw [Game.coe_advantage, saltedHibeAdaptRealGame, saltedHibeAdaptRandGame, hreal, hrand]
  norm_num

/-- **Unsalted Adaptive-ID Left-vs-Right `IND-CPA` Break.** Exact advantage `1` with zero RO
queries and `S >= |F|` advice bits. -/
public theorem advantage_unsaltedHibeAdaptTableAdversary_lr_eq (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ)
    (g₁ : G₁) (target : HibeId L Id) (q : ℕ) (hS : Fintype.card F ≤ S) :
    (Game.advantage
      (saltedHibeAdaptLRGame (Salt := Unit) pair g₁ false q
        (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target
          (fun _ => false, fun _ => true) hS))
      (saltedHibeAdaptLRGame (Salt := Unit) pair g₁ true q
        (unsaltedHibeAdaptTableAdversary (L := L) (mLen := mLen) pair g₁ target
          (fun _ => false, fun _ => true) hS)) : ℝ) = 1 :=
  advantage_eq_one_of_succProb
    (by
      change (Game.succProbability (airomGame (saltedHibeAdaptRealExp pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1)
        q) _) : ℝ) = 1
      simpa using succProb_hibe_adapt_table_real_eq pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if false then p.2 else p.1)
        target q (fun _ => false, fun _ => true) hS)
    (by
      change (Game.succProbability (airomGame (saltedHibeAdaptRealExp pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1)
        q) _) : ℝ) = 0
      simpa using succProb_hibe_adapt_table_real_eq pair g₁
        (fun p : BitString (mLen + 1) × BitString (mLen + 1) => if true then p.2 else p.1)
        target q (fun _ => false, fun _ => true) hS)

end UnsaltedBreaks

/-! ### Concrete Depth-`2` Salted-vs-Unsalted Separation Witness -/

private theorem zmod3_salted_bound_lt :
    (1024 : ℝ) / (2 ^ 14 : ℝ) +
      2 * Real.log 2 * ((3 : ℝ) + 4) * (hibeExpQueryBound 2 1 0 : ℝ) / (1024 : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ)) < 1 / 4 := by
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
    rw [Real.rpow_neg zero_le_two]
    norm_num
  rw [h2pow]
  dsimp only [hibeExpQueryBound]
  nlinarith

private theorem lt_quarter_of_zmod3_bound {x c : ℝ}
    (h : x ≤ ((1024 : ℕ) : ℝ) / (Fintype.card (BitString 14) : ℝ) + c * 0 +
      2 * Real.log 2 * (((3 : ℕ) : ℝ) + 4) * (hibeExpQueryBound 2 1 0 : ℝ) / ((1024 : ℕ) : ℝ) +
      (2 : ℝ) ^ (-(4 : ℝ))) : x < 1 / 4 := by
  have hSalt : Fintype.card (BitString 14) = 2 ^ 14 := by simp [BitString]
  rw [hSalt, mul_zero, add_zero] at h
  exact lt_of_le_of_lt (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h) zmod3_salted_bound_lt

/-- **Salted vs. Unsalted Depth-`2` HIBE Separation Witness.** Over `ZMod 3` with `L = 2`,
`Id = Fin 2`, `mLen = 1`, `S = 3`, `q = 1`, and `T = 0` online RO queries: unsalted (`Salt = Unit`)
HIBE suffers exact advantage `1 / 2` (`IND$-CPA`) and `1` (`IND-CPA`) in both selective-ID and
adaptive-ID games, whereas every `(3, 0)`-`AI-ROM` adversary against salted HIBE with
`Salt = BitString 14` has advantage strictly below `1 / 4` across all four games. -/
public theorem salted_vs_unsalted_hibe_separation :
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let pair := LinearMap.mul (ZMod 3) (ZMod 3)
    let idStar : HibeId 2 (Fin 2) := HibeId.ofRoot 2 0
    (∃ (hS : Fintype.card (ZMod 3) ≤ 3),
      (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
        (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
        ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) hS).IsQueryBounded 0 ∧
      (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
        (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
        ((fun _ : Fin 1 => false), (fun _ : Fin 1 => true)) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedHibeRealGame (Salt := Unit) pair (1 : ZMod 3) idStar 1
          (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
            (fun _ => false) hS))
        (saltedHibeRandGame (Salt := Unit) pair (1 : ZMod 3) idStar 1
          (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
            (fun _ => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedHibeLRGame (Salt := Unit) pair (1 : ZMod 3) false idStar 1
          (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
            (fun _ => false, fun _ => true) hS))
        (saltedHibeLRGame (Salt := Unit) pair (1 : ZMod 3) true idStar 1
          (unsaltedHibeTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) (0 : Fin 2)
            (fun _ => false, fun _ => true) hS)) : ℝ) = 1 ∧
      (Game.advantage
        (saltedHibeAdaptRealGame (Salt := Unit) pair (1 : ZMod 3) 1
          (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
            (fun _ => false) hS))
        (saltedHibeAdaptRandGame (Salt := Unit) pair (1 : ZMod 3) 1
          (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
            (fun _ => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedHibeAdaptLRGame (Salt := Unit) pair (1 : ZMod 3) false 1
          (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
            (fun _ => false, fun _ => true) hS))
        (saltedHibeAdaptLRGame (Salt := Unit) pair (1 : ZMod 3) true 1
          (unsaltedHibeAdaptTableAdversary (L := 2) (mLen := 0) pair (1 : ZMod 3) idStar
            (fun _ => false, fun _ => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : SaltedHibeAdversary 2 (BitString 14) (ZMod 3) (ZMod 3) (ZMod 3) (Fin 2) State
        (BitString 1) 1 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHibeRealGame pair (1 : ZMod 3) idStar 1 A)
        (saltedHibeRandGame pair (1 : ZMod 3) idStar 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedHibeAdversary 2 (BitString 14) (ZMod 3) (ZMod 3) (ZMod 3) (Fin 2) State
        (BitString 1 × BitString 1) 1 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHibeLRGame pair (1 : ZMod 3) false idStar 1 A)
        (saltedHibeLRGame pair (1 : ZMod 3) true idStar 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedHibeAdaptAdversary 2 (BitString 14) (ZMod 3) (ZMod 3) (ZMod 3) (Fin 2) State
        (BitString 1) 1 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHibeAdaptRealGame pair (1 : ZMod 3) 1 A)
        (saltedHibeAdaptRandGame pair (1 : ZMod 3) 1 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : SaltedHibeAdaptAdversary 2 (BitString 14) (ZMod 3) (ZMod 3) (ZMod 3) (Fin 2) State
        (BitString 1 × BitString 1) 1 3),
      A.IsQueryBounded 0 →
      (Game.advantage (saltedHibeAdaptLRGame pair (1 : ZMod 3) false 1 A)
        (saltedHibeAdaptLRGame pair (1 : ZMod 3) true 1 A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro pair idStar
  have hbij : Function.Bijective fun k : ZMod 3 => k • (1 : ZMod 3) := by simp [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hS : Fintype.card (ZMod 3) ≤ 3 := by rw [ZMod.card 3]
    exact ⟨hS, isQueryBounded_unsaltedHibeTableAdversary pair (1 : ZMod 3) (0 : Fin 2) _ hS,
      isQueryBounded_unsaltedHibeTableAdversary pair (1 : ZMod 3) (0 : Fin 2) _ hS,
      isQueryBounded_unsaltedHibeAdaptTableAdversary pair (1 : ZMod 3) idStar _ hS,
      isQueryBounded_unsaltedHibeAdaptTableAdversary pair (1 : ZMod 3) idStar _ hS,
      advantage_unsaltedHibeTableAdversary_realRand_eq pair (1 : ZMod 3) idStar 1 hS,
      advantage_unsaltedHibeTableAdversary_lr_eq pair (1 : ZMod 3) idStar 1 hS,
      advantage_unsaltedHibeAdaptTableAdversary_realRand_eq pair (1 : ZMod 3) idStar 1 hS,
      advantage_unsaltedHibeAdaptTableAdversary_lr_eq pair (1 : ZMod 3) idStar 1 hS⟩
  · exact fun _ hA => lt_quarter_of_zmod3_bound
      (airom_saltedHibeRealRand_le_of_bdh_le (S := 3) (q := 1) (T := 0) (P := 1024)
        (slack := 4) (eps_bdh := 0) pair (1 : ZMod 3) (1 : ZMod 3) hbij idStar _ hA (by norm_num)
        (by norm_num) fun _ _ => by simp [Game.succProbability])
  · exact fun _ hA => lt_quarter_of_zmod3_bound
      (airom_saltedHibeLR_le_of_bdh_le (S := 3) (q := 1) (T := 0) (P := 1024)
        (slack := 4) (eps_bdh := 0) pair (1 : ZMod 3) (1 : ZMod 3) hbij idStar _ hA (by norm_num)
        (by norm_num) fun _ _ => by simp [Game.succProbability])
  · exact fun _ hA => lt_quarter_of_zmod3_bound
      (airom_saltedHibeAdaptRealRand_le_of_bdh_le (S := 3) (q := 1) (T := 0) (P := 1024)
        (slack := 4) (eps_bdh := 0) pair (1 : ZMod 3) (1 : ZMod 3) hbij _ hA (by norm_num)
        (by norm_num) fun _ _ => by simp [Game.succProbability])
  · exact fun _ hA => lt_quarter_of_zmod3_bound
      (airom_saltedHibeAdaptLR_le_of_bdh_le (S := 3) (q := 1) (T := 0) (P := 1024)
        (slack := 4) (eps_bdh := 0) pair (1 : ZMod 3) (1 : ZMod 3) hbij _ hA (by norm_num)
        (by norm_num) fun _ _ => by simp [Game.succProbability])

/-! ### Closed Negative Witnesses (`> 0`) for All `BDH` Target Games -/

private theorem prob_mul_triple_zmod2_pos :
    (0 : ℝ) <
      Pr[(PMF.uniformOfFintype (ZMod 2)).bind fun a_sk =>
        (PMF.uniformOfFintype (ZMod 2)).bind fun b =>
          (PMF.uniformOfFintype (ZMod 2)).map fun c =>
            decide ((1 : ZMod 2) = (a_sk * b * c) • LinearMap.mul (ZMod 2) (ZMod 2) 1 1)] := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  simp only [PMF.map, Function.comp_def, Probability.PMF.uniformOfFintype_bind_apply_toReal,
    ZMod.card 2, huniv, Finset.sum_pair h01]
  norm_num [LinearMap.mul_apply']

/-- Negative witness (`> 0`) for `saltedHibeBDHGameAt` on `ZMod 2` (`L = 0`, `q = 0`, `T = 1`). -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedHibeDomain 0 Unit Unit (ZMod 2))
        (SaltedHibeRange (ZMod 2) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    let B : SaltedHibeOnline 0 Unit (ZMod 2) (ZMod 2) (ZMod 2) Unit Unit (BitString 1) 1 :=
      fun c => ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 2)) >>= fun _ => pure (.halt false)
    (0 : ℝ) < (Game.succProbability (saltedHibeBDHGameAt (LinearMap.mul (ZMod 2) (ZMod 2))
      (1 : ZMod 2) (1 : ZMod 2) (HibeId.ofRoot 0 ()) () 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro O B
  rw [succProbability_saltedHibeBDHGameAt_singleQuery Nat.one_pos]
  exact mul_pos (by norm_num) prob_mul_triple_zmod2_pos

/-- Negative witness (`> 0`) for `saltedHibeBDHGame` on `ZMod 2` (`L = 0`, `q = 0`, `T = 1`). -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedHibeDomain 0 Unit Unit (ZMod 2))
        (SaltedHibeRange (ZMod 2) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    let B : SaltedHibeOnline 0 Unit (ZMod 2) (ZMod 2) (ZMod 2) Unit Unit (BitString 1) 1 :=
      fun c => ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 2)) >>= fun _ => pure (.halt false)
    (0 : ℝ) < (Game.succProbability (saltedHibeBDHGame (LinearMap.mul (ZMod 2) (ZMod 2))
      (1 : ZMod 2) (1 : ZMod 2) (HibeId.ofRoot 0 ()) 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro O B
  rw [succProbability_saltedHibeBDHGame_singleQuery Nat.one_pos]
  exact mul_pos (by norm_num) prob_mul_triple_zmod2_pos

/-- Negative witness (`> 0`) for `saltedHibeAdaptBDHGameAt` on `ZMod 2`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedHibeDomain 0 Unit Unit (ZMod 2))
        (SaltedHibeRange (ZMod 2) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    let B : SaltedHibeAdaptOnline 0 Unit (ZMod 2) (ZMod 2) (ZMod 2) Unit Unit (BitString 1) 1 :=
      fun c => ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 2)) >>= fun _ => pure (.halt false)
    (0 : ℝ) < (Game.succProbability (saltedHibeAdaptBDHGameAt (LinearMap.mul (ZMod 2) (ZMod 2))
      (1 : ZMod 2) (1 : ZMod 2) () 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro O B
  rw [succProbability_saltedHibeAdaptBDHGameAt_singleQuery Nat.one_pos]
  exact mul_pos (by norm_num) prob_mul_triple_zmod2_pos

/-- Negative witness (`> 0`) for `saltedHibeAdaptBDHGame` on `ZMod 2`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let O : BitFixingOracle (SaltedHibeDomain 0 Unit Unit (ZMod 2))
        (SaltedHibeRange (ZMod 2) 1) 0 := ⟨∅, le_rfl, fun _ => (0, fun _ => false)⟩
    let B : SaltedHibeAdaptOnline 0 Unit (ZMod 2) (ZMod 2) (ZMod 2) Unit Unit (BitString 1) 1 :=
      fun c => ProbOracleComp.query (c.salt, Sum.inr (1 : ZMod 2)) >>= fun _ => pure (.halt false)
    (0 : ℝ) < (Game.succProbability (saltedHibeAdaptBDHGame (LinearMap.mul (ZMod 2) (ZMod 2))
      (1 : ZMod 2) (1 : ZMod 2) 0 1 O B) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro O B
  rw [succProbability_saltedHibeAdaptBDHGame_singleQuery Nat.one_pos]
  exact mul_pos (by norm_num) prob_mul_triple_zmod2_pos

end Cslib.Crypto.AIROM.SaltedHIBE
