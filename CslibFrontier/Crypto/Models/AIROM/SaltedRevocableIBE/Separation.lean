/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Defs
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Crypto.Models.AIROM.SaltedRevocableIBE.Bounds
import CslibFrontier.Probability.PMF.UniformPi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-!
# Unsalted Revocable IBE Preprocessing Break and Salted-vs-Unsalted Separation

Constructs a zero-random-oracle-query (`T = 0`) preprocessing adversary against unsalted
(`Salt = Unit`) revocable IBE using `S >= |G1| * |G1|` advice bits to store the first bit of the
challenge pad `H((), .padHash id0 ep0 u (r * pair pk (qId + qEp))).2 0` indexed directly by
`(pk, u) : G1 x G1` (requiring no `Function.Injective` hypothesis on `k |-> k * g1`).

It achieves exact advantage `1 / 2` in Real-vs-Random adaptive `IND-RID-CPA` and `1` in
Left-vs-Right adaptive `IND-RID-CPA`. Combined with the unconditional `T = 0` bounds
`airom_saltedRevIbe_real_rand_zero_le` and `airom_saltedRevIbe_lr_zero_le`, this yields the
concrete separation witness `salted_vs_unsalted_revocable_ibe_separation` at `F = G1 = G2 = Gt =
ZMod 3`, `Id = Bool`, `Epoch = Fin 2`, `mLen = 1`, `q1 = q2 = 0`, `S = 9`, `T = 0`, and
`Salt = BitString 16`: exact `1 / 2` and `1` unsalted versus strictly `< 1 / 4` salted for every
`(9, 0)`-`AI-ROM` adversary.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.unsaltedRevIbeTableAdversary`: zero-RO-query preprocessing
  distinguisher against unsalted (`Salt = Unit`) revocable IBE.

## Main results

* `Cslib.Crypto.AIROM.SaltedRevocableIBE.isQueryBounded_unsaltedRevIbeTableAdversary`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.advantage_unsaltedRevIbeTableAdversary_realRand_eq`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.advantage_unsaltedRevIbeTableAdversary_lr_eq`
* `Cslib.Crypto.AIROM.SaltedRevocableIBE.salted_vs_unsalted_revocable_ibe_separation`
-/

namespace Cslib.Crypto.AIROM.SaltedRevocableIBE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Unsalted `|G1|^2`-Bit Table Distinguisher -/

private noncomputable def revIbePadFirstBit {F Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) (pk u : G₁) : Bool :=
  open scoped Classical in
  if h : ∃ x r : F, x • g₁ = pk ∧ r • g₁ = u then
    let q := (H ((), .idHash id₀)).1 + (H ((), .epHash id₀ ep₀)).1
    (H ((), .padHash id₀ ep₀ u (h.choose_spec.choose • pair pk q))).2 0
  else false

private theorem revIbePadFirstBit_smul {F Id Epoch G₁ G₂ Gₜ : Type} {mLen : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) (x r : F) :
    revIbePadFirstBit pair g₁ id₀ ep₀ H (x • g₁) (r • g₁) =
      (H ((), .padHash id₀ ep₀ (r • g₁)
        (r • pair (x • g₁) ((H ((), .idHash id₀)).1 + (H ((), .epHash id₀ ep₀)).1)))).2 0 := by
  have hex : ∃ x' r' : F, x' • g₁ = x • g₁ ∧ r' • g₁ = r • g₁ := ⟨x, r, rfl, rfl⟩
  simp only [revIbePadFirstBit, hex, ↓reduceDIte]
  set x' := hex.choose
  set r' := hex.choose_spec.choose
  obtain ⟨hx', hr'⟩ := hex.choose_spec.choose_spec
  set q := (H ((), .idHash id₀)).1 + (H ((), .epHash id₀ ep₀)).1
  have hshared : r' • pair (x • g₁) q = r • pair (x • g₁) q :=
    calc r' • pair (x • g₁) q
        = r' • pair (x' • g₁) q := by rw [← hx']
      _ = pair (r' • (x' • g₁)) q := by simp
      _ = pair (x' • (r' • g₁)) q := by rw [smul_comm]
      _ = pair (x' • (r • g₁)) q := by rw [hr']
      _ = pair (r • (x' • g₁)) q := by rw [smul_comm]
      _ = pair (r • (x • g₁)) q := by rw [hx']
      _ = r • pair (x • g₁) q := by simp
  rw [hshared]

private noncomputable def revIbeTableAdvice {F Id Epoch G₁ G₂ Gₜ : Type} {mLen S : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) : BitString S :=
  fun i =>
    if h : i.val < Fintype.card (G₁ × G₁) then
      let p := (Fintype.equivFin (G₁ × G₁)).symm ⟨i.val, h⟩
      revIbePadFirstBit pair g₁ id₀ ep₀ H p.1 p.2
    else false

/-- Zero-RO-query preprocessing adversary against unsalted (`Salt = Unit`) revocable IBE using
`S >= |G1| * |G1|` advice bits to store the first pad bit for `(id0, ep0)` indexed by
`(mpk, eph) : G1 x G1`. -/
public noncomputable def unsaltedRevIbeTableAdversary
    {F Id Epoch G₁ G₂ Gₜ Req : Type} {mLen S : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch) (req₀ : Req)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S) :
    RevIbeAdversary Unit Id Epoch G₁ G₂ Gₜ Unit Req (mLen + 1) S where
  preprocess H := revIbeTableAdvice pair g₁ id₀ ep₀ H
  online σ inp :=
    match inp.reply with
    | .init => pure (.challenge id₀ ep₀ req₀ ())
    | .challenged ct =>
      let idx := Fintype.equivFin (G₁ × G₁) (inp.mpk, ct.eph)
      have hlt : idx.val < S :=
        lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod] using hS)
      pure (.guess (ct.body 0 == σ ⟨idx.val, hlt⟩))
    | _ => pure (.guess false)

/-- `unsaltedRevIbeTableAdversary` makes zero online random-oracle queries. -/
@[simp] public theorem isQueryBounded_unsaltedRevIbeTableAdversary
    {F Id Epoch G₁ G₂ Gₜ Req : Type} {mLen S : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch) (req₀ : Req)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S) :
    (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀
      hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ inp => by
    dsimp only [unsaltedRevIbeTableAdversary]
    cases inp.reply <;> exact OracleComp.IsCostBounded.pure _ 0

private theorem revIbeTableAdvice_lookup {F Id Epoch G₁ G₂ Gₜ : Type} {mLen S : ℕ}
    [Field F]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) (x r : F) :
    let idx := Fintype.equivFin (G₁ × G₁) (x • g₁, r • g₁)
    revIbeTableAdvice (S := S) pair g₁ id₀ ep₀ H
        ⟨idx.val, lt_of_lt_of_le idx.isLt (by simpa only [Fintype.card_prod] using hS)⟩ =
      (H ((), .padHash id₀ ep₀ (r • g₁)
        (r • pair (x • g₁) ((H ((), .idHash id₀)).1 + (H ((), .epHash id₀ ep₀)).1)))).2 0 := by
  intro idx
  have hlt : idx.val < Fintype.card (G₁ × G₁) := idx.isLt
  simp only [revIbeTableAdvice, hlt, ↓reduceDIte]
  have hsymm : (Fintype.equivFin (G₁ × G₁)).symm ⟨idx.val, hlt⟩ = (x • g₁, r • g₁) :=
    (Fintype.equivFin (G₁ × G₁)).symm_apply_apply (x • g₁, r • g₁)
  rw [hsymm, revIbePadFirstBit_smul]

private theorem tableAdv_phase1_run {F Id Epoch G₁ G₂ Gₜ Req : Type} {mLen q₁ S : ℕ}
    [Field F] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch) (req₀ : Req)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) (msk : F) :
    (revIbePhase1Loop g₁ msk ()
      ((unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀ hS).online
        ((unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀
          hS).preprocess H))
      q₁ [] [] [] none .init).run (fun d => pure (H d)) =
      pure (.challenged id₀ ep₀ req₀ () [] [] []) := by
  cases q₁ <;> (
    unfold revIbePhase1Loop
    simp only [unsaltedRevIbeTableAdversary, run_pure, pure_bind, List.not_mem_nil, false_and,
      ↓reduceIte])

private theorem tableAdv_phase2_run {F Id Epoch G₁ G₂ Gₜ Req : Type} {mLen q₂ S : ℕ}
    [Field F] [DecidableEq Id] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁]
    [AddCommGroup G₂] [Module F G₂]
    [AddCommGroup Gₜ] [Module F Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch) (req₀ : Req)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S)
    (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1))
    (msk : F) (ct : RevIbeCiphertext G₁ (mLen + 1)) :
    (revIbePhase2Loop g₁ msk () id₀ ep₀
      ((unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀ hS).online
        ((unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀
          hS).preprocess H))
      q₂ [] [] [] (some ()) (.challenged ct)).run (fun d => pure (H d)) =
      pure (ct.body 0 ==
        (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀
          hS).preprocess H
          ⟨(Fintype.equivFin (G₁ × G₁) (msk • g₁, ct.eph)).val,
            lt_of_lt_of_le (Fintype.equivFin (G₁ × G₁) (msk • g₁, ct.eph)).isLt
              (by simpa only [Fintype.card_prod] using hS)⟩) := by
  cases q₂ <;> (
    unfold revIbePhase2Loop
    simp only [unsaltedRevIbeTableAdversary, run_pure, pure_bind])

private theorem succProb_table_sel_eq {F Id Epoch G₁ G₂ Gₜ Req : Type} {mLen q₁ q₂ S : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (sel : Req → BitString (mLen + 1))
    (id₀ : Id) (ep₀ : Epoch) (req₀ : Req)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S) :
    (Game.succProbability (airomGame (saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂)
      (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀ hS)) : ℝ) =
      if sel req₀ 0 then 0 else 1 := by
  let A := unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀ req₀ hS
  have hbody (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1))
      (msk r : Fˣ) (a : Unit) :
      ProbComp.eval ((saltedRevIbeRealBody pair g₁ sel q₁ q₂ (msk : F) (r : F) a
        (A.online (A.preprocess H))).run fun d => pure (H d)) true =
        if sel req₀ 0 then 0 else 1 := by
    cases a
    unfold saltedRevIbeRealBody
    rw [run_bind, tableAdv_phase1_run, pure_bind, run_bind, run_query, pure_bind, run_bind,
      run_query, pure_bind, run_bind, run_query, pure_bind, tableAdv_phase2_run]
    dsimp only [A, unsaltedRevIbeTableAdversary]
    rw [revIbeTableAdvice_lookup pair g₁ id₀ ep₀ hS H (msk : F) (r : F), ProbComp.eval_pure,
      PMF.pure_apply]
    have hbit : (sel req₀ + (H ((), .padHash id₀ ep₀ ((r : F) • g₁)
        ((r : F) • pair ((msk : F) • g₁) ((H ((), .idHash id₀)).1 +
          (H ((), .epHash id₀ ep₀)).1)))).2) 0 =
        xor (sel req₀ 0) ((H ((), .padHash id₀ ep₀ ((r : F) • g₁)
          ((r : F) • pair ((msk : F) • g₁) ((H ((), .idHash id₀)).1 +
            (H ((), .epHash id₀ ep₀)).1)))).2 0) := rfl
    rw [hbit]
    cases sel req₀ 0 <;>
      cases (H ((), .padHash id₀ ep₀ ((r : F) • g₁)
        ((r : F) • pair ((msk : F) • g₁) ((H ((), .idHash id₀)).1 +
          (H ((), .epHash id₀ ep₀)).1)))).2 0 <;> simp
  have hexp (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) :
      ProbComp.eval ((saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂
        (A.online (A.preprocess H))).run fun d => pure (H d)) true =
        if sel req₀ 0 then 0 else 1 := by
    simp only [saltedRevIbeSelExp, run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_apply, hbody H, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  change (Game.succProbability (airomGame (saltedRevIbeSelExp (F := F) pair g₁ sel q₁ q₂) A) : ℝ) =
    if sel req₀ 0 then 0 else 1
  rw [Game.coe_succProbability, airomGame, PMF.bind_apply]
  simp_rw [hexp, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  cases sel req₀ 0 <;> simp

/-- **Unsalted Adaptive `IND-RID-CPA` Real-vs-Random Break.** Exact advantage `1 / 2` with zero RO
queries and `S >= |G1| * |G1|` advice bits (for any `q1, q2`). -/
public theorem advantage_unsaltedRevIbeTableAdversary_realRand_eq
    {F Id Epoch G₁ G₂ Gₜ : Type} {mLen q₁ q₂ S : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S) :
    (Game.advantage
      (saltedRevIbeRealGame (Salt := Unit) (F := F) pair g₁ q₁ q₂
        (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
          (fun _ : Fin (mLen + 1) => false) hS))
      (saltedRevIbeRandGame (Salt := Unit) (F := F) g₁ q₁ q₂
        (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
          (fun _ : Fin (mLen + 1) => false) hS)) : ℝ) = 1 / 2 := by
  let A := unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
    (fun _ : Fin (mLen + 1) => false) hS
  have hreal : (Game.succProbability (saltedRevIbeRealGame (F := F) pair g₁ q₁ q₂ A) : ℝ) = 1 :=
    succProb_table_sel_eq pair g₁ id id₀ ep₀ (fun _ : Fin (mLen + 1) => false) hS
  have hrand : (Game.succProbability (saltedRevIbeRandGame (F := F) g₁ q₁ q₂ A) : ℝ) = 1 / 2 := by
    have hbody (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1))
        (msk r : Fˣ) (a : Unit) :
        ProbComp.eval ((saltedRevIbeRandBody g₁ q₁ q₂ (msk : F) (r : F) a
          (A.online (A.preprocess H))).run fun d => pure (H d)) true = 2⁻¹ := by
      cases a
      unfold saltedRevIbeRandBody
      rw [run_bind, tableAdv_phase1_run, pure_bind, run_bind, run_sample]
      dsimp only [A]
      simp_rw [tableAdv_phase2_run, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      let b := A.preprocess H
        ⟨(Fintype.equivFin (G₁ × G₁) ((msk : F) • g₁, (r : F) • g₁)).val,
          lt_of_lt_of_le (Fintype.equivFin (G₁ × G₁) ((msk : F) • g₁, (r : F) • g₁)).isLt
            (by simpa only [Fintype.card_prod] using hS)⟩
      have hbeq : (fun ct : BitString (mLen + 1) => PMF.pure (ct 0 == b)) =
          fun ct => PMF.pure (decide (b = ct 0)) :=
        funext fun ct => congrArg PMF.pure (by cases ct 0 <;> cases b <;> rfl)
      rw [hbeq]
      simpa only [Fintype.card_bool, Nat.cast_ofNat] using
        Cslib.Probability.PMF.eval_uniformOfFintype_pi_eq_const (ι := Fin (mLen + 1)) (α := Bool)
          0 b
    have hexp (H : RevIbeDomain Unit Id Epoch G₁ Gₜ → RevIbeRange G₂ (mLen + 1)) :
        ProbComp.eval ((saltedRevIbeRandExp (F := F) g₁ q₁ q₂
          (A.online (A.preprocess H))).run fun d => pure (H d)) true = 2⁻¹ := by
      simp only [saltedRevIbeRandExp, run_bind, run_sample, ProbComp.eval_bind,
        ProbComp.eval_uniform, PMF.bind_apply, hbody H, ENNReal.tsum_mul_right, PMF.tsum_coe,
        one_mul]
    rw [Game.coe_succProbability, saltedRevIbeRandGame, airomGame, PMF.bind_apply]
    simp_rw [hexp, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    norm_num
  rw [Game.coe_advantage, hreal, hrand]
  norm_num

/-- **Unsalted Adaptive `IND-RID-CPA` Left-vs-Right Break.** Exact advantage `1` with zero RO
queries and `S >= |G1| * |G1|` advice bits (for any `q1, q2`). -/
public theorem advantage_unsaltedRevIbeTableAdversary_lr_eq
    {F Id Epoch G₁ G₂ Gₜ : Type} {mLen q₁ q₂ S : ℕ}
    [Field F] [Fintype F] [DecidableEq F]
    [Fintype Id] [DecidableEq Id]
    [Fintype Epoch] [DecidableEq Epoch] [LE Epoch] [DecidableLE Epoch]
    [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
    [AddCommGroup G₂] [Module F G₂] [Fintype G₂]
    [AddCommGroup Gₜ] [Module F Gₜ] [Fintype Gₜ] [DecidableEq Gₜ]
    (pair : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (id₀ : Id) (ep₀ : Epoch)
    (hS : Fintype.card G₁ * Fintype.card G₁ ≤ S) :
    (Game.advantage
      (saltedRevIbeLRGame (Salt := Unit) (F := F) pair g₁ q₁ q₂ false
        (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS))
      (saltedRevIbeLRGame (Salt := Unit) (F := F) pair g₁ q₁ q₂ true
        (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
          (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS)) : ℝ) = 1 := by
  have hL : (Game.succProbability (saltedRevIbeLRGame (Salt := Unit) (F := F) pair g₁ q₁ q₂ false
      (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
        (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS)) : ℝ) = 1 :=
    succProb_table_sel_eq pair g₁ (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      cond false p.2 p.1) id₀ ep₀ (fun _ => false, fun _ => true) hS
  have hR : (Game.succProbability (saltedRevIbeLRGame (Salt := Unit) (F := F) pair g₁ q₁ q₂ true
      (unsaltedRevIbeTableAdversary (G₂ := G₂) (mLen := mLen) pair g₁ id₀ ep₀
        (fun _ : Fin (mLen + 1) => false, fun _ : Fin (mLen + 1) => true) hS)) : ℝ) = 0 :=
    succProb_table_sel_eq pair g₁ (fun p : BitString (mLen + 1) × BitString (mLen + 1) =>
      cond true p.2 p.1) id₀ ep₀ (fun _ => false, fun _ => true) hS
  rw [Game.coe_advantage, hL, hR]
  norm_num

/-! ### Concrete Salted-vs-Unsalted Separation Witness -/

/-- **Salted vs. Unsalted Revocable IBE Separation Witness.** At `F = G1 = G2 = Gt = ZMod 3`,
`Id = Bool`, `Epoch = Fin 2`, `mLen = 1`, `q1 = q2 = 0`, `S = 9`, `T = 0`: unsalted (`Salt = Unit`)
achieves exact advantage `1 / 2` (Real-vs-Random) and `1` (Left-vs-Right), while every
`(9, 0)`-`AI-ROM` adversary against `Salt = BitString 16` achieves advantage strictly below `1 / 4`
in both games unconditionally. -/
public theorem salted_vs_unsalted_revocable_ibe_separation :
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    (∃ (hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9),
      (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
        (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
        (fun _ : Fin 1 => false) hS).IsQueryBounded 0 ∧
      (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
        (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
        (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS).IsQueryBounded 0 ∧
      (Game.advantage
        (saltedRevIbeRealGame (Salt := Unit) (F := ZMod 3)
          (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0
          (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
            (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
            (fun _ : Fin 1 => false) hS))
        (saltedRevIbeRandGame (Salt := Unit) (F := ZMod 3) (1 : ZMod 3) 0 0
          (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
            (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
            (fun _ : Fin 1 => false) hS)) : ℝ) = 1 / 2 ∧
      (Game.advantage
        (saltedRevIbeLRGame (Salt := Unit) (F := ZMod 3)
          (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0 false
          (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
            (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS))
        (saltedRevIbeLRGame (Salt := Unit) (F := ZMod 3)
          (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0 true
          (unsaltedRevIbeTableAdversary (G₂ := ZMod 3) (mLen := 0)
            (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) false (0 : Fin 2)
            (fun _ : Fin 1 => false, fun _ : Fin 1 => true) hS)) : ℝ) = 1) ∧
    (∀ {State : Type}
      (A : RevIbeAdversary (BitString 16) Bool (Fin 2) (ZMod 3) (ZMod 3) (ZMod 3) State
        (BitString 1) 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedRevIbeRealGame (F := ZMod 3) (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0 A)
        (saltedRevIbeRandGame (F := ZMod 3) (1 : ZMod 3) 0 0 A) : ℝ) < 1 / 4) ∧
    (∀ {State : Type}
      (A : RevIbeAdversary (BitString 16) Bool (Fin 2) (ZMod 3) (ZMod 3) (ZMod 3) State
        (BitString 1 × BitString 1) 1 9),
      A.IsQueryBounded 0 →
      (Game.advantage
        (saltedRevIbeLRGame (F := ZMod 3) (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0
          false A)
        (saltedRevIbeLRGame (F := ZMod 3) (LinearMap.mul (ZMod 3) (ZMod 3)) (1 : ZMod 3) 0 0
          true A) : ℝ) < 1 / 4) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hS : Fintype.card (ZMod 3) * Fintype.card (ZMod 3) ≤ 9 := by simp [ZMod.card]
  have haux {adv : ℝ}
      (h : adv ≤ (2048 : ℝ) / (Fintype.card (BitString 16) : ℝ) +
        2 * Real.log 2 * ((9 : ℝ) + 4) * (revIbeExpQueries 0 0 0 : ℝ) / (2048 : ℝ) +
        (2 : ℝ) ^ (-(4 : ℝ))) : adv < 1 / 4 := by
    have hSalt : Fintype.card (BitString 16) = 2 ^ 16 := by simp [BitString]
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
    have h2pow : (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 16 := by
      rw [Real.rpow_neg zero_le_two]
      norm_num
    simp only [revIbeExpQueries, hSalt, h2pow] at h
    norm_num at h
    linarith
  refine ⟨⟨hS, isQueryBounded_unsaltedRevIbeTableAdversary _ _ _ _ _ hS,
    isQueryBounded_unsaltedRevIbeTableAdversary _ _ _ _ _ hS,
    advantage_unsaltedRevIbeTableAdversary_realRand_eq _ _ _ _ hS,
    advantage_unsaltedRevIbeTableAdversary_lr_eq _ _ _ _ hS⟩, ?_, ?_⟩
  · intro State A hA
    exact haux (airom_saltedRevIbe_real_rand_zero_le (LinearMap.mul (ZMod 3) (ZMod 3))
      (1 : ZMod 3) 0 0 A hA (P := 2048) (by norm_num) (slack := 4) (by norm_num))
  · intro State A hA
    exact haux (airom_saltedRevIbe_lr_zero_le (LinearMap.mul (ZMod 3) (ZMod 3))
      (1 : ZMod 3) 0 0 A hA (P := 2048) (by norm_num) (slack := 4) (by norm_num))

end Cslib.Crypto.AIROM.SaltedRevocableIBE
