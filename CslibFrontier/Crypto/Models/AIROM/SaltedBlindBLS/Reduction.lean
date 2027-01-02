/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Internal.BlindSigBridge
import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Reduction
import CslibFrontier.Crypto.Models.AIROM.SaltedFDH.Reduction
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` One-More Unforgeability Reductions for Salted Blind BLS

Proves two concrete `(P, T)`-`BF-ROM` reductions for Boldyreva-style salted random-oracle Blind
BLS signatures (the unconditional `T = 0` bound for all `q` lives in
`CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.ZeroQuery`):

1. **General `(P, q)` reduction to One-More CDH (`bfrom_blindBls_le`)**: zero-loss bridge into
   `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le_of_cti_le` over `Multiplicative G0` with
   the keyed homomorphic bijection `x |-> sk^(-1) * x`, yielding
   `P / |Salt| + Pr[blindBlsOmCdhGame F g0 g1 q O B]` for all `P`, `q`, and `|Salt|` (no query bound
   needed).
2. **Zero-signing-query (`q = 0`) reduction to single-target CDH (`bfrom_blindBls_zero_sign_le`)**:
   zero-loss bridge into `Cslib.Crypto.AIROM.SaltedFDH.bfrom_saltedFdh_le` (at `q = 0`), yielding
   `P / |Salt| + 1 / |G0| + T * Pr[blindBlsCdhGame F g0 g1 T O B]`.

All explicit reduction adapter helpers are kept `private`, and exported theorems state conditional
bounds directly on `blindBlsOmCdhGame` / `blindBlsCdhGame` (zero reduction rows under
`SecurityPremises.lean --reductions`).

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_le_of_omCdh_le`: general `BF-ROM` reduction to
  One-More CDH.
* `Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_sign_le`,
  `Cslib.Crypto.AIROM.SaltedBlindBLS.bfrom_blindBls_zero_sign_le_of_cdh_le`: `q = 0` `BF-ROM`
  reduction to single-target CDH.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedBlindBLS.Internal
open Cslib.Crypto.AIROM.SaltedBlindSig
open Cslib.Crypto.AIROM.SaltedFDH

/-! ### Private Oracle Transport -/

private theorem toMulOracle_toPMF {G₀ Salt M : Type} [Fintype Salt] [DecidableEq Salt]
    [Fintype M] [DecidableEq M] [Fintype G₀] [AddCommGroup G₀] {P : ℕ}
    (O : BitFixingOracle (Salt × M) G₀ P) :
    (toMulOracle O).toPMF = O.toPMF.map (fun H p => Multiplicative.ofAdd (H p)) := by
  rw [BitFixingOracle.toPMF_eq_pi, BitFixingOracle.toPMF_eq_pi, ← Probability.PMF.pi_map]
  refine congrArg Probability.PMF.pi (funext fun d => ?_)
  by_cases hd : d ∈ O.fixed <;>
    simp [toMulOracle, hd, Probability.PMF.uniformOfFintype_map_equiv Multiplicative.ofAdd]

/-! ### Main `BF-ROM` Reductions -/

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

/-- **BF-ROM One-More Unforgeability Reduction for Salted Blind BLS (General `q`).**
Against any `P`-bit-fixing oracle `O` on `Salt x M -> G0`, every adaptive `q`-blind-signing-query
forger `B` wins `blindBlsExp` with probability at most
`P / |Salt| + Pr[blindBlsOmCdhGame F g0 g1 q O B]`, valid for all `P`, `q`, and `|Salt|`
(no query bound needed). -/
public theorem bfrom_blindBls_le {P q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O B) : ℝ) := by
  have hgame : bfromGame O (blindBlsExp pair g₀ g₁ q) B =
      bfromGame (toMulOracle O) (blindSigExp (blsMulEquiv (F := F) (G₀ := G₀)) q)
        (blindBlsToBlindSig F g₀ g₁ B) := by
    unfold bfromGame evalAgainstOracle
    rw [toMulOracle_toPMF, PMF.bind_map]
    refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
    simp only [Function.comp_def, blindBlsExp, blindSigExp, run_bind, run_sample,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a => ?_))
    simpa using congrArg ProbComp.eval (run_blindBlsLoop_eq hpair sk a H B q 0 none)
  have hcti : blindSigCtiGame (blsMulEquiv (F := F) (G₀ := G₀)) q
      (toMulOracle O) (blindBlsToBlindSig F g₀ g₁ B) = blindBlsOmCdhGame F g₀ g₁ q O B := by
    let et : (M → G₀) ≃ (M → Multiplicative G₀) :=
      Equiv.arrowCongr (Equiv.refl M) Multiplicative.ofAdd
    unfold blindSigCtiGame ctiExp blindSigCoins blindBlsOmCdhGame
    rw [toMulOracle_toPMF, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [PMF.map_comp, PMF.bind_map]
    refine congrArg (PMF.bind O.toPMF) (funext fun H0 =>
      congrArg (PMF.bind _) (funext fun sk => ?_))
    rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv et, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun t => ?_)
    dsimp only [Function.comp_def, blindSigInverter]
    rw [show (fun x => Multiplicative.ofAdd (H0 x)) = Multiplicative.ofAdd ∘ H0 from rfl,
      show et t = Multiplicative.ofAdd ∘ t from rfl]
    simpa using congrArg ProbComp.eval (omCdhLoop_sim_eq g₀ g₁ sk a H0 t B q 0 none)
  have h := bfrom_blindSig_le_of_cti_le (q := q) (blsMulEquiv (F := F) (G₀ := G₀))
    (toMulOracle O) (blindBlsToBlindSig F g₀ g₁ B) (eps := _) le_rfl
  rw [← hgame] at h
  exact h.trans_eq (by rw [← hcti]; rfl)

/-- `bfrom_blindBls_le` with an assumed bound `eps` on `blindBlsOmCdhGame`. -/
public theorem bfrom_blindBls_le_of_omCdh_le {P q : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State)
    {eps : ℝ} (hOm : (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps :=
  (bfrom_blindBls_le pair g₀ g₁ hpair O B).trans (add_le_add le_rfl hOm)

/-! ### Zero-Signing-Query (`q = 0`) Reduction to Single-Target CDH -/

private noncomputable def scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) :
    (M → F) ≃ (M → G₀) :=
  Equiv.arrowCongr (Equiv.refl M)
    ((Equiv.mulLeft₀ (sk : F) sk.ne_zero).trans
      (Equiv.ofBijective (fun k : F => k • g₀) hg₀))

omit [Fintype F] [DecidableEq F] [Fintype G₀] [DecidableEq G₀] [Fintype M] [DecidableEq M] in
private theorem blsPerm_scalarTableEquiv (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ) (r : M → F) (m : M) :
    blsPerm sk (scalarTableEquiv g₀ hg₀ sk r m) = r m • g₀ := by
  simp [blsPerm, scalarTableEquiv, ← mul_smul]

private def blindBlsToFdh0 (F : Type) [Field F] [Module F G₀] [Module F G₁]
    (g₀ : G₀) (g₁ : G₁) (m0 : M) (B : BlindBlsOnline G₀ G₁ Salt M State)
    (c : SaltedFdhChallenge Fˣ Salt G₀ Unit) :
    ProbOracleComp (fun _ : Salt × M => G₀) (SaltedFdhQuery M Salt G₀ Unit) :=
  B ⟨(c.pk : F) • g₀, (c.pk : F) • g₁, c.salt, none⟩ >>= fun
    | .forge [(m, σ)] => pure (.forge m ⟨c.salt, σ⟩)
    | _ => pure (.sign m0 ())

omit [Fintype F] [DecidableEq F] [Fintype G₀] [DecidableEq G₀] [Fintype Salt] [Nonempty Salt]
  [Fintype M] in
private theorem plantOracle_bls_eq (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (sk : Fˣ)
    (a : Salt) (H0 : Salt × M → G₀) (r : M → F) (y : G₀) (idx : ℕ) :
    saltedFdhPlantOracle (fun s => blsPerm s) sk a H0 (scalarTableEquiv g₀ hg₀ sk r) y idx =
      saltedFdhPlantOracle (PK := Unit) (fun _ x => x) () a H0 (fun m => r m • g₀) y idx := by
  funext ⟨a', m⟩ sim
  simp only [saltedFdhPlantOracle, blsPerm_scalarTableEquiv g₀ hg₀ sk r m]

private theorem saltedFdhTarget_eq_blindBlsCdhGame {P T : ℕ} (hT : 0 < T)
    (g₀ : G₀) (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁) (m0 : M)
    (O : BitFixingOracle (Salt × M) G₀ P) (B : BlindBlsOnline G₀ G₁ Salt M State) :
    saltedFdhTargetInvertGame (fun s => blsPerm s) 0 T O (blindBlsToFdh0 F g₀ g₁ m0 B) =
      blindBlsCdhGame F g₀ g₁ T O B := by
  have hQ : 0 < (0 + 1) * T := by omega
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have : Nonempty (Fin ((0 + 1) * T)) := ⟨⟨0, hQ⟩⟩
  have heqFin : (0 + 1) * T = T := one_mul T
  unfold saltedFdhTargetInvertGame blindBlsCdhGame
  rw [dite_eq_left hQ, dite_eq_left hT]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun y =>
    congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun H0 => ?_))))
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv (scalarTableEquiv g₀ hg₀ sk),
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_def]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (Fin.castOrderIso heqFin.symm).toEquiv,
    PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun idx => ?_)
  dsimp only [Function.comp_def]
  rw [saltedFdhSimLoop, blindBlsToFdh0, plantOracle_bls_eq g₀ hg₀ sk]
  simp only [runState_bind, StateT.run_bind, bind_assoc]
  refine congrArg ProbComp.eval (congrArg (_ >>= ·) (funext fun (resp, _) => ?_))
  cases resp with
  | forge out =>
    cases out with
    | nil => simp [runState_pure, StateT.run_pure]
    | cons p rest =>
      cases rest with
      | nil => simp [runState_pure, StateT.run_pure, blsPerm_eq_iff]
      | cons _ _ => simp [runState_pure, StateT.run_pure]
  | sign _ _ => simp [runState_pure, StateT.run_pure]

/-- **BF-ROM Zero-Signing-Query (`q = 0`) Reduction to Single-Target CDH.**
Against any `P`-bit-fixing oracle `O` on `Salt x M -> G0`, every `T`-query Blind BLS forger making
zero blind-signing queries wins `blindBlsExp pair g0 g1 0` with probability at most
`P / |Salt| + 1 / |G0| + T * Pr[blindBlsCdhGame F g0 g1 T O B]`. -/
public theorem bfrom_blindBls_zero_sign_le {P T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Surjective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ 0) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G₀ : ℝ) +
        (T : ℝ) * (Game.succProbability (blindBlsCdhGame F g₀ g₁ T O B) : ℝ) := by
  rcases eq_or_ne g₀ 0 with rfl | hne
  · have hcard : Fintype.card G₀ = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x => (hg₀ x).elim fun k hk => hk ▸ smul_zero k⟩
    rw [hcard, Nat.cast_one, div_one]
    have hprob : (Game.succProbability (bfromGame O (blindBlsExp pair 0 g₁ 0) B) : ℝ) ≤ 1 :=
      Game.coe_succProbability _ ▸ Probability.PMF.toReal_apply_le_one _ true
    linarith [show (0 : ℝ) ≤ (P : ℝ) / (Fintype.card Salt : ℝ) by positivity,
      show (0 : ℝ) ≤ (T : ℝ) * (Game.succProbability (blindBlsCdhGame F 0 g₁ T O B) : ℝ) by
        positivity]
  have hbij : Function.Bijective fun k : F => k • g₀ :=
    ⟨fun k₁ k₂ heq => sub_eq_zero.mp
        ((smul_eq_zero.mp (by rwa [sub_smul, sub_eq_zero])).resolve_right hne), hg₀⟩
  by_cases hM : Nonempty M
  · let m0 : M := Classical.arbitrary M
    have hgame : bfromGame O (blindBlsExp pair g₀ g₁ 0) B =
        bfromGame O (saltedFdhExp (blsPerm (F := F) (G₀ := G₀)) 0)
          (blindBlsToFdh0 F g₀ g₁ m0 B) := by
      simp only [bfromGame, evalAgainstOracle, blindBlsExp, saltedFdhExp, run_bind, run_sample,
        ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind O.toPMF) (funext fun H => congrArg (PMF.bind _) (funext fun sk =>
        congrArg (PMF.bind _) (funext fun a => ?_)))
      rw [blindBlsLoop, saltedFdhLoop, blindBlsToFdh0]
      simp only [bind_assoc, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      rcases resp with ⟨_, _⟩ | (_ | ⟨⟨m, σ⟩, _ | _⟩)
      · simp [run_pure, ProbComp.eval_pure]
      · simp [run_pure, ProbComp.eval_pure]
      · simp only [blindBlsVerifyAll, run_bind, run_query, run_pure, pure_bind,
          ProbComp.eval_pure, PMF.pure_bind, List.length_singleton, List.map_cons, List.map_nil,
          List.nodup_singleton, and_self, ↓reduceIte, Bool.and_true, List.not_mem_nil,
          not_false_eq_true, true_and, pair_eq_iff_blsPerm_eq hpair sk]
      · simp [run_pure, ProbComp.eval_pure]
    have hB' : ∀ c, (blindBlsToFdh0 F g₀ g₁ m0 B c).IsQueryBounded T := fun c =>
      ((hB _).bind (m := 0) fun resp => by
        rcases resp with ⟨_, _⟩ | (_ | ⟨_, _ | _⟩) <;> exact .pure _ 0).mono (Nat.add_zero T).le
    have hmain := bfrom_saltedFdh_le (q := 0) (blsPerm (F := F) (G₀ := G₀)) O
      (blindBlsToFdh0 F g₀ g₁ m0 B) hB'
    rw [← hgame, zero_add, one_mul] at hmain
    by_cases hT : 0 < T
    · rwa [saltedFdhTarget_eq_blindBlsCdhGame hT g₀ hbij g₁ m0 O B] at hmain
    · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
      subst hT0
      simpa using hmain
  · have hloop (H : Salt × M → G₀) (sk : Fˣ) (a : Salt) :
        ProbComp.eval ((blindBlsLoop pair g₀ g₁ sk a B 0 0 none).run fun x => pure (H x)) =
          PMF.pure false := by
      rw [blindBlsLoop, run_bind, ProbComp.eval_bind]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun resp _ =>
        ?_).trans (PMF.bind_const _ _)
      rcases resp with ⟨_, _⟩ | (_ | ⟨p, _⟩)
      · simp [run_pure, ProbComp.eval_pure]
      · simp [run_pure, ProbComp.eval_pure]
      · exact absurd ⟨p.1⟩ hM
    have hfalse : bfromGame O (blindBlsExp pair g₀ g₁ 0) B = PMF.pure false := by
      simp [bfromGame, evalAgainstOracle, blindBlsExp, run_bind, run_sample, ProbComp.eval_bind,
        hloop, PMF.bind_const]
    rw [hfalse]
    simp only [Game.succProbability, PMF.pure_apply_of_ne false true (by decide)]
    positivity

/-- `bfrom_blindBls_zero_sign_le` with an assumed bound `eps` on `blindBlsCdhGame`. -/
public theorem bfrom_blindBls_zero_sign_le_of_cdh_le {P T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Surjective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T)
    {eps : ℝ} (hCdh : (Game.succProbability (blindBlsCdhGame F g₀ g₁ T O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ 0) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + 1 / (Fintype.card G₀ : ℝ) + (T : ℝ) * eps :=
  (bfrom_blindBls_zero_sign_le pair g₀ hg₀ g₁ hpair O B hB).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hCdh (Nat.cast_nonneg T)))

end MainBFROM

end Cslib.Crypto.AIROM.SaltedBlindBLS
