/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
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

1. **General `(P, q, T)` reduction to One-More CDH (`bfrom_blindBls_le`)**: zero-loss bridge into
   `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le` over `Multiplicative G0` with the keyed
   homomorphic bijection `x |-> sk^(-1) * x`, yielding
   `P / |Salt| + Pr[blindBlsOmCdhGame F g0 g1 q O B]` for all `P`, `q`, `T`, and `|Salt|`.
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
open Cslib.Crypto.AIROM.SaltedBlindSig
open Cslib.Crypto.AIROM.SaltedFDH
open scoped ENNReal

/-! ### Private Algebraic BLS Adapters -/

section Adapters

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

private def blsPerm (sk : Fˣ) : G₀ ≃ G₀ where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]
  right_inv h := by
    dsimp only
    rw [← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]

private def blsMulEquiv (sk : Fˣ) : Multiplicative G₀ ≃* Multiplicative G₀ where
  toFun x := Multiplicative.ofAdd ((sk : F)⁻¹ • Multiplicative.toAdd x)
  invFun y := Multiplicative.ofAdd ((sk : F) • Multiplicative.toAdd y)
  left_inv x := by simp [← mul_smul]
  right_inv y := by simp [← mul_smul]
  map_mul' x y := by simp [toAdd_mul, smul_add, ofAdd_add]

private theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G₀) :
    blsPerm sk σ = h ↔ σ = (sk : F) • h :=
  ⟨fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul],
    fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]⟩

private theorem pair_eq_iff_blsPerm_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ blsPerm sk σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff, blsPerm_eq_iff]

private theorem pair_eq_iff_blsMulEquiv_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔
      blsMulEquiv sk (Multiplicative.ofAdd σ) = Multiplicative.ofAdd h := by
  rw [pair_eq_iff_blsPerm_eq hpair sk]
  simp [blsMulEquiv, blsPerm]

private def toMulOracle {P : ℕ} (O : BitFixingOracle (Salt × M) G₀ P) :
    BitFixingOracle (Salt × M) (Multiplicative G₀) P :=
  ⟨O.fixed, O.card_le, fun p => Multiplicative.ofAdd (O.vals p)⟩

private theorem toMulOracle_toPMF [Fintype Salt] [DecidableEq Salt] [Fintype M] [DecidableEq M]
    [Fintype G₀] [Nonempty G₀] {P : ℕ} (O : BitFixingOracle (Salt × M) G₀ P) :
    (toMulOracle O).toPMF =
      O.toPMF.map (fun H : Salt × M → G₀ => fun p => Multiplicative.ofAdd (H p)) := by
  let e : (Salt × M → G₀) ≃ (Salt × M → Multiplicative G₀) :=
    Equiv.arrowCongr (Equiv.refl _) Multiplicative.ofAdd
  ext H'
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm H')]
  · rw [ite_eq_left (by
      ext p
      simp [e])]
    simp only [BitFixingOracle.toPMF_eq_pi, Probability.PMF.pi_apply]
    refine Finset.prod_congr rfl fun d _ => ?_
    by_cases hd : d ∈ O.fixed
    · simp only [toMulOracle, hd, ↓reduceIte, PMF.pure_apply]
      have hiff : H' d = Multiplicative.ofAdd (O.vals d) ↔ e.symm H' d = O.vals d :=
        ⟨fun h => Multiplicative.ofAdd.injective (by simpa [e] using h),
          fun h => by simpa [e] using congrArg Multiplicative.ofAdd h⟩
      by_cases h1 : H' d = Multiplicative.ofAdd (O.vals d)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.mpr h2))]
    · simp only [toMulOracle, hd, ↓reduceIte, PMF.uniformOfFintype_apply]
      exact congrArg (fun n : ℕ => (n : ENNReal)⁻¹) (Fintype.card_congr Multiplicative.ofAdd).symm
  · intro H _ hne
    have hne' : H' ≠ fun p => Multiplicative.ofAdd (H p) := fun heq =>
      hne (by
        ext p
        exact Multiplicative.ofAdd.injective (by simpa [e] using congrFun heq.symm p))
    simp [hne']
  · intro h
    exact absurd (Finset.mem_univ _) h

private def blindBlsToBlindSig (F : Type) [Field F] [Module F G₀] [Module F G₁]
    (g₀ : G₀) (g₁ : G₁) (B : BlindBlsOnline G₀ G₁ Salt M State)
    (c : BlindSigChallenge Fˣ Salt (Multiplicative G₀) State) :
    ProbOracleComp (fun _ : Salt × M => Multiplicative G₀)
      (BlindSigQuery M (Multiplicative G₀) State) := do
  let resp ← (B ⟨(c.pk : F) • g₀, (c.pk : F) • g₁, c.salt,
    c.reply.map fun (s, y) => (s, Multiplicative.toAdd y)⟩).simulate
    (fun q => Multiplicative.toAdd <$> ProbOracleComp.query q)
  return match resp with
    | .forge out => .forge (out.map fun (m, σ) => (m, Multiplicative.ofAdd σ))
    | .sign y st' => .sign (Multiplicative.ofAdd y) st'

private theorem isQueryBounded_blindBlsToBlindSig {T : ℕ} (g₀ : G₀) (g₁ : G₁)
    {B : BlindBlsOnline G₀ G₁ Salt M State} (hB : ∀ c, (B c).IsQueryBounded T)
    (c : BlindSigChallenge Fˣ Salt (Multiplicative G₀) State) :
    (blindBlsToBlindSig F g₀ g₁ B c).IsQueryBounded T := by
  unfold blindBlsToBlindSig
  have hsim := (hB ⟨(c.pk : F) • g₀, (c.pk : F) • g₁, c.salt,
    c.reply.map fun (s, y) => (s, Multiplicative.toAdd y)⟩).simulate fun q => by
    simpa [map_eq_bind_pure_comp] using
      (IsQueryBounded.query (spec := fun _ : Salt × M => Multiplicative G₀) q).bind
        fun y => .pure (Multiplicative.toAdd y) 0
  refine (hsim.bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (Nat.add_zero T).le

omit [AddCommGroup G₀] in
private theorem run_simulate_toAdd {α : Type} (p : ProbOracleComp (fun _ : Salt × M => G₀) α)
    (H : Salt × M → G₀) :
    (p.simulate (fun q => Multiplicative.toAdd <$>
        ProbOracleComp.query (spec := fun _ : Salt × M => Multiplicative G₀) q)).run
      (fun q => pure (Multiplicative.ofAdd (H q))) =
    p.run (fun q => pure (H q)) := by
  rw [run, interpret_simulate]
  rfl

private theorem run_verifyAll_eq [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H : Salt × M → G₀) :
    ∀ out : List (M × G₀),
      (blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a out).run (fun x => pure (H x)) =
      (blindSigVerifyAll (blsMulEquiv (G₀ := G₀)) sk a
        (out.map fun (m, σ) => (m, Multiplicative.ofAdd σ))).run
          (fun x => pure (Multiplicative.ofAdd (H x)))
  | [] => rfl
  | (m, σ) :: rest => by
    simp only [blindBlsVerifyAll, List.map_cons, blindSigVerifyAll, run_bind, run_query, pure_bind,
      run_verifyAll_eq hpair sk a H rest, run_pure]
    refine congrArg (_ >>= ·) (funext fun b => ?_)
    exact congrArg (fun d => pure (d && b))
      (decide_eq_decide.mpr (pair_eq_iff_blsMulEquiv_eq hpair sk σ (H (a, m))))

private theorem run_blindBlsLoop_eq [DecidableEq M] [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H : Salt × M → G₀) (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ∀ (rem used : ℕ) (st : Option (State × G₀)),
      (blindBlsLoop pair g₀ g₁ sk a B rem used st).run (fun x => pure (H x)) =
      (blindSigLoop (blsMulEquiv (G₀ := G₀)) sk a (blindBlsToBlindSig F g₀ g₁ B) rem used
        (st.map fun (s, y) => (s, Multiplicative.ofAdd y))).run
          (fun x => pure (Multiplicative.ofAdd (H x)))
  | rem, used, st => by
    rw [blindBlsLoop, blindSigLoop, blindBlsToBlindSig]
    have hreply : (st.map fun (s, y) => (s, Multiplicative.ofAdd y)).map
        (fun (s, y) => (s, Multiplicative.toAdd y)) = st := by cases st <;> simp
    simp only [hreply, run_bind, run_simulate_toAdd, bind_assoc, pure_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge out =>
      have hlen : (out.map fun (m, σ) => (m, Multiplicative.ofAdd σ)).length = out.length :=
        List.length_map _
      have hmap : (out.map fun (m, σ) => (m, Multiplicative.ofAdd σ)).map Prod.fst =
          out.map Prod.fst := by simp [List.map_map, Function.comp_def]
      simp only [hlen, hmap]
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
      · simp only [hw, and_self, ↓reduceIte, run_verifyAll_eq hpair sk a H out]
      · simp only [hw, ↓reduceIte, run_pure]
    | sign y st' =>
      cases rem with
      | zero => rfl
      | succ rem' =>
        dsimp only
        have hsymm : (blsMulEquiv sk).symm (Multiplicative.ofAdd y) =
            Multiplicative.ofAdd ((sk : F) • y) := rfl
        rw [hsymm]
        exact run_blindBlsLoop_eq hpair sk a H B rem' (used + 1) (some (st', (sk : F) • y))

private theorem runState_simulate_omCdh [DecidableEq Salt] {α : Type}
    (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀) (t : M → G₀)
    (p : ProbOracleComp (fun _ : Salt × M => G₀) α) (n : ℕ) :
    (((p.simulate (fun q => Multiplicative.toAdd <$> ProbOracleComp.query q)).simulate
        (blindSigRoHandler a fun x => Multiplicative.ofAdd (H0 x))).runState
      (ctiOracle (fun s => (blsMulEquiv s).toEquiv) sk fun m => Multiplicative.ofAdd (t m))).run n =
    ((p.simulate (blindSigRoHandler a H0)).runState (omCdhOracle sk t)).run n := by
  rw [runState, runState, interpret_simulate, interpret_simulate, interpret_simulate]
  refine congrArg (fun h => StateT.run (OracleComp.interpret (OracleComp.sumHandler _ h) p) n) ?_
  funext ⟨a', m⟩
  by_cases ha : a' = a
  · subst ha
    rw [map_eq_bind_pure_comp, OracleComp.interpret_bind]
    simp only [Function.comp_def, interpret_query, OracleComp.interpret_pure,
      blindSigRoHandler, ↓reduceIte]
    rfl
  · rw [map_eq_bind_pure_comp, OracleComp.interpret_bind]
    simp only [Function.comp_def, interpret_query, OracleComp.interpret_pure,
      blindSigRoHandler, ha, ↓reduceIte]
    rfl

private theorem omCdhLoop_sim_eq [DecidableEq Salt] [DecidableEq M] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀) (t : M → G₀)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ∀ (rem n : ℕ) (st : Option (State × G₀)),
      (((blindSigInvLoop sk a (fun x => Multiplicative.ofAdd (H0 x))
          (blindBlsToBlindSig F g₀ g₁ B) rem
          (st.map fun (s, y) => (s, Multiplicative.ofAdd y))).runState
        (ctiOracle (fun s => (blsMulEquiv s).toEquiv) sk fun m => Multiplicative.ofAdd (t m))).run
        n >>= fun z =>
          pure (ctiWin (fun s x => (blsMulEquiv s).toEquiv x) sk
            (fun m => Multiplicative.ofAdd (t m)) z.2 z.1)) =
      (((blindBlsOmCdhLoop ((sk : F) • g₀) ((sk : F) • g₁) a H0 B rem st).runState
        (omCdhOracle sk t)).run n >>= fun z => pure (omCdhWin sk t z.2 z.1))
  | rem, n, st => by
    rw [blindSigInvLoop, blindBlsOmCdhLoop, blindBlsToBlindSig]
    have hreply : (st.map fun (s, y) => (s, Multiplicative.ofAdd y)).map
        (fun (s, y) => (s, Multiplicative.toAdd y)) = st := by cases st <;> simp
    simp only [hreply, simulate_bind, simulate_pure, runState_bind, StateT.run_bind,
      runState_simulate_omCdh, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun (resp, n') => ?_)
    cases resp with
    | forge out =>
      simp only [pure_bind, runState_pure, StateT.run_pure, ctiWin, omCdhWin,
        List.length_map, List.map_map, Function.comp_def, List.all_map]
      congr 2
      refine congrArg (out.all ·) (funext fun (m, σ) => ?_)
      exact decide_eq_decide.mpr (by simpa [blsMulEquiv, blsPerm] using blsPerm_eq_iff sk σ (t m))
    | sign y st' =>
      cases rem with
      | zero => simp [ctiWin, omCdhWin]
      | succ rem' =>
        have hs2 : StateT.run (omCdhOracle sk t (.inr y)) n' = pure ((sk : F) • y, n' + 1) := rfl
        simp only [pure_bind, runState_bind, runState_query, StateT.run_bind, hs2]
        exact omCdhLoop_sim_eq g₀ g₁ sk a H0 t B rem' (n' + 1) (some (st', (sk : F) • y))

end Adapters

/-! ### Main `BF-ROM` Reductions -/

section MainBFROM

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private theorem bfromGame_blindBls_eq_blindSig {P q : ℕ}
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P) (B : BlindBlsOnline G₀ G₁ Salt M State) :
    bfromGame O (blindBlsExp pair g₀ g₁ q) B =
      bfromGame (toMulOracle O) (blindSigExp (blsMulEquiv (F := F) (G₀ := G₀)) q)
        (blindBlsToBlindSig F g₀ g₁ B) := by
  unfold bfromGame evalAgainstOracle
  rw [toMulOracle_toPMF, PMF.bind_map]
  refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
  dsimp only [Function.comp_def]
  unfold blindBlsExp blindSigExp
  simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a => ?_))
  simpa using congrArg ProbComp.eval (run_blindBlsLoop_eq hpair sk a H B q 0 none)

private theorem blindSigCtiGame_eq_omCdhGame {P q : ℕ}
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) :
    blindSigCtiGame (blsMulEquiv (F := F) (G₀ := G₀)) q (toMulOracle O)
      (blindBlsToBlindSig F g₀ g₁ B) = blindBlsOmCdhGame F g₀ g₁ q O B := by
  let et : (M → G₀) ≃ (M → Multiplicative G₀) :=
    Equiv.arrowCongr (Equiv.refl M) Multiplicative.ofAdd
  unfold blindSigCtiGame ctiExp blindSigCoins blindBlsOmCdhGame
  rw [toMulOracle_toPMF, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind O.toPMF) (funext fun H0 => ?_)
  refine congrArg (PMF.bind _) (funext fun sk => ?_)
  rw [uniformOracle, ← Probability.PMF.uniformOfFintype_map_equiv et, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun t => ?_)
  dsimp only [Function.comp_def, blindSigInverter]
  have het : et t = fun m => Multiplicative.ofAdd (t m) := rfl
  rw [het]
  simpa using congrArg ProbComp.eval (omCdhLoop_sim_eq g₀ g₁ sk a H0 t B q 0 none)

/-- **BF-ROM One-More Unforgeability Reduction for Salted Blind BLS (General `q`).**
Against any `P`-bit-fixing oracle `O` on `Salt x M -> G0`, every adaptive `q`-blind-signing-query
forger `B` wins `blindBlsExp` with probability at most
`P / |Salt| + Pr[blindBlsOmCdhGame F g0 g1 q O B]`, valid for all `P`, `q`, `T`, and `|Salt|`. -/
public theorem bfrom_blindBls_le {P q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O B) : ℝ) := by
  have h := (bfrom_blindSig_le (q := q) (blsMulEquiv (F := F) (G₀ := G₀)) (toMulOracle O)
    (blindBlsToBlindSig F g₀ g₁ B) (isQueryBounded_blindBlsToBlindSig g₀ g₁ hB)).2
  rwa [← bfromGame_blindBls_eq_blindSig hpair O B,
    blindSigCtiGame_eq_omCdhGame g₀ g₁ O B] at h

/-- `bfrom_blindBls_le` with an assumed bound `eps` on `blindBlsOmCdhGame`. -/
public theorem bfrom_blindBls_le_of_omCdh_le {P q T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T)
    {eps : ℝ} (hOm : (Game.succProbability (blindBlsOmCdhGame F g₀ g₁ q O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps :=
  (bfrom_blindBls_le pair g₀ g₁ hpair O B hB).trans (add_le_add le_rfl hOm)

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
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (O : BitFixingOracle (Salt × M) G₀ P)
    (B : BlindBlsOnline G₀ G₁ Salt M State) (hB : ∀ c, (B c).IsQueryBounded T) :
    (Game.succProbability (bfromGame O (blindBlsExp pair g₀ g₁ 0) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        1 / (Fintype.card G₀ : ℝ) +
        (T : ℝ) * (Game.succProbability (blindBlsCdhGame F g₀ g₁ T O B) : ℝ) := by
  by_cases hM : Nonempty M
  · let m0 : M := Classical.arbitrary M
    have hgame : bfromGame O (blindBlsExp pair g₀ g₁ 0) B =
        bfromGame O (saltedFdhExp (blsPerm (F := F) (G₀ := G₀)) 0)
          (blindBlsToFdh0 F g₀ g₁ m0 B) := by
      unfold bfromGame evalAgainstOracle
      refine congrArg (PMF.bind O.toPMF) (funext fun H => ?_)
      unfold blindBlsExp saltedFdhExp
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg (PMF.bind _) (funext fun sk => congrArg (PMF.bind _) (funext fun a => ?_))
      rw [blindBlsLoop, saltedFdhLoop, blindBlsToFdh0]
      simp only [bind_assoc, run_bind, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun resp => ?_)
      cases resp with
      | forge out =>
        cases out with
        | nil => simp [run_pure, ProbComp.eval_pure]
        | cons p rest =>
          cases rest with
          | nil =>
            obtain ⟨m, σ⟩ := p
            simp only [blindBlsVerifyAll, run_bind, run_query, run_pure, pure_bind,
              ProbComp.eval_pure, PMF.pure_bind, List.length_singleton, List.map_cons, List.map_nil,
              List.nodup_singleton, and_self, ↓reduceIte, Bool.and_true, List.not_mem_nil,
              not_false_eq_true, true_and, pair_eq_iff_blsPerm_eq hpair sk]
          | cons _ _ => simp [run_pure, ProbComp.eval_pure]
      | sign _ _ => simp [run_pure, ProbComp.eval_pure]
    have hB' : ∀ c, (blindBlsToFdh0 F g₀ g₁ m0 B c).IsQueryBounded T := fun c =>
      ((hB _).bind (m := 0) fun resp => by
        cases resp with
        | forge out =>
          cases out with
          | nil => exact .pure _ 0
          | cons _ rest =>
            cases rest with
            | nil => exact .pure _ 0
            | cons _ _ => exact .pure _ 0
        | sign _ _ => exact .pure _ 0).mono (Nat.add_zero T).le
    have hmain := bfrom_saltedFdh_le (q := 0) (blsPerm (F := F) (G₀ := G₀)) O
      (blindBlsToFdh0 F g₀ g₁ m0 B) hB'
    rw [← hgame] at hmain
    simp only [zero_add, one_mul] at hmain
    by_cases hT : 0 < T
    · rwa [saltedFdhTarget_eq_blindBlsCdhGame hT g₀ hg₀ g₁ m0 O B] at hmain
    · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT
      subst hT0
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hmain
  · have hfalse : bfromGame O (blindBlsExp pair g₀ g₁ 0) B = PMF.pure false := by
      unfold bfromGame evalAgainstOracle blindBlsExp
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false)
        fun H _ => ?_).trans (PMF.bind_const _ _)
      simp only [run_bind, run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun sk _ =>
        ?_).trans (PMF.bind_const _ _)
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun a _ =>
        ?_).trans (PMF.bind_const _ _)
      rw [blindBlsLoop, run_bind, ProbComp.eval_bind]
      refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun resp _ =>
        ?_).trans (PMF.bind_const _ _)
      cases resp with
      | forge out =>
        cases out with
        | nil => simp [run_pure, ProbComp.eval_pure]
        | cons p _ => exact absurd ⟨p.1⟩ hM
      | sign _ _ => simp [run_pure, ProbComp.eval_pure]
    rw [hfalse]
    simp only [Game.succProbability, PMF.pure_apply_of_ne false true (by decide)]
    positivity

/-- `bfrom_blindBls_zero_sign_le` with an assumed bound `eps` on `blindBlsCdhGame`. -/
public theorem bfrom_blindBls_zero_sign_le_of_cdh_le {P T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀)
    (hg₀ : Function.Bijective fun k : F => k • g₀) (g₁ : G₁)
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
