/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Defs
public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs

/-!
# Internal Algebraic Bridge Between Salted Blind BLS and Salted Blind Signatures

Internal adapter helpers translating `AddCommGroup G0` Blind BLS executions into `Multiplicative G0`
`SaltedBlindSig` and One-More CDH executions for
`CslibFrontier.Crypto.Models.AIROM.SaltedBlindBLS.Reduction`. Not re-exported by the umbrella
`SaltedBlindBLS` module.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindBLS.Internal

open Cslib.ProbOracleComp
open Cslib.Crypto.AIROM.SaltedBlindSig

/-- Transport a `BitFixingOracle` from `G0` to `Multiplicative G0`. -/
@[expose] public def toMulOracle {G₀ Salt M : Type} {P : ℕ}
    (O : BitFixingOracle (Salt × M) G₀ P) :
    BitFixingOracle (Salt × M) (Multiplicative G₀) P :=
  ⟨O.fixed, O.card_le, Multiplicative.ofAdd ∘ O.vals⟩

section Adapters

variable {F G₀ G₁ Gₜ Salt M State : Type} [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Keyed scalar-inversion permutation `sigma |-> sk^(-1) * sigma` on `G0`. -/
@[expose] public def blsPerm (sk : Fˣ) : G₀ ≃ G₀ where
  toFun σ := (sk : F)⁻¹ • σ
  invFun h := (sk : F) • h
  left_inv σ := by
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul]
  right_inv h := by
    dsimp only
    rw [← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]

/-- Keyed multiplicative automorphism lifting `blsPerm sk` to `Multiplicative G0`. -/
@[expose] public def blsMulEquiv (sk : Fˣ) : Multiplicative G₀ ≃* Multiplicative G₀ :=
  (AddEquiv.mk (blsPerm sk) fun x y => by simp [blsPerm, smul_add]).toMultiplicative

/-- Characterization of `blsPerm sk sigma = h` as `sigma = sk * h`. -/
public theorem blsPerm_eq_iff (sk : Fˣ) (σ h : G₀) :
    blsPerm sk σ = h ↔ σ = (sk : F) • h :=
  ⟨fun heq => by
      rw [← heq, blsPerm, Equiv.coe_fn_mk, ← mul_smul, mul_inv_cancel₀ sk.ne_zero, one_smul],
    fun heq => by
      rw [blsPerm, Equiv.coe_fn_mk, heq, ← mul_smul, inv_mul_cancel₀ sk.ne_zero, one_smul]⟩

/-- Pairing verification under `pk1 = sk * g1` agrees with `blsPerm sk sigma = h`. -/
public theorem pair_eq_iff_blsPerm_eq {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (σ h : G₀) :
    pair σ g₁ = pair h ((sk : F) • g₁) ↔ blsPerm sk σ = h := by
  rw [map_smul, ← LinearMap.map_smul₂, hpair.eq_iff, blsPerm_eq_iff]

/-- Adapt a `BlindBlsOnline` forger to a `BlindSigChallenge` forger over `Multiplicative G0`. -/
@[expose] public def blindBlsToBlindSig (F : Type) [Field F] [Module F G₀] [Module F G₁]
    (g₀ : G₀) (g₁ : G₁) (B : BlindBlsOnline G₀ G₁ Salt M State)
    (c : BlindSigChallenge Fˣ Salt (Multiplicative G₀) State) :
    ProbOracleComp (fun _ : Salt × M => Multiplicative G₀)
      (BlindSigQuery M (Multiplicative G₀) State) := do
  match ← (B ⟨(c.pk : F) • g₀, (c.pk : F) • g₁, c.salt,
      c.reply.map fun (s, y) => (s, Multiplicative.toAdd y)⟩).simulate
      (fun q => Multiplicative.toAdd <$> ProbOracleComp.query q) with
  | .forge out => return .forge (out.map fun (m, σ) => (m, Multiplicative.ofAdd σ))
  | .sign y st' => return .sign (Multiplicative.ofAdd y) st'

private theorem run_verifyAll_eq [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₁ : G₁} (hpair : Function.Injective fun σ : G₀ => pair σ g₁)
    (sk : Fˣ) (a : Salt) (H : Salt × M → G₀) : ∀ out : List (M × G₀),
    (blindBlsVerifyAll pair g₁ ((sk : F) • g₁) a out).run (fun x => pure (H x)) =
    (blindSigVerifyAll (blsMulEquiv (G₀ := G₀)) sk a (out.map fun (m, σ) =>
      (m, Multiplicative.ofAdd σ))).run (fun x => pure (Multiplicative.ofAdd (H x)))
  | [] => rfl
  | (m, σ) :: rest => by
    simp only [blindBlsVerifyAll, List.map_cons, blindSigVerifyAll, run_bind, run_query, pure_bind,
      run_verifyAll_eq hpair sk a H rest, run_pure]
    refine congrArg (_ >>= ·) (funext fun b => congrArg (fun d => pure (d && b))
      (decide_eq_decide.mpr (by
        simpa [blsMulEquiv, blsPerm] using pair_eq_iff_blsPerm_eq hpair sk σ (H (a, m)))))

/-- Running `blindBlsLoop` against `H` agrees with running `blindSigLoop` on the adapted forger
against `Multiplicative.ofAdd ∘ H`. -/
public theorem run_blindBlsLoop_eq [DecidableEq M] [DecidableEq G₀] [DecidableEq Gₜ]
    {pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ} {g₀ : G₀} {g₁ : G₁}
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (sk : Fˣ) (a : Salt)
    (H : Salt × M → G₀) (B : BlindBlsOnline G₀ G₁ Salt M State) :
    ∀ (rem used : ℕ) (st : Option (State × G₀)),
      (blindBlsLoop pair g₀ g₁ sk a B rem used st).run (fun x => pure (H x)) =
      (blindSigLoop (blsMulEquiv (G₀ := G₀)) sk a (blindBlsToBlindSig F g₀ g₁ B) rem used
        (st.map fun (s, y) => (s, Multiplicative.ofAdd y))).run
          (fun x => pure (Multiplicative.ofAdd (H x)))
  | rem, used, st => by
    have hreply : (st.map fun (s, y) => (s, Multiplicative.ofAdd y)).map
        (fun (s, y) => (s, Multiplicative.toAdd y)) = st := by cases st <;> simp
    rw [blindBlsLoop, blindSigLoop, blindBlsToBlindSig]
    dsimp only
    simp only [hreply, run_bind]
    rw [show ((B ⟨(sk : F) • g₀, (sk : F) • g₁, a, st⟩).simulate
          (fun q => Multiplicative.toAdd <$> ProbOracleComp.query q)).run
          (fun x => pure (Multiplicative.ofAdd (H x))) =
        (B ⟨(sk : F) • g₀, (sk : F) • g₁, a, st⟩).run (fun x => pure (H x)) from by
          rw [run, interpret_simulate]
          rfl, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge out =>
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup <;>
        simp [hw, List.map_map, Function.comp_def, run_verifyAll_eq hpair sk a H out]
    | sign y st' =>
      cases rem with
      | zero => rfl
      | succ rem' => exact run_blindBlsLoop_eq hpair sk a H B rem' (used + 1) _

/-- Running `blindSigInvLoop` against `ctiOracle` agrees with running `blindBlsOmCdhLoop` against
`omCdhOracle`. -/
public theorem omCdhLoop_sim_eq [DecidableEq Salt] [DecidableEq M] [DecidableEq G₀]
    (g₀ : G₀) (g₁ : G₁) (sk : Fˣ) (a : Salt) (H0 : Salt × M → G₀) (t : M → G₀)
    (B : BlindBlsOnline G₀ G₁ Salt M State) : ∀ (rem n : ℕ) (st : Option (State × G₀)),
    (((blindSigInvLoop sk a (Multiplicative.ofAdd ∘ H0) (blindBlsToBlindSig F g₀ g₁ B) rem
        (st.map fun (s, y) => (s, Multiplicative.ofAdd y))).runState
      (ctiOracle (fun s => (blsMulEquiv s).toEquiv) sk (Multiplicative.ofAdd ∘ t))).run n >>=
        fun z => pure (ctiWin (fun s x => (blsMulEquiv s).toEquiv x) sk
          (Multiplicative.ofAdd ∘ t) z.2 z.1)) =
    (((blindBlsOmCdhLoop ((sk : F) • g₀) ((sk : F) • g₁) a H0 B rem st).runState
      (omCdhOracle sk t)).run n >>= fun z => pure (omCdhWin sk t z.2 z.1))
  | rem, n, st => by
    have hsim {α : Type} (p : ProbOracleComp (fun _ : Salt × M => G₀) α) (k : ℕ) :
        (((p.simulate (fun q => Multiplicative.toAdd <$> ProbOracleComp.query q)).simulate
            (blindSigRoHandler a (Multiplicative.ofAdd ∘ H0))).runState
          (ctiOracle (fun s => (blsMulEquiv s).toEquiv) sk (Multiplicative.ofAdd ∘ t))).run k =
        ((p.simulate (blindSigRoHandler a H0)).runState (omCdhOracle sk t)).run k := by
      rw [runState, runState, interpret_simulate, interpret_simulate, interpret_simulate]
      refine congrArg (fun h =>
          StateT.run (OracleComp.interpret (OracleComp.sumHandler _ h) p) k)
        (funext fun ⟨a', m⟩ => ?_)
      by_cases ha : a' = a
      · simp [map_eq_bind_pure_comp, OracleComp.interpret_bind, interpret_query,
          blindSigRoHandler, ha]
        rfl
      · simp [map_eq_bind_pure_comp, OracleComp.interpret_pure, blindSigRoHandler, ha]
    have hreply : (st.map fun (s, y) => (s, Multiplicative.ofAdd y)).map
        (fun (s, y) => (s, Multiplicative.toAdd y)) = st := by cases st <;> simp
    rw [blindSigInvLoop, blindBlsOmCdhLoop, blindBlsToBlindSig, hreply]
    simp only [simulate_bind, runState_bind, StateT.run_bind, hsim, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun (resp, n') => ?_)
    cases resp with
    | forge out =>
      simp only [simulate_pure, pure_bind, runState_pure, StateT.run_pure, ctiWin, omCdhWin,
        List.length_map, List.map_map, Function.comp_def, List.all_map]
      congr 2
      refine congrArg (out.all ·) (funext fun p => decide_eq_decide.mpr ?_)
      simpa [blsMulEquiv, blsPerm] using blsPerm_eq_iff sk p.2 (t p.1)
    | sign y st' =>
      cases rem with
      | zero => simp [simulate_pure, ctiWin, omCdhWin]
      | succ rem' =>
        simp only [simulate_pure, pure_bind, runState_bind, runState_query, StateT.run_bind,
          show StateT.run (omCdhOracle sk t (.inr y)) n' = pure ((sk : F) • y, n' + 1) from rfl]
        exact omCdhLoop_sim_eq g₀ g₁ sk a H0 t B rem' (n' + 1) (some (st', (sk : F) • y))

end Adapters

end Cslib.Crypto.AIROM.SaltedBlindBLS.Internal
