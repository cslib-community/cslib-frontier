/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSchnorr.TargetGame
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice

/-!
# `BF-ROM` One-More Unforgeability Reduction for Salted Blind Schnorr

Proves the concrete zero-loss `(P, T)`-`BF-ROM` reduction from concurrent adaptive `q`-session
one-more unforgeability of salted Blind Schnorr signatures to the trapdoor-free One-More Schnorr
target game `blindSchnorrOmGame`, reusing `Cslib.Crypto.AIROM.bfrom_weighted_resample_le`.

On every salt `a` outside the at most `P` salts touched by `O.fixed`, resampling the salt-`a` slice
decouples it into an independent uniform challenge table `t : (G x G x M) -> F`, and
`blindSchnorrOmLoop` reproduces `blindSchnorrLoop` identically with zero loss.

All explicit reduction simulation lemmas remain `private`, and exported theorems state conditional
bounds directly on `blindSchnorrOmGame` (zero reduction rows under
`SecurityPremises.lean --reductions`).

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_le`: concrete `(P, T)`-`BF-ROM` bound
  `P / |Salt| + Pr[blindSchnorrOmGame F g q O B]`, valid for all `P`, `q`, `|Salt|`, and `g` (no
  query bound needed).
* `Cslib.Crypto.AIROM.SaltedBlindSchnorr.bfrom_blindSchnorr_le_of_om_le`: assumed-bound corollary.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSchnorr

open Cslib.Probability Cslib.ProbOracleComp

section Simulation

variable {F G Salt M State : Type} [Field F] [Fintype F]
  [AddCommGroup G] [Module F G] [DecidableEq G] [DecidableEq Salt] [DecidableEq M]

omit [DecidableEq G] [DecidableEq M] in
private theorem run_simulate_roHandler (g : G) (sk : Fˣ) (a : Salt)
    (H0 : BlindSchnorrDomain Salt G M → F) (t : (G × G × M) → F) {α : Type}
    (A : ProbOracleComp (fun _ : BlindSchnorrDomain Salt G M => F) α)
    (st : OmSchnorrState F) :
    ((A.simulate (blindSchnorrRoHandler a H0)).runState (omSchnorrOracle g sk t)).run st =
      (·, st) <$> A.run fun x =>
        pure (Function.extend (fun y : G × G × M => (a, y)) t H0 x) := by
  have hh : (fun x => OracleComp.interpret (OracleComp.sumHandler
      (fun n => StateT.lift (ProbComp.unifFin n)) (omSchnorrOracle g sk t))
      (blindSchnorrRoHandler a H0 x)) =
      fun x => StateT.lift (pure (Function.extend (fun y : G × G × M => (a, y)) t H0 x)) := by
    funext ⟨a', y⟩
    by_cases ha : a' = a
    · subst ha
      rw [(Prod.mk_right_injective a').extend_apply]
      simp only [blindSchnorrRoHandler, ↓reduceIte, interpret_query]
      rfl
    · have hnot : ¬ ∃ y' : G × G × M, (a, y') = (a', y) :=
        fun ⟨_, hy⟩ => ha (congrArg Prod.fst hy).symm
      rw [Function.extend_apply' _ _ _ hnot]
      simp only [blindSchnorrRoHandler, ha, ↓reduceIte]
      rfl
  rw [runState, interpret_simulate, hh]
  exact runState_lift A _ st

private theorem blindSchnorrOmLoop_sim (g : G) (sk : Fˣ) (a : Salt)
    (H0 : BlindSchnorrDomain Salt G M → F) (t : (G × G × M) → F)
    (B : BlindSchnorrOnline G Salt M F State)
    (remOpen nextSid closed : ℕ) (sessions : List (ℕ × F))
    (st : Option (State × BlindSchnorrReply G F)) :
    (((blindSchnorrOmLoop ((sk : F) • g) a H0 B remOpen sessions.length st).runState
        (omSchnorrOracle g sk t)).run ⟨nextSid, closed, sessions⟩ >>= fun z =>
      pure (omSchnorrWin g ((sk : F) • g) t z.2.closed z.1)) =
      (blindSchnorrLoop g sk a B remOpen nextSid closed sessions st).run fun x =>
        pure (Function.extend (fun y : G × G × M => (a, y)) t H0 x) := by
  rw [blindSchnorrOmLoop, blindSchnorrLoop, runState_bind, StateT.run_bind,
    run_simulate_roHandler, bind_map_left, bind_assoc, run_bind]
  refine congrArg (_ >>= ·) (funext fun resp => ?_)
  cases resp with
  | forge out =>
    by_cases hw : out.length = closed + 1 ∧ (out.map Prod.fst).Nodup
    · simp only [runState_pure, StateT.run_pure, pure_bind, hw, ↓reduceIte,
        run_blindSchnorrVerifyAll, (Prod.mk_right_injective a).extend_apply, omSchnorrWin,
        true_and]
    · simp only [runState_pure, StateT.run_pure, pure_bind, hw, ↓reduceIte, run_pure, omSchnorrWin]
      exact congrArg pure (decide_eq_false fun ⟨hl, hn, _⟩ => hw ⟨hl, hn⟩)
  | openSession st' =>
    cases remOpen with
    | zero => simp [omSchnorrWin]
    | succ rem' =>
      have hopen : StateT.run (omSchnorrOracle g sk t (.inr .openSession))
            ⟨nextSid, closed, sessions⟩ =
          $ᵗ F >>= fun k =>
            pure (some (nextSid, k • g),
              ⟨nextSid + 1, closed, (nextSid, k) :: sessions⟩) := rfl
      simp only [runState_bind, runState_query, StateT.run_bind, hopen, bind_assoc, pure_bind,
        run_bind, run_sample]
      refine congrArg ($ᵗ F >>= ·) (funext fun k => ?_)
      simpa only [List.length_cons] using
        blindSchnorrOmLoop_sim g sk a H0 t B rem' (nextSid + 1) closed
          ((nextSid, k) :: sessions) (some (st', .opened nextSid (k • g)))
  | closeSession sid c' st' =>
    cases hc : sessions.length with
    | zero =>
      have hnil : sessions = [] := List.eq_nil_of_length_eq_zero hc
      subst hnil
      simp [lookupRemove, omSchnorrWin]
    | succ c =>
      cases h : lookupRemove sid sessions with
      | none =>
        have hclose : StateT.run (omSchnorrOracle g sk t (.inr (.closeSession sid c')))
              ⟨nextSid, closed, sessions⟩ =
            pure (none, ⟨nextSid, closed, sessions⟩) := by
          simp only [omSchnorrOracle, StateT.run, h]
        rw [runState_bind, runState_query, StateT.run_bind, hclose, pure_bind]
        dsimp only
        rw [runState_pure, StateT.run_pure, pure_bind]
        split
        · simp [omSchnorrWin]
        · rename_i _ _ h2
          simp [h] at h2
      | some p =>
        obtain ⟨k, rest⟩ := p
        have hlen : rest.length = c := by
          have hl := length_of_lookupRemove_eq_some h
          omega
        have hclose : StateT.run (omSchnorrOracle g sk t (.inr (.closeSession sid c')))
              ⟨nextSid, closed, sessions⟩ =
            pure (some (blindSchnorrSign sk k c'), ⟨nextSid, closed + 1, rest⟩) := by
          simp only [omSchnorrOracle, StateT.run, h]
        rw [runState_bind, runState_query, StateT.run_bind, hclose, pure_bind]
        dsimp only
        split
        · rename_i h2
          simp [h] at h2
        · rename_i k' rest' h2
          rw [h] at h2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
          rw [← hlen]
          exact blindSchnorrOmLoop_sim g sk a H0 t B remOpen nextSid (closed + 1) rest
            (some (st', .closed (blindSchnorrSign sk k c')))
termination_by 2 * remOpen + sessions.length

end Simulation

/-! ### Main `BF-ROM` Reduction -/

section MainBFROM

variable {F G Salt M State : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M]

private noncomputable def blindSchnorrSaltBody (q : ℕ) (g : G)
    (B : BlindSchnorrOnline G Salt M F State) (a : Salt)
    (H : BlindSchnorrDomain Salt G M → F) : PMF Bool :=
  (PMF.uniformOfFintype Fˣ).bind fun sk =>
    ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run fun x => pure (H x))

private theorem bfromGame_blindSchnorr_eq {P q : ℕ} (g : G)
    (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (B : BlindSchnorrOnline G Salt M F State) :
    bfromGame O (blindSchnorrExp g q) B = (PMF.uniformOfFintype Salt).bind fun a =>
      O.toPMF.bind fun H => blindSchnorrSaltBody q g B a H := by
  simp only [bfromGame, evalAgainstOracle, blindSchnorrExp, blindSchnorrSaltBody, run_bind,
    run_sample, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [congrArg (PMF.bind _) (funext fun H => PMF.bind_comm _ _ _)]
  exact PMF.bind_comm _ _ _

private theorem omGame_blindSchnorr_eq {P q : ℕ} (g : G)
    (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (B : BlindSchnorrOnline G Salt M F State) :
    blindSchnorrOmGame F g q O B = (PMF.uniformOfFintype Salt).bind fun a =>
      O.toPMF.bind fun H0 => (uniformOracle (G × G × M) F).bind fun t =>
        blindSchnorrSaltBody q g B a (Function.extend (fun y : G × G × M => (a, y)) t H0) := by
  unfold blindSchnorrOmGame blindSchnorrSaltBody
  refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun H0 => ?_))
  simp_rw [show ∀ (sk : Fˣ) (t : (G × G × M) → F),
      ProbComp.eval (((blindSchnorrOmLoop ((sk : F) • g) a H0 B q 0 none).runState
        (omSchnorrOracle g sk t)).run ⟨0, 0, []⟩ >>= fun z =>
          pure (omSchnorrWin g ((sk : F) • g) t z.2.closed z.1)) =
      ProbComp.eval ((blindSchnorrLoop g sk a B q 0 0 [] none).run fun x =>
        pure (Function.extend (fun y : G × G × M => (a, y)) t H0 x)) from fun sk t =>
    congrArg ProbComp.eval (blindSchnorrOmLoop_sim g sk a H0 t B q 0 0 [] none)]
  exact PMF.bind_comm _ _ _

/-- **BF-ROM One-More Unforgeability Reduction for Salted Blind Schnorr.**
Against any `P`-bit-fixing oracle `O` on `Salt x (G x G x M) -> F`, every adaptive concurrent
`q`-session forger `B` wins `blindSchnorrExp` with probability at most
`P / |Salt| + Pr[blindSchnorrOmGame F g q O B]`, valid for all `P`, `q`, `|Salt|`, and `g` (no
query bound needed). -/
public theorem bfrom_blindSchnorr_le {P q : ℕ} (g : G)
    (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (B : BlindSchnorrOnline G Salt M F State) :
    (Game.succProbability (bfromGame O (blindSchnorrExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability (blindSchnorrOmGame F g q O B) : ℝ) := by
  let bad : Salt → Finset Unit := fun a => if a ∈ O.fixed.image Prod.fst then Finset.univ else ∅
  have hbad_sum : ∑ a : Salt, (bad a).card ≤ P := by
    have hcard (a : Salt) : (bad a).card = if a ∈ O.fixed.image Prod.fst then 1 else 0 := by
      dsimp only [bad]
      split_ifs <;> simp
    simp_rw [hcard, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Finset.card_image_le.trans O.card_le
  have hres := bfrom_weighted_resample_le O (PMF.pure ()) (wmax := 1) (fun _ => by simp)
    (fun a _ y => (a, y)) (fun a _ => Prod.mk_right_injective a) bad
    (fun a _ ha y hy => ha (by
      simp only [bad, ite_eq_left (Finset.mem_image.mpr ⟨(a, y), hy, rfl⟩)]
      exact Finset.mem_univ ()))
    hbad_sum
    (fun a _ H => (blindSchnorrSaltBody q g B a H true).toReal)
    (fun a H0 t =>
      (blindSchnorrSaltBody q g B a
        (Function.extend (fun y : G × G × M => (a, y)) t H0) true).toReal)
    (fun _ _ _ _ => 0)
    (fun a H0 => (((uniformOracle (G × G × M) F).bind fun t =>
      blindSchnorrSaltBody q g B a
        (Function.extend (fun y : G × G × M => (a, y)) t H0)) true).toReal)
    (fun _ _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (fun _ _ => ⟨ENNReal.toReal_nonneg, Probability.PMF.toReal_apply_le_one _ _⟩)
    (budget := 0) (err := 0)
    (fun _ _ _ _ => by simp only [sub_self, abs_zero, le_refl])
    (fun a H0 => by
      rw [Probability.PMF.bind_apply_toReal]
      simp only [sub_self, abs_zero, le_refl])
    (fun _ _ _ => by simp only [Finset.sum_const_zero, le_refl])
  have hdiff : (Game.succProbability (bfromGame O (blindSchnorrExp g q) B) : ℝ) -
      (Game.succProbability (blindSchnorrOmGame F g q O B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) := by
    refine (le_abs_self _).trans (le_of_eq_of_le ?_ (hres.trans_eq (by simp)))
    rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame_blindSchnorr_eq,
      omGame_blindSchnorr_eq]
    simp only [Probability.PMF.bind_apply_toReal, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.sum_unique, PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one,
      one_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (abs ·) (congrArg ((Fintype.card Salt : ℝ)⁻¹ * ·)
      (Finset.sum_congr rfl fun a _ => ?_))
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun H _ => (mul_sub _ _ _).symm
  exact sub_le_iff_le_add.mp hdiff

/-- `bfrom_blindSchnorr_le` with an assumed bound `eps` on `blindSchnorrOmGame`. -/
public theorem bfrom_blindSchnorr_le_of_om_le {P q : ℕ} (g : G)
    (O : BitFixingOracle (BlindSchnorrDomain Salt G M) F P)
    (B : BlindSchnorrOnline G Salt M F State) {eps : ℝ}
    (hOm : (Game.succProbability (blindSchnorrOmGame F g q O B) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindSchnorrExp g q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps :=
  (bfrom_blindSchnorr_le g O B).trans (add_le_add le_rfl hOm)

end MainBFROM

end Cslib.Crypto.AIROM.SaltedBlindSchnorr
