/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedBlindSig.Defs
import CslibFrontier.Probability.PMF.UniformEval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `BF-ROM` One-More Unforgeability Reduction for Salted FDH Blind Signatures

Proves the concrete `(P, T)`-`BF-ROM` reduction from one-more unforgeability of salted
full-domain-hash blind signatures to the chosen-target one-more inversion experiment `ctiExp`,
run against the explicit trapdoor-free inverter `blindSigInverter` with coins `blindSigCoins O`.

On every salt `a` outside the at most `P` salts touched by `O.fixed`,
`BitFixingOracle.toPMF_bind_bind_extend` decouples the salt-`a` slice of the oracle into independent
uniform targets, and the reduction reproduces the forger's experiment exactly: random-oracle queries
on salt `a` become target queries, blinded signer queries become inversion queries, and the winning
forgeries (with `used + 1` distinct messages after `used` signer queries) become winning one-more
inversions.

## Main results

* `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le`: the explicit inverter makes at most
  `(q + 1) * T + q` oracle queries, and every forger succeeds with probability at most
  `P / |Salt| + Pr[ctiExp f (blindSigCoins O) (blindSigInverter q B)]`.
* `Cslib.Crypto.AIROM.SaltedBlindSig.bfrom_blindSig_le_of_cti_le`: the same bound with an assumed
  upper bound `eps` on the chosen-target one-more inversion experiment.
-/

namespace Cslib.Crypto.AIROM.SaltedBlindSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

section Simulation

variable {PK Salt M G State : Type} [Mul G] [DecidableEq Salt] [DecidableEq M] [DecidableEq G]

omit [DecidableEq M] [DecidableEq G] in
private theorem run_simulate_blindSigRoHandler (f : PK → G ≃* G) (pk : PK) (a : Salt)
    (H0 : Salt × M → G) (t : M → G) {α : Type}
    (A : ProbOracleComp (fun _ : Salt × M => G) α) (s : ℕ) :
    ((A.simulate (blindSigRoHandler a H0)).runState
        (ctiOracle (fun pk => (f pk).toEquiv) pk t)).run s =
      (·, s) <$> A.run fun x => pure (Function.extend (fun m : M => (a, m)) t H0 x) := by
  have hinj : Function.Injective (fun m : M => (a, m)) := fun _ _ h => by simpa using h
  have hh : (fun x => OracleComp.interpret (OracleComp.sumHandler
      (fun n => StateT.lift (ProbComp.unifFin n)) (ctiOracle (fun pk => (f pk).toEquiv) pk t))
      (blindSigRoHandler a H0 x)) =
      fun x => StateT.lift (pure (Function.extend (fun m : M => (a, m)) t H0 x)) := by
    funext ⟨a', m⟩
    by_cases ha : a' = a
    · subst ha
      rw [hinj.extend_apply]
      simp only [blindSigRoHandler, ↓reduceIte, interpret_query]
      rfl
    · have hnot : ¬ ∃ m' : M, (a, m') = (a', m) := fun ⟨_, hm⟩ => ha (congrArg Prod.fst hm).symm
      rw [Function.extend_apply' _ _ _ hnot]
      simp only [blindSigRoHandler, ha, ↓reduceIte]
      rfl
  rw [runState, interpret_simulate, hh]
  exact runState_lift A _ s

omit [DecidableEq Salt] [DecidableEq M] in
private theorem run_blindSigVerifyAll (f : PK → G ≃* G) (pk : PK) (a : Salt) (H : Salt × M → G) :
    ∀ out : List (M × G), (blindSigVerifyAll f pk a out).run (fun x => pure (H x)) =
      pure (out.all fun p => decide (f pk p.2 = H (a, p.1)))
  | [] => rfl
  | (m, σ) :: rest => by
    simp only [blindSigVerifyAll, run_bind, run_query, pure_bind,
      run_blindSigVerifyAll f pk a H rest, run_pure, List.all_cons]

private theorem blindSigInvLoop_sim (f : PK → G ≃* G) (pk : PK) (a : Salt)
    (H0 : Salt × M → G) (t : M → G)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ∀ (r used : ℕ) (st : Option (State × G)),
      (((blindSigInvLoop pk a H0 B r st).runState
          (ctiOracle (fun pk => (f pk).toEquiv) pk t)).run used >>= fun z =>
        pure (ctiWin (fun pk x => (f pk).toEquiv x) pk t z.2 z.1)) =
        (blindSigLoop f pk a B r used st).run fun x =>
          pure (Function.extend (fun m : M => (a, m)) t H0 x)
  | r, used, st => by
    have hinj : Function.Injective (fun m : M => (a, m)) := fun _ _ h => by simpa using h
    rw [blindSigInvLoop, blindSigLoop, runState_bind, StateT.run_bind,
      run_simulate_blindSigRoHandler, bind_map_left, bind_assoc, run_bind]
    refine congrArg (_ >>= ·) (funext fun resp => ?_)
    cases resp with
    | forge out =>
      by_cases hw : out.length = used + 1 ∧ (out.map Prod.fst).Nodup
      · simp [hw, ctiWin, run_blindSigVerifyAll, hinj.extend_apply]
      · simp [hw, ctiWin]
    | sign y st' =>
      cases r with
      | zero => simp [ctiWin]
      | succ r' =>
        have hstep : StateT.run (ctiOracle (fun pk => (f pk).toEquiv) pk t (.inr y)) used =
            pure ((f pk).symm y, used + 1) := rfl
        simp only [runState_bind, runState_query, StateT.run_bind, hstep, pure_bind]
        simpa using
          blindSigInvLoop_sim f pk a H0 t B r' (used + 1) (some (st', (f pk).symm y))

end Simulation

/-! ### Main `BF-ROM` Reduction -/

section Reduction

variable {PK Salt M G State : Type} [Mul G]
  [Fintype PK] [Nonempty PK] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G]

omit [DecidableEq Salt] [Fintype M] [DecidableEq M] [Fintype G] [Nonempty G] [DecidableEq G] in
private theorem bind_uniform_le_of_eq_off {μ ν : PK → Salt → PMF Bool} (bad : Finset Salt)
    (hgood : ∀ pk a, a ∉ bad → μ pk a = ν pk a) :
    (((PMF.uniformOfFintype PK).bind fun pk => (PMF.uniformOfFintype Salt).bind (μ pk))
        true).toReal ≤
      (bad.card : ℝ) / (Fintype.card Salt : ℝ) +
        (((PMF.uniformOfFintype PK).bind fun pk => (PMF.uniformOfFintype Salt).bind (ν pk))
          true).toReal := by
  classical
  have hterm (pk : PK) (a : Salt) : ((μ pk a) true).toReal ≤
      (if a ∈ bad then (1 : ℝ) else 0) + ((ν pk a) true).toReal := by
    by_cases ha : a ∈ bad
    · simp only [ha, ↓reduceIte]
      linarith [Probability.PMF.toReal_apply_le_one (μ pk a) true,
        (ENNReal.toReal_nonneg : 0 ≤ ((ν pk a) true).toReal)]
    · simp [ha, hgood pk a ha]
  simp only [Probability.PMF.bind_apply_toReal, Probability.PMF.uniformOfFintype_apply_toReal]
  have hinner (pk : PK) : ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ * ((μ pk a) true).toReal ≤
      (bad.card : ℝ) / (Fintype.card Salt : ℝ) +
        ∑ a : Salt, (Fintype.card Salt : ℝ)⁻¹ * ((ν pk a) true).toReal := by
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hterm pk a)
      (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add, inv_mul_eq_div]
  refine (Finset.sum_le_sum fun pk _ => mul_le_mul_of_nonneg_left (hinner pk)
    (by positivity)).trans_eq ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

private theorem bfromGame_blindSig_eq {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    bfromGame O (blindSigExp f q) B = (PMF.uniformOfFintype PK).bind fun pk =>
      (PMF.uniformOfFintype Salt).bind fun a => O.toPMF.bind fun H =>
        ProbComp.eval ((blindSigLoop f pk a B q 0 none).run fun x => pure (H x)) := by
  simp only [bfromGame, evalAgainstOracle, blindSigExp, run_bind, run_sample,
    ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun pk => PMF.bind_comm _ _ _)

private theorem ctiExp_blindSig_eq {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B) =
      (PMF.uniformOfFintype PK).bind fun pk => (PMF.uniformOfFintype Salt).bind fun a =>
        O.toPMF.bind fun H0 => (uniformOracle M G).bind fun t =>
          ProbComp.eval ((blindSigLoop f pk a B q 0 none).run fun x =>
            pure (Function.extend (fun m : M => (a, m)) t H0 x)) := by
  simp only [ctiExp, blindSigCoins, PMF.bind_bind, PMF.bind_map, Function.comp_def,
    blindSigInverter, blindSigInvLoop_sim]
  exact (congrArg _ (funext fun a => PMF.bind_comm _ _ _)).trans (PMF.bind_comm _ _ _)

private theorem succProbability_bfromGame_blindSig_le {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) :
    (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) +
        (Game.succProbability
          (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)) : ℝ) := by
  let bad : Finset Salt := O.fixed.image Prod.fst
  have hbad : (bad.card : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := Prod.fst)).trans O.card_le
  rw [Game.coe_succProbability, Game.coe_succProbability, bfromGame_blindSig_eq,
    ctiExp_blindSig_eq]
  refine (bind_uniform_le_of_eq_off bad fun pk a ha => ?_).trans
    (add_le_add (div_le_div_of_nonneg_right hbad (Nat.cast_nonneg _)) le_rfl)
  exact (O.toPMF_bind_bind_extend (e := fun m : M => (a, m)) (fun _ _ h => by simpa using h)
    (fun m hm => ha (Finset.mem_image.mpr ⟨(a, m), hm, rfl⟩)) _).symm

/-- **BF-ROM One-More Unforgeability Reduction for Salted FDH Blind Signatures.** For every
`P`-bit-fixing oracle `O` on `Salt × M -> G`, every keyed homomorphic trapdoor bijection family
`f : PK -> G ≃* G`, and every adaptive one-more forger `B` making at most `T` random-oracle queries
per round and at most `q` blinded signer queries, the explicit trapdoor-free inverter
`blindSigInverter q B` makes at most `(q + 1) * T + q` chosen-target oracle queries, and `B` wins
with probability at most `P / |Salt| + Pr[ctiExp f (blindSigCoins O) (blindSigInverter q B)]`.
Valid for all `P`, `q`, `T`, and `|Salt|`. -/
public theorem bfrom_blindSig_le {P q T : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State))
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (∀ k pk, (blindSigInverter q B k pk).IsQueryBounded ((q + 1) * T + q)) ∧
      (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
        (P : ℝ) / (Fintype.card Salt : ℝ) +
          (Game.succProbability
            (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)) : ℝ) :=
  ⟨isQueryBounded_blindSigInverter hB, succProbability_bfromGame_blindSig_le f O B⟩

/-- `bfrom_blindSig_le` with an assumed bound `eps` on the chosen-target one-more inversion
experiment against the explicit inverter. -/
public theorem bfrom_blindSig_le_of_cti_le {P q : ℕ} (f : PK → G ≃* G)
    (O : BitFixingOracle (Salt × M) G P)
    (B : BlindSigChallenge PK Salt G State →
      ProbOracleComp (fun _ : Salt × M => G) (BlindSigQuery M G State)) {eps : ℝ}
    (hInv : (Game.succProbability
      (ctiExp (fun pk => (f pk).toEquiv) (blindSigCoins O) (blindSigInverter q B)) : ℝ) ≤ eps) :
    (Game.succProbability (bfromGame O (blindSigExp f q) B) : ℝ) ≤
      (P : ℝ) / (Fintype.card Salt : ℝ) + eps :=
  (succProbability_bfromGame_blindSig_le f O B).trans (add_le_add le_rfl hInv)

end Reduction

end Cslib.Crypto.AIROM.SaltedBlindSig
