/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedORProof.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Exact Witness Indistinguishability and Special HVZK for Salted OR-Proofs

Proves exact witness indistinguishability (for arbitrary fixed random oracle `H` and salt `a`, when
both `sk0 * g = pk0` and `sk1 * g = pk1` hold) and exact special honest-verifier zero-knowledge
(for every fixed challenge `c`, against both branch-0 and branch-1 honest provers) of the
Cramer-Damgard-Schoenmakers 1-out-of-2 Schnorr OR-proof over an additive `F`-module `(G, g)`.

Both properties hold unconditionally without requiring injectivity of `k |-> k * g`, via explicit
bijections on the prover randomness space `F x F x F`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedORProof.orWiGame`: witness-indistinguishability game comparing branch 0
  (`b = false`) against branch 1 (`b = true`) under an arbitrary randomized distinguisher `D`.
* `Cslib.Crypto.AIROM.SaltedORProof.orHvzkRealGame`,
  `Cslib.Crypto.AIROM.SaltedORProof.orHvzkSimGame`: real and simulated special-HVZK games for a
  fixed challenge `c`.

## Main results

* `Cslib.Crypto.AIROM.SaltedORProof.orWiGame_false_eq_true`,
  `Cslib.Crypto.AIROM.SaltedORProof.advantage_orWiGame_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedORProof.prob_orProve_false_eq_true`: exact witness indistinguishability.
* `Cslib.Crypto.AIROM.SaltedORProof.orHvzkRealGame_false_eq_sim`,
  `Cslib.Crypto.AIROM.SaltedORProof.orHvzkRealGame_true_eq_sim`,
  `Cslib.Crypto.AIROM.SaltedORProof.advantage_orHvzk_false_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedORProof.advantage_orHvzk_true_eq_zero`,
  `Cslib.Crypto.AIROM.SaltedORProof.prob_orProveWithChallenge_false_eq_orSim`,
  `Cslib.Crypto.AIROM.SaltedORProof.prob_orProveWithChallenge_true_eq_orSim`,
  `Cslib.Crypto.AIROM.SaltedORProof.prob_orTranscriptVerify_orSim`: exact special HVZK.
-/

namespace Cslib.Crypto.AIROM.SaltedORProof

open Cslib.Probability
open scoped Probability

section ZeroKnowledge

variable {F G Salt : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]

/-- Witness-indistinguishability game for a fixed oracle `H`, salt `a`, statement `(pk0, pk1)`,
witnesses `(sk0, sk1)`, and randomized distinguisher `D`. -/
@[expose] public noncomputable def orWiGame (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    (pk₀ pk₁ : G) (sk₀ sk₁ : F) (D : ORProof G F → ProbComp Bool) (b : Bool) : Game :=
  ProbComp.eval (orProve g H a pk₀ pk₁ b (if b then sk₁ else sk₀) >>= D)

/-- Real special-HVZK game for fixed challenge `c`, witness branch `b`, and distinguisher `D`. -/
@[expose] public noncomputable def orHvzkRealGame (g pk₀ pk₁ : G) (b : Bool) (sk c : F)
    (D : ORProof G F → ProbComp Bool) : Game :=
  ProbComp.eval (orProveWithChallenge g pk₀ pk₁ b sk c >>= D)

/-- Simulated special-HVZK game for fixed challenge `c` and distinguisher `D`. -/
@[expose] public noncomputable def orHvzkSimGame (g pk₀ pk₁ : G) (c : F)
    (D : ORProof G F → ProbComp Bool) : Game :=
  ProbComp.eval (orSim g pk₀ pk₁ c >>= D)

/-- Explicit bijection on `F x F x F` transporting branch-0 prover randomness `(r0, c1, z1)` to
branch-1 prover randomness `(r1, c0, z0)` while preserving `(R0, R1)` and the hash challenge `c`. -/
private def wiEquiv (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ pk₁ : G)
    (sk₀ sk₁ : F) : (F × F × F) ≃ (F × F × F) where
  toFun := fun (r₀, c₁, z₁) =>
    let r₁ := z₁ - c₁ * sk₁
    let c := H (a, ⟨pk₀, pk₁, r₀ • g, r₁ • g⟩)
    let c₀ := c - c₁
    (r₁, c₀, r₀ + c₀ * sk₀)
  invFun := fun (r₁, c₀, z₀) =>
    let r₀ := z₀ - c₀ * sk₀
    let c := H (a, ⟨pk₀, pk₁, r₀ • g, r₁ • g⟩)
    let c₁ := c - c₀
    (r₀, c₁, r₁ + c₁ * sk₁)
  left_inv := fun (r₀, c₁, z₁) => by
    dsimp only
    have hr₀ : r₀ + (H (a, ⟨pk₀, pk₁, r₀ • g, (z₁ - c₁ * sk₁) • g⟩) - c₁) * sk₀ -
        (H (a, ⟨pk₀, pk₁, r₀ • g, (z₁ - c₁ * sk₁) • g⟩) - c₁) * sk₀ = r₀ := by ring
    simp only [hr₀, sub_sub_cancel, sub_add_cancel]
  right_inv := fun (r₁, c₀, z₀) => by
    dsimp only
    have hr₁ : r₁ + (H (a, ⟨pk₀, pk₁, (z₀ - c₀ * sk₀) • g, r₁ • g⟩) - c₀) * sk₁ -
        (H (a, ⟨pk₀, pk₁, (z₀ - c₀ * sk₀) • g, r₁ • g⟩) - c₀) * sk₁ = r₁ := by ring
    simp only [hr₁, sub_sub_cancel, sub_add_cancel]

omit [Fintype F] in
private theorem orProveDet_wiEquiv (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    {pk₀ pk₁ : G} {sk₀ sk₁ : F} (hsk₀ : sk₀ • g = pk₀) (hsk₁ : sk₁ • g = pk₁)
    (r₀ c₁ z₁ : F) :
    let (r₁, c₀, z₀) := wiEquiv g H a pk₀ pk₁ sk₀ sk₁ (r₀, c₁, z₁)
    orProveDet g H a pk₀ pk₁ true sk₁ r₁ c₀ z₀ =
      orProveDet g H a pk₀ pk₁ false sk₀ r₀ c₁ z₁ := by
  have hR₁ : (z₁ - c₁ * sk₁) • g = z₁ • g - c₁ • pk₁ := by
    rw [sub_smul, mul_smul, hsk₁]
  have hR₀ : (r₀ + (H (a, ⟨pk₀, pk₁, r₀ • g, z₁ • g - c₁ • pk₁⟩) - c₁) * sk₀) • g -
      (H (a, ⟨pk₀, pk₁, r₀ • g, z₁ • g - c₁ • pk₁⟩) - c₁) • pk₀ = r₀ • g := by
    rw [add_smul, mul_smul, hsk₀, add_sub_cancel_right]
  simp only [wiEquiv, Equiv.coe_fn_mk, orProveDet, Bool.false_eq_true, ↓reduceIte, hR₁, hR₀,
    sub_sub_cancel, sub_add_cancel]

private theorem eval_orProve_false_eq_true (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    {pk₀ pk₁ : G} {sk₀ sk₁ : F} (hsk₀ : sk₀ • g = pk₀) (hsk₁ : sk₁ • g = pk₁) :
    ProbComp.eval (orProve g H a pk₀ pk₁ false sk₀) =
      ProbComp.eval (orProve g H a pk₀ pk₁ true sk₁) := by
  unfold orProve
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Probability.PMF.uniformOfFintype_bind_bijective
    (wiEquiv g H a pk₀ pk₁ sk₀ sk₁).bijective fun (r₀, c₁, z₁) => ?_
  exact congrArg PMF.pure (orProveDet_wiEquiv g H a hsk₀ hsk₁ r₀ c₁ z₁).symm

/-- **Exact Witness Indistinguishability (`Game` equality).** When both `sk0 * g = pk0` and
`sk1 * g = pk1`, the witness-indistinguishability games for `b = false` and `b = true` are
identical for every oracle `H`, salt `a`, and randomized distinguisher `D`. -/
public theorem orWiGame_false_eq_true (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    {pk₀ pk₁ : G} {sk₀ sk₁ : F} (hsk₀ : sk₀ • g = pk₀) (hsk₁ : sk₁ • g = pk₁)
    (D : ORProof G F → ProbComp Bool) :
    orWiGame g H a pk₀ pk₁ sk₀ sk₁ D false = orWiGame g H a pk₀ pk₁ sk₀ sk₁ D true := by
  simp only [orWiGame, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    eval_orProve_false_eq_true g H a hsk₀ hsk₁]

/-- **Exact Witness Indistinguishability (zero advantage).** Every randomized distinguisher `D` has
advantage exactly `0` distinguishing proofs generated with `sk0` from proofs generated with `sk1`.
-/
public theorem advantage_orWiGame_eq_zero (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    {pk₀ pk₁ : G} {sk₀ sk₁ : F} (hsk₀ : sk₀ • g = pk₀) (hsk₁ : sk₁ • g = pk₁)
    (D : ORProof G F → ProbComp Bool) :
    Game.advantage (orWiGame g H a pk₀ pk₁ sk₀ sk₁ D false)
      (orWiGame g H a pk₀ pk₁ sk₀ sk₁ D true) = 0 := by
  rw [orWiGame_false_eq_true g H a hsk₀ hsk₁ D, Game.advantage_self]

/-- **Exact Witness Indistinguishability (all Boolean events).** For every Boolean predicate `E` on
proofs, honest proofs using `sk0` and `sk1` satisfy `E` with the exact same probability. -/
public theorem prob_orProve_false_eq_true (g : G) (H : Salt × ORHashInput G → F) (a : Salt)
    {pk₀ pk₁ : G} {sk₀ sk₁ : F} (hsk₀ : sk₀ • g = pk₀) (hsk₁ : sk₁ • g = pk₁)
    (E : ORProof G F → Bool) :
    Pr[do let π ← orProve g H a pk₀ pk₁ false sk₀; return E π] =
      Pr[do let π ← orProve g H a pk₀ pk₁ true sk₁; return E π] := by
  have heq := orWiGame_false_eq_true g H a hsk₀ hsk₁ (fun π => pure (E π))
  simpa only [orWiGame, Bool.false_eq_true, ↓reduceIte] using
    congrArg (fun ν : Game => (ν true).toReal) heq

/-- Explicit bijection transporting branch-0 interactive prover randomness `(r0, c1, z1)` to
simulator randomness `(c0, z0, z1)` for fixed challenge `c`. -/
private def hvzkEquivFalse (sk₀ c : F) : (F × F × F) ≃ (F × F × F) where
  toFun := fun (r₀, c₁, z₁) => (c - c₁, r₀ + (c - c₁) * sk₀, z₁)
  invFun := fun (c₀, z₀, z₁) => (z₀ - c₀ * sk₀, c - c₀, z₁)
  left_inv := fun (r₀, c₁, z₁) => by
    dsimp only
    ext <;> ring
  right_inv := fun (c₀, z₀, z₁) => by
    dsimp only
    ext <;> ring

/-- Explicit bijection transporting branch-1 interactive prover randomness `(r1, c0, z0)` to
simulator randomness `(c0, z0, z1)` for fixed challenge `c`. -/
private def hvzkEquivTrue (sk₁ c : F) : (F × F × F) ≃ (F × F × F) where
  toFun := fun (r₁, c₀, z₀) => (c₀, z₀, r₁ + (c - c₀) * sk₁)
  invFun := fun (c₀, z₀, z₁) => (z₁ - (c - c₀) * sk₁, c₀, z₀)
  left_inv := fun (r₁, c₀, z₀) => by
    dsimp only
    ext <;> ring
  right_inv := fun (c₀, z₀, z₁) => by
    dsimp only
    ext <;> ring

private theorem eval_orProveWithChallenge_false_eq_sim (g : G) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) (c : F) :
    ProbComp.eval (orProveWithChallenge g pk₀ pk₁ false sk₀ c) =
      ProbComp.eval (orSim g pk₀ pk₁ c) := by
  unfold orProveWithChallenge orSim
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Probability.PMF.uniformOfFintype_bind_bijective (hvzkEquivFalse sk₀ c).bijective
    fun (r₀, c₁, z₁) => ?_
  refine congrArg PMF.pure ?_
  simp only [hvzkEquivFalse, Equiv.coe_fn_mk, orSimDet, orProveWithChallengeDet,
    Bool.false_eq_true, ↓reduceIte, add_smul, mul_smul, hsk₀, add_sub_cancel_right, sub_sub_cancel]

private theorem eval_orProveWithChallenge_true_eq_sim (g pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) (c : F) :
    ProbComp.eval (orProveWithChallenge g pk₀ pk₁ true sk₁ c) =
      ProbComp.eval (orSim g pk₀ pk₁ c) := by
  unfold orProveWithChallenge orSim
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  refine Probability.PMF.uniformOfFintype_bind_bijective (hvzkEquivTrue sk₁ c).bijective
    fun (r₁, c₀, z₀) => ?_
  refine congrArg PMF.pure ?_
  simp only [hvzkEquivTrue, Equiv.coe_fn_mk, orSimDet, orProveWithChallengeDet, ↓reduceIte,
    add_smul, mul_smul, hsk₁, add_sub_cancel_right]

/-- **Exact Special HVZK (branch 0, `Game` equality).** Whenever `sk0 * g = pk0`, the branch-0
interactive prover and `orSim` induce identical distributions for every challenge `c` and
distinguisher `D`. -/
public theorem orHvzkRealGame_false_eq_sim (g : G) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) (c : F) (D : ORProof G F → ProbComp Bool) :
    orHvzkRealGame g pk₀ pk₁ false sk₀ c D = orHvzkSimGame g pk₀ pk₁ c D := by
  simp only [orHvzkRealGame, orHvzkSimGame, ProbComp.eval_bind,
    eval_orProveWithChallenge_false_eq_sim g pk₁ hsk₀ c]

/-- **Exact Special HVZK (branch 1, `Game` equality).** Whenever `sk1 * g = pk1`, the branch-1
interactive prover and `orSim` induce identical distributions for every challenge `c` and
distinguisher `D`. -/
public theorem orHvzkRealGame_true_eq_sim (g pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) (c : F) (D : ORProof G F → ProbComp Bool) :
    orHvzkRealGame g pk₀ pk₁ true sk₁ c D = orHvzkSimGame g pk₀ pk₁ c D := by
  simp only [orHvzkRealGame, orHvzkSimGame, ProbComp.eval_bind,
    eval_orProveWithChallenge_true_eq_sim g pk₀ hsk₁ c]

/-- **Exact Special HVZK (branch 0, zero advantage).** -/
public theorem advantage_orHvzk_false_eq_zero (g : G) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) (c : F) (D : ORProof G F → ProbComp Bool) :
    Game.advantage (orHvzkRealGame g pk₀ pk₁ false sk₀ c D) (orHvzkSimGame g pk₀ pk₁ c D) = 0 := by
  rw [orHvzkRealGame_false_eq_sim g pk₁ hsk₀ c D, Game.advantage_self]

/-- **Exact Special HVZK (branch 1, zero advantage).** -/
public theorem advantage_orHvzk_true_eq_zero (g pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) (c : F) (D : ORProof G F → ProbComp Bool) :
    Game.advantage (orHvzkRealGame g pk₀ pk₁ true sk₁ c D) (orHvzkSimGame g pk₀ pk₁ c D) = 0 := by
  rw [orHvzkRealGame_true_eq_sim g pk₀ hsk₁ c D, Game.advantage_self]

/-- **Exact Special HVZK (branch 0, all Boolean events).** -/
public theorem prob_orProveWithChallenge_false_eq_orSim (g : G) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) (c : F) (E : ORProof G F → Bool) :
    Pr[do let π ← orProveWithChallenge g pk₀ pk₁ false sk₀ c; return E π] =
      Pr[do let π ← orSim g pk₀ pk₁ c; return E π] := by
  have heq := orHvzkRealGame_false_eq_sim g pk₁ hsk₀ c (fun π => pure (E π))
  simpa only [orHvzkRealGame, orHvzkSimGame] using
    congrArg (fun ν : Game => (ν true).toReal) heq

/-- **Exact Special HVZK (branch 1, all Boolean events).** -/
public theorem prob_orProveWithChallenge_true_eq_orSim (g pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) (c : F) (E : ORProof G F → Bool) :
    Pr[do let π ← orProveWithChallenge g pk₀ pk₁ true sk₁ c; return E π] =
      Pr[do let π ← orSim g pk₀ pk₁ c; return E π] := by
  have heq := orHvzkRealGame_true_eq_sim g pk₀ hsk₁ c (fun π => pure (E π))
  simpa only [orHvzkRealGame, orHvzkSimGame] using
    congrArg (fun ν : Game => (ν true).toReal) heq

/-- Simulated transcripts from `orSim` verify with probability `1` for every `(pk0, pk1)` and `c`.
-/
public theorem prob_orTranscriptVerify_orSim [DecidableEq F] [DecidableEq G]
    (g pk₀ pk₁ : G) (c : F) :
    Pr[do let π ← orSim g pk₀ pk₁ c; return orTranscriptVerify g pk₀ pk₁ c π] = 1 := by
  have heval : ProbComp.eval
      (do let π ← orSim g pk₀ pk₁ c; return orTranscriptVerify g pk₀ pk₁ c π) =
      PMF.pure true := by
    unfold orSim
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    have hpt : ∀ x : F × F × F,
        PMF.pure (orTranscriptVerify g pk₀ pk₁ c
          (let (c₀, z₀, z₁) := x; orSimDet g pk₀ pk₁ c c₀ z₀ z₁)) =
          PMF.pure true := fun (c₀, z₀, z₁) => by
      dsimp only
      rw [orTranscriptVerify_orSimDet]
    simp_rw [hpt, PMF.bind_const]
  rw [heval]
  simp

end ZeroKnowledge

/-! ### Non-Vacuity / Separation Witnesses for WI and HVZK Games -/

/-- Negative witness for `orWiGame`: when `sk0 = 0` is valid (`0 * 1 = 0`) and `sk1 = 0` is invalid
(`0 * 1 != 1`) under constant oracle `H = fun _ => 1`, the verifier distinguisher accepts branch 0
with probability `1` and rejects branch 1 whenever `c0 = 0` (so `c1 = 1`), yielding strictly
positive advantage. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let H : Unit × ORHashInput (ZMod 2) → ZMod 2 := fun _ => 1
    let D : ORProof (ZMod 2) (ZMod 2) → ProbComp Bool := fun π =>
      pure (orVerify (1 : ZMod 2) H () 0 1 π)
    0 < (Game.advantage (orWiGame (1 : ZMod 2) H () 0 1 0 0 D false)
      (orWiGame (1 : ZMod 2) H () 0 1 0 0 D true) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro H D
  have hfalse : orWiGame (1 : ZMod 2) H () 0 1 0 0 D false = PMF.pure true := by
    unfold orWiGame orProve
    simp only [D, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    have hpt : ∀ x : ZMod 2 × ZMod 2 × ZMod 2,
        PMF.pure (orVerify (1 : ZMod 2) H () 0 1
          (let (r, cSim, zSim) := x; orProveDet (1 : ZMod 2) H () 0 1 false 0 r cSim zSim)) =
          PMF.pure true :=
      fun (r, cSim, zSim) => by
        dsimp only
        rw [orVerify_orProveDet_false (1 : ZMod 2) H () 1 (by simp) r cSim zSim]
    simp_rw [hpt, PMF.bind_const]
  have hmem : false ∈ (orWiGame (1 : ZMod 2) H () 0 1 0 0 D true).support := by
    unfold orWiGame orProve
    simp only [D, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff]
    refine ⟨(0, 0, 0), ?_, ?_⟩
    · refine Function.mem_support.mpr ?_
      rw [PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · simp [H, orProveDet, orVerify, orTranscriptVerify]
  rw [hfalse, Game.advantage_comm, Game.advantage_pure_true, Game.coe_failProbability]
  exact ENNReal.toReal_pos (Function.mem_support.mp hmem) (PMF.apply_ne_top _ _)

/-- Negative witness for `orHvzkRealGame` and `orHvzkSimGame`: the transcript verifier `D` accepts
`orHvzkSimGame` with probability `1` and distinguishes `orHvzkRealGame` with an invalid witness
`sk = 0` for `pk1 = 1` from `orHvzkSimGame` with strictly positive advantage. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let D : ORProof (ZMod 2) (ZMod 2) → ProbComp Bool := fun π =>
      pure (orTranscriptVerify (1 : ZMod 2) 0 1 1 π)
    Game.succProbability (orHvzkSimGame (1 : ZMod 2) 0 1 1 D) = 1 ∧
      0 < (Game.advantage (orHvzkRealGame (1 : ZMod 2) 0 1 true 0 1 D)
        (orHvzkSimGame (1 : ZMod 2) 0 1 1 D) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro D
  have hsim : orHvzkSimGame (1 : ZMod 2) 0 1 1 D = PMF.pure true := by
    unfold orHvzkSimGame orSim
    simp only [D, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    have hpt : ∀ x : ZMod 2 × ZMod 2 × ZMod 2,
        PMF.pure (orTranscriptVerify (1 : ZMod 2) 0 1 1
          (let (c₀, z₀, z₁) := x; orSimDet (1 : ZMod 2) 0 1 1 c₀ z₀ z₁)) = PMF.pure true :=
      fun (c₀, z₀, z₁) => by
        dsimp only
        rw [orTranscriptVerify_orSimDet]
    simp_rw [hpt, PMF.bind_const]
  refine ⟨?_, ?_⟩
  · rw [hsim]
    simp [Game.succProbability]
  rw [hsim, Game.advantage_pure_true, Game.coe_failProbability]
  have hmem : false ∈ (orHvzkRealGame (1 : ZMod 2) 0 1 true 0 1 D).support := by
    unfold orHvzkRealGame orProveWithChallenge
    simp only [D, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure, PMF.mem_support_bind_iff]
    refine ⟨(0, 0, 0), ?_, ?_⟩
    · refine Function.mem_support.mpr ?_
      rw [PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · simp [orProveWithChallengeDet, orTranscriptVerify]
  exact ENNReal.toReal_pos (Function.mem_support.mp hmem) (PMF.apply_ne_top _ _)

end Cslib.Crypto.AIROM.SaltedORProof
