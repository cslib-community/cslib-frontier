/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Salted Random-Oracle Cramer-Damgard-Schoenmakers 1-out-of-2 OR-Proof: Definitions and Completeness

Core types, prover, verifier, special-HVZK simulator, exact completeness (for both witnesses
`b = false` and `b = true`), fixed-statement and adaptive soundness experiments/games, and query
bounds for the salted Fiat-Shamir 1-out-of-2 Schnorr OR-proof over an additive `F`-module `(G, g)`.

A proof `(R0, R1, c0, c1, z0, z1)` for statement `(pk0, pk1)` under public salt `a` and random
oracle `H : Salt x ORHashInput G -> F` verifies iff:
1. `z0 * g = R0 + c0 * pk0`,
2. `z1 * g = R1 + c1 * pk1`, and
3. `c0 + c1 = H (a, { pk0, pk1, R0, R1 })`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedORProof.ORHashInput`, `Cslib.Crypto.AIROM.SaltedORProof.ORProof`:
  hash input and transcript structures.
* `Cslib.Crypto.AIROM.SaltedORProof.InSpan`: discrete-log language membership
  `exists sk, sk * g = pk`.
* `Cslib.Crypto.AIROM.SaltedORProof.orTranscriptVerify`,
  `Cslib.Crypto.AIROM.SaltedORProof.orVerify`: transcript and salted-RO verification predicates.
* `Cslib.Crypto.AIROM.SaltedORProof.orProveDet`, `Cslib.Crypto.AIROM.SaltedORProof.orProve`,
  `Cslib.Crypto.AIROM.SaltedORProof.orProveWithChallengeDet`,
  `Cslib.Crypto.AIROM.SaltedORProof.orProveWithChallenge`,
  `Cslib.Crypto.AIROM.SaltedORProof.orSimDet`, `Cslib.Crypto.AIROM.SaltedORProof.orSim`:
  deterministic and randomized honest provers and special-HVZK simulator.
* `Cslib.Crypto.AIROM.SaltedORProof.OROnline`, `Cslib.Crypto.AIROM.SaltedORProof.ORAdversary`,
  `Cslib.Crypto.AIROM.SaltedORProof.ORAdaptiveOnline`,
  `Cslib.Crypto.AIROM.SaltedORProof.ORAdaptiveAdversary`: online and `AI-ROM` adversary types.
* `Cslib.Crypto.AIROM.SaltedORProof.saltedOrSoundnessExp`,
  `Cslib.Crypto.AIROM.SaltedORProof.saltedOrSoundnessGame`,
  `Cslib.Crypto.AIROM.SaltedORProof.saltedOrAdaptiveSoundnessExp`,
  `Cslib.Crypto.AIROM.SaltedORProof.saltedOrAdaptiveSoundnessGame`: fixed-statement and adaptive
  soundness experiments and `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedORProof.orVerify_orProveDet_false`,
  `Cslib.Crypto.AIROM.SaltedORProof.orVerify_orProveDet_true`,
  `Cslib.Crypto.AIROM.SaltedORProof.orTranscriptVerify_orSimDet`: exact deterministic completeness.
* `Cslib.Crypto.AIROM.SaltedORProof.prob_orVerify_orProve_false`,
  `Cslib.Crypto.AIROM.SaltedORProof.prob_orVerify_orProve_true`: exact randomized completeness.
* `Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_saltedOrSoundnessExp`,
  `Cslib.Crypto.AIROM.SaltedORProof.isQueryBounded_saltedOrAdaptiveSoundnessExp`: experiment query
  bounds (`T + 1`).
-/

namespace Cslib.Crypto.AIROM.SaltedORProof

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain Structures and Language Predicate -/

/-- Random-oracle hash input `(pk0, pk1, R0, R1)` bound to the public salt `a`. -/
@[ext] public structure ORHashInput (G : Type) where
  /-- First statement group element `pk0`. -/
  pk₀ : G
  /-- Second statement group element `pk1`. -/
  pk₁ : G
  /-- First commitment group element `R0`. -/
  R₀ : G
  /-- Second commitment group element `R1`. -/
  R₁ : G
  deriving DecidableEq

/-- Equivalence between `ORHashInput G` and `(G x G) x (G x G)` for finite-type instances. -/
@[expose] public def ORHashInput.equivProd (G : Type) :
    ORHashInput G ≃ (G × G) × (G × G) where
  toFun x := ((x.pk₀, x.pk₁), (x.R₀, x.R₁))
  invFun := fun ((pk₀, pk₁), (R₀, R₁)) => ⟨pk₀, pk₁, R₀, R₁⟩
  left_inv _ := rfl
  right_inv := fun ((_, _), (_, _)) => rfl

public noncomputable instance {G : Type} [Fintype G] : Fintype (ORHashInput G) :=
  Fintype.ofEquiv ((G × G) × (G × G)) (ORHashInput.equivProd G).symm

/-- A 1-out-of-2 Cramer-Damgard-Schoenmakers Schnorr OR-proof transcript `(R0, R1, c0, c1, z0, z1)`.
-/
@[ext] public structure ORProof (G F : Type) where
  /-- Commitment for branch 0. -/
  R₀ : G
  /-- Commitment for branch 1. -/
  R₁ : G
  /-- Challenge share for branch 0. -/
  c₀ : F
  /-- Challenge share for branch 1. -/
  c₁ : F
  /-- Schnorr response for branch 0. -/
  z₀ : F
  /-- Schnorr response for branch 1. -/
  z₁ : F
  deriving DecidableEq

/-- Discrete-log language membership in the `F`-span of generator `g`: `exists sk : F, sk * g = pk`.
-/
@[expose] public def InSpan {F G : Type} [SMul F G] (g pk : G) : Prop :=
  ∃ sk : F, sk • g = pk

/-! ### Prover, Verifier, Simulator, and Exact Completeness -/

section Scheme

variable {F G Salt : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Interactive / transcript verification check for challenge `c`: checks
`z0 * g = R0 + c0 * pk0`, `z1 * g = R1 + c1 * pk1`, and `c0 + c1 = c`. -/
@[expose] public def orTranscriptVerify [DecidableEq F] [DecidableEq G]
    (g pk₀ pk₁ : G) (c : F) (π : ORProof G F) : Bool :=
  decide (π.z₀ • g = π.R₀ + π.c₀ • pk₀ ∧ π.z₁ • g = π.R₁ + π.c₁ • pk₁ ∧ π.c₀ + π.c₁ = c)

/-- Salted Fiat-Shamir OR-proof verifier against oracle `H` and public salt `a`. -/
@[expose] public def orVerify [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ pk₁ : G) (π : ORProof G F) : Bool :=
  orTranscriptVerify g pk₀ pk₁ (H (a, ⟨pk₀, pk₁, π.R₀, π.R₁⟩)) π

/-- Deterministic interactive OR-prover for fixed challenge `c` and randomness `(r, cSim, zSim)`.
For `b = false`, proves knowledge of `sk` for `pk0` and simulates branch 1; for `b = true`, proves
knowledge of `sk` for `pk1` and simulates branch 0. -/
@[expose] public def orProveWithChallengeDet (g pk₀ pk₁ : G) (b : Bool) (sk c r cSim zSim : F) :
    ORProof G F :=
  if b then
    let R₀ := zSim • g - cSim • pk₀
    let R₁ := r • g
    let c₁ := c - cSim
    ⟨R₀, R₁, cSim, c₁, zSim, r + c₁ * sk⟩
  else
    let R₀ := r • g
    let R₁ := zSim • g - cSim • pk₁
    let c₀ := c - cSim
    ⟨R₀, R₁, c₀, cSim, r + c₀ * sk, zSim⟩

/-- Deterministic salted-RO Fiat-Shamir OR-prover for witness branch `b` and randomness
`(r, cSim, zSim)`. -/
@[expose] public def orProveDet (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ pk₁ : G)
    (b : Bool) (sk r cSim zSim : F) : ORProof G F :=
  if b then
    let R₀ := zSim • g - cSim • pk₀
    let R₁ := r • g
    let c := H (a, ⟨pk₀, pk₁, R₀, R₁⟩)
    let c₁ := c - cSim
    ⟨R₀, R₁, cSim, c₁, zSim, r + c₁ * sk⟩
  else
    let R₀ := r • g
    let R₁ := zSim • g - cSim • pk₁
    let c := H (a, ⟨pk₀, pk₁, R₀, R₁⟩)
    let c₀ := c - cSim
    ⟨R₀, R₁, c₀, cSim, r + c₀ * sk, zSim⟩

/-- Deterministic special-HVZK simulator for challenge `c` and randomness `(c0, z0, z1)`. -/
@[expose] public def orSimDet (g pk₀ pk₁ : G) (c c₀ z₀ z₁ : F) : ORProof G F :=
  let c₁ := c - c₀
  ⟨z₀ • g - c₀ • pk₀, z₁ • g - c₁ • pk₁, c₀, c₁, z₀, z₁⟩

/-- Randomized salted-RO Fiat-Shamir OR-prover sampling uniform `(r, cSim, zSim)` in `F^3`. -/
@[expose] public noncomputable def orProve [Fintype F] (g : G) (H : Salt × ORHashInput G → F)
    (a : Salt) (pk₀ pk₁ : G) (b : Bool) (sk : F) : ProbComp (ORProof G F) := do
  let (r, cSim, zSim) ← $ᵗ (F × F × F)
  return orProveDet g H a pk₀ pk₁ b sk r cSim zSim

/-- Randomized interactive OR-prover for fixed challenge `c`, sampling uniform `(r, cSim, zSim)`. -/
@[expose] public noncomputable def orProveWithChallenge [Fintype F] (g pk₀ pk₁ : G) (b : Bool)
    (sk c : F) : ProbComp (ORProof G F) := do
  let (r, cSim, zSim) ← $ᵗ (F × F × F)
  return orProveWithChallengeDet g pk₀ pk₁ b sk c r cSim zSim

/-- Randomized special-HVZK simulator for challenge `c`, sampling uniform `(c0, z0, z1)` in `F^3`.
-/
@[expose] public noncomputable def orSim [Fintype F] (g pk₀ pk₁ : G) (c : F) :
    ProbComp (ORProof G F) := do
  let (c₀, z₀, z₁) ← $ᵗ (F × F × F)
  return orSimDet g pk₀ pk₁ c c₀ z₀ z₁

/-- **Exact Completeness (branch 0, deterministic).** Whenever `sk0 * g = pk0`, `orProveDet` for
`b = false` passes `orVerify` for every oracle `H`, salt `a`, and randomness `(r, cSim, zSim)`. -/
public theorem orVerify_orProveDet_false [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) (r cSim zSim : F) :
    orVerify g H a pk₀ pk₁ (orProveDet g H a pk₀ pk₁ false sk₀ r cSim zSim) = true := by
  simp only [orVerify, orTranscriptVerify, orProveDet, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq, add_smul, mul_smul, hsk₀, sub_add_cancel, and_self]

/-- **Exact Completeness (branch 1, deterministic).** Whenever `sk1 * g = pk1`, `orProveDet` for
`b = true` passes `orVerify` for every oracle `H`, salt `a`, and randomness `(r, cSim, zSim)`. -/
public theorem orVerify_orProveDet_true [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) (r cSim zSim : F) :
    orVerify g H a pk₀ pk₁ (orProveDet g H a pk₀ pk₁ true sk₁ r cSim zSim) = true := by
  simp only [orVerify, orTranscriptVerify, orProveDet, ↓reduceIte, decide_eq_true_eq,
    add_smul, mul_smul, hsk₁, sub_add_cancel, add_sub_cancel, and_self]

/-- Every transcript produced by the deterministic special-HVZK simulator `orSimDet` passes
`orTranscriptVerify` for every `(pk0, pk1)` (even false statements) and challenge `c`. -/
@[simp] public theorem orTranscriptVerify_orSimDet [DecidableEq F] [DecidableEq G]
    (g pk₀ pk₁ : G) (c c₀ z₀ z₁ : F) :
    orTranscriptVerify g pk₀ pk₁ c (orSimDet g pk₀ pk₁ c c₀ z₀ z₁) = true := by
  simp only [orTranscriptVerify, orSimDet, decide_eq_true_eq, sub_add_cancel, add_sub_cancel,
    and_self]

private theorem prob_orVerify_orProve_of_forall [Fintype F] [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ pk₁ : G) (b : Bool) (sk : F)
    (hdet : ∀ r cSim zSim : F,
      orVerify g H a pk₀ pk₁ (orProveDet g H a pk₀ pk₁ b sk r cSim zSim) = true) :
    Pr[do let π ← orProve g H a pk₀ pk₁ b sk; return orVerify g H a pk₀ pk₁ π] = 1 := by
  have heval : ProbComp.eval
      (do let π ← orProve g H a pk₀ pk₁ b sk; return orVerify g H a pk₀ pk₁ π) =
      PMF.pure true := by
    unfold orProve
    simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    have hpt : ∀ x : F × F × F,
        PMF.pure (orVerify g H a pk₀ pk₁
          (let (r, cSim, zSim) := x; orProveDet g H a pk₀ pk₁ b sk r cSim zSim)) =
          PMF.pure true := fun (r, cSim, zSim) => by
      dsimp only
      rw [hdet r cSim zSim]
    simp_rw [hpt, PMF.bind_const]
  rw [heval]
  simp

/-- **Exact Completeness (branch 0, randomized).** Whenever `sk0 * g = pk0`, an honest proof from
`orProve` with `b = false` verifies with probability `1`. -/
public theorem prob_orVerify_orProve_false [Fintype F] [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) {pk₀ : G} (pk₁ : G) {sk₀ : F}
    (hsk₀ : sk₀ • g = pk₀) :
    Pr[do let π ← orProve g H a pk₀ pk₁ false sk₀; return orVerify g H a pk₀ pk₁ π] = 1 :=
  prob_orVerify_orProve_of_forall g H a pk₀ pk₁ false sk₀
    (orVerify_orProveDet_false g H a pk₁ hsk₀)

/-- **Exact Completeness (branch 1, randomized).** Whenever `sk1 * g = pk1`, an honest proof from
`orProve` with `b = true` verifies with probability `1`. -/
public theorem prob_orVerify_orProve_true [Fintype F] [DecidableEq F] [DecidableEq G]
    (g : G) (H : Salt × ORHashInput G → F) (a : Salt) (pk₀ : G) {pk₁ : G} {sk₁ : F}
    (hsk₁ : sk₁ • g = pk₁) :
    Pr[do let π ← orProve g H a pk₀ pk₁ true sk₁; return orVerify g H a pk₀ pk₁ π] = 1 :=
  prob_orVerify_orProve_of_forall g H a pk₀ pk₁ true sk₁
    (orVerify_orProveDet_true g H a pk₀ hsk₁)

end Scheme

/-! ### Soundness Experiments, Games, and Query Bounds -/

section Experiments

/-- Online fixed-statement soundness adversary outputting a candidate `ORProof G F`. -/
public abbrev OROnline (Salt G F : Type) : Type :=
  Salt → ProbOracleComp (fun _ : Salt × ORHashInput G => F) (ORProof G F)

/-- `(S, T)`-`AI-ROM` fixed-statement soundness adversary. -/
public abbrev ORAdversary (Salt G F : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × ORHashInput G) F S Salt (ORProof G F)

/-- Online adaptive-statement soundness adversary outputting `(pk0, pk1, proof)`. -/
public abbrev ORAdaptiveOnline (Salt G F : Type) : Type :=
  Salt → ProbOracleComp (fun _ : Salt × ORHashInput G => F) (G × G × ORProof G F)

/-- `(S, T)`-`AI-ROM` adaptive-statement soundness adversary. -/
public abbrev ORAdaptiveAdversary (Salt G F : Type) (S : ℕ) : Type :=
  AIROMAdversary (Salt × ORHashInput G) F S Salt (G × G × ORProof G F)

variable {F G Salt : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Fixed-statement salted OR-proof soundness experiment: samples uniform salt `a`, runs `B a` to
obtain `pi`, queries `c = H (a, { pk0, pk1, pi.R0, pi.R1 })`, and accepts iff `orTranscriptVerify`
holds. -/
@[expose] public noncomputable def saltedOrSoundnessExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq F] [DecidableEq G] (g pk₀ pk₁ : G) (B : OROnline Salt G F) :
    ProbOracleComp (fun _ : Salt × ORHashInput G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let π ← B a
  let c ← ProbOracleComp.query (a, ⟨pk₀, pk₁, π.R₀, π.R₁⟩)
  return orTranscriptVerify g pk₀ pk₁ c π

/-- The `AI-ROM` fixed-statement salted OR-proof soundness game. -/
@[expose] public noncomputable def saltedOrSoundnessGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [Fintype F] [DecidableEq F] {S : ℕ}
    (g pk₀ pk₁ : G) (A : ORAdversary Salt G F S) : Game :=
  airomGame (saltedOrSoundnessExp g pk₀ pk₁) A

/-- Adaptive-statement salted OR-proof soundness experiment: samples uniform salt `a`, runs `B a` to
obtain `(pk0, pk1, pi)`, queries `c = H (a, { pk0, pk1, pi.R0, pi.R1 })`, and accepts iff neither
`pk0` nor `pk1` lies in the `F`-span of `g` and `orTranscriptVerify` holds. -/
@[expose] public noncomputable def saltedOrAdaptiveSoundnessExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq F] [DecidableEq G] (g : G) (B : ORAdaptiveOnline Salt G F) :
    ProbOracleComp (fun _ : Salt × ORHashInput G => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let (pk₀, pk₁, π) ← B a
  let c ← ProbOracleComp.query (a, ⟨pk₀, pk₁, π.R₀, π.R₁⟩)
  return open scoped Classical in
    decide (¬ InSpan (F := F) g pk₀ ∧ ¬ InSpan (F := F) g pk₁) &&
      orTranscriptVerify g pk₀ pk₁ c π

/-- The `AI-ROM` adaptive-statement salted OR-proof soundness game. -/
@[expose] public noncomputable def saltedOrAdaptiveSoundnessGame [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype G] [DecidableEq G] [Fintype F] [DecidableEq F] {S : ℕ}
    (g : G) (A : ORAdaptiveAdversary Salt G F S) : Game :=
  airomGame (saltedOrAdaptiveSoundnessExp g) A

/-- `saltedOrSoundnessExp` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedOrSoundnessExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq F] [DecidableEq G] {T : ℕ} (g pk₀ pk₁ : G)
    {B : OROnline Salt G F} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedOrSoundnessExp g pk₀ pk₁ B).IsQueryBounded (T + 1) := by
  unfold saltedOrSoundnessExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun π => (IsQueryBounded.query (a, ⟨pk₀, pk₁, π.R₀, π.R₁⟩)).bind fun _ => .pure _ 0

/-- `saltedOrAdaptiveSoundnessExp` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedOrAdaptiveSoundnessExp [Fintype Salt] [Nonempty Salt]
    [DecidableEq F] [DecidableEq G] {T : ℕ} (g : G)
    {B : ORAdaptiveOnline Salt G F} (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedOrAdaptiveSoundnessExp g B).IsQueryBounded (T + 1) := by
  unfold saltedOrAdaptiveSoundnessExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun (pk₀, pk₁, π) =>
      (IsQueryBounded.query (a, (⟨pk₀, pk₁, π.R₀, π.R₁⟩ : ORHashInput G))).bind fun _ => .pure _ 0

end Experiments

/-! ### Non-Vacuity Witnesses for Soundness Games -/

/-- Non-vacuity witness for `saltedOrSoundnessGame`: on the true statement `(0, 0)` over `ZMod 2`,
querying the oracle once and outputting `(0, 0, c, 0, 0, 0)` verifies with exact probability `1`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let A : ORAdversary Unit (ZMod 2) (ZMod 2) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ a => do
          let c ← ProbOracleComp.query (a, (⟨0, 0, 0, 0⟩ : ORHashInput (ZMod 2)))
          return ⟨0, 0, c, 0, 0, 0⟩ }
    Game.succProbability (saltedOrSoundnessGame (1 : ZMod 2) (0 : ZMod 2) (0 : ZMod 2) A) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro A
  have hgame : saltedOrSoundnessGame (1 : ZMod 2) (0 : ZMod 2) (0 : ZMod 2) A = PMF.pure true := by
    unfold saltedOrSoundnessGame airomGame saltedOrSoundnessExp
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun H _ => ?_).trans
      (PMF.bind_const _ _)
    simp only [A, run_bind, run_sample, run_query, run_pure, pure_bind, ProbComp.eval_bind,
      ProbComp.eval_uniform, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ => ?_).trans
      (PMF.bind_const _ _)
    simp [orTranscriptVerify]
  rw [hgame]
  simp [Game.succProbability]

/-- Non-vacuity witness for `saltedOrAdaptiveSoundnessGame`: on `ZMod 2 x ZMod 2` with `g = (1, 0)`
and false statement `pk0 = pk1 = (0, 1)`, guessing the all-zero proof succeeds iff `H` returns `0`,
which occurs with exact probability `1 / 2 > 0`. -/
private example :
    haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
    let g : ZMod 2 × ZMod 2 := (1, 0)
    let pk : ZMod 2 × ZMod 2 := (0, 1)
    let A : ORAdaptiveAdversary Unit (ZMod 2 × ZMod 2) (ZMod 2) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ _ => pure (pk, pk, ⟨0, 0, 0, 0, 0, 0⟩) }
    0 < (Game.succProbability (saltedOrAdaptiveSoundnessGame g A) : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  intro g pk A
  have hnot : ¬ InSpan (F := ZMod 2) g pk := by
    rintro ⟨sk, hsk⟩
    have h2 := congrArg Prod.snd hsk
    simp [g, pk] at h2
  have hmem : true ∈ (saltedOrAdaptiveSoundnessGame g A).support := by
    have hunit : PMF.uniformOfFintype Unit = PMF.pure () := by
      ext u
      cases u
      simp
    unfold saltedOrAdaptiveSoundnessGame airomGame saltedOrAdaptiveSoundnessExp
    rw [PMF.mem_support_bind_iff]
    refine ⟨fun _ => 0, ?_, ?_⟩
    · refine Function.mem_support.mpr ?_
      rw [uniformOracle, PMF.uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · simp [A, hunit, hnot, orTranscriptVerify]
  rw [Game.coe_succProbability]
  exact ENNReal.toReal_pos (Function.mem_support.mp hmem) (PMF.apply_ne_top _ _)

end Cslib.Crypto.AIROM.SaltedORProof
