/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-!
# Salted Random-Oracle Verifiably Encrypted Signatures (BGLS): Definitions and Target Games

Formalizes the pairing-based Boneh-Gentry-Lynn-Shacham (BGLS) verifiably encrypted signature (VES)
scheme with salted message hashing `H(a, (pk, m))` over a finite field `F`, additive `F`-modules
`G0`, `G1`, `Gt`, and a bilinear pairing `pair : G0 -> G1 -> Gt`, together with exact verification
and adjudication correctness, key-only unforgeability and opacity experiments in the `AI-ROM` and
`BF-ROM`, query bounds, and trapdoor-free `@[expose]` CDH/BDH target games.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.SaltedVES`: salted VES `(salt, omega, mu)`.
* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.adjKeyValid`,
  `vesSign`, `vesVerify`, `vesVerifySig`, `vesAdjudicate`, `vesReRand`: BGLS salted VES operations.
* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.VesUnforgeOnline`,
  `VesUnforgeAdversary`, `vesUnforgeExp`, `vesUnforgeGame`: key-only unforgeability game.
* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.VesOpacityOnline`,
  `VesOpacityAdversary`, `vesOpacityExp`, `vesOpacityGame`: opacity (extraction resistance) game.
* `Cslib.Crypto.AIROM.SaltedVerifiableEncSig.VesSimState`, `vesPlantOracle`,
  `vesUnforgeCDHGame`, `vesOpacityBDHGame`: trapdoor-free `@[expose]` CDH/BDH target games.
-/

namespace Cslib.Crypto.AIROM.SaltedVerifiableEncSig

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Scheme Definitions and Exact Algebraic Correctness -/

/-- A salted BGLS verifiably encrypted signature `(salt, omega, mu)`. -/
@[ext]
public structure SaltedVES (Salt G₀ : Type) where
  /-- Salt value bound into the random-oracle hash `H(salt, (pk, m))`. -/
  salt : Salt
  /-- Encrypted signature component `omega = skS • H(salt, (pk, m)) + r • pkA1`. -/
  omega : G₀
  /-- Blinding component `mu = r • g0`. -/
  mu : G₀

/-- Decidable equality on `SaltedVES`. -/
public instance instDecidableEqSaltedVES {Salt G₀ : Type} [DecidableEq Salt] [DecidableEq G₀] :
    DecidableEq (SaltedVES Salt G₀) :=
  fun _ _ => decidable_of_iff _ SaltedVES.ext_iff.symm

section Algebraic

variable {F G₀ G₁ Gₜ Salt : Type}
  [Field F]
  [AddCommGroup G₀] [Module F G₀]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Cross-group consistency predicate for an adjudicator public key `apk = (pkA1, pkA2)`. -/
@[expose] public def adjKeyValid (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (apk : G₀ × G₁) : Prop :=
  pair apk.1 g₁ = pair g₀ apk.2

/-- Plain BLS signature verification `pair sigma g1 = pair h pkS`. -/
@[expose] public def vesVerifySig (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (pkS : G₁) (h σ : G₀) : Prop :=
  pair σ g₁ = pair h pkS

/-- Decidability of `vesVerifySig`. -/
public instance instDecidableVesVerifySig [DecidableEq Gₜ] (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g₁ : G₁) (pkS : G₁) (h σ : G₀) : Decidable (vesVerifySig pair g₁ pkS h σ) :=
  inferInstanceAs (Decidable (pair σ g₁ = pair h pkS))

/-- Salted BGLS VES creation on digest `h` with salt `a` and blinding scalar `r`. -/
@[expose] public def vesSign (g₀ : G₀) (skS : F) (pkA₁ : G₀) (a : Salt) (h : G₀) (r : F) :
    SaltedVES Salt G₀ :=
  ⟨a, skS • h + r • pkA₁, r • g₀⟩

/-- Salted BGLS VES verification against signer key `pkS`, adjudicator `G1`-key `pkA2`, salt `a`,
and message digest `h`. -/
@[expose] public def vesVerify (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (pkS pkA₂ : G₁) (a : Salt) (h : G₀) (v : SaltedVES Salt G₀) : Prop :=
  v.salt = a ∧ pair v.omega g₁ = pair h pkS + pair v.mu pkA₂

/-- Decidability of `vesVerify`. -/
public instance instDecidableVesVerify [DecidableEq Salt] [DecidableEq Gₜ]
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁) (pkS pkA₂ : G₁) (a : Salt) (h : G₀)
    (v : SaltedVES Salt G₀) : Decidable (vesVerify pair g₁ pkS pkA₂ a h v) :=
  inferInstanceAs (Decidable (v.salt = a ∧ pair v.omega g₁ = pair h pkS + pair v.mu pkA₂))

/-- Adjudicator extraction recovering `omega - skA • mu`. -/
@[expose] public def vesAdjudicate (skA : F) (v : SaltedVES Salt G₀) : G₀ :=
  v.omega - skA • v.mu

/-- Public rerandomization of a salted VES using fresh blinding scalar `r'`. -/
@[expose] public def vesReRand (g₀ pkA₁ : G₀) (r' : F) (v : SaltedVES Salt G₀) :
    SaltedVES Salt G₀ :=
  ⟨v.salt, v.omega + r' • pkA₁, v.mu + r' • g₀⟩

/-- Matched adjudicator keys `(skA • g0, skA • g1)` satisfy `adjKeyValid`. -/
public theorem adjKeyValid_of_sk (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁) (skA : F) :
    adjKeyValid pair g₀ g₁ (skA • g₀, skA • g₁) := by
  rw [adjKeyValid, LinearMap.map_smul₂, map_smul]

/-- Exact VES verification completeness for honestly created signatures. -/
public theorem vesVerify_vesSign (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    {skS r : F} {apk : G₀ × G₁} (hkey : adjKeyValid pair g₀ g₁ apk) (a : Salt) (h : G₀) :
    vesVerify pair g₁ (skS • g₁) apk.2 a h (vesSign g₀ skS apk.1 a h r) := by
  refine ⟨rfl, ?_⟩
  rw [vesSign, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
    LinearMap.map_smul₂, map_smul, hkey]

/-- Public rerandomization preserves `vesVerify`. -/
public theorem vesVerify_vesReRand (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    {pkS : G₁} {apk : G₀ × G₁} (hkey : adjKeyValid pair g₀ g₁ apk) {a : Salt} {h : G₀}
    {r' : F} {v : SaltedVES Salt G₀} (hver : vesVerify pair g₁ pkS apk.2 a h v) :
    vesVerify pair g₁ pkS apk.2 a h (vesReRand g₀ apk.1 r' v) := by
  refine ⟨hver.1, ?_⟩
  rw [vesReRand, LinearMap.map_add₂, LinearMap.map_add₂, LinearMap.map_smul₂,
    LinearMap.map_smul₂, hver.2, hkey, add_assoc]

/-- Exact adjudication correctness on an honestly created VES. -/
public theorem vesAdjudicate_vesSign (g₀ : G₀) (skS skA r : F) (a : Salt) (h : G₀) :
    vesAdjudicate skA (vesSign g₀ skS (skA • g₀) a h r) = skS • h := by
  simp only [vesAdjudicate, vesSign, smul_comm skA r g₀]
  abel

/-- Public rerandomization leaves adjudication invariant. -/
public theorem vesAdjudicate_vesReRand (g₀ : G₀) (skA r' : F) (v : SaltedVES Salt G₀) :
    vesAdjudicate skA (vesReRand g₀ (skA • g₀) r' v) = vesAdjudicate skA v := by
  simp only [vesAdjudicate, vesReRand, smul_add, smul_comm skA r' g₀]
  abel

/-- Universal adjudication soundness: adjudicating any valid VES yields a valid BLS signature. -/
public theorem vesVerifySig_vesAdjudicate_of_vesVerify (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    {pkS : G₁} {skA : F} {a : Salt} {h : G₀} {v : SaltedVES Salt G₀}
    (hver : vesVerify pair g₁ pkS (skA • g₁) a h v) :
    vesVerifySig pair g₁ pkS h (vesAdjudicate skA v) := by
  have heq := hver.2
  rw [map_smul] at heq
  rw [vesVerifySig, vesAdjudicate, LinearMap.map_sub₂, LinearMap.map_smul₂, heq,
    add_sub_cancel_right]

/-- Uniqueness of adjudication under left non-degeneracy of the pairing at `g1`. -/
public theorem vesAdjudicate_eq_sign_of_vesVerify (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) {skS skA : F} {a : Salt} {h : G₀}
    {v : SaltedVES Salt G₀} (hver : vesVerify pair g₁ (skS • g₁) (skA • g₁) a h v) :
    vesAdjudicate skA v = skS • h := by
  apply hpair
  dsimp only
  rw [vesVerifySig_vesAdjudicate_of_vesVerify pair g₁ hver, map_smul, ← LinearMap.map_smul₂]

/-- Exact characterization of `vesVerify` under left non-degeneracy. -/
public theorem vesVerify_iff_adjudicate_eq (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₁ : G₁)
    (hpair : Function.Injective fun σ : G₀ => pair σ g₁) (skS skA : F) (a : Salt) (h : G₀)
    (v : SaltedVES Salt G₀) :
    vesVerify pair g₁ (skS • g₁) (skA • g₁) a h v ↔
      v.salt = a ∧ vesAdjudicate skA v = skS • h := by
  constructor
  · intro hv
    exact ⟨hv.1, vesAdjudicate_eq_sign_of_vesVerify pair g₁ hpair hv⟩
  · rintro ⟨hsalt, hadj⟩
    refine ⟨hsalt, ?_⟩
    have hp := congrArg (fun σ => pair σ g₁) hadj
    rw [vesAdjudicate, LinearMap.map_sub₂, LinearMap.map_smul₂, LinearMap.map_smul₂,
      ← map_smul, ← map_smul] at hp
    exact sub_eq_iff_eq_add.mp hp

end Algebraic

/-! ### Oracle Slice Helpers, Adversaries, Games, and Target Games -/

/-- Replace the `a`-salt slice of a salted oracle `H : Salt × X → R` with `f : X → R`. -/
@[expose] public def plantSlice {Salt X R : Type} [DecidableEq Salt] (a : Salt)
    (H : Salt × X → R) (f : X → R) : Salt × X → R :=
  fun (a', x) => if a' = a then f x else H (a', x)

/-- Online key-only VES unforgeability adversary receiving `(pkS, apk, a)`. -/
public abbrev VesUnforgeOnline (G₀ G₁ Salt M : Type) :=
  (G₁ × (G₀ × G₁) × Salt) →
    ProbOracleComp (fun _ : Salt × (G₁ × M) => G₀) (M × SaltedVES Salt G₀)

/-- `AI-ROM` key-only VES unforgeability adversary with `S` bits of preprocessing advice. -/
public abbrev VesUnforgeAdversary (G₀ G₁ Salt M : Type) (S : ℕ) :=
  AIROMAdversary (Salt × (G₁ × M)) G₀ S (G₁ × (G₀ × G₁) × Salt) (M × SaltedVES Salt G₀)

/-- Online VES opacity adversary receiving `(pkS, apk, a, m, v)` and outputting `sigma : G0`. -/
public abbrev VesOpacityOnline (G₀ G₁ Salt M : Type) :=
  (G₁ × (G₀ × G₁) × Salt × M × SaltedVES Salt G₀) →
    ProbOracleComp (fun _ : Salt × (G₁ × M) => G₀) G₀

/-- `AI-ROM` VES opacity adversary with `S` bits of preprocessing advice. -/
public abbrev VesOpacityAdversary (G₀ G₁ Salt M : Type) (S : ℕ) :=
  AIROMAdversary (Salt × (G₁ × M)) G₀ S (G₁ × (G₀ × G₁) × Salt × M × SaltedVES Salt G₀) G₀

/-- Simulator state tracking seen queries, distinct query count, and optional planted query on the
challenge salt slice. -/
public structure VesSimState (X : Type) where
  /-- Distinct slice queries already seen. -/
  seen : List X
  /-- Number of distinct slice queries seen so far. -/
  roCount : ℕ
  /-- Optional query index where the CDH challenge `y` was planted. -/
  planted : Option X

/-- Trapdoor-free target-planting RO handler returning `y` on the `targetIdx`-th distinct query in
slice `a` and `H` on all other queries. -/
@[expose] public def vesPlantOracle {Salt X G₀ : Type} [DecidableEq Salt] [DecidableEq X]
    (a : Salt) (H : Salt × X → G₀) (targetIdx : ℕ) (y : G₀) :
    (Salt × X) → StateT (VesSimState X) ProbComp G₀ :=
  fun (a', x) sim =>
    if a' ≠ a then pure (H (a', x), sim)
    else match sim.planted with
      | some xt =>
        let sim' := if x ∈ sim.seen then sim else ⟨x :: sim.seen, sim.roCount + 1, some xt⟩
        pure (if x = xt then y else H (a, x), sim')
      | none =>
        if x ∈ sim.seen then pure (H (a, x), sim)
        else if sim.roCount = targetIdx then
          pure (y, ⟨x :: sim.seen, sim.roCount + 1, some x⟩)
        else
          pure (H (a, x), ⟨x :: sim.seen, sim.roCount + 1, none⟩)

section Games

variable {F G₀ G₁ Gₜ Salt M : Type}
  [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₀] [Module F G₀] [Fintype G₀] [DecidableEq G₀]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype M] [Nonempty M] [DecidableEq M]

/-- Key-only salted VES unforgeability experiment. -/
@[expose] public noncomputable def vesUnforgeExp
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (B : VesUnforgeOnline G₀ G₁ Salt M) :
    ProbOracleComp (fun _ : Salt × (G₁ × M) => G₀) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skA ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  let (m, v) ← B (pkS, apk, a)
  let h ← ProbOracleComp.query (a, (pkS, m))
  return decide (vesVerify pair g₁ pkS apk.2 a h v)

/-- `AI-ROM` key-only salted VES unforgeability game. -/
@[expose] public noncomputable def vesUnforgeGame {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (A : VesUnforgeAdversary G₀ G₁ Salt M S) : Game :=
  airomGame (vesUnforgeExp pair g₀ g₁) A

/-- Salted VES opacity experiment: given an honest encrypted signature on a uniform message `m`,
the adversary must output a valid ordinary BLS signature on `(a, (pkS, m))`. -/
@[expose] public noncomputable def vesOpacityExp
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (B : VesOpacityOnline G₀ G₁ Salt M) :
    ProbOracleComp (fun _ : Salt × (G₁ × M) => G₀) Bool := do
  let skS ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skA ← ProbOracleComp.sample ($ᵗ Fˣ)
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let m ← ProbOracleComp.sample ($ᵗ M)
  let r ← ProbOracleComp.sample ($ᵗ F)
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  let h ← ProbOracleComp.query (a, (pkS, m))
  let v := vesSign g₀ (skS : F) apk.1 a h r
  let σ ← B (pkS, apk, a, m, v)
  return decide (vesVerifySig pair g₁ pkS h σ)

/-- `AI-ROM` salted VES opacity game. -/
@[expose] public noncomputable def vesOpacityGame {S : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    (A : VesOpacityAdversary G₀ G₁ Salt M S) : Game :=
  airomGame (vesOpacityExp pair g₀ g₁) A

/-- Trapdoor-free Bellare-Rogaway co-CDH target game for salted VES unforgeability: samples
`skS`, `skA`, salt `a`, oracle `H` from `O`, CDH target `y`, and query index `idx < T`, runs `B`
with `vesPlantOracle`, and accepts iff `B` outputs a valid VES on the planted query (`y`). -/
@[expose] public noncomputable def vesUnforgeCDHGame {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (T : ℕ) (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P)
    (B : VesUnforgeOnline G₀ G₁ Salt M) : Game :=
  match T with
  | 0 => PMF.pure false
  | T' + 1 => do
    let skS ← PMF.uniformOfFintype Fˣ
    let skA ← PMF.uniformOfFintype Fˣ
    let a ← PMF.uniformOfFintype Salt
    let y ← PMF.uniformOfFintype G₀
    let idx ← PMF.uniformOfFintype (Fin (T' + 1))
    let H ← O.toPMF
    let pkS := (skS : F) • g₁
    let apk := ((skA : F) • g₀, (skA : F) • g₁)
    let ((m, v), sim') ←
      ProbComp.eval ((ProbOracleComp.runState (B (pkS, apk, a))
        (vesPlantOracle a H idx.val y)).run ⟨[], 0, none⟩)
    return decide (v.salt = a ∧ sim'.planted = some (pkS, m) ∧
      vesAdjudicate (skA : F) v = (skS : F) • y)

/-- Trapdoor-free BDH/VES-extraction target game for salted VES opacity: samples `skS`, `skA`,
salt `a`, message `m`, blinding scalar `r`, target digest `y`, and oracle `H` from `O`, hands `B`
the VES encryption of `(skS : F) • y`, answers `(a, (pkS, m))` consistently with `y`, and accepts
iff `B` outputs `(skS : F) • y`. -/
@[expose] public noncomputable def vesOpacityBDHGame {P : ℕ}
    (g₀ : G₀) (g₁ : G₁) (O : BitFixingOracle (Salt × (G₁ × M)) G₀ P)
    (B : VesOpacityOnline G₀ G₁ Salt M) : Game := do
  let skS ← PMF.uniformOfFintype Fˣ
  let skA ← PMF.uniformOfFintype Fˣ
  let a ← PMF.uniformOfFintype Salt
  let m ← PMF.uniformOfFintype M
  let r ← PMF.uniformOfFintype F
  let y ← PMF.uniformOfFintype G₀
  let H ← O.toPMF
  let pkS := (skS : F) • g₁
  let apk := ((skA : F) • g₀, (skA : F) • g₁)
  let v := vesSign g₀ (skS : F) apk.1 a y r
  let σ ← ProbComp.eval
    ((B (pkS, apk, a, m, v)).run fun q => pure (Function.update H (a, (pkS, m)) y q))
  return decide (σ = (skS : F) • y)

omit [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
  [Fintype M] [Nonempty M] [DecidableEq M] in
/-- Query bound for `vesUnforgeExp`: at most `T + 1` oracle queries. -/
public theorem isQueryBounded_vesUnforgeExp {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    {B : VesUnforgeOnline G₀ G₁ Salt M} (hB : ∀ c, (B c).IsQueryBounded T) :
    (vesUnforgeExp pair g₀ g₁ B).IsQueryBounded (T + 1) := by
  unfold vesUnforgeExp
  exact ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun skS =>
    ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun skA =>
      ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a =>
        (hB _).bind (m := 1) fun ⟨m, _⟩ =>
          (IsQueryBounded.query (spec := fun _ : Salt × (G₁ × M) => G₀)
            (a, ((skS : F) • g₁, m))).bind (m := 0) fun _ =>
            .pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)

omit [Fintype G₀] [DecidableEq G₀] [Fintype G₁] [DecidableEq G₁]
  [DecidableEq Salt] [DecidableEq M] in
/-- Query bound for `vesOpacityExp`: at most `T + 1` oracle queries. -/
public theorem isQueryBounded_vesOpacityExp {T : ℕ}
    (pair : G₀ →ₗ[F] G₁ →ₗ[F] Gₜ) (g₀ : G₀) (g₁ : G₁)
    {B : VesOpacityOnline G₀ G₁ Salt M} (hB : ∀ c, (B c).IsQueryBounded T) :
    (vesOpacityExp pair g₀ g₁ B).IsQueryBounded (T + 1) := by
  unfold vesOpacityExp
  exact ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun skS =>
    ((IsQueryBounded.sample ($ᵗ Fˣ)).bind (m := T + 1) fun skA =>
      ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a =>
        ((IsQueryBounded.sample ($ᵗ M)).bind (m := T + 1) fun m =>
          ((IsQueryBounded.sample ($ᵗ F)).bind (m := T + 1) fun r =>
            ((IsQueryBounded.query (spec := fun _ : Salt × (G₁ × M) => G₀)
              (a, ((skS : F) • g₁, m))).bind (m := T) fun h =>
              (hB _).bind (m := 0) fun _ =>
                .pure _ 0).mono (by omega)).mono (by omega)).mono (by omega)).mono (by omega)).mono
      (by omega)).mono (by omega)

end Games

end Cslib.Crypto.AIROM.SaltedVerifiableEncSig
