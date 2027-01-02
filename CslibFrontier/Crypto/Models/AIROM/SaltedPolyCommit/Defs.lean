/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Salted Random-Oracle KZG Batch Polynomial Commitments: Definitions

Scheme definitions, Fiat-Shamir batch-opening transcripts, security experiments, games, and
query-count bounds for pairing-based KZG polynomial commitments with salted random linear
combination batch verification over a finite field `F` and bilinear pairing
`e : G1 ->_l[F] G2 ->_l[F] GT` with generators `g1 : G1`, `g2 : G2`.

## Fiat-Shamir transcript design

For a batch of `m` opening claims `(c_i, z_i, y_i, pi_i)`, the verifier derives the random linear
combination challenge as `gamma = H (a, stmt)` where `a : Salt` is a fresh public salt and
`stmt : BatchStatement G1 F m` contains `(commits, points, evals, proofs)`. Binding `proofs` inside
the hashed transcript is essential for adaptive Fiat-Shamir soundness: omitting `proofs` from the
input to `H` lets an adaptive prover pick `f_2` (sharing `f_2(tau)`) or a combined proof `pi_gamma`
after observing `gamma` and fool the batched pairing check with probability `1 - 1 / |F|`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPolyCommit.PolyCommitSrs`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.PolyCommitSrs.setup`: degree-`d` KZG structured reference
  string and honest trapdoor setup.
* `Cslib.Crypto.AIROM.SaltedPolyCommit.polyCommit`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyQuotient`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyOpen`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyVerify`: single-point KZG operations.
* `Cslib.Crypto.AIROM.SaltedPolyCommit.BatchStatement`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchOpen`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchCommit`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchEval`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchProof`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.batchDiscrepancy`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchVerify`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.batchHasFalse`: 2-pairing KZG batch opening and verification.
* `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchSoundGame`: unconditional batching-soundness
  experiment and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPolyCommit.BatchBindOutput`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchBindExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polyBatchBindGame`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polySingleBindExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polySingleBindGame`: batch evaluation-binding game and
  trapdoor-free single-opening equivocation target game.
* `Cslib.Crypto.AIROM.SaltedPolyCommit.SingleEvalOutput`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.isSingleEvalEquivocation`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polySingleEvalExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.polySingleEvalGame`: standalone single-opening evaluation
  equivocation game.

## Main results

* `Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polyBatchSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polyBatchBindExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polySingleBindExp`,
  `Cslib.Crypto.AIROM.SaltedPolyCommit.isQueryBounded_polySingleEvalExp`: exact query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPolyCommit

open Polynomial Cslib.Probability Cslib.ProbOracleComp
open scoped BigOperators

/-! ### Structured Reference String and Batch Statements -/

/-- Degree-`d` KZG structured reference string over groups `G1` and `G2`, storing powers
`[tau ^ i]_1` for `0 <= i <= d` and the trapdoor point `[tau]_2`. -/
@[ext] public structure PolyCommitSrs (G₁ G₂ : Type) (d : ℕ) where
  /-- Powers of the trapdoor in `G1`: `(tau ^ i) * g1` for `0 <= i <= d`. -/
  g1Pow : Fin (d + 1) → G₁
  /-- Trapdoor point `tau * g2` in `G2`. -/
  g2Tau : G₂

/-- Honest trusted-setup SRS generated from trapdoor scalar `tau : F`. -/
@[expose] public def PolyCommitSrs.setup {F G₁ G₂ : Type} [Field F]
    [AddCommGroup G₁] [Module F G₁] [AddCommGroup G₂] [Module F G₂]
    (g₁ : G₁) (g₂ : G₂) (d : ℕ) (τ : F) : PolyCommitSrs G₁ G₂ d where
  g1Pow i := (τ ^ i.val) • g₁
  g2Tau := τ • g₂

/-- A batch of `m` KZG opening claims `(commits i, points i, evals i, proofs i)`.
The salted Fiat-Shamir challenge is derived as `gamma = H (a, stmt)`. -/
@[ext] public structure BatchStatement (G₁ F : Type) (m : ℕ) where
  /-- Commitments `c_i` in `G1`. -/
  commits : Fin m → G₁
  /-- Evaluation points `z_i` in `F`. -/
  points : Fin m → F
  /-- Claimed evaluations `y_i` in `F`. -/
  evals : Fin m → F
  /-- Individual KZG opening proofs `pi_i` in `G1`. -/
  proofs : Fin m → G₁
  deriving DecidableEq

/-- Product equivalence witnessing finiteness of `BatchStatement G1 F m`. -/
@[expose] public def batchStatementEquiv (G₁ F : Type) (m : ℕ) :
    BatchStatement G₁ F m ≃ (Fin m → G₁) × (Fin m → F) × (Fin m → F) × (Fin m → G₁) where
  toFun s := (s.commits, s.points, s.evals, s.proofs)
  invFun := fun (c, z, y, π) => ⟨c, z, y, π⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨c, z, y, π⟩; rfl

public instance instFintypeBatchStatement {G₁ F : Type} {m : ℕ}
    [Fintype G₁] [Fintype F] : Fintype (BatchStatement G₁ F m) :=
  Fintype.ofEquiv _ (batchStatementEquiv G₁ F m).symm

/-- Output of a batch evaluation-binding adversary: a batch statement `stmt` together with an
optional conflicting single opening `(idx, altEval, altProof)` at index `idx`. -/
@[ext] public structure BatchBindOutput (G₁ F : Type) (m : ℕ) where
  /-- Batch opening statement submitted to the Fiat-Shamir batch verifier. -/
  stmt : BatchStatement G₁ F m
  /-- Optional conflicting single-point opening `(idx, altEval, altProof)`. -/
  alt : Option (Fin m × F × G₁)
  deriving DecidableEq

/-- Standalone output of a single-opening evaluation-equivocation adversary. -/
@[ext] public structure SingleEvalOutput (G₁ F : Type) where
  /-- Target commitment in `G1`. -/
  commit : G₁
  /-- Evaluation point in `F`. -/
  point : F
  /-- First claimed evaluation in `F`. -/
  eval₁ : F
  /-- First opening proof in `G1`. -/
  proof₁ : G₁
  /-- Second claimed evaluation in `F`. -/
  eval₂ : F
  /-- Second opening proof in `G1`. -/
  proof₂ : G₁
  deriving DecidableEq

/-! ### KZG Commitment, Opening, and Batch Verification Algorithms -/

section Algorithms

variable {F G₁ G₂ Gₜ : Type} [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- KZG commitment to polynomial `f` in `G1` under `srs`: `sum_{i <= d} f.coeff i * g1Pow i`. -/
@[expose] public def polyCommit {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d) (f : Polynomial F) : G₁ :=
  ∑ i : Fin (d + 1), f.coeff i.val • srs.g1Pow i

/-- Euclidean witness quotient `(f - C (f.eval z)) / (X - C z)` for opening `f` at `z`. -/
@[expose] public noncomputable def polyQuotient (f : Polynomial F) (z : F) : Polynomial F :=
  (f - C (f.eval z)) / (X - C z)

/-- Single-point KZG opening proof for polynomial `f` at point `z`. -/
@[expose] public noncomputable def polyOpen {d : ℕ} (srs : PolyCommitSrs G₁ G₂ d)
    (f : Polynomial F) (z : F) : G₁ :=
  polyCommit srs (polyQuotient f z)

/-- Single-point KZG pairing verification:
checks `e (c - y * g1) g2 = e pi (srs.g2Tau - z * g2)`. -/
@[expose] public def polyVerify [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (c : G₁) (z y : F) (π : G₁) : Bool :=
  decide (e (c - y • g₁) g₂ = e π (srs.g2Tau - z • g₂))

/-- Honest batch opening producing the `m` commitments, points, evaluations, and KZG proofs. -/
@[expose] public noncomputable def polyBatchOpen {d m : ℕ} (srs : PolyCommitSrs G₁ G₂ d)
    (polys : Fin m → Polynomial F) (points : Fin m → F) : BatchStatement G₁ F m where
  commits i := polyCommit srs (polys i)
  points := points
  evals i := (polys i).eval (points i)
  proofs i := polyOpen srs (polys i) (points i)

/-- Random linear combination of commitments `sum_i gamma ^ i * commits i`. -/
@[expose] public def polyBatchCommit {m : ℕ} (commits : Fin m → G₁) (γ : F) : G₁ :=
  ∑ i : Fin m, γ ^ i.val • commits i

/-- Random linear combination of claimed evaluations `sum_i gamma ^ i * evals i`. -/
@[expose] public def polyBatchEval {m : ℕ} (evals : Fin m → F) (γ : F) : F :=
  ∑ i : Fin m, γ ^ i.val * evals i

/-- Random linear combination of opening proofs `sum_i gamma ^ i * proofs i`. -/
@[expose] public def polyBatchProof {m : ℕ} (proofs : Fin m → G₁) (γ : F) : G₁ :=
  ∑ i : Fin m, γ ^ i.val • proofs i

/-- Target-group discrepancy of a single KZG opening claim:
`e (c - y * g1) g2 - e pi (srs.g2Tau - z * g2)`. Equals `0` iff `polyVerify` accepts. -/
@[expose] public def batchDiscrepancy (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (c : G₁) (z y : F) (π : G₁) : Gₜ :=
  e (c - y • g₁) g₂ - e π (srs.g2Tau - z • g₂)

/-- Two-pairing KZG batch verification with challenge `gamma : F`: checks
`e (sum_i gamma ^ i * (c_i - y_i * g1 + z_i * pi_i)) g2 = e (sum_i gamma ^ i * pi_i) srs.g2Tau`. -/
@[expose] public def polyBatchVerify [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (stmt : BatchStatement G₁ F m) (γ : F) : Bool :=
  let lhs := ∑ i : Fin m,
    γ ^ i.val • (stmt.commits i - stmt.evals i • g₁ + stmt.points i • stmt.proofs i)
  let rhs := polyBatchProof stmt.proofs γ
  decide (e lhs g₂ = e rhs srs.g2Tau)

/-- Boolean predicate holding iff at least one individual claim in `stmt` fails `polyVerify`. -/
@[expose] public def batchHasFalse [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d m : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (stmt : BatchStatement G₁ F m) : Bool :=
  decide (∃ i : Fin m,
    polyVerify e g₁ g₂ srs (stmt.commits i) (stmt.points i) (stmt.evals i) (stmt.proofs i) = false)

/-- Boolean predicate recognizing a valid single-opening evaluation equivocation. -/
@[expose] public def isSingleEvalEquivocation [DecidableEq F] [DecidableEq Gₜ]
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) {d : ℕ}
    (srs : PolyCommitSrs G₁ G₂ d) (out : SingleEvalOutput G₁ F) : Bool :=
  decide (out.eval₁ ≠ out.eval₂) &&
    polyVerify e g₁ g₂ srs out.commit out.point out.eval₁ out.proof₁ &&
    polyVerify e g₁ g₂ srs out.commit out.point out.eval₂ out.proof₂

end Algorithms

/-! ### Adversary Types, Experiments, Games, and Query Bounds -/

section Experiments

variable {F G₁ G₂ Gₜ Salt : Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup G₁] [Module F G₁] [Fintype G₁] [DecidableEq G₁]
  [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup Gₜ] [Module F Gₜ] [DecidableEq Gₜ]
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]

/-- Online batching-soundness adversary type receiving public salt `a` and querying
`H : Salt x BatchStatement G1 F m -> F`. -/
public abbrev BatchSoundOnline (G₁ F Salt : Type) (m : ℕ) :=
  Salt → ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) (BatchStatement G₁ F m)

/-- `(S, T)`-`AI-ROM` batching-soundness adversary type. -/
public abbrev BatchSoundAdversary (G₁ F Salt : Type) (m S : ℕ) :=
  AIROMAdversary (Salt × BatchStatement G₁ F m) F S Salt (BatchStatement G₁ F m)

/-- Online batch evaluation-binding adversary type receiving `(srs, a)` and querying
`H : Salt x BatchStatement G1 F m -> F`. -/
public abbrev BatchBindOnline (G₁ G₂ F Salt : Type) (d m : ℕ) :=
  PolyCommitSrs G₁ G₂ d × Salt →
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) (BatchBindOutput G₁ F m)

/-- `(S, T)`-`AI-ROM` batch evaluation-binding adversary type. -/
public abbrev BatchBindAdversary (G₁ G₂ F Salt : Type) (d m S : ℕ) :=
  AIROMAdversary (Salt × BatchStatement G₁ F m) F S
    (PolyCommitSrs G₁ G₂ d × Salt) (BatchBindOutput G₁ F m)

/-- Online standalone single-opening evaluation-equivocation adversary type. -/
public abbrev SingleEvalOnline (G₁ G₂ F Salt : Type) (d m : ℕ) :=
  PolyCommitSrs G₁ G₂ d × Salt →
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) (SingleEvalOutput G₁ F)

/-- `(S, T)`-`AI-ROM` standalone single-opening evaluation-equivocation adversary type. -/
public abbrev SingleEvalAdversary (G₁ G₂ F Salt : Type) (d m S : ℕ) :=
  AIROMAdversary (Salt × BatchStatement G₁ F m) F S
    (PolyCommitSrs G₁ G₂ d × Salt) (SingleEvalOutput G₁ F)

/-- Unconditional batching-soundness experiment for any fixed `srs` (no trapdoor distribution
required): draws `a <- Salt`, runs `B a`, derives `gamma = H (a, stmt)`, and accepts iff some
individual claim fails `polyVerify` while `polyBatchVerify` accepts at `gamma`. -/
@[expose] public noncomputable def polyBatchSoundExp {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (B : BatchSoundOnline G₁ F Salt m) :
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let stmt ← B a
  let γ ← ProbOracleComp.query (a, stmt)
  return batchHasFalse e g₁ g₂ srs stmt && polyBatchVerify e g₁ g₂ srs stmt γ

/-- `AI-ROM` game for `polyBatchSoundExp`. -/
@[expose] public noncomputable def polyBatchSoundGame {d m S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    (A : BatchSoundAdversary G₁ F Salt m S) : Game :=
  airomGame (polyBatchSoundExp e g₁ g₂ srs) A

/-- Batch evaluation-binding experiment: samples uniform trapdoor `tau : F` and salt `a : Salt`,
forms `srs = PolyCommitSrs.setup g1 g2 d tau`, runs `B (srs, a)`, derives `gamma = H (a, out.stmt)`,
and accepts iff `out.alt = some (i, y', pi')` supplies a valid opening with `y' != out.stmt.evals i`
while `polyBatchVerify` accepts `out.stmt` at `gamma`. -/
@[expose] public noncomputable def polyBatchBindExp {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (B : BatchBindOnline G₁ G₂ F Salt d m) :
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) Bool := do
  let τ ← ProbOracleComp.sample ($ᵗ F)
  let srs := PolyCommitSrs.setup g₁ g₂ d τ
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let out ← B (srs, a)
  let γ ← ProbOracleComp.query (a, out.stmt)
  return match out.alt with
    | none => false
    | some (i, y', π') =>
      polyBatchVerify e g₁ g₂ srs out.stmt γ &&
        decide (y' ≠ out.stmt.evals i) &&
        polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i) y' π'

/-- `AI-ROM` game for `polyBatchBindExp`. -/
@[expose] public noncomputable def polyBatchBindGame {d m S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : BatchBindAdversary G₁ G₂ F Salt d m S) : Game :=
  airomGame (polyBatchBindExp e g₁ g₂) A

/-- Single-opening evaluation-binding experiment extracted from a `BatchBindOnline` output without
querying the batching challenge `gamma`: accepts iff `out.alt = some (i, y', pi')` and claim `i` of
`out.stmt` together with `(y', pi')` form a valid single-opening equivocation. -/
@[expose] public noncomputable def polySingleBindExp {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (B : BatchBindOnline G₁ G₂ F Salt d m) :
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) Bool := do
  let τ ← ProbOracleComp.sample ($ᵗ F)
  let srs := PolyCommitSrs.setup g₁ g₂ d τ
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let out ← B (srs, a)
  return match out.alt with
    | none => false
    | some (i, y', π') =>
      decide (y' ≠ out.stmt.evals i) &&
        polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i)
          (out.stmt.evals i) (out.stmt.proofs i) &&
        polyVerify e g₁ g₂ srs (out.stmt.commits i) (out.stmt.points i) y' π'

/-- Trapdoor-free `BF-ROM` single-opening evaluation-binding target game for `B`. Carries no
adversary efficiency class or reduction efficiency certificate, so bounding it directly yields a
conditional reduction step rather than a standalone computational binding theorem. -/
@[expose] public noncomputable def polySingleBindGame {d m P : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (O : BitFixingOracle (Salt × BatchStatement G₁ F m) F P)
    (B : BatchBindOnline G₁ G₂ F Salt d m) : Game :=
  bfromGame O (polySingleBindExp e g₁ g₂) B

/-- Standalone single-opening evaluation-equivocation experiment (outputting `SingleEvalOutput`). -/
@[expose] public noncomputable def polySingleEvalExp {d m : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (B : SingleEvalOnline G₁ G₂ F Salt d m) :
    ProbOracleComp (fun _ : Salt × BatchStatement G₁ F m => F) Bool := do
  let τ ← ProbOracleComp.sample ($ᵗ F)
  let srs := PolyCommitSrs.setup g₁ g₂ d τ
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let out ← B (srs, a)
  return isSingleEvalEquivocation e g₁ g₂ srs out

/-- Standalone `AI-ROM` single-opening evaluation-equivocation game. -/
@[expose] public noncomputable def polySingleEvalGame {d m S : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    (A : SingleEvalAdversary G₁ G₂ F Salt d m S) : Game :=
  airomGame (polySingleEvalExp e g₁ g₂) A

omit [Fintype F] [DecidableEq F] [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] in
/-- `polyBatchSoundExp` makes at most `T + 1` random-oracle queries. -/
public theorem isQueryBounded_polyBatchSoundExp {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂) (srs : PolyCommitSrs G₁ G₂ d)
    {B : BatchSoundOnline G₁ F Salt m} (hB : ∀ a, (B a).IsQueryBounded T) :
    (polyBatchSoundExp e g₁ g₂ srs B).IsQueryBounded (T + 1) := by
  unfold polyBatchSoundExp
  refine (IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) (fun a => ?_) |>.mono (by omega)
  exact (hB a).bind (m := 1) fun stmt =>
    (IsQueryBounded.query (a, stmt)).bind (m := 0) fun _ => .pure _ 0

omit [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] in
/-- `polyBatchBindExp` makes at most `T + 1` random-oracle queries. -/
public theorem isQueryBounded_polyBatchBindExp {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    {B : BatchBindOnline G₁ G₂ F Salt d m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polyBatchBindExp e g₁ g₂ B).IsQueryBounded (T + 1) := by
  unfold polyBatchBindExp
  refine (IsQueryBounded.sample ($ᵗ F)).bind (m := T + 1) (fun τ => ?_) |>.mono (by omega)
  refine (IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) (fun a => ?_) |>.mono (by omega)
  exact (hB _).bind (m := 1) fun out =>
    (IsQueryBounded.query (a, out.stmt)).bind (m := 0) fun _ => .pure _ 0

omit [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] in
/-- `polySingleBindExp` makes at most `T` random-oracle queries. -/
public theorem isQueryBounded_polySingleBindExp {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    {B : BatchBindOnline G₁ G₂ F Salt d m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polySingleBindExp e g₁ g₂ B).IsQueryBounded T := by
  unfold polySingleBindExp
  refine (IsQueryBounded.sample ($ᵗ F)).bind (m := T) (fun τ => ?_) |>.mono (by omega)
  refine (IsQueryBounded.sample ($ᵗ Salt)).bind (m := T) (fun a => ?_) |>.mono (by omega)
  exact (hB _).bind (m := 0) fun _ => .pure _ 0

omit [Fintype G₁] [DecidableEq G₁] [DecidableEq Salt] in
/-- `polySingleEvalExp` makes at most `T` random-oracle queries. -/
public theorem isQueryBounded_polySingleEvalExp {d m T : ℕ}
    (e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)
    {B : SingleEvalOnline G₁ G₂ F Salt d m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (polySingleEvalExp e g₁ g₂ B).IsQueryBounded T := by
  unfold polySingleEvalExp
  refine (IsQueryBounded.sample ($ᵗ F)).bind (m := T) (fun τ => ?_) |>.mono (by omega)
  refine (IsQueryBounded.sample ($ᵗ Salt)).bind (m := T) (fun a => ?_) |>.mono (by omega)
  exact (hB _).bind (m := 0) fun _ => .pure _ 0

end Experiments

end Cslib.Crypto.AIROM.SaltedPolyCommit
