/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core

/-!
# Salted Password Hashing Games in `BF-ROM` and `AI-ROM`

Core definitions and query bounds for per-user salted password hashing `H(a_j, pw_j)` over a finite
user set `U`, with independent uniform public salts `a_j <- K` and independent passwords
`pw_j <- D`. Covers both multi-user and single-user experiments for exact password recovery and
hash-preimage cracking.

## Main definitions

* `Cslib.Crypto.AIROM.sampleFin`, `Cslib.Crypto.AIROM.samplePi`,
  `Cslib.Crypto.AIROM.buildPwdFileFin`, `Cslib.Crypto.AIROM.buildPwdFile`.
* `Cslib.Crypto.AIROM.saltedMultiUserPwdExp`, `Cslib.Crypto.AIROM.saltedMultiUserPwdGame`,
  `Cslib.Crypto.AIROM.saltedMultiUserPwdPreimgExp`,
  `Cslib.Crypto.AIROM.saltedMultiUserPwdPreimgGame`.
* `Cslib.Crypto.AIROM.saltedPwdInvExp`, `Cslib.Crypto.AIROM.saltedPwdInvGame`,
  `Cslib.Crypto.AIROM.saltedPwdInvPreimgExp`, `Cslib.Crypto.AIROM.saltedPwdInvPreimgGame`.

## Main results

* `Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedMultiUserPwdPreimgExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedPwdInvPreimgExp`.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Password Sampling and Password-File Construction -/

/-- Sample `k` independent draws from `D : ProbComp PW` as a vector `Fin k -> PW`. -/
@[expose] public def sampleFin {PW : Type} (D : ProbComp PW) : (k : ℕ) → ProbComp (Fin k → PW)
  | 0 => pure Fin.elim0
  | m + 1 => D >>= fun x => (sampleFin D m).map (Fin.cons x)

/-- Sample independent passwords for all users in `U` from `D : ProbComp PW`. -/
@[expose] public noncomputable def samplePi (U : Type) [Fintype U] {PW : Type} (D : ProbComp PW) :
    ProbComp (U → PW) :=
  (sampleFin D (Fintype.card U)).map fun v j => v (Fintype.equivFin U j)

/-- Query `H (a i, pw i)` for all `i : Fin k` and return the resulting hash vector. -/
@[expose] public noncomputable def buildPwdFileFin {K PW Out : Type} :
    (k : ℕ) → (Fin k → K) → (Fin k → PW) →
      ProbOracleComp (fun _ : K × PW => Out) (Fin k → Out)
  | 0, _, _ => pure Fin.elim0
  | m + 1, a, pw => do
    let y0 ← ProbOracleComp.query (a 0, pw 0)
    let rest ← buildPwdFileFin m (fun i => a i.succ) (fun i => pw i.succ)
    return Fin.cons y0 rest

/-- Construct the public salted password file `j |-> (a j, H (a j, pw j))` in `|U|` queries. -/
@[expose] public noncomputable def buildPwdFile {U K PW Out : Type} [Fintype U]
    (a : U → K) (pw : U → PW) : ProbOracleComp (fun _ : K × PW => Out) (U → K × Out) := do
  let e := Fintype.equivFin U
  let ys ← buildPwdFileFin (Fintype.card U) (a ∘ e.symm) (pw ∘ e.symm)
  return fun j => (a j, ys (e j))


private theorem isQueryBounded_buildPwdFileFin {K PW Out : Type} :
    ∀ (k : ℕ) (a : Fin k → K) (pw : Fin k → PW),
      (buildPwdFileFin (Out := Out) k a pw).IsQueryBounded k
  | 0, _, _ => .pure Fin.elim0 0
  | m + 1, a, pw => by
    unfold buildPwdFileFin
    have hrest (y0 : Out) :
        (buildPwdFileFin m (fun i => a i.succ) (fun i => pw i.succ) >>=
          fun rest => pure (Fin.cons (n := m) (α := fun _ => Out) y0 rest)).IsQueryBounded m :=
      ((isQueryBounded_buildPwdFileFin m _ _).bind (m := 0) fun _ =>
        .pure _ 0).mono (by omega)
    have hq : (ProbOracleComp.query (spec := fun _ : K × PW => Out) (a 0, pw 0)).IsQueryBounded 1 :=
      IsQueryBounded.query (a 0, pw 0)
    exact (hq.bind (m := m) hrest).mono (by omega)

private theorem isQueryBounded_buildPwdFile {U K PW Out : Type} [Fintype U]
    (a : U → K) (pw : U → PW) : (buildPwdFile (Out := Out) a pw).IsQueryBounded (Fintype.card U) :=
  ((isQueryBounded_buildPwdFileFin _ _ _).bind fun _ => .pure _ 0).mono (by rw [Nat.add_zero])


/-! ### Multi-User and Single-User Salted Password Hashing Games -/

/-- Multi-user exact salted password recovery experiment: sample uniform salts `a : U -> K` and
passwords `pw : U -> PW` from `D`, give `B` the file `j |-> (a j, H (a j, pw j))`, and accept
iff `B` outputs `(j*, pw*)` with `pw* = pw j*`. -/
@[expose] public noncomputable def saltedMultiUserPwdExp {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] (D : ProbComp PW)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open scoped Classical in do
    let a ← ProbOracleComp.sample ($ᵗ (U → K))
    let pw ← ProbOracleComp.sample (samplePi U D)
    let file ← buildPwdFile a pw
    let res ← B file
    return decide (res.2 = pw res.1)

/-- Multi-user salted hash-preimage cracking experiment: wins iff `H (a j*, pw*) = H (a j*, pw j*)`.
-/
@[expose] public noncomputable def saltedMultiUserPwdPreimgExp {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] (D : ProbComp PW)
    (B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW)) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open scoped Classical in do
    let a ← ProbOracleComp.sample ($ᵗ (U → K))
    let pw ← ProbOracleComp.sample (samplePi U D)
    let file ← buildPwdFile a pw
    let res ← B file
    let y' ← ProbOracleComp.query (a res.1, res.2)
    return decide (y' = (file res.1).2)

/-- The `AI-ROM` multi-user exact salted password recovery game. -/
@[expose] public noncomputable def saltedMultiUserPwdGame {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (D : ProbComp PW) (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW)) : Game :=
  open scoped Classical in airomGame (saltedMultiUserPwdExp D) A

/-- The `AI-ROM` multi-user salted hash-preimage cracking game. -/
@[expose] public noncomputable def saltedMultiUserPwdPreimgGame {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (D : ProbComp PW) (A : AIROMAdversary (K × PW) Out S (U → K × Out) (U × PW)) : Game :=
  open scoped Classical in airomGame (saltedMultiUserPwdPreimgExp D) A

/-- Single-user exact salted password recovery experiment. -/
@[expose] public noncomputable def saltedPwdInvExp {K PW Out : Type}
    [Fintype K] [Nonempty K] (D : ProbComp PW)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open scoped Classical in do
    let a ← ProbOracleComp.sample ($ᵗ K)
    let pw ← ProbOracleComp.sample D
    let y ← ProbOracleComp.query (a, pw)
    let pw' ← B (a, y)
    return decide (pw' = pw)

/-- Single-user salted hash-preimage cracking experiment. -/
@[expose] public noncomputable def saltedPwdInvPreimgExp {K PW Out : Type}
    [Fintype K] [Nonempty K] (D : ProbComp PW)
    (B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW) :
    ProbOracleComp (fun _ : K × PW => Out) Bool :=
  open scoped Classical in do
    let a ← ProbOracleComp.sample ($ᵗ K)
    let pw ← ProbOracleComp.sample D
    let y ← ProbOracleComp.query (a, pw)
    let pw' ← B (a, y)
    let y' ← ProbOracleComp.query (a, pw')
    return decide (y' = y)

/-- The `AI-ROM` single-user exact salted password recovery game. -/
@[expose] public noncomputable def saltedPwdInvGame {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (D : ProbComp PW) (A : AIROMAdversary (K × PW) Out S (K × Out) PW) : Game :=
  open scoped Classical in airomGame (saltedPwdInvExp D) A

/-- The `AI-ROM` single-user salted hash-preimage cracking game. -/
@[expose] public noncomputable def saltedPwdInvPreimgGame {K PW Out : Type}
    [Fintype K] [Nonempty K] [Fintype PW] [Fintype Out] [Nonempty Out]
    {S : ℕ} (D : ProbComp PW) (A : AIROMAdversary (K × PW) Out S (K × Out) PW) : Game :=
  open scoped Classical in airomGame (saltedPwdInvPreimgExp D) A

/-- `saltedMultiUserPwdExp D` lifts a `T`-query adversary to a `(|U| + T)`-query experiment. -/
public theorem isQueryBounded_saltedMultiUserPwdExp {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] {T : ℕ} (D : ProbComp PW)
    {B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW)}
    (hB : ∀ file, (B file).IsQueryBounded T) :
    (saltedMultiUserPwdExp D B).IsQueryBounded (Fintype.card U + T) := by
  classical
  unfold saltedMultiUserPwdExp
  refine ((IsQueryBounded.sample ($ᵗ (U → K))).bind fun a =>
    (IsQueryBounded.sample (samplePi U D)).bind fun pw =>
      (isQueryBounded_buildPwdFile a pw).bind fun file =>
        (hB file).bind fun _ => .pure _ 0).mono (by simp)

/-- `saltedMultiUserPwdPreimgExp D` lifts a `T`-query adversary to a `(|U| + T + 1)`-query
experiment. -/
public theorem isQueryBounded_saltedMultiUserPwdPreimgExp {U K PW Out : Type}
    [Fintype U] [Fintype K] [Nonempty K] {T : ℕ} (D : ProbComp PW)
    {B : (U → K × Out) → ProbOracleComp (fun _ : K × PW => Out) (U × PW)}
    (hB : ∀ file, (B file).IsQueryBounded T) :
    (saltedMultiUserPwdPreimgExp D B).IsQueryBounded (Fintype.card U + T + 1) := by
  classical
  unfold saltedMultiUserPwdPreimgExp
  refine ((IsQueryBounded.sample ($ᵗ (U → K))).bind fun a =>
    (IsQueryBounded.sample (samplePi U D)).bind fun pw =>
      (isQueryBounded_buildPwdFile a pw).bind fun file =>
        (hB file).bind (m := 1) fun res =>
          (IsQueryBounded.query (a res.1, res.2)).bind (m := 0) fun _ => .pure _ 0).mono
    (by omega)

/-- `saltedPwdInvExp D` lifts a `T`-query adversary to a `(T + 1)`-query experiment. -/
public theorem isQueryBounded_saltedPwdInvExp {K PW Out : Type}
    [Fintype K] [Nonempty K] {T : ℕ} (D : ProbComp PW)
    {B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW}
    (hB : ∀ c, (B c).IsQueryBounded T) : (saltedPwdInvExp D B).IsQueryBounded (T + 1) := by
  classical
  unfold saltedPwdInvExp
  have h2 (a : K) (pw : PW) :
      (ProbOracleComp.query (spec := fun _ : K × PW => Out) (a, pw) >>= fun y =>
        B (a, y) >>= fun pw' => pure (decide (pw' = pw))).IsQueryBounded (T + 1) :=
    ((IsQueryBounded.query (a, pw)).bind (m := T) fun y =>
      (hB (a, y)).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
  exact ((IsQueryBounded.sample ($ᵗ K)).bind (m := T + 1) fun a =>
    ((IsQueryBounded.sample D).bind (m := T + 1) fun pw => h2 a pw).mono (by omega)).mono
      (by omega)

/-- `saltedPwdInvPreimgExp D` lifts a `T`-query adversary to a `(T + 2)`-query experiment. -/
public theorem isQueryBounded_saltedPwdInvPreimgExp {K PW Out : Type}
    [Fintype K] [Nonempty K] {T : ℕ} (D : ProbComp PW)
    {B : K × Out → ProbOracleComp (fun _ : K × PW => Out) PW}
    (hB : ∀ c, (B c).IsQueryBounded T) : (saltedPwdInvPreimgExp D B).IsQueryBounded (T + 2) := by
  classical
  unfold saltedPwdInvPreimgExp
  have h2 (a : K) (pw : PW) :
      (ProbOracleComp.query (spec := fun _ : K × PW => Out) (a, pw) >>= fun y =>
        B (a, y) >>= fun pw' =>
          ProbOracleComp.query (a, pw') >>= fun y' => pure (decide (y' = y))).IsQueryBounded
        (T + 2) :=
    ((IsQueryBounded.query (a, pw)).bind (m := T + 1) fun y =>
      ((hB (a, y)).bind (m := 1) fun pw' =>
        (IsQueryBounded.query (a, pw')).bind (m := 0) fun _ => .pure _ 0).mono
          (by omega)).mono (by omega)
  exact ((IsQueryBounded.sample ($ᵗ K)).bind (m := T + 2) fun a =>
    ((IsQueryBounded.sample D).bind (m := T + 2) fun pw => h2 a pw).mono (by omega)).mono
      (by omega)

end Cslib.Crypto.AIROM
