/-
Copyright (c) 2027 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedEdDSA.Defs

/-!
# Adaptive `q`-Signing-Query Experiments, Games, and Query Bounds for Salted EdDSA

Defines the memoized uniform nonce lookup `lookupOrSampleNonce`, the adaptive `q`-signing-query
loops, experiments, and `AI-ROM` games for:

* deterministic-nonce `EUF-CMA` (`eddsaEufCmaExp`, `eddsaEufCmaGame`),
* deterministic-nonce `SUF-CMA` (`eddsaSufCmaExp`, `eddsaSufCmaGame`),
* memoized randomized-nonce `EUF-CMA` (`eddsaRandEufCmaExp`, `eddsaRandEufCmaGame`),
* memoized randomized-nonce `SUF-CMA` (`eddsaRandSufCmaExp`, `eddsaRandSufCmaGame`),
* deterministic-vs-randomized nonce distinguishing (`eddsaDetDistExp`, `eddsaDetDistGame`,
  `eddsaRandDistExp`, `eddsaRandDistGame`),

and proves exact oracle query bounds for all six experiments.
-/

namespace Cslib.Crypto.AIROM.SaltedEdDSA

open Cslib.Probability Cslib.ProbOracleComp

/-! ### Memoized Nonce Lookup and Adaptive `q`-Signing-Query Loops -/

/-- Lookup or lazily sample a memoized nonce for `m` in `tbl : List (M x F)`. -/
@[expose] public noncomputable def lookupOrSampleNonce {M F : Type}
    [DecidableEq M] [Fintype F] [Nonempty F]
    (tbl : List (M × F)) (m : M) : ProbComp (F × List (M × F)) :=
  match tbl.find? fun p => decide (p.1 = m) with
  | some (_, r) => pure (r, tbl)
  | none => do
    let r ← $ᵗ F
    pure (r, (m, r) :: tbl)

/-- Freshness predicate for `EUF-CMA` (`strong = false`) and `SUF-CMA` (`strong = true`). -/
@[expose] public def checkEddsaFresh {G M F : Type}
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (log : List (M × EddsaSig G F)) (m : M) (sig : EddsaSig G F) : Bool :=
  if strong then decide ((m, sig) ∉ log) else decide (m ∉ log.map Prod.fst)

/-- Adaptive `q`-signing-query oracle loop for deterministic-nonce salted EdDSA. When `strong` is
`false`, wins on message-fresh `EUF-CMA` forgeries; when `strong` is `true`, wins on
pair-fresh `SUF-CMA` forgeries. -/
@[expose] public def eddsaDetForgeLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaOnline Salt Seed G M F State) :
    ℕ → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, log, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .forge m sig =>
      let c ← ProbOracleComp.query (Sum.inr (a, sig.R, pk, m))
      return checkEddsaFresh strong log m sig && decide (pk ≠ 0 ∧ sig.s • g = sig.R + c • pk)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.query (Sum.inl (a, skSeed, m))
        let R := r • g
        let c ← ProbOracleComp.query (Sum.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        eddsaDetForgeLoop strong g a sk skSeed B rem' ((m, sig) :: log) (some (st', sig))

/-- Adaptive `q`-signing-query oracle loop for memoized randomized-nonce salted EdDSA (key-prefixed
Schnorr with lazy per-message nonce memoization). -/
@[expose] public noncomputable def eddsaRandForgeLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (strong : Bool) (g : G) (a : Salt) (sk : F)
    (B : EddsaOnline Salt Seed G M F State) :
    ℕ → List (M × F) → List (M × EddsaSig G F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, tbl, log, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .forge m sig =>
      let c ← ProbOracleComp.query (Sum.inr (a, sig.R, pk, m))
      return checkEddsaFresh strong log m sig && decide (pk ≠ 0 ∧ sig.s • g = sig.R + c • pk)
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let (r, tbl') ← ProbOracleComp.sample (lookupOrSampleNonce tbl m)
        let R := r • g
        let c ← ProbOracleComp.query (Sum.inr (a, R, pk, m))
        let sig : EddsaSig G F := ⟨R, r + c * sk⟩
        eddsaRandForgeLoop strong g a sk B rem' tbl' ((m, sig) :: log) (some (st', sig))

/-- Adaptive `q`-signing-query distinguisher loop for deterministic-nonce salted EdDSA. -/
@[expose] public def eddsaDetDistLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    (B : EddsaDistOnline Salt Seed G M F State) :
    ℕ → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .halt b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let r ← ProbOracleComp.query (Sum.inl (a, skSeed, m))
        let R := r • g
        let c ← ProbOracleComp.query (Sum.inr (a, R, pk, m))
        eddsaDetDistLoop g a sk skSeed B rem' (some (st', ⟨R, r + c * sk⟩))

/-- Adaptive `q`-signing-query distinguisher loop for memoized randomized-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaRandDistLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    (g : G) (a : Salt) (sk : F)
    (B : EddsaDistOnline Salt Seed G M F State) :
    ℕ → List (M × F) → Option (State × EddsaSig G F) →
      ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool
  | rem, tbl, st => do
    let pk := sk • g
    match ← B ⟨a, pk, st⟩ with
    | .halt b => return b
    | .sign m st' =>
      match rem with
      | 0 => return false
      | rem' + 1 =>
        let (r, tbl') ← ProbOracleComp.sample (lookupOrSampleNonce tbl m)
        let R := r • g
        let c ← ProbOracleComp.query (Sum.inr (a, R, pk, m))
        eddsaRandDistLoop g a sk B rem' tbl' (some (st', ⟨R, r + c * sk⟩))

/-! ### Experiments and `AI-ROM` Games -/

/-- Adaptive `q`-signing-query `EUF-CMA` experiment for deterministic-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaEufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (B : EddsaOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skSeed ← ProbOracleComp.sample ($ᵗ Seed)
  eddsaDetForgeLoop false g a (sk : F) skSeed B q [] none

/-- Adaptive `q`-signing-query `SUF-CMA` experiment for deterministic-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaSufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (B : EddsaOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skSeed ← ProbOracleComp.sample ($ᵗ Seed)
  eddsaDetForgeLoop true g a (sk : F) skSeed B q [] none

/-- Adaptive `q`-signing-query `EUF-CMA` experiment for memoized randomized-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaRandEufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (B : EddsaOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  eddsaRandForgeLoop false g a (sk : F) B q [] [] none

/-- Adaptive `q`-signing-query `SUF-CMA` experiment for memoized randomized-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaRandSufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (B : EddsaOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  eddsaRandForgeLoop true g a (sk : F) B q [] [] none

/-- Adaptive `q`-signing-query distinguishing experiment (deterministic-nonce side). -/
@[expose] public noncomputable def eddsaDetDistExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    (g : G) (q : ℕ) (B : EddsaDistOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let skSeed ← ProbOracleComp.sample ($ᵗ Seed)
  eddsaDetDistLoop g a (sk : F) skSeed B q none

/-- Adaptive `q`-signing-query distinguishing experiment (memoized randomized-nonce side). -/
@[expose] public noncomputable def eddsaRandDistExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M]
    (g : G) (q : ℕ) (B : EddsaDistOnline Salt Seed G M F State) :
    ProbOracleComp (fun _ : EddsaDomain Salt Seed G M => F) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  eddsaRandDistLoop g a (sk : F) B q [] none

/-- `(S, T)`-`AI-ROM` `EUF-CMA` game for deterministic-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaEufCmaGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaEufCmaExp g q) A

/-- `(S, T)`-`AI-ROM` `SUF-CMA` game for deterministic-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaSufCmaGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaSufCmaExp g q) A

/-- `(S, T)`-`AI-ROM` `EUF-CMA` game for memoized randomized-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaRandEufCmaGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaRandEufCmaExp g q) A

/-- `(S, T)`-`AI-ROM` `SUF-CMA` game for memoized randomized-nonce salted EdDSA. -/
@[expose] public noncomputable def eddsaRandSufCmaGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaRandSufCmaExp g q) A

/-- `(S, T)`-`AI-ROM` nonce-distinguishing game (deterministic-nonce side). -/
@[expose] public noncomputable def eddsaDetDistGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [Nonempty Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaDistAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaDetDistExp g q) A

/-- `(S, T)`-`AI-ROM` nonce-distinguishing game (memoized randomized-nonce side). -/
@[expose] public noncomputable def eddsaRandDistGame {Salt Seed G M F State : Type} {S : ℕ}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
    [Fintype Seed] [DecidableEq Seed]
    [Fintype G] [DecidableEq G] [Fintype M] [DecidableEq M] [DecidableEq F]
    (g : G) (q : ℕ) (A : EddsaDistAdversary Salt Seed G M F State S) : Game :=
  airomGame (eddsaRandDistExp g q) A

/-! ### Query Bounds -/

private theorem isQueryBounded_eddsaDetForgeLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G] [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {T : ℕ} (strong : Bool) (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    {B : EddsaOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List (M × EddsaSig G F)) (st : Option (State × EddsaSig G F)),
      (eddsaDetForgeLoop strong g a sk skSeed B rem log st).IsQueryBounded
        ((rem + 1) * T + 2 * rem + 1)
  | 0, _, _ => by
    unfold eddsaDetForgeLoop
    refine ((hB _).bind (m := 1) fun resp => ?_).mono (by omega)
    cases resp with
    | sign _ _ => exact .pure false 1
    | forge m sig =>
      exact (IsQueryBounded.query (Sum.inr (a, sig.R, sk • g, m))).bind fun _ => .pure _ 0
  | rem + 1, _, _ => by
    unfold eddsaDetForgeLoop
    have heq : T + (1 + (1 + ((rem + 1) * T + 2 * rem + 1))) =
        (rem + 1 + 1) * T + 2 * (rem + 1) + 1 := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m sig =>
      exact ((IsQueryBounded.query (Sum.inr (a, sig.R, sk • g, m))).bind fun _ => .pure _ 0).mono
        (by omega)
    | sign m st' =>
      exact (IsQueryBounded.query (Sum.inl (a, skSeed, m))).bind fun r =>
        (IsQueryBounded.query (Sum.inr (a, r • g, sk • g, m))).bind fun _ =>
          isQueryBounded_eddsaDetForgeLoop strong g a sk skSeed hB rem _ _

private theorem isQueryBounded_eddsaRandForgeLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {T : ℕ} (strong : Bool) (g : G) (a : Salt) (sk : F)
    {B : EddsaOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (log : List (M × EddsaSig G F))
      (st : Option (State × EddsaSig G F)),
      (eddsaRandForgeLoop strong g a sk B rem tbl log st).IsQueryBounded
        ((rem + 1) * T + rem + 1)
  | 0, _, _, _ => by
    unfold eddsaRandForgeLoop
    refine ((hB _).bind (m := 1) fun resp => ?_).mono (by omega)
    cases resp with
    | sign _ _ => exact .pure false 1
    | forge m sig =>
      exact (IsQueryBounded.query (Sum.inr (a, sig.R, sk • g, m))).bind fun _ => .pure _ 0
  | rem + 1, tbl, _, _ => by
    unfold eddsaRandForgeLoop
    have heq : T + (0 + (1 + ((rem + 1) * T + rem + 1))) =
        (rem + 1 + 1) * T + (rem + 1) + 1 := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | forge m sig =>
      exact ((IsQueryBounded.query (Sum.inr (a, sig.R, sk • g, m))).bind fun _ => .pure _ 0).mono
        (by omega)
    | sign m st' =>
      exact (IsQueryBounded.sample (lookupOrSampleNonce tbl m)).bind fun ⟨r, tbl'⟩ =>
        (IsQueryBounded.query (Sum.inr (a, r • g, sk • g, m))).bind fun _ =>
          isQueryBounded_eddsaRandForgeLoop strong g a sk hB rem tbl' _ _

private theorem isQueryBounded_eddsaDetDistLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Module F G]
    {T : ℕ} (g : G) (a : Salt) (sk : F) (skSeed : Seed)
    {B : EddsaDistOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (st : Option (State × EddsaSig G F)),
      (eddsaDetDistLoop g a sk skSeed B rem st).IsQueryBounded ((rem + 1) * T + 2 * rem)
  | 0, _ => by
    unfold eddsaDetDistLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem + 1, _ => by
    unfold eddsaDetDistLoop
    have heq : T + (1 + (1 + ((rem + 1) * T + 2 * rem))) =
        (rem + 1 + 1) * T + 2 * (rem + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | halt b => exact .pure b _
    | sign m st' =>
      exact (IsQueryBounded.query (Sum.inl (a, skSeed, m))).bind fun r =>
        (IsQueryBounded.query (Sum.inr (a, r • g, sk • g, m))).bind fun _ =>
          isQueryBounded_eddsaDetDistLoop g a sk skSeed hB rem _

private theorem isQueryBounded_eddsaRandDistLoop {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G] [DecidableEq M]
    {T : ℕ} (g : G) (a : Salt) (sk : F)
    {B : EddsaDistOnline Salt Seed G M F State} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (tbl : List (M × F)) (st : Option (State × EddsaSig G F)),
      (eddsaRandDistLoop g a sk B rem tbl st).IsQueryBounded ((rem + 1) * T + rem)
  | 0, _, _ => by
    unfold eddsaRandDistLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by omega)
    cases resp <;> exact .pure _ 0
  | rem + 1, tbl, _ => by
    unfold eddsaRandDistLoop
    have heq : T + (0 + (1 + ((rem + 1) * T + rem))) =
        (rem + 1 + 1) * T + (rem + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | halt b => exact .pure b _
    | sign m st' =>
      exact (IsQueryBounded.sample (lookupOrSampleNonce tbl m)).bind fun ⟨r, tbl'⟩ =>
        (IsQueryBounded.query (Sum.inr (a, r • g, sk • g, m))).bind fun _ =>
          isQueryBounded_eddsaRandDistLoop g a sk hB rem tbl' _

/-- Exact `(q + 1) * T + 2 * q + 1` query bound for `eddsaEufCmaExp`. -/
public theorem isQueryBounded_eddsaEufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {q T : ℕ} (g : G) {B : EddsaOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaEufCmaExp g q B).IsQueryBounded ((q + 1) * T + 2 * q + 1) := by
  unfold eddsaEufCmaExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Seed)).bind fun skSeed =>
        isQueryBounded_eddsaDetForgeLoop false g a (sk : F) skSeed hB q [] none

/-- Exact `(q + 1) * T + 2 * q + 1` query bound for `eddsaSufCmaExp`. -/
public theorem isQueryBounded_eddsaSufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {q T : ℕ} (g : G) {B : EddsaOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaSufCmaExp g q B).IsQueryBounded ((q + 1) * T + 2 * q + 1) := by
  unfold eddsaSufCmaExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Seed)).bind fun skSeed =>
        isQueryBounded_eddsaDetForgeLoop true g a (sk : F) skSeed hB q [] none

/-- Exact `(q + 1) * T + q + 1` query bound for `eddsaRandEufCmaExp`. -/
public theorem isQueryBounded_eddsaRandEufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {q T : ℕ} (g : G) {B : EddsaOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaRandEufCmaExp g q B).IsQueryBounded ((q + 1) * T + q + 1) := by
  unfold eddsaRandEufCmaExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      isQueryBounded_eddsaRandForgeLoop false g a (sk : F) hB q [] [] none

/-- Exact `(q + 1) * T + q + 1` query bound for `eddsaRandSufCmaExp`. -/
public theorem isQueryBounded_eddsaRandSufCmaExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [Module F G]
    [Fintype Salt] [Nonempty Salt]
    [DecidableEq G] [DecidableEq M] [DecidableEq F]
    {q T : ℕ} (g : G) {B : EddsaOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaRandSufCmaExp g q B).IsQueryBounded ((q + 1) * T + q + 1) := by
  unfold eddsaRandSufCmaExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      isQueryBounded_eddsaRandForgeLoop true g a (sk : F) hB q [] [] none

/-- Exact `(q + 1) * T + 2 * q` query bound for `eddsaDetDistExp`. -/
public theorem isQueryBounded_eddsaDetDistExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [Fintype Seed] [Nonempty Seed]
    {q T : ℕ} (g : G) {B : EddsaDistOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaDetDistExp g q B).IsQueryBounded ((q + 1) * T + 2 * q) := by
  unfold eddsaDetDistExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Seed)).bind fun skSeed =>
        isQueryBounded_eddsaDetDistLoop g a (sk : F) skSeed hB q none

/-- Exact `(q + 1) * T + q` query bound for `eddsaRandDistExp`. -/
public theorem isQueryBounded_eddsaRandDistExp {Salt Seed G M F State : Type}
    [AddCommGroup G] [Field F] [Fintype F] [DecidableEq F] [Module F G]
    [Fintype Salt] [Nonempty Salt] [DecidableEq M]
    {q T : ℕ} (g : G) {B : EddsaDistOnline Salt Seed G M F State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (eddsaRandDistExp g q B).IsQueryBounded ((q + 1) * T + q) := by
  unfold eddsaRandDistExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      isQueryBounded_eddsaRandDistLoop g a (sk : F) hB q [] none

end Cslib.Crypto.AIROM.SaltedEdDSA
