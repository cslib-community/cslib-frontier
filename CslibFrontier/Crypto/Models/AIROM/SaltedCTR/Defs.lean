/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Salted Random-Oracle Multi-Block CTR-Mode Encryption: Definitions

Definitions, decryption correctness, keystream evaluation helper, and query-budget bounds for
salted random-oracle multi-block counter-mode encryption over `BitString m`:
given a random oracle `H : Salt x K x Nonce x Fin L -> BitString m`, a public uniform salt
`a : Salt`, a secret uniform key `k : K`, a fresh uniform nonce `iv : Nonce`, and message blocks
`ms : Fin L -> BitString m`, block `i` is encrypted as `ms i + H (a, k, iv, i)` using XOR (`+`)
from `CslibFrontier.Foundations.Data.BitString.Basic`.

All experiments handle boundary parameters (`q = 0`, `L = 0`, `m = 0`) uniformly. The real loop
queries the `L` counter coordinates using `List.mapM ProbOracleComp.query`.

## Main definitions

* `Cslib.Crypto.AIROM.saltedCTREncrypt`, `Cslib.Crypto.AIROM.saltedCTRDecrypt`: encryption and
  matching decryption for `L` blocks of `m` bits.
* `Cslib.Crypto.AIROM.saltedCTRRealLoop`, `Cslib.Crypto.AIROM.saltedCTRRandLoop`: adaptive
  `q`-encryption-query loops for real CTR encryption and ideal uniform ciphertext blocks.
* `Cslib.Crypto.AIROM.saltedCTRRealExp`, `Cslib.Crypto.AIROM.saltedCTRRandExp`,
  `Cslib.Crypto.AIROM.saltedCTRLRExp`: IND$-CPA and left-vs-right IND-CPA experiments.
* `Cslib.Crypto.AIROM.saltedCTRRealGame`, `Cslib.Crypto.AIROM.saltedCTRRandGame`,
  `Cslib.Crypto.AIROM.saltedCTRLRGame`: their `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.saltedCTRDecrypt_encrypt`: exact decryption correctness.
* `Cslib.Crypto.AIROM.run_ctrPadQueries`, `Cslib.Crypto.AIROM.getD_map_finRange`: deterministic
  oracle evaluation of the `L` counter queries and block lookup.
* `Cslib.Crypto.AIROM.isQueryBounded_saltedCTRRealExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedCTRRandExp`,
  `Cslib.Crypto.AIROM.isQueryBounded_saltedCTRLRExp`: query-budget bounds.
-/

namespace Cslib.Crypto.AIROM

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Encryption, Decryption, and Correctness -/

/-- Salted random-oracle `L`-block CTR encryption: `(iv, fun i => ms i + H (a, k, iv, i))`. -/
@[expose] public def saltedCTREncrypt {Salt K Nonce : Type} {L m : ℕ}
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K) (iv : Nonce)
    (ms : Fin L → BitString m) : Nonce × (Fin L → BitString m) :=
  (iv, fun i => ms i + H (a, k, iv, i))

/-- Matching decryption for `saltedCTREncrypt`: `fun i => ct.2 i + H (a, k, ct.1, i)`. -/
@[expose] public def saltedCTRDecrypt {Salt K Nonce : Type} {L m : ℕ}
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K)
    (ct : Nonce × (Fin L → BitString m)) : Fin L → BitString m :=
  fun i => ct.2 i + H (a, k, ct.1, i)

/-- Exact decryption correctness for salted random-oracle multi-block CTR encryption. -/
@[simp] public theorem saltedCTRDecrypt_encrypt {Salt K Nonce : Type} {L m : ℕ}
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K) (iv : Nonce)
    (ms : Fin L → BitString m) :
    saltedCTRDecrypt H a k (saltedCTREncrypt H a k iv ms) = ms :=
  funext fun i => BitString.add_cancel_right (ms i) (H (a, k, iv, i))

/-! ### Counter Query Helpers -/

private theorem isQueryBounded_mapM_query {Q R : Type} :
    ∀ l : List Q,
      (l.mapM (ProbOracleComp.query (spec := fun _ : Q => R))).IsQueryBounded l.length
  | [] => .pure [] 0
  | q :: qs => by
    rw [List.mapM_cons]
    refine ((IsQueryBounded.query q).bind (m := qs.length) fun r =>
      (isQueryBounded_mapM_query qs).bind (m := 0) fun rs => .pure (r :: rs) 0).mono ?_
    simp only [List.length_cons]
    omega

private theorem run_mapM_query {Q R : Type} (H : Q → R) :
    ∀ l : List Q,
      ((l.mapM (ProbOracleComp.query (spec := fun _ : Q => R))).run fun x => pure (H x)) =
        pure (l.map H)
  | [] => by simp only [List.mapM_nil, List.map_nil, ProbOracleComp.run_pure]
  | q :: qs => by
    simp only [List.mapM_cons, List.map_cons, ProbOracleComp.run_bind, ProbOracleComp.run_query,
      pure_bind, run_mapM_query H qs, ProbOracleComp.run_pure]

/-- Running the `L` counter-mode oracle queries against a deterministic oracle `H` returns the
keystream block list `((List.finRange L).map fun i => H (a, k, iv, i))`. -/
public theorem run_ctrPadQueries {Salt K Nonce : Type} {L m : ℕ}
    (H : Salt × K × Nonce × Fin L → BitString m) (a : Salt) (k : K) (iv : Nonce) :
    ((((List.finRange L).map fun i => (a, k, iv, i)).mapM ProbOracleComp.query).run
      fun x => pure (H x)) = pure ((List.finRange L).map fun i => H (a, k, iv, i)) := by
  simpa only [List.map_map, Function.comp_def] using
    run_mapM_query H ((List.finRange L).map fun i => (a, k, iv, i))

/-- Indexing a mapped `List.finRange L` at `i : Fin L` with `getD` recovers `f i`. -/
public theorem getD_map_finRange {L m : ℕ} (f : Fin L → BitString m) (i : Fin L) :
    ((List.finRange L).map f).getD i.val 0 = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-! ### Multi-Query IND$-CPA and IND-CPA Experiments -/

section Defs

variable {Salt K Nonce Req State : Type} {L m : ℕ}

/-- Adaptive `r`-encryption-query real loop for salted `L`-block CTR mode over `BitString m`. -/
@[expose] public noncomputable def saltedCTRRealLoop [Fintype Nonce] [Nonempty Nonce]
    (sel : Req → Fin L → BitString m) (a : Salt) (k : K)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)) :
    ℕ → Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (req, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let iv ← ProbOracleComp.sample ($ᵗ Nonce)
        let pads ← ((List.finRange L).map fun i => (a, k, iv, i)).mapM ProbOracleComp.query
        let ct : Fin L → BitString m := fun i => sel req i + pads.getD i.val 0
        saltedCTRRealLoop sel a k B r' (some (st', (iv, ct)))

/-- Adaptive `r`-encryption-query ideal uniform-ciphertext-blocks loop. -/
@[expose] public noncomputable def saltedCTRRandLoop [Fintype Nonce] [Nonempty Nonce] (a : Salt)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)) :
    ℕ → Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool
  | r, st => do
    match ← B (a, st) with
    | Sum.inr b => return b
    | Sum.inl (_, st') =>
      match r with
      | 0 => return false
      | r' + 1 =>
        let iv ← ProbOracleComp.sample ($ᵗ Nonce)
        let ct ← ProbOracleComp.sample ($ᵗ (Fin L → BitString m))
        saltedCTRRandLoop a B r' (some (st', (iv, ct)))

variable [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K]
  [Fintype Nonce] [Nonempty Nonce]

/-- Multi-query real encryption experiment for IND$-CPA of salted `L`-block CTR mode. -/
@[expose] public noncomputable def saltedCTRRealExp (q : ℕ)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCTRRealLoop id a k B q none

omit [Fintype K] [Nonempty K] in
/-- Multi-query ideal uniform-ciphertext experiment for IND$-CPA of salted `L`-block CTR mode. -/
@[expose] public noncomputable def saltedCTRRandExp (q : ℕ)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  saltedCTRRandLoop a B q none

/-- Multi-query left-vs-right IND-CPA experiment (`false` left, `true` right). -/
@[expose] public noncomputable def saltedCTRLRExp (q : ℕ) (side : Bool)
    (B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool)) :
    ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  saltedCTRRealLoop (fun p => if side then p.2 else p.1) a k B q none

section Games

variable [DecidableEq Salt] [DecidableEq K] [DecidableEq Nonce]

/-- The `AI-ROM` real encryption game for IND$-CPA of salted `L`-block CTR mode. -/
@[expose] public noncomputable def saltedCTRRealGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool)) : Game :=
  airomGame (saltedCTRRealExp q) A

omit [Nonempty K] in
/-- The `AI-ROM` ideal uniform-ciphertext game for IND$-CPA of salted `L`-block CTR mode. -/
@[expose] public noncomputable def saltedCTRRandGame {S : ℕ} (q : ℕ)
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      (((Fin L → BitString m) × State) ⊕ Bool)) : Game :=
  airomGame (saltedCTRRandExp q) A

/-- The `AI-ROM` left-vs-right IND-CPA game (`false` left, `true` right). -/
@[expose] public noncomputable def saltedCTRLRGame {S : ℕ} (q : ℕ) (side : Bool)
    (A : AIROMAdversary (Salt × K × Nonce × Fin L) (BitString m) S
      (Salt × Option (State × Nonce × (Fin L → BitString m)))
      ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool)) : Game :=
  airomGame (saltedCTRLRExp q side) A

end Games

omit [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] in
private theorem isQueryBounded_realLoop {T : ℕ}
    (sel : Req → Fin L → BitString m) (a : Salt) (k : K)
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      (saltedCTRRealLoop sel a k B r st).IsQueryBounded ((r + 1) * T + r * L)
  | 0, st => by
    unfold saltedCTRRealLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold saltedCTRRealLoop
    have hstep : T + (L + ((r' + 1) * T + r' * L)) ≤ (r' + 1 + 1) * T + (r' + 1) * L := by
      have : (r' + 1 + 1) * T = T + (r' + 1) * T := by rw [Nat.add_comm (r' + 1) 1, Nat.add_mul,
        Nat.one_mul]
      have : (r' + 1) * L = L + r' * L := by rw [Nat.add_comm r' 1, Nat.add_mul, Nat.one_mul]
      omega
    refine ((hB (a, st)).bind (m := L + ((r' + 1) * T + r' * L)) fun resp => ?_).mono hstep
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      refine ((IsQueryBounded.sample ($ᵗ Nonce)).bind (m := L + ((r' + 1) * T + r' * L))
        fun iv => ?_).mono (by simp only [zero_add, le_rfl])
      refine ((isQueryBounded_mapM_query (R := BitString m)
        ((List.finRange L).map fun i => (a, k, iv, i))).bind (m := (r' + 1) * T + r' * L)
        fun pads => isQueryBounded_realLoop sel a k hB r'
          (some (p.2, (iv, fun i => sel p.1 i + pads.getD i.val 0)))).mono ?_
      simp only [List.length_map, List.length_finRange, le_rfl]

omit [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] in
private theorem isQueryBounded_randLoop {T : ℕ} (a : Salt)
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m) ((Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (st : Option (State × Nonce × (Fin L → BitString m))),
      (saltedCTRRandLoop a B r st).IsQueryBounded ((r + 1) * T)
  | 0, st => by
    unfold saltedCTRRandLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, st => by
    unfold saltedCTRRandLoop
    have hstep : T + (r' + 1) * T ≤ (r' + 1 + 1) * T := by
      have : (r' + 1 + 1) * T = T + (r' + 1) * T := by
        rw [Nat.add_comm (r' + 1) 1, Nat.add_mul, Nat.one_mul]
      omega
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono hstep
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      refine ((IsQueryBounded.sample ($ᵗ Nonce)).bind (m := (r' + 1) * T) fun iv =>
        ((IsQueryBounded.sample ($ᵗ (Fin L → BitString m))).bind (m := (r' + 1) * T) fun ct =>
          isQueryBounded_randLoop a hB r' (some (p.2, (iv, ct)))).mono
          (by simp only [zero_add, le_rfl])).mono (by simp only [zero_add, le_rfl])

/-- `saltedCTRRealExp q` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries. -/
public theorem isQueryBounded_saltedCTRRealExp {q T : ℕ}
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCTRRealExp q B).IsQueryBounded ((q + 1) * T + q * L) := by
  simpa [saltedCTRRealExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k => isQueryBounded_realLoop id a k hB q none

omit [Fintype K] [Nonempty K] in
/-- `saltedCTRRandExp q` lifts a per-round `T`-query adversary to `(q + 1) * T` queries. -/
public theorem isQueryBounded_saltedCTRRandExp {q T : ℕ}
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        (((Fin L → BitString m) × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCTRRandExp q B).IsQueryBounded ((q + 1) * T) := by
  simpa [saltedCTRRandExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_randLoop a hB q none

/-- `saltedCTRLRExp q side` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries.
-/
public theorem isQueryBounded_saltedCTRLRExp {q T : ℕ} (side : Bool)
    {B : Salt × Option (State × Nonce × (Fin L → BitString m)) →
      ProbOracleComp (fun _ : Salt × K × Nonce × Fin L => BitString m)
        ((((Fin L → BitString m) × (Fin L → BitString m)) × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedCTRLRExp q side B).IsQueryBounded ((q + 1) * T + q * L) := by
  simpa [saltedCTRLRExp] using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_realLoop (fun p => if side then p.2 else p.1) a k hB q none

end Defs

end Cslib.Crypto.AIROM
