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
# Salted Random-Oracle Sector-Tweakable XTS Encryption: Definitions

This module defines a domain-separated, salted random-oracle sector-tweakable XTS-style encryption
mode on `L`-block sectors `XTSSector L m := Fin L -> BitString m`. Given a public uniform salt
`a : Salt`, secret uniform key `k : K`, and adversary-chosen distinct sector tweak `tw : Tweak`,
encryption XORs each block coordinatewise with the domain-separated mask `H (a, k, tw, i)`:

`encrypt H a k tw ms i := ms i + H (a, k, tw, i)`.

Because each sector uses a distinct tweak `tw` enforced by `used : Finset Tweak` (duplicate tweaks
are rejected with `none` without querying the oracle), there is no nonce-collision term in the
resulting `IND$-CPA` and left-vs-right `IND-CPA` bounds.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedXTS.XTSSector`, `Cslib.Crypto.AIROM.SaltedXTS.XTSDomain`,
  `Cslib.Crypto.AIROM.SaltedXTS.XTSStateReply`, `Cslib.Crypto.AIROM.SaltedXTS.XTSOnline`,
  `Cslib.Crypto.AIROM.SaltedXTS.XTSAdversary`, `Cslib.Crypto.AIROM.SaltedXTS.XTSLROnline`,
  `Cslib.Crypto.AIROM.SaltedXTS.XTSLRAdversary`: sector, domain, and adversary types.
* `Cslib.Crypto.AIROM.SaltedXTS.encrypt`, `Cslib.Crypto.AIROM.SaltedXTS.decrypt`,
  `Cslib.Crypto.AIROM.SaltedXTS.querySectorM`: pure encryption/decryption and `L`-query mask
  evaluation.
* `Cslib.Crypto.AIROM.SaltedXTS.realLoop`, `Cslib.Crypto.AIROM.SaltedXTS.randLoop`,
  `Cslib.Crypto.AIROM.SaltedXTS.realExp`, `Cslib.Crypto.AIROM.SaltedXTS.randExp`,
  `Cslib.Crypto.AIROM.SaltedXTS.lrExp`, `Cslib.Crypto.AIROM.SaltedXTS.realGame`,
  `Cslib.Crypto.AIROM.SaltedXTS.randGame`, `Cslib.Crypto.AIROM.SaltedXTS.lrGame`:
  adaptive distinct-tweak `q`-sector `IND$-CPA` and left-vs-right `IND-CPA` experiments and games.

## Main results

* `Cslib.Crypto.AIROM.SaltedXTS.decrypt_encrypt`: exact sector decryption correctness.
* `Cslib.Crypto.AIROM.SaltedXTS.isQueryBounded_querySectorM`,
  `Cslib.Crypto.AIROM.SaltedXTS.run_querySectorM`: query bound and semantics of `querySectorM`.
* `Cslib.Crypto.AIROM.SaltedXTS.isQueryBounded_realExp`,
  `Cslib.Crypto.AIROM.SaltedXTS.isQueryBounded_randExp`,
  `Cslib.Crypto.AIROM.SaltedXTS.isQueryBounded_lrExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedXTS

open Cslib.ProbOracleComp
open scoped Probability

/-! ### Types and Pure Scheme -/

/-- An `L`-block sector of `m`-bit strings. -/
public abbrev XTSSector (L m : ℕ) : Type := Fin L → BitString m

/-- Domain of the salted sector-tweakable random oracle `H (a, k, tw, i)`. -/
public abbrev XTSDomain (Salt K Tweak : Type) (L : ℕ) : Type :=
  Salt × K × Tweak × Fin L

/-- Adversary input: public salt paired with optional saved state and previous oracle reply
(`none` indicates a rejected duplicate tweak). -/
public abbrev XTSStateReply (Salt State : Type) (L m : ℕ) : Type :=
  Salt × Option (State × Option (XTSSector L m))

/-- Online adversary callback for adaptive `IND$-CPA` sector encryption queries. -/
public abbrev XTSOnline (Salt K Tweak State : Type) (L m : ℕ) : Type :=
  XTSStateReply Salt State L m →
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
      ((Tweak × XTSSector L m × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive `IND$-CPA` sector encryption. -/
public abbrev XTSAdversary (Salt K Tweak State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (XTSDomain Salt K Tweak L) (BitString m) S
    (XTSStateReply Salt State L m) ((Tweak × XTSSector L m × State) ⊕ Bool)

/-- Online adversary callback for adaptive left-vs-right `IND-CPA` sector encryption queries. -/
public abbrev XTSLROnline (Salt K Tweak State : Type) (L m : ℕ) : Type :=
  XTSStateReply Salt State L m →
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
      ((Tweak × (XTSSector L m × XTSSector L m) × State) ⊕ Bool)

/-- `(S, T)`-`AI-ROM` adversary type for adaptive left-vs-right `IND-CPA` sector encryption. -/
public abbrev XTSLRAdversary (Salt K Tweak State : Type) (L m S : ℕ) : Type :=
  AIROMAdversary (XTSDomain Salt K Tweak L) (BitString m) S
    (XTSStateReply Salt State L m) ((Tweak × (XTSSector L m × XTSSector L m) × State) ⊕ Bool)

/-- Encrypt an `L`-block sector `ms` under salt `a`, key `k`, and tweak `tw`. -/
@[expose] public def encrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : XTSDomain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (ms : XTSSector L m) : XTSSector L m :=
  fun i => ms i + H (a, k, tw, i)

/-- Decrypt an `L`-block ciphertext sector `cs` under salt `a`, key `k`, and tweak `tw`. -/
@[expose] public def decrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : XTSDomain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (cs : XTSSector L m) : XTSSector L m :=
  fun i => cs i + H (a, k, tw, i)

/-- Exact decryption correctness for every salt, key, tweak, sector, and block count `L`. -/
@[simp] public theorem decrypt_encrypt {Salt K Tweak : Type} {L m : ℕ}
    (H : XTSDomain Salt K Tweak L → BitString m)
    (a : Salt) (k : K) (tw : Tweak) (ms : XTSSector L m) :
    decrypt H a k tw (encrypt H a k tw ms) = ms :=
  funext fun i => BitString.add_cancel_right (ms i) (H (a, k, tw, i))

/-! ### Oracle Evaluation of a Sector Mask -/

/-- Helper building the first `l` blocks (`l <= L`) of sector tweak `tw`. -/
@[expose] public noncomputable def querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    (l : ℕ) → l ≤ L →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        (Fin l → BitString m)
  | 0, _ => pure Fin.elim0
  | l' + 1, hl => do
    let pref ← querySectorAux a k tw l' (Nat.le_of_succ_le hl)
    let blk ← ProbOracleComp.query (a, k, tw, ⟨l', hl⟩)
    pure (Fin.snoc pref blk)

private theorem isQueryBounded_querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    ∀ (l : ℕ) (hl : l ≤ L), (querySectorAux (m := m) a k tw l hl).IsQueryBounded l
  | 0, _ => .pure _ 0
  | l' + 1, hl => by
    unfold querySectorAux
    refine ((isQueryBounded_querySectorAux a k tw l' (Nat.le_of_succ_le hl)).bind
      (m := 1) fun _ => (IsQueryBounded.query (a, k, tw, ⟨l', hl⟩)).bind fun _ =>
        .pure _ 0).mono (le_rfl)

private theorem run_querySectorAux {Salt K Tweak : Type} {L m : ℕ}
    (H : XTSDomain Salt K Tweak L → BitString m) (a : Salt) (k : K) (tw : Tweak) :
    ∀ (l : ℕ) (hl : l ≤ L),
      (querySectorAux (m := m) a k tw l hl).run (fun x => pure (H x)) =
        pure (fun i : Fin l => H (a, k, tw, ⟨i.val, lt_of_lt_of_le i.isLt hl⟩))
  | 0, _ => by
    unfold querySectorAux
    rw [run_pure]
    congr 1
    funext i
    exact Fin.elim0 i
  | l' + 1, hl => by
    unfold querySectorAux
    rw [run_bind, run_querySectorAux H a k tw l' (Nat.le_of_succ_le hl), pure_bind,
      run_bind, run_query, pure_bind, run_pure]
    congr 1
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.snoc_last, Fin.val_last]
    · intro j
      simp only [Fin.snoc_castSucc, Fin.val_castSucc]

/-- Oracle computation querying the full `L`-block mask `fun i => H (a, k, tw, i)`. -/
@[expose] public noncomputable def querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) (XTSSector L m) :=
  querySectorAux a k tw L le_rfl

/-- `querySectorM` makes at most `L` random-oracle queries. -/
public theorem isQueryBounded_querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (a : Salt) (k : K) (tw : Tweak) :
    (querySectorM (L := L) (m := m) a k tw).IsQueryBounded L :=
  isQueryBounded_querySectorAux a k tw L le_rfl

/-- Running `querySectorM` against `H` returns `fun i => H (a, k, tw, i)`. -/
@[simp] public theorem run_querySectorM {Salt K Tweak : Type} {L m : ℕ}
    (H : XTSDomain Salt K Tweak L → BitString m) (a : Salt) (k : K) (tw : Tweak) :
    (querySectorM (L := L) (m := m) a k tw).run (fun x => pure (H x)) =
      pure (fun i : Fin L => H (a, k, tw, i)) :=
  run_querySectorAux H a k tw L le_rfl

/-! ### Adaptive Distinct-Tweak Experiments and `AI-ROM` Games -/

section Loops

variable {Salt K Tweak Req State : Type} {L m : ℕ} [DecidableEq Tweak]

/-- Adaptive `r`-query real sector-encryption loop enforcing distinct tweaks via `used`. -/
@[expose] public noncomputable def realLoop (sel : Req → XTSSector L m) (a : Salt) (k : K)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, req, st') =>
      if tw ∈ used then
        realLoop sel a k B r' used (some (st', none))
      else do
        let pad ← querySectorM a k tw
        realLoop sel a k B r' (insert tw used) (some (st', some (fun i => sel req i + pad i)))

/-- Adaptive `r`-query ideal uniform-sector loop matching `realLoop`'s duplicate-tweak policy. -/
@[expose] public noncomputable def randLoop (a : Salt)
    (B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)) :
    ℕ → Finset Tweak → Option (State × Option (XTSSector L m)) →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool
  | 0, _, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl _ => pure false
  | r' + 1, used, st => do
    match ← B (a, st) with
    | .inr b => pure b
    | .inl (tw, _, st') =>
      if tw ∈ used then
        randLoop a B r' used (some (st', none))
      else do
        let cs ← ProbOracleComp.sample ($ᵗ XTSSector L m)
        randLoop a B r' (insert tw used) (some (st', some cs))

private theorem isQueryBounded_realLoop {T : ℕ} (sel : Req → XTSSector L m) (a : Salt) (k : K)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (realLoop sel a k B r used st).IsQueryBounded ((r + 1) * T + r * L)
  | 0, _, st => by
    unfold realLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, used, st => by
    unfold realLoop
    have hsum : T + (L + ((r' + 1) * T + r' * L)) = (r' + 2) * T + (r' + 1) * L := by ring
    refine ((hB (a, st)).bind (m := L + ((r' + 1) * T + r' * L)) fun resp => ?_).mono hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, req, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_realLoop sel a k hB r' used _).mono (Nat.le_add_left _ L)
      · simp only [hmem, ↓reduceIte]
        exact (isQueryBounded_querySectorM a k tw).bind fun pad =>
          isQueryBounded_realLoop sel a k hB r' (insert tw used) _

private theorem isQueryBounded_randLoop {T : ℕ} (a : Salt)
    {B : XTSStateReply Salt State L m →
      ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m)
        ((Tweak × Req × State) ⊕ Bool)}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (r : ℕ) (used : Finset Tweak) (st : Option (State × Option (XTSSector L m))),
      (randLoop a B r used st).IsQueryBounded ((r + 1) * T)
  | 0, _, st => by
    unfold randLoop
    exact ((hB (a, st)).bind (m := 0) fun resp => by cases resp <;> exact .pure _ 0).mono (by simp)
  | r' + 1, used, st => by
    unfold randLoop
    have hsum : T + (r' + 1) * T = (r' + 2) * T := by ring
    refine ((hB (a, st)).bind (m := (r' + 1) * T) fun resp => ?_).mono hsum.le
    cases resp with
    | inr b => exact .pure b _
    | inl p =>
      rcases p with ⟨tw, _, st'⟩
      by_cases hmem : tw ∈ used
      · simp only [hmem, ↓reduceIte]
        exact isQueryBounded_randLoop a hB r' used _
      · simp only [hmem, ↓reduceIte]
        refine ((IsQueryBounded.sample ($ᵗ XTSSector L m)).bind (m := (r' + 1) * T) fun _ =>
          isQueryBounded_randLoop a hB r' (insert tw used) _).mono (le_of_eq (zero_add _))

end Loops

section Experiments

variable {Salt K Tweak State : Type} {L m : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype K] [Nonempty K] [DecidableEq Tweak]

/-- Multi-query real `IND$-CPA` experiment for salted sector-tweakable XTS encryption. -/
@[expose] public noncomputable def realExp (q : ℕ)
    (B : XTSOnline Salt K Tweak State L m) :
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  realLoop id a k B q ∅ none

omit [Fintype K] [Nonempty K] in
/-- Multi-query ideal random-sector `IND$-CPA` experiment for salted sector-tweakable XTS. -/
@[expose] public noncomputable def randExp (q : ℕ)
    (B : XTSOnline Salt K Tweak State L m) :
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  randLoop a B q ∅ none

/-- Multi-query left-vs-right `IND-CPA` experiment (`false` left, `true` right). -/
@[expose] public noncomputable def lrExp (q : ℕ) (side : Bool)
    (B : XTSLROnline Salt K Tweak State L m) :
    ProbOracleComp (fun _ : XTSDomain Salt K Tweak L => BitString m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let k ← ProbOracleComp.sample ($ᵗ K)
  realLoop (fun p => if side then p.2 else p.1) a k B q ∅ none

/-- `realExp q` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries. -/
public theorem isQueryBounded_realExp {q T : ℕ}
    {B : XTSOnline Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (realExp q B).IsQueryBounded ((q + 1) * T + q * L) := by
  unfold realExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    ((IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_realLoop id a k hB q ∅ none).mono (le_of_eq (zero_add _))).mono
    (le_of_eq (zero_add _))

omit [Fintype K] [Nonempty K] in
/-- `randExp q` lifts a per-round `T`-query adversary to `(q + 1) * T` queries. -/
public theorem isQueryBounded_randExp {q T : ℕ}
    {B : XTSOnline Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (randExp q B).IsQueryBounded ((q + 1) * T) := by
  unfold randExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    isQueryBounded_randLoop a hB q ∅ none).mono (le_of_eq (zero_add _))

/-- `lrExp q side` lifts a per-round `T`-query adversary to `(q + 1) * T + q * L` queries. -/
public theorem isQueryBounded_lrExp {q T : ℕ} (side : Bool)
    {B : XTSLROnline Salt K Tweak State L m} (hB : ∀ c, (B c).IsQueryBounded T) :
    (lrExp q side B).IsQueryBounded ((q + 1) * T + q * L) := by
  unfold lrExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    ((IsQueryBounded.sample ($ᵗ K)).bind fun k =>
      isQueryBounded_realLoop (fun p => if side then p.2 else p.1) a k hB q ∅ none).mono
      (le_of_eq (zero_add _))).mono
    (le_of_eq (zero_add _))

section Games

variable [DecidableEq Salt] [DecidableEq K] [Fintype Tweak]

/-- The `AI-ROM` real `IND$-CPA` game for salted sector-tweakable XTS encryption. -/
@[expose] public noncomputable def realGame {S : ℕ} (q : ℕ)
    (A : XTSAdversary Salt K Tweak State L m S) : Game :=
  airomGame (realExp q) A

omit [Nonempty K] in
/-- The `AI-ROM` ideal `IND$-CPA` game for salted sector-tweakable XTS encryption. -/
@[expose] public noncomputable def randGame {S : ℕ} (q : ℕ)
    (A : XTSAdversary Salt K Tweak State L m S) : Game :=
  airomGame (randExp q) A

/-- The `AI-ROM` left-vs-right `IND-CPA` game (`false` left, `true` right). -/
@[expose] public noncomputable def lrGame {S : ℕ} (q : ℕ) (side : Bool)
    (A : XTSLRAdversary Salt K Tweak State L m S) : Game :=
  airomGame (lrExp q side) A

end Games

end Experiments

end Cslib.Crypto.AIROM.SaltedXTS
