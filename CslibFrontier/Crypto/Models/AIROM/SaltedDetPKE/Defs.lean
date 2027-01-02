/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Probability.MinEntropy

/-!
# Salted Random-Oracle Deterministic PKE (Encrypt-with-Hash): Definitions

Defines the salted Bellare-Boldyreva-O'Neill Encrypt-with-Hash (`EwH`) construction over an
abstract derandomized public-key encryption scheme `BasePKE` (`gen`, `enc pk m r`, `dec sk ct`)
and an explicit public salt `a : Salt`:

```
saltedEwHEnc E H a pk m := E.enc pk m (H (a, pk, m))
saltedEwHDec E sk ct    := E.dec sk ct
```

Covers exact decryption correctness (`saltedEwHDec_enc`), determinism / local oracle consistency
(`saltedEwHEnc_eq_of_oracle_eq`), ciphertext injectivity / equality leakage under correctness
(`saltedEwHEnc_injective_msg`, `saltedEwHEnc_eq_iff`), marginal min-entropy / max-probability
predicates linked to `Cslib.Probability.PMF.minEntropy`, multi-message (`q`-tuple) and
single-message (`PRIV1-CDA`) `AI-ROM` games, query-count bounds, and the underlying randomized PKE
left-vs-right `IND-CPA` games (`basePkeMultiIndCpaGame`, `basePkeIndCpaGame`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedDetPKE.EwHDomain`: random-oracle domain `Salt x PK x M`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.BasePKE`, `BasePKE.Correct`: abstract randomized PKE with
  explicit randomness input `R` and exact decryption correctness.
* `Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHEnc`, `saltedEwHDec`: salted `EwH` encryption and
  decryption.
* `Cslib.Crypto.AIROM.SaltedDetPKE.HasMaxMarginalProb`: upper bound `mu` on every coordinate
  marginal probability of a `q`-tuple message distribution.
* `Cslib.Crypto.AIROM.SaltedDetPKE.SaltedEwHChallenge`, `SaltedEwHOnline`, `SaltedEwHAdversary`
  (and `1`-message variants): online and `AI-ROM` adversary interfaces using named fields.
* `Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHPrivExp`, `saltedEwHRandExp`,
  `saltedEwHPrivGame`, `saltedEwHRandGame` (and `1`-message variants): real `EwH` and idealized
  randomized-PKE experiments and `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedDetPKE.IndCpaChallenge`, `BasePkeMultiIndCpaAdv`,
  `basePkeMultiIndCpaGame`, `BasePkeIndCpaAdv`, `basePkeIndCpaGame`: underlying randomized PKE
  left-vs-right `IND-CPA` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHDec_enc`: exact decryption correctness.
* `Cslib.Crypto.AIROM.SaltedDetPKE.saltedEwHEnc_eq_of_oracle_eq`,
  `saltedEwHEnc_injective_msg`, `saltedEwHEnc_eq_iff`: determinism and ciphertext-consistency.
* `Cslib.Crypto.AIROM.SaltedDetPKE.hasMaxMarginalProb_of_minEntropy`: link from
  `Cslib.Probability.PMF.minEntropy` to `HasMaxMarginalProb`.
* `Cslib.Crypto.AIROM.SaltedDetPKE.isQueryBounded_saltedEwHPrivExp`,
  `isQueryBounded_saltedEwHRandExp`, `isQueryBounded_saltedEwHPriv1Exp`,
  `isQueryBounded_saltedEwHRand1Exp`: experiment query-count bounds.

## References

* M. Bellare, A. Boldyreva, A. O'Neill, *Deterministic and Efficiently Searchable Encryption*
  (Encrypt-with-Hash construction; locator not verified).
-/

namespace Cslib.Crypto.AIROM.SaltedDetPKE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Base Randomized PKE and Salted `EwH` Construction -/

/-- Random-oracle domain `Salt x PK x M` for salted Encrypt-with-Hash `H(a, pk, m)`. -/
public abbrev EwHDomain (Salt PK M : Type) : Type := Salt × PK × M

/-- Abstract randomized public-key encryption scheme with explicit randomness input `R`,
encryption `enc pk m r`, and partial decryption `dec sk ct` (`none` rejects). -/
public structure BasePKE (PK SK M R C : Type) where
  /-- Key generation sampling a `(pk, sk)` key pair. -/
  gen : ProbComp (PK × SK)
  /-- Deterministic encryption given public key, message, and explicit randomness `r : R`. -/
  enc : PK → M → R → C
  /-- Deterministic decryption given secret key and ciphertext (`none` rejects). -/
  dec : SK → C → Option M

/-- Exact decryption correctness for every key pair in the support of `E.gen`, every message `m`,
and every randomness value `r`. -/
@[expose] public def BasePKE.Correct {PK SK M R C : Type} (E : BasePKE PK SK M R C) : Prop :=
  ∀ keys ∈ (ProbComp.eval E.gen).support, ∀ m r, E.dec keys.2 (E.enc keys.1 m r) = some m

/-- Salted Encrypt-with-Hash deterministic encryption:
`saltedEwHEnc E H a pk m = E.enc pk m (H (a, pk, m))`. -/
@[expose] public def saltedEwHEnc {Salt PK SK M R C : Type}
    (E : BasePKE PK SK M R C) (H : EwHDomain Salt PK M → R)
    (a : Salt) (pk : PK) (m : M) : C :=
  E.enc pk m (H (a, pk, m))

/-- Decryption for salted Encrypt-with-Hash delegates directly to `E.dec`. -/
@[expose] public def saltedEwHDec {PK SK M R C : Type}
    (E : BasePKE PK SK M R C) (sk : SK) (ct : C) : Option M :=
  E.dec sk ct

/-- **Exact decryption correctness** of salted `EwH` from correctness of the base PKE. -/
@[simp] public theorem saltedEwHDec_enc {Salt PK SK M R C : Type}
    (E : BasePKE PK SK M R C) (hcorr : E.Correct) (H : EwHDomain Salt PK M → R)
    (a : Salt) {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval E.gen).support) (m : M) :
    saltedEwHDec E sk (saltedEwHEnc E H a pk m) = some m :=
  hcorr (pk, sk) hkeys m (H (a, pk, m))

/-- **Local determinism / consistency**: equal oracle outputs at `(a, pk, m)` produce identical
ciphertexts. -/
public theorem saltedEwHEnc_eq_of_oracle_eq {Salt PK SK M R C : Type}
    (E : BasePKE PK SK M R C) {H₁ H₂ : EwHDomain Salt PK M → R}
    (a : Salt) (pk : PK) (m : M) (hH : H₁ (a, pk, m) = H₂ (a, pk, m)) :
    saltedEwHEnc E H₁ a pk m = saltedEwHEnc E H₂ a pk m := by
  simp [saltedEwHEnc, hH]

/-- Under base PKE correctness, salted `EwH` encryption is injective in the message for every
valid public key, salt, and oracle. -/
public theorem saltedEwHEnc_injective_msg {Salt PK SK M R C : Type}
    (E : BasePKE PK SK M R C) (hcorr : E.Correct) (H : EwHDomain Salt PK M → R)
    (a : Salt) {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval E.gen).support) :
    Function.Injective (saltedEwHEnc E H a pk) := by
  intro m₁ m₂ hct
  have h := congrArg (saltedEwHDec E sk) hct
  rw [saltedEwHDec_enc E hcorr H a hkeys m₁, saltedEwHDec_enc E hcorr H a hkeys m₂] at h
  exact Option.some.inj h

/-- Under base PKE correctness, two salted `EwH` ciphertexts under the same `(H, a, pk)` are equal
if and only if their underlying plaintexts are equal. -/
public theorem saltedEwHEnc_eq_iff {Salt PK SK M R C : Type}
    (E : BasePKE PK SK M R C) (hcorr : E.Correct) (H : EwHDomain Salt PK M → R)
    (a : Salt) {pk : PK} {sk : SK} (hkeys : (pk, sk) ∈ (ProbComp.eval E.gen).support)
    (m₁ m₂ : M) :
    saltedEwHEnc E H a pk m₁ = saltedEwHEnc E H a pk m₂ ↔ m₁ = m₂ :=
  (saltedEwHEnc_injective_msg E hcorr H a hkeys).eq_iff

/-! ### High-Min-Entropy Message Distributions -/

/-- Support distinctness for a `q`-tuple message sampler: every supported tuple is injective. -/
@[expose] public def IsDistinctTupleSampler {M : Type} {q : ℕ}
    (msgSamp : ProbComp (Fin q → M)) : Prop :=
  ∀ ms ∈ (ProbComp.eval msgSamp).support, Function.Injective ms

/-- Every coordinate marginal of `msgSamp` places probability at most `mu` on each message. -/
@[expose] public def HasMaxMarginalProb {M : Type} {q : ℕ}
    (msgSamp : ProbComp (Fin q → M)) (mu : ℝ) : Prop :=
  ∀ (i : Fin q) (m : M), (((ProbComp.eval msgSamp).map (fun ms => ms i)) m).toReal ≤ mu

/-- A lower bound on `Cslib.Probability.PMF.minEntropy` of every coordinate marginal yields
`HasMaxMarginalProb` with `mu = 2 ^ (-k)`. -/
public theorem hasMaxMarginalProb_of_minEntropy {M : Type} {q : ℕ}
    (msgSamp : ProbComp (Fin q → M)) {k : ℝ}
    (hmin : ∀ i : Fin q, k ≤ PMF.minEntropy ((ProbComp.eval msgSamp).map (fun ms => ms i))) :
    HasMaxMarginalProb msgSamp ((2 : ℝ) ^ (-k)) :=
  fun i m => (PMF.le_minEntropy_iff _).mp (hmin i) m

/-- A single-message min-entropy lower bound yields `HasMaxMarginalProb` for the lifted `1`-tuple
sampler. -/
public theorem hasMaxMarginalProb_of_maxProb {M : Type} (samp : ProbComp M) {mu : ℝ}
    (hmax : ∀ m : M, (ProbComp.eval samp m).toReal ≤ mu) :
    HasMaxMarginalProb (do let m ← samp; pure fun _ : Fin 1 => m) mu := by
  intro i m
  have hmap : (ProbComp.eval (do let m ← samp; pure fun _ : Fin 1 => m)).map (fun ms => ms i) =
      ProbComp.eval samp := by
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
    exact PMF.bind_pure _
  rw [hmap]
  exact hmax m

/-- Every `1`-tuple message sampler is automatically distinct on its support. -/
public theorem isDistinctTupleSampler_fin_one {M : Type} (msgSamp : ProbComp (Fin 1 → M)) :
    IsDistinctTupleSampler msgSamp :=
  fun _ _ i j _ => Subsingleton.elim i j

/-! ### Adversary Interfaces, `EwH` Experiments, and `AI-ROM` Games -/

/-- Challenge handed to the online adversary in the `q`-message salted `EwH` `PRIV-CDA` game. -/
public structure SaltedEwHChallenge (Salt PK C : Type) (q : ℕ) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public key. -/
  pk : PK
  /-- Challenge ciphertext vector. -/
  cts : Fin q → C

/-- Challenge handed to the online adversary in the single-message salted `EwH` `PRIV1-CDA` game. -/
public structure SaltedEwH1Challenge (Salt PK C : Type) where
  /-- Public per-key salt. -/
  salt : Salt
  /-- Public key. -/
  pk : PK
  /-- Single challenge ciphertext. -/
  ct : C

/-- Online adversary callback for `q`-message salted `EwH` `PRIV-CDA`. -/
public abbrev SaltedEwHOnline (Salt PK M R C : Type) (q : ℕ) : Type :=
  SaltedEwHChallenge Salt PK C q → ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool

/-- `(S, T)`-`AI-ROM` adversary for `q`-message salted `EwH` `PRIV-CDA`. -/
public abbrev SaltedEwHAdversary (Salt PK M R C : Type) (q S : ℕ) : Type :=
  AIROMAdversary (EwHDomain Salt PK M) R S (SaltedEwHChallenge Salt PK C q) Bool

/-- Online adversary callback for single-message salted `EwH` `PRIV1-CDA`. -/
public abbrev SaltedEwH1Online (Salt PK M R C : Type) : Type :=
  SaltedEwH1Challenge Salt PK C → ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool

/-- `(S, T)`-`AI-ROM` adversary for single-message salted `EwH` `PRIV1-CDA`. -/
public abbrev SaltedEwH1Adversary (Salt PK M R C : Type) (S : ℕ) : Type :=
  AIROMAdversary (EwHDomain Salt PK M) R S (SaltedEwH1Challenge Salt PK C) Bool

/-- Lift a single-message sampler to a `1`-tuple sampler. -/
@[expose] public def lift1Msg {M : Type} (samp : ProbComp M) : ProbComp (Fin 1 → M) := do
  let m ← samp
  pure fun _ => m

/-- Lift a single-message online callback to a `1`-message multi-message callback. -/
@[expose] public def lift1Online {Salt PK M R C : Type}
    (B : SaltedEwH1Online Salt PK M R C) : SaltedEwHOnline Salt PK M R C 1 :=
  fun ch => B ⟨ch.salt, ch.pk, ch.cts 0⟩

/-- Lift a single-message `AI-ROM` adversary to a `1`-message multi-message adversary. -/
@[expose] public def lift1Adv {Salt PK M R C : Type} {S : ℕ}
    (A : SaltedEwH1Adversary Salt PK M R C S) : SaltedEwHAdversary Salt PK M R C 1 S where
  preprocess := A.preprocess
  online σ := lift1Online (A.online σ)

/-- Lifting preserves online query bounds. -/
public theorem isQueryBounded_lift1Adv {Salt PK M R C : Type} {S T : ℕ}
    {A : SaltedEwH1Adversary Salt PK M R C S} (hA : A.IsQueryBounded T) :
    (lift1Adv A).IsQueryBounded T :=
  AIROMAdversary.isQueryBounded_of_forall fun σ ch => hA.online_bounded σ ⟨ch.salt, ch.pk, ch.cts 0⟩

/-- Sequentially query a vector of `q` points in the oracle. -/
@[expose] public noncomputable def queryVec {D R : Type} :
    ∀ {q : ℕ}, (Fin q → D) → ProbOracleComp (fun _ : D => R) (Fin q → R)
  | 0, _ => pure Fin.elim0
  | _ + 1, xs => do
    let r0 ← ProbOracleComp.query (xs 0)
    let rs ← queryVec fun i => xs i.succ
    pure (Fin.cons r0 rs)

/-- `queryVec` on `q` points makes at most `q` oracle queries. -/
public theorem isQueryBounded_queryVec {D R : Type} :
    ∀ {q : ℕ} (xs : Fin q → D), (queryVec (R := R) xs).IsQueryBounded q
  | 0, _ => .pure _ 0
  | q + 1, xs =>
    ((IsQueryBounded.query (xs 0)).bind fun _ =>
      (isQueryBounded_queryVec fun i => xs i.succ).bind fun _ => .pure _ 0).mono (by omega)

/-- Running `queryVec` against a deterministic oracle `H` returns `fun i => H (xs i)`. -/
@[simp] public theorem run_queryVec {D R : Type} (H : D → R) :
    ∀ {q : ℕ} (xs : Fin q → D),
      (queryVec xs).run (fun x => pure (H x)) = pure (fun i => H (xs i))
  | 0, _ => by
    simp only [queryVec, run_pure]
    exact congrArg pure (funext fun i => i.elim0)
  | q + 1, xs => by
    simp only [queryVec, run_bind, run_query, pure_bind, run_queryVec H, run_pure]
    exact congrArg pure (funext fun i => by cases i using Fin.cases <;> rfl)

section Experiments

variable {Salt PK SK M R C : Type} {q S : ℕ}
  [Fintype Salt] [Nonempty Salt] [Fintype R] [Nonempty R]

/-- Real `q`-message salted `EwH` `PRIV-CDA` experiment: sample salt `a`, key pair `(pk, sk)`,
and message tuple `ms`, encrypt via `H(a, pk, ms i)`, and run `B`. -/
@[expose] public noncomputable def saltedEwHPrivExp
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let keys ← ProbOracleComp.sample E.gen
  let ms ← ProbOracleComp.sample msgSamp
  let rs ← queryVec fun i => (a, keys.1, ms i)
  B ⟨a, keys.1, fun i => E.enc keys.1 (ms i) (rs i)⟩

/-- Idealized `q`-message randomized-PKE experiment: replace `H(a, pk, ms i)` by fresh uniform
randomness `rs : Fin q -> R` independent of the random oracle `H`. -/
@[expose] public noncomputable def saltedEwHRandExp
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (B : SaltedEwHOnline Salt PK M R C q) :
    ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let keys ← ProbOracleComp.sample E.gen
  let ms ← ProbOracleComp.sample msgSamp
  let rs ← ProbOracleComp.sample ($ᵗ (Fin q → R))
  B ⟨a, keys.1, fun i => E.enc keys.1 (ms i) (rs i)⟩

/-- Single-message salted `EwH` `PRIV1-CDA` experiment. -/
@[expose] public noncomputable def saltedEwHPriv1Exp
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    (B : SaltedEwH1Online Salt PK M R C) :
    ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool :=
  saltedEwHPrivExp E (lift1Msg msgSamp) (lift1Online B)

/-- Single-message idealized randomized-PKE experiment. -/
@[expose] public noncomputable def saltedEwHRand1Exp
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    (B : SaltedEwH1Online Salt PK M R C) :
    ProbOracleComp (fun _ : EwHDomain Salt PK M => R) Bool :=
  saltedEwHRandExp E (lift1Msg msgSamp) (lift1Online B)

omit [Fintype R] [Nonempty R] in
/-- `saltedEwHPrivExp` makes at most `T + q` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedEwHPrivExp {T : ℕ}
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (saltedEwHPrivExp E msgSamp B).IsQueryBounded (T + q) := by
  unfold saltedEwHPrivExp
  exact ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample E.gen).bind fun keys =>
      (IsQueryBounded.sample msgSamp).bind fun ms =>
        (isQueryBounded_queryVec (fun i => (a, keys.1, ms i))).bind fun rs =>
          hB ⟨a, keys.1, fun i => E.enc keys.1 (ms i) (rs i)⟩).mono (by omega)

/-- `saltedEwHRandExp` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedEwHRandExp {T : ℕ}
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    {B : SaltedEwHOnline Salt PK M R C q} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (saltedEwHRandExp E msgSamp B).IsQueryBounded T := by
  unfold saltedEwHRandExp
  simpa using (IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample E.gen).bind fun keys =>
      (IsQueryBounded.sample msgSamp).bind fun ms =>
        (IsQueryBounded.sample ($ᵗ (Fin q → R))).bind fun rs =>
          hB ⟨a, keys.1, fun i => E.enc keys.1 (ms i) (rs i)⟩

omit [Fintype R] [Nonempty R] in
/-- `saltedEwHPriv1Exp` makes at most `T + 1` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedEwHPriv1Exp {T : ℕ}
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    {B : SaltedEwH1Online Salt PK M R C} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (saltedEwHPriv1Exp E msgSamp B).IsQueryBounded (T + 1) :=
  isQueryBounded_saltedEwHPrivExp E (lift1Msg msgSamp) fun ch => hB ⟨ch.salt, ch.pk, ch.cts 0⟩

/-- `saltedEwHRand1Exp` makes at most `T` oracle queries when `B` makes at most `T`. -/
public theorem isQueryBounded_saltedEwHRand1Exp {T : ℕ}
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    {B : SaltedEwH1Online Salt PK M R C} (hB : ∀ ch, (B ch).IsQueryBounded T) :
    (saltedEwHRand1Exp E msgSamp B).IsQueryBounded T :=
  isQueryBounded_saltedEwHRandExp E (lift1Msg msgSamp) fun ch => hB ⟨ch.salt, ch.pk, ch.cts 0⟩

end Experiments

section Games

variable {Salt PK SK M R C : Type} {q S : ℕ}
  [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype PK] [DecidableEq PK]
  [Fintype M] [DecidableEq M]
  [Fintype R] [Nonempty R]

/-- The `AI-ROM` `q`-message salted `EwH` `PRIV-CDA` game. -/
@[expose] public noncomputable def saltedEwHPrivGame
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (A : SaltedEwHAdversary Salt PK M R C q S) : Game :=
  airomGame (saltedEwHPrivExp E msgSamp) A

/-- The `AI-ROM` `q`-message idealized randomized-PKE game. -/
@[expose] public noncomputable def saltedEwHRandGame
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp (Fin q → M))
    (A : SaltedEwHAdversary Salt PK M R C q S) : Game :=
  airomGame (saltedEwHRandExp E msgSamp) A

/-- The `AI-ROM` single-message salted `EwH` `PRIV1-CDA` game. -/
@[expose] public noncomputable def saltedEwHPriv1Game
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    (A : SaltedEwH1Adversary Salt PK M R C S) : Game :=
  airomGame (saltedEwHPriv1Exp E msgSamp) A

/-- The `AI-ROM` single-message idealized randomized-PKE game. -/
@[expose] public noncomputable def saltedEwHRand1Game
    (E : BasePKE PK SK M R C) (msgSamp : ProbComp M)
    (A : SaltedEwH1Adversary Salt PK M R C S) : Game :=
  airomGame (saltedEwHRand1Exp E msgSamp) A

end Games

/-! ### Underlying Randomized PKE Left-vs-Right `IND-CPA` Games -/

/-- Stage-1 challenge output of a `q`-message left-vs-right randomized PKE `IND-CPA` adversary. -/
public structure IndCpaChallenge (M St : Type) (q : ℕ) where
  /-- Left message vector (`side = false`). -/
  left : Fin q → M
  /-- Right message vector (`side = true`). -/
  right : Fin q → M
  /-- State forwarded to stage 2. -/
  state : St

/-- Two-stage `q`-message left-vs-right `IND-CPA` adversary against a randomized `BasePKE`. -/
public structure BasePkeMultiIndCpaAdv (PK M C St : Type) (q : ℕ) where
  /-- Stage 1: given `pk`, sample a challenge pair `(left, right)` and state `state`. -/
  choose : PK → PMF (IndCpaChallenge M St q)
  /-- Stage 2: given `state` and challenge ciphertexts, output a Boolean guess. -/
  guess : St → (Fin q → C) → PMF Bool

/-- Two-stage single-message left-vs-right `IND-CPA` adversary against a randomized `BasePKE`. -/
public abbrev BasePkeIndCpaAdv (PK M C St : Type) : Type :=
  BasePkeMultiIndCpaAdv PK M C St 1

/-- Standard `q`-message left-vs-right `IND-CPA` game for the underlying randomized PKE `E`.
Fresh randomness `rs : Fin q -> R` is drawn uniformly and independently of the adversary. -/
@[expose] public noncomputable def basePkeMultiIndCpaGame
    {PK SK M R C St : Type} {q : ℕ} [Fintype R] [Nonempty R]
    (E : BasePKE PK SK M R C) (D : BasePkeMultiIndCpaAdv PK M C St q) (side : Bool) : Game := do
  let keys ← ProbComp.eval E.gen
  let ch ← D.choose keys.1
  let rs ← PMF.uniformOfFintype (Fin q → R)
  let ms := if side then ch.right else ch.left
  D.guess ch.state fun i => E.enc keys.1 (ms i) (rs i)

/-- Standard single-message left-vs-right `IND-CPA` game for the underlying randomized PKE `E`. -/
@[expose] public noncomputable def basePkeIndCpaGame
    {PK SK M R C St : Type} [Fintype R] [Nonempty R]
    (E : BasePKE PK SK M R C) (D : BasePkeIndCpaAdv PK M C St) (side : Bool) : Game :=
  basePkeMultiIndCpaGame E D side

/-! ### Checked `T = 1` Non-Vacuity and Distinguishing Witnesses -/

private def revealBasePKE : BasePKE Unit Unit Bool Bool (Bool × Bool) where
  gen := pure ((), ())
  enc _ m r := (m, r)
  dec _ ct := some ct.1

/-- Closed `T = 1` non-vacuity and distinguishing witness covering `saltedEwHPrivGame`,
`saltedEwHRandGame`, `saltedEwHPriv1Game`, and `saltedEwHRand1Game`: a `1`-query adversary reading
the challenge bit achieves exact success probability `1` on `true` vs `0` on `false` (advantage
`1`) in both real and idealized games. -/
private example :
    let A1 : SaltedEwH1Adversary Unit Unit Bool Bool (Bool × Bool) 0 :=
      { preprocess := fun _ => Fin.elim0
        online := fun _ ch => do
          let _ ← ProbOracleComp.query (ch.salt, ch.pk, false)
          pure ch.ct.1 }
    let A := lift1Adv A1
    A1.IsQueryBounded 1 ∧
      Game.succProbability (saltedEwHPriv1Game revealBasePKE (pure true) A1) = 1 ∧
      Game.succProbability (saltedEwHRand1Game revealBasePKE (pure true) A1) = 1 ∧
      Game.advantage (saltedEwHPrivGame revealBasePKE (lift1Msg (pure false)) A)
        (saltedEwHPrivGame revealBasePKE (lift1Msg (pure true)) A) = 1 ∧
      Game.advantage (saltedEwHRandGame revealBasePKE (lift1Msg (pure false)) A)
        (saltedEwHRandGame revealBasePKE (lift1Msg (pure true)) A) = 1 := by
  intro A1 A
  have hpriv (b : Bool) : saltedEwHPrivGame revealBasePKE (lift1Msg (pure b)) A = PMF.pure b := by
    unfold saltedEwHPrivGame airomGame saltedEwHPrivExp lift1Msg A lift1Adv lift1Online A1
      revealBasePKE
    simp only [run_bind, run_sample, run_query, run_pure, run_queryVec, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    simp [PMF.bind_const]
  have hrand (b : Bool) : saltedEwHRandGame revealBasePKE (lift1Msg (pure b)) A = PMF.pure b := by
    unfold saltedEwHRandGame airomGame saltedEwHRandExp lift1Msg A lift1Adv lift1Online A1
      revealBasePKE
    simp only [run_bind, run_sample, run_query, run_pure, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
    simp [PMF.bind_const]
  have hpriv1 : saltedEwHPriv1Game revealBasePKE (pure true) A1 = PMF.pure true := hpriv true
  have hrand1 : saltedEwHRand1Game revealBasePKE (pure true) A1 = PMF.pure true := hrand true
  refine ⟨AIROMAdversary.isQueryBounded_of_forall fun _ ch =>
      (IsQueryBounded.query (ch.salt, ch.pk, false)).bind fun _ => .pure _ 0,
    by simp [hpriv1, Game.succProbability],
    by simp [hrand1, Game.succProbability],
    by simp [hpriv, Game.advantage, Game.succProbability],
    by simp [hrand, Game.advantage, Game.succProbability]⟩

/-- Closed non-vacuity and distinguishing witness for `basePkeMultiIndCpaGame` and
`basePkeIndCpaGame`: exact advantage `1` on `revealBasePKE`. -/
private example :
    let D : BasePkeIndCpaAdv Unit Bool (Bool × Bool) Unit :=
      { choose := fun _ => PMF.pure ⟨fun _ => false, fun _ => true, ()⟩
        guess := fun _ cts => PMF.pure (cts 0).1 }
    Game.succProbability (basePkeIndCpaGame revealBasePKE D true) = 1 ∧
      Game.advantage (basePkeMultiIndCpaGame revealBasePKE D false)
        (basePkeMultiIndCpaGame revealBasePKE D true) = 1 := by
  intro D
  have hside (b : Bool) : basePkeMultiIndCpaGame revealBasePKE D b = PMF.pure b := by
    unfold basePkeMultiIndCpaGame D revealBasePKE
    cases b <;> simp [PMF.bind_const]
  exact ⟨by simp [basePkeIndCpaGame, hside true, Game.succProbability],
    by simp [hside, Game.advantage, Game.succProbability]⟩

end Cslib.Crypto.AIROM.SaltedDetPKE
