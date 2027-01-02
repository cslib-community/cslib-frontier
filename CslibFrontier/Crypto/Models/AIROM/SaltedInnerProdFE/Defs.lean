/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.Latch
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
public import Mathlib.Algebra.Module.Defs

/-!
# Salted Random-Oracle Inner-Product Functional Encryption: Definitions and Correctness

Library-original formalization inspired by Abdalla-Bourse-De Caro-Pointcheval (PKC 2015) of a
salted random-oracle DDH-based Inner-Product Functional Encryption (IPFE) scheme over an additive
`F`-module `(G, g)` of vector dimension `ell`:

* Master secret key: `s : Fin ell -> F`; master public key: `mpk i = s i * g`.
* Functional secret key for weight vector `y : Fin ell -> F`: `sk_y = sum_i y i * s i`.
* Encryption of `x : Fin ell -> F` under public salt `a : Salt`, master public key `mpk`, and
  ephemeral scalar `r : F`:
  `c0 = r * g`, `c1 i = r * mpk i + x i * g + H (a, (mpk, r * g), i)`.
* Decryption with `(a, mpk, y, sk_y)`:
  `(sum_i y i * (c1 i - H (a, (mpk, c0), i))) - sk_y * c0 = (innerProd y x) * g`.

Each ciphertext coordinate mask is derived from a domain-separated salted random oracle
`H : Salt x ((Fin ell -> G) x G) x Fin ell -> G` binding the public salt `a`, master public key
`mpk`, ephemeral element `c0`, and coordinate index `i`.

This module also defines the selective IND-CPA experiments and `AI-ROM` games (allowing up to `q`
adaptive pre- and post-challenge functional key queries `y` with `innerProd y x0 = innerProd y x1`),
the pre-challenge mask-hitting experiment `saltedIPFEPreHitExp`, the trapdoor-free DDH target games
`saltedIPFEDDHRealGame` and `saltedIPFEDDHRandGame`, and oracle query-count bounds.

## Main definitions

* Types: `SaltedIPFEDomain`, `SaltedIPFECiphertext`, `SaltedIPFEInput`, `SaltedIPFEAction`,
  `SaltedIPFEOnline`, `SaltedIPFEAdversary`.
* Scheme: `innerProd`, `saltedIPFEMpkGen`, `saltedIPFEKeyGen`, `saltedIPFEEncrypt`,
  `saltedIPFEDecrypt`.
* Experiments/games: `saltedIPFEPostLoop`, `saltedIPFEPreLoop`, `saltedIPFEExp`, `saltedIPFEGame`,
  `saltedIPFEPreCore`, `saltedIPFEPreHitExp`, `saltedIPFEPreHitGame`, `saltedIPFEDDHRealExp`,
  `saltedIPFEDDHRandExp`, `saltedIPFEDDHRealGame`, `saltedIPFEDDHRandGame`.

## Main results

* `saltedIPFEDecrypt_encrypt`, `saltedIPFEDecrypt_encrypt_wrong_salt`: exact correctness and
  salt-binding mismatch identity.
* `isQueryBounded_saltedIPFEExp`, `isQueryBounded_saltedIPFEPreHitExp`,
  `isQueryBounded_saltedIPFEDDHRealExp`, `isQueryBounded_saltedIPFEDDHRandExp`: query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedInnerProdFE

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal Probability

/-! ### Domain, Ciphertext, Adversary Types, and Inner Product -/

/-- Domain-separated salted random oracle domain `Salt x ((Fin ell -> G) x G) x Fin ell` binding
the public salt, master public key, ephemeral element `c0`, and coordinate index. -/
public abbrev SaltedIPFEDomain (Salt G : Type) (ell : ℕ) : Type :=
  Salt × ((Fin ell → G) × G) × Fin ell

/-- Ciphertext of the salted RO DDH-based IPFE scheme. -/
public structure SaltedIPFECiphertext (G : Type) (ell : ℕ) where
  /-- Ephemeral group element `r * g`. -/
  c0 : G
  /-- Salted RO-masked coordinate ciphertexts `r * mpk i + x i * g + H (a, (mpk, r * g), i)`. -/
  c1 : Fin ell → G
  deriving DecidableEq

/-- Challenge input supplied to the online selective IPFE adversary at each step. -/
public structure SaltedIPFEInput (F G Salt State : Type) (ell : ℕ) where
  /-- Public salt `a`. -/
  salt : Salt
  /-- Master public key (`none` during the initial selective commit call). -/
  mpk : Option (Fin ell → G)
  /-- Challenge ciphertext (`none` before `.challenge`). -/
  ct : Option (SaltedIPFECiphertext G ell)
  /-- Functional secret key returned for the previous admissible `.keyQuery`. -/
  lastKey : Option F
  /-- Adversary state passed from the previous round (`none` initially). -/
  st : Option State

/-- Action returned by the online selective IPFE adversary. -/
public inductive SaltedIPFEAction (F : Type) (ell : ℕ) (State : Type)
  /-- Initial selective commitment to challenge message vectors `(x0, x1)` and state `st`. -/
  | commit (x0 x1 : Fin ell → F) (st : State)
  /-- Functional secret-key query for weight vector `y`. -/
  | keyQuery (y : Fin ell → F) (st : State)
  /-- Request the challenge ciphertext for the committed pair `(x0, x1)`. -/
  | challenge (st : State)
  /-- Output the distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Online adversary callback for selective salted RO IPFE. -/
public abbrev SaltedIPFEOnline (F G Salt State : Type) (ell : ℕ) : Type :=
  SaltedIPFEInput F G Salt State ell →
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) (SaltedIPFEAction F ell State)

/-- `(S, T)`-`AI-ROM` adversary type for selective salted RO IPFE. -/
public abbrev SaltedIPFEAdversary (F G Salt State : Type) (ell S : ℕ) : Type :=
  AIROMAdversary (SaltedIPFEDomain Salt G ell) G S
    (SaltedIPFEInput F G Salt State ell) (SaltedIPFEAction F ell State)

/-- Standard inner product `sum_i y i * x i` on `Fin ell -> F`. -/
@[expose] public def innerProd {F : Type} [CommSemiring F] {ell : ℕ}
    (y x : Fin ell → F) : F :=
  ∑ i : Fin ell, y i * x i

/-- Right-additivity of `innerProd`. -/
@[simp] public theorem innerProd_add_right {F : Type} [CommSemiring F] {ell : ℕ}
    (y x z : Fin ell → F) :
    innerProd y (fun i => x i + z i) = innerProd y x + innerProd y z := by
  simp only [innerProd, mul_add, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `innerProd`. -/
@[simp] public theorem innerProd_smul_right {F : Type} [CommSemiring F] {ell : ℕ}
    (y x : Fin ell → F) (c : F) :
    innerProd y (fun i => c * x i) = c * innerProd y x := by
  simp only [innerProd, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Right-subtractivity of `innerProd`. -/
@[simp] public theorem innerProd_sub_right {F : Type} [CommRing F] {ell : ℕ}
    (y x z : Fin ell → F) :
    innerProd y (fun i => x i - z i) = innerProd y x - innerProd y z := by
  simp only [innerProd, mul_sub, Finset.sum_sub_distrib]

/-- Admissibility check `innerProd y x0 = innerProd y x1` implies `innerProd y delta = 0` for
both `x1 - x0` and `x0 - x1`. -/
public theorem innerProd_diff_eq_zero {F : Type} [CommRing F] {ell : ℕ}
    {y x0 x1 : Fin ell → F} (hadm : innerProd y x0 = innerProd y x1) (side : Bool) :
    innerProd y (fun i => if side then x0 i - x1 i else x1 i - x0 i) = 0 := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, innerProd_sub_right, hadm, sub_self]
  · simp only [↓reduceIte, innerProd_sub_right, hadm, sub_self]

/-! ### Scheme Definition and Exact Correctness -/

section Scheme

variable {F G Salt : Type} {ell : ℕ}
  [Field F] [AddCommGroup G] [Module F G]

/-- Master public key derivation `mpk i = s i * g`. -/
@[expose] public def saltedIPFEMpkGen (g : G) (s : Fin ell → F) : Fin ell → G :=
  fun i => s i • g

/-- Functional secret-key derivation `sk_y = innerProd y s`. -/
@[expose] public def saltedIPFEKeyGen (s y : Fin ell → F) : F :=
  innerProd y s

/-- Deterministic salted RO IPFE encryption under salt `a`, master public key `mpk`, and ephemeral
scalar `r`. -/
@[expose] public def saltedIPFEEncrypt (g : G)
    (H : SaltedIPFEDomain Salt G ell → G)
    (a : Salt) (mpk : Fin ell → G) (r : F) (x : Fin ell → F) :
    SaltedIPFECiphertext G ell :=
  ⟨r • g, fun i => r • mpk i + x i • g + H (a, (mpk, r • g), i)⟩

/-- Deterministic salted RO IPFE decryption recovering `innerProd y x * g` from `(a, mpk, y, sky)`
and ciphertext `ct`. -/
@[expose] public def saltedIPFEDecrypt
    (H : SaltedIPFEDomain Salt G ell → G)
    (a : Salt) (mpk : Fin ell → G) (y : Fin ell → F) (sky : F)
    (ct : SaltedIPFECiphertext G ell) : G :=
  (∑ i : Fin ell, y i • (ct.c1 i - H (a, (mpk, ct.c0), i))) - sky • ct.c0

/-- Exact inner-product decryption correctness: for all `H`, `a`, `s`, `r`, `x`, and `y`,
decrypting an honest ciphertext recovers `(innerProd y x) * g`. -/
@[simp] public theorem saltedIPFEDecrypt_encrypt (g : G)
    (H : SaltedIPFEDomain Salt G ell → G)
    (a : Salt) (s : Fin ell → F) (r : F) (x y : Fin ell → F) :
    saltedIPFEDecrypt H a (saltedIPFEMpkGen g s) y (saltedIPFEKeyGen s y)
      (saltedIPFEEncrypt g H a (saltedIPFEMpkGen g s) r x) =
      innerProd y x • g := by
  simp only [saltedIPFEDecrypt, saltedIPFEEncrypt, saltedIPFEMpkGen, saltedIPFEKeyGen,
    add_sub_cancel_right]
  have hterm (i : Fin ell) :
      y i • (r • (s i • g) + x i • g) = (y i * s i * r) • g + (y i * x i) • g := by
    rw [smul_add, ← mul_smul, ← mul_smul, ← mul_smul]
    congr 1
    congr 1
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ← Finset.sum_mul,
    ← mul_smul, show innerProd y s * r = (∑ i : Fin ell, y i * s i) * r from rfl,
    add_sub_cancel_left]
  rfl

/-- Salt-binding mismatch identity: decrypting under salt `a'` shifts the recovered inner product
by the `y`-weighted sum of mask differences `H (a, (mpk, r * g), i) - H (a', (mpk, r * g), i)`. -/
public theorem saltedIPFEDecrypt_encrypt_wrong_salt (g : G)
    (H : SaltedIPFEDomain Salt G ell → G)
    (a a' : Salt) (s : Fin ell → F) (r : F) (x y : Fin ell → F) :
    saltedIPFEDecrypt H a' (saltedIPFEMpkGen g s) y (saltedIPFEKeyGen s y)
      (saltedIPFEEncrypt g H a (saltedIPFEMpkGen g s) r x) =
      innerProd y x • g +
        ∑ i : Fin ell, y i • (H (a, (saltedIPFEMpkGen g s, r • g), i) -
          H (a', (saltedIPFEMpkGen g s, r • g), i)) := by
  have hterm (i : Fin ell) :
      y i • (r • saltedIPFEMpkGen g s i + x i • g + H (a, (saltedIPFEMpkGen g s, r • g), i) -
        H (a', (saltedIPFEMpkGen g s, r • g), i)) =
      y i • (r • saltedIPFEMpkGen g s i + x i • g) +
        y i • (H (a, (saltedIPFEMpkGen g s, r • g), i) -
          H (a', (saltedIPFEMpkGen g s, r • g), i)) := by
    rw [add_sub_assoc, smul_add]
  have hmain := saltedIPFEDecrypt_encrypt g H a s r x y
  simp only [saltedIPFEDecrypt, saltedIPFEEncrypt, add_sub_cancel_right] at hmain
  rw [saltedIPFEDecrypt, saltedIPFEEncrypt]
  dsimp only
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, add_sub_right_comm]
  exact congrArg (· + _) hmain

end Scheme

/-! ### Selective IND-CPA, Pre-Challenge Hit, and DDH Target Experiments -/

section Experiments

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

/-- Post-challenge functional key-query loop with remaining query budget `rem`. Rejects
inadmissible queries (`innerProd y x0 != innerProd y x1`) or unexpected actions with `false`. -/
@[expose] public noncomputable def saltedIPFEPostLoop
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (ct : SaltedIPFECiphertext G ell) (B : SaltedIPFEOnline F G Salt State ell) :
    ℕ → Option F → State → ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool
  | rem, lastKey, st => do
    match ← B ⟨a, some mpk, some ct, lastKey, some st⟩ with
    | .guess b => pure b
    | .keyQuery y st' =>
      match rem with
      | 0 => pure false
      | rem' + 1 =>
        if innerProd y x0 = innerProd y x1 then
          saltedIPFEPostLoop x0 x1 a mpk keyOf ct B rem' (some (keyOf y)) st'
        else
          pure false
    | .commit _ _ _ => pure false
    | .challenge _ => pure false

/-- Pre-challenge functional key-query loop with remaining query budget `rem`. On `.challenge`,
queries the `ell` salted RO mask coordinates `(a, (mpk, c0), i)` via `OracleComp.pi`, builds the
challenge ciphertext with `encOf`, and enters `saltedIPFEPostLoop`. -/
@[expose] public noncomputable def saltedIPFEPreLoop
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (c0 : G) (encOf : (Fin ell → G) → SaltedIPFECiphertext G ell)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ℕ → Option F → State → ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool
  | rem, lastKey, st => do
    match ← B ⟨a, some mpk, none, lastKey, some st⟩ with
    | .guess b => pure b
    | .keyQuery y st' =>
      match rem with
      | 0 => pure false
      | rem' + 1 =>
        if innerProd y x0 = innerProd y x1 then
          saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf B rem' (some (keyOf y)) st'
        else
          pure false
    | .challenge st' => do
      let pad ← OracleComp.pi fun i : Fin ell =>
        ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G) (a, (mpk, c0), i)
      saltedIPFEPostLoop x0 x1 a mpk keyOf (encOf pad) B rem none st'
    | .commit _ _ _ => pure false

/-- Pre-challenge selective core ending as soon as the adversary requests `.challenge`, guesses,
forfeits, or exhausts its `q` key queries. Does not depend on the challenge randomness `r`. -/
@[expose] public noncomputable def saltedIPFEPreCoreLoop
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ℕ → Option F → State → ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool
  | rem, lastKey, st => do
    match ← B ⟨a, some mpk, none, lastKey, some st⟩ with
    | .keyQuery y st' =>
      match rem with
      | 0 => pure false
      | rem' + 1 =>
        if innerProd y x0 = innerProd y x1 then
          saltedIPFEPreCoreLoop x0 x1 a mpk keyOf B rem' (some (keyOf y)) st'
        else
          pure false
    | .guess _ => pure false
    | .challenge _ => pure false
    | .commit _ _ _ => pure false

/-- Full pre-challenge selective core starting from the initial `.commit` call. -/
@[expose] public noncomputable def saltedIPFEPreCore
    (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F) (q : ℕ)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  match ← B ⟨a, none, none, none, none⟩ with
  | .commit x0 x1 st => saltedIPFEPreCoreLoop x0 x1 a mpk keyOf B q none st
  | .guess _ => pure false
  | .keyQuery _ _ => pure false
  | .challenge _ => pure false

/-- Selective IND-CPA experiment body parameterized by `side : Bool` (`false` encrypts `x0`,
`true` encrypts `x1`) for fixed salt `a`, master secret `s`, and ephemeral scalar `r`. -/
@[expose] public noncomputable def saltedIPFEBody (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (s : Fin ell → F) (r : F)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  match ← B ⟨a, none, none, none, none⟩ with
  | .commit x0 x1 st =>
    let mpk := saltedIPFEMpkGen g s
    let x := if side then x1 else x0
    let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
      ⟨r • g, fun i => r • mpk i + x i • g + pad i⟩
    saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s) (r • g) encOf B q none st
  | .guess b => pure b
  | .keyQuery _ _ => pure false
  | .challenge _ => pure false

/-- Trapdoor-free DDH-parameterized selective IPFE body receiving only `(u, v, w)` and blind
secret vector `s'`. Sets `delta = if side then x0 - x1 else x1 - x0`, `mpk i = s' i * g +
delta i * u`, `sk_y = innerProd y s'`, `c0 = v`, and
`c1 i = s' i * v + delta i * w + x_side i * g + pad i`. -/
@[expose] public noncomputable def saltedIPFEDDHBody (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (u v w : G) (s' : Fin ell → F)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  match ← B ⟨a, none, none, none, none⟩ with
  | .commit x0 x1 st =>
    let delta (i : Fin ell) : F := if side then x0 i - x1 i else x1 i - x0 i
    let mpk (i : Fin ell) : G := s' i • g + delta i • u
    let x := if side then x1 else x0
    let encOf (pad : Fin ell → G) : SaltedIPFECiphertext G ell :=
      ⟨v, fun i => s' i • v + delta i • w + x i • g + pad i⟩
    saltedIPFEPreLoop x0 x1 a mpk (saltedIPFEKeyGen s') v encOf B q none st
  | .guess b => pure b
  | .keyQuery _ _ => pure false
  | .challenge _ => pure false

variable [Fintype F] [Fintype Salt] [Nonempty Salt]

/-- Selective IND-CPA experiment for salted RO IPFE (`side = false` encrypts `x0`, `side = true`
encrypts `x1`). -/
@[expose] public noncomputable def saltedIPFEExp (g : G) (q : ℕ) (side : Bool)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let s ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
  let r ← ProbOracleComp.sample ($ᵗ F)
  saltedIPFEBody g q side a s r B

/-- The `AI-ROM` selective IND-CPA game for salted RO IPFE. -/
@[expose] public noncomputable def saltedIPFEGame [Fintype G] [DecidableEq Salt] [DecidableEq G]
    {S : ℕ} (g : G) (q : ℕ) (side : Bool)
    (A : SaltedIPFEAdversary F G Salt State ell S) : Game :=
  airomGame (saltedIPFEExp g q side) A

/-- Pre-challenge mask-hitting experiment: outputs `true` iff `B` queries any coordinate of
`(a, (mpk, r * g), *)` before requesting the challenge ciphertext. -/
@[expose] public noncomputable def saltedIPFEPreHitExp [DecidableEq Salt] [DecidableEq G]
    (g : G) (q : ℕ) (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let s ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
  let r ← ProbOracleComp.sample ($ᵗ F)
  let mpk := saltedIPFEMpkGen g s
  let latch := OracleComp.latchHandler
    (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
    (fun d _ => match d with
      | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = mpk ∧ qc0 = r • g))
  let res ← (ProbOracleComp.simulateState latch
    (saltedIPFEPreCore a mpk (saltedIPFEKeyGen s) q B)).run false
  pure res.2

/-- The `AI-ROM` pre-challenge mask-hitting game for salted RO IPFE. -/
@[expose] public noncomputable def saltedIPFEPreHitGame [Fintype G] [DecidableEq Salt]
    [DecidableEq G] {S : ℕ} (g : G) (q : ℕ)
    (A : SaltedIPFEAdversary F G Salt State ell S) : Game :=
  airomGame (saltedIPFEPreHitExp g q) A

/-- Real DDH target experiment passing `(alpha * g, r * g, (r * alpha) * g)` into the
trapdoor-free `saltedIPFEDDHBody`. -/
@[expose] public noncomputable def saltedIPFEDDHRealExp (g : G) (q : ℕ) (side : Bool)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let alpha ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  let s' ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
  saltedIPFEDDHBody g q side a (alpha • g) (r • g) ((r * alpha) • g) s' B

/-- Random DDH target experiment passing `(alpha * g, r * g, z * g)` with independent uniform
`z : F` into the trapdoor-free `saltedIPFEDDHBody`. -/
@[expose] public noncomputable def saltedIPFEDDHRandExp (g : G) (q : ℕ) (side : Bool)
    (B : SaltedIPFEOnline F G Salt State ell) :
    ProbOracleComp (fun _ : SaltedIPFEDomain Salt G ell => G) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let alpha ← ProbOracleComp.sample ($ᵗ F)
  let r ← ProbOracleComp.sample ($ᵗ F)
  let z ← ProbOracleComp.sample ($ᵗ F)
  let s' ← ProbOracleComp.sample ($ᵗ (Fin ell → F))
  saltedIPFEDDHBody g q side a (alpha • g) (r • g) (z • g) s' B

/-- Trapdoor-free `BF-ROM` real DDH target game. -/
@[expose] public noncomputable def saltedIPFEDDHRealGame [Fintype G] [DecidableEq Salt]
    [DecidableEq G] {P : ℕ} (g : G) (q : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) : Game :=
  bfromGame O (saltedIPFEDDHRealExp g q side) B

/-- Trapdoor-free `BF-ROM` random DDH target game. -/
@[expose] public noncomputable def saltedIPFEDDHRandGame [Fintype G] [DecidableEq Salt]
    [DecidableEq G] {P : ℕ} (g : G) (q : ℕ) (side : Bool)
    (O : BitFixingOracle (SaltedIPFEDomain Salt G ell) G P)
    (B : SaltedIPFEOnline F G Salt State ell) : Game :=
  bfromGame O (saltedIPFEDDHRandExp g q side) B

end Experiments

/-! ### Oracle Query-Count Bounds -/

section QueryBounds

variable {F G Salt State : Type} {ell : ℕ}
  [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

omit [AddCommGroup G] [Module F G] in
/-- Query bound for `saltedIPFEPostLoop`: at most `(rem + 1) * T` RO queries. -/
public theorem isQueryBounded_saltedIPFEPostLoop {T : ℕ}
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (ct : SaltedIPFECiphertext G ell) {B : SaltedIPFEOnline F G Salt State ell}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      (saltedIPFEPostLoop x0 x1 a mpk keyOf ct B rem lastKey st).IsQueryBounded ((rem + 1) * T)
  | 0, lastKey, st => by
    unfold saltedIPFEPostLoop
    refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
    cases act <;> exact .pure _ 0
  | rem + 1, lastKey, st => by
    unfold saltedIPFEPostLoop
    refine ((hB _).bind (m := (rem + 1) * T) fun act => ?_).mono (by
      have hring : (rem + 1) * T + T = (rem + 1 + 1) * T := by ring
      omega)
    cases act with
    | keyQuery y st' =>
      by_cases h : innerProd y x0 = innerProd y x1
      · simp only [h, ↓reduceIte]
        exact isQueryBounded_saltedIPFEPostLoop x0 x1 a mpk keyOf ct hB rem (some (keyOf y)) st'
      · simp only [h, ↓reduceIte]
        exact .pure false _
    | _ => exact .pure _ _

omit [AddCommGroup G] [Module F G] in
/-- Query bound for `saltedIPFEPreLoop`: at most `(rem + 2) * T + ell` RO queries. -/
public theorem isQueryBounded_saltedIPFEPreLoop {T : ℕ}
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    (c0 : G) (encOf : (Fin ell → G) → SaltedIPFECiphertext G ell)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      (saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf B rem lastKey st).IsQueryBounded
        ((rem + 2) * T + ell)
  | 0, lastKey, st => by
    unfold saltedIPFEPreLoop
    refine ((hB _).bind (m := T + ell) fun act => ?_).mono (by
      rw [Nat.zero_add, two_mul, Nat.add_assoc])
    cases act with
    | challenge st' =>
      have hpi := ProbOracleComp.isQueryBounded_pi_query
        (spec := fun _ : SaltedIPFEDomain Salt G ell => G) (fun i : Fin ell => (a, (mpk, c0), i))
      refine (hpi.bind (m := T) fun pad => ?_).mono (Nat.add_comm ell T).le
      simpa only [Nat.zero_add, one_mul] using
        isQueryBounded_saltedIPFEPostLoop x0 x1 a mpk keyOf (encOf pad) hB 0 none st'
    | _ => exact .pure _ _
  | rem + 1, lastKey, st => by
    unfold saltedIPFEPreLoop
    refine ((hB _).bind (m := (rem + 2) * T + ell) fun act => ?_).mono (by
      have hring : T + ((rem + 2) * T + ell) = (rem + 1 + 2) * T + ell := by ring
      omega)
    cases act with
    | keyQuery y st' =>
      by_cases h : innerProd y x0 = innerProd y x1
      · simp only [h, ↓reduceIte]
        exact isQueryBounded_saltedIPFEPreLoop x0 x1 a mpk keyOf c0 encOf hB rem
          (some (keyOf y)) st'
      · simp only [h, ↓reduceIte]
        exact .pure false _
    | challenge st' =>
      have hpi := ProbOracleComp.isQueryBounded_pi_query
        (spec := fun _ : SaltedIPFEDomain Salt G ell => G) (fun i : Fin ell => (a, (mpk, c0), i))
      refine (hpi.bind (m := (rem + 2) * T) fun pad => ?_).mono
        (Nat.add_comm ell ((rem + 2) * T)).le
      exact isQueryBounded_saltedIPFEPostLoop x0 x1 a mpk keyOf (encOf pad) hB (rem + 1) none st'
    | _ => exact .pure _ _

omit [AddCommGroup G] [Module F G] in
/-- Query bound for `saltedIPFEPreCoreLoop`: at most `(rem + 1) * T` RO queries. -/
public theorem isQueryBounded_saltedIPFEPreCoreLoop {T : ℕ}
    (x0 x1 : Fin ell → F) (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    ∀ (rem : ℕ) (lastKey : Option F) (st : State),
      (saltedIPFEPreCoreLoop x0 x1 a mpk keyOf B rem lastKey st).IsQueryBounded ((rem + 1) * T)
  | 0, lastKey, st => by
    unfold saltedIPFEPreCoreLoop
    refine ((hB _).bind (m := 0) fun act => ?_).mono (by omega)
    cases act <;> exact .pure _ 0
  | rem + 1, lastKey, st => by
    unfold saltedIPFEPreCoreLoop
    refine ((hB _).bind (m := (rem + 1) * T) fun act => ?_).mono (by
      have hring : (rem + 1) * T + T = (rem + 1 + 1) * T := by ring
      omega)
    cases act with
    | keyQuery y st' =>
      by_cases h : innerProd y x0 = innerProd y x1
      · simp only [h, ↓reduceIte]
        exact isQueryBounded_saltedIPFEPreCoreLoop x0 x1 a mpk keyOf hB rem (some (keyOf y)) st'
      · simp only [h, ↓reduceIte]
        exact .pure false _
    | _ => exact .pure _ _

omit [AddCommGroup G] [Module F G] in
/-- Query bound for `saltedIPFEPreCore`: at most `(q + 2) * T` RO queries. -/
public theorem isQueryBounded_saltedIPFEPreCore {T : ℕ}
    (a : Salt) (mpk : Fin ell → G) (keyOf : (Fin ell → F) → F) (q : ℕ)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEPreCore a mpk keyOf q B).IsQueryBounded ((q + 2) * T) := by
  unfold saltedIPFEPreCore
  refine ((hB _).bind (m := (q + 1) * T) fun act => ?_).mono (by
    have hring : T + (q + 1) * T = (q + 2) * T := by ring
    omega)
  cases act with
  | commit x0 x1 st =>
    exact isQueryBounded_saltedIPFEPreCoreLoop x0 x1 a mpk keyOf hB q none st
  | _ => exact .pure false _

variable [Fintype F] [Fintype Salt] [Nonempty Salt]

omit [Fintype F] [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_saltedIPFEBody {T : ℕ} (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (s : Fin ell → F) (r : F)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEBody g q side a s r B).IsQueryBounded ((q + 3) * T + ell) := by
  unfold saltedIPFEBody
  refine ((hB _).bind (m := (q + 2) * T + ell) fun act => ?_).mono (by
    have hring : (q + 2) * T + ell + T = (q + 3) * T + ell := by ring
    omega)
  cases act with
  | commit x0 x1 st =>
    exact isQueryBounded_saltedIPFEPreLoop x0 x1 a (saltedIPFEMpkGen g s)
      (saltedIPFEKeyGen s) (r • g) _ hB q none st
  | _ => exact .pure _ _

/-- Query bound for `saltedIPFEExp`: at most `(q + 3) * T + ell` RO queries. -/
public theorem isQueryBounded_saltedIPFEExp {T : ℕ} (g : G) (q : ℕ) (side : Bool)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEExp g q side B).IsQueryBounded ((q + 3) * T + ell) := by
  unfold saltedIPFEExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin ell → F))).bind fun s =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        isQueryBounded_saltedIPFEBody g q side a s r hB).mono (by omega)

/-- Query bound for `saltedIPFEPreHitExp`: at most `(q + 2) * T` RO queries. -/
public theorem isQueryBounded_saltedIPFEPreHitExp [DecidableEq Salt] [DecidableEq G] {T : ℕ}
    (g : G) (q : ℕ) {B : SaltedIPFEOnline F G Salt State ell}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEPreHitExp g q B).IsQueryBounded ((q + 2) * T) := by
  unfold saltedIPFEPreHitExp
  have hinner (a : Salt) (s : Fin ell → F) (r : F) :
      ((ProbOracleComp.simulateState
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => match d with
            | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = saltedIPFEMpkGen g s ∧ qc0 = r • g)))
        (saltedIPFEPreCore a (saltedIPFEMpkGen g s) (saltedIPFEKeyGen s) q B)).run false >>=
        fun res => pure res.2).IsQueryBounded ((q + 2) * T) := by
    have hlatch (d : SaltedIPFEDomain Salt G ell) (b : Bool) :
        (OracleComp.latchHandler
          (ProbOracleComp.query (spec := fun _ : SaltedIPFEDomain Salt G ell => G))
          (fun d _ => match d with
            | (qa, (qmpk, qc0), _) => decide (qa = a ∧ qmpk = saltedIPFEMpkGen g s ∧ qc0 = r • g))
          d b).IsQueryBounded 1 := by
      simp only [OracleComp.latchHandler_apply, map_eq_pure_bind]
      exact (IsQueryBounded.query d).bind fun _ => .pure _ 0
    have hsim := simulateState_isQueryBounded _ hlatch
      (isQueryBounded_saltedIPFEPreCore a (saltedIPFEMpkGen g s) (saltedIPFEKeyGen s) q hB) false
    exact (hsim.bind (m := 0) fun _ => .pure _ 0).mono (by rw [one_mul, Nat.add_zero])
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ (Fin ell → F))).bind fun s =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r => hinner a s r).mono (by omega)

omit [Fintype F] [Fintype Salt] [Nonempty Salt] in
private theorem isQueryBounded_saltedIPFEDDHBody {T : ℕ} (g : G) (q : ℕ) (side : Bool)
    (a : Salt) (u v w : G) (s' : Fin ell → F)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEDDHBody g q side a u v w s' B).IsQueryBounded ((q + 3) * T + ell) := by
  unfold saltedIPFEDDHBody
  refine ((hB _).bind (m := (q + 2) * T + ell) fun act => ?_).mono (by
    have hring : (q + 2) * T + ell + T = (q + 3) * T + ell := by ring
    omega)
  cases act with
  | commit x0 x1 st =>
    exact isQueryBounded_saltedIPFEPreLoop x0 x1 a _ (saltedIPFEKeyGen s') v _ hB q none st
  | _ => exact .pure _ _

/-- Query bound for `saltedIPFEDDHRealExp`: at most `(q + 3) * T + ell` RO queries. -/
public theorem isQueryBounded_saltedIPFEDDHRealExp {T : ℕ} (g : G) (q : ℕ) (side : Bool)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEDDHRealExp g q side B).IsQueryBounded ((q + 3) * T + ell) := by
  unfold saltedIPFEDDHRealExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun alpha =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ (Fin ell → F))).bind fun s' =>
          isQueryBounded_saltedIPFEDDHBody g q side a (alpha • g) (r • g) ((r * alpha) • g)
            s' hB).mono (by omega)

/-- Query bound for `saltedIPFEDDHRandExp`: at most `(q + 3) * T + ell` RO queries. -/
public theorem isQueryBounded_saltedIPFEDDHRandExp {T : ℕ} (g : G) (q : ℕ) (side : Bool)
    {B : SaltedIPFEOnline F G Salt State ell} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedIPFEDDHRandExp g q side B).IsQueryBounded ((q + 3) * T + ell) := by
  unfold saltedIPFEDDHRandExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ F)).bind fun alpha =>
      (IsQueryBounded.sample ($ᵗ F)).bind fun r =>
        (IsQueryBounded.sample ($ᵗ F)).bind fun z =>
          (IsQueryBounded.sample ($ᵗ (Fin ell → F))).bind fun s' =>
            isQueryBounded_saltedIPFEDDHBody g q side a (alpha • g) (r • g) (z • g)
              s' hB).mono (by omega)

end QueryBounds

end Cslib.Crypto.AIROM.SaltedInnerProdFE
