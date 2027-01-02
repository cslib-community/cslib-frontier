/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Ring

/-!
# Salted Random-Oracle PEKS (BDOP04): Definitions, Correctness, and Experiments

Core definitions, exact search correctness, deterministic false-positive characterization, adaptive
`q`-trapdoor-query `IND$-CKA` and left-vs-right `IND-CKA` experiments/games, and query-count
bounds for salted Boneh-Di Crescenzo-Ostrovsky-Persiano (BDOP04) Public-Key Encryption with
Keyword Search over a finite field `F` and bilinear pairing `pair : G1 ->_l[F] G1 ->_l[F] Gt`.

Two domain-separated salted random oracles are encoded inside a single salted random oracle
`H : Salt x (W + Gt) -> G1 x Tag`:
* `peksH1 H a w := (H (a, Sum.inl w)).1 : G1` (keyword hash into `G1`),
* `peksH2 H a t := (H (a, Sum.inr t)).2 : Tag` (pairing-output hash into `Tag`).

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSDomain`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSOut`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSCiphertext`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSAction`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSInput`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSOnline`,
  `Cslib.Crypto.AIROM.SaltedPEKS.SaltedPEKSAdversary`: domain records and adversary types.
* `Cslib.Crypto.AIROM.SaltedPEKS.peksH1`, `Cslib.Crypto.AIROM.SaltedPEKS.peksH2`,
  `Cslib.Crypto.AIROM.SaltedPEKS.peksTrapdoor`, `Cslib.Crypto.AIROM.SaltedPEKS.peksEnc`,
  `Cslib.Crypto.AIROM.SaltedPEKS.peksTest`: BDOP04 salted PEKS algorithms.
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSPostLoop`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSTrackLoop`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSRealExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSIdealExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSLRExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSHitExp`: adaptive `q`-trapdoor-query experiments.
* `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSRealGame`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSIdealGame`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSLRGame`,
  `Cslib.Crypto.AIROM.SaltedPEKS.saltedPEKSHitGame`: `AI-ROM` games.

## Main results

* `Cslib.Crypto.AIROM.SaltedPEKS.peksTest_peksEnc_eq_true`,
  `Cslib.Crypto.AIROM.SaltedPEKS.peksTest_peksEnc_iff`: exact search correctness and deterministic
  non-matching acceptance characterization.
* `Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSRealExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSIdealExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSLRExp`,
  `Cslib.Crypto.AIROM.SaltedPEKS.isQueryBounded_saltedPEKSHitExp`: experiment query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPEKS

open Cslib.Probability Cslib.ProbOracleComp
open scoped Probability

/-! ### Domain Types, Ciphertexts, and Adversary Interfaces -/

/-- Domain-separated salted PEKS random-oracle domain: `Sum.inl w` queries `H1(a, w)` and
`Sum.inr t` queries `H2(a, t)`. -/
public abbrev SaltedPEKSDomain (Salt W Gₜ : Type) : Type :=
  Salt × (W ⊕ Gₜ)

/-- Paired random-oracle output `G1 x Tag` supporting independent uniform `H1 : G1` and
`H2 : Tag` projections. -/
public abbrev SaltedPEKSOut (G₁ Tag : Type) : Type :=
  G₁ × Tag

/-- A salted BDOP04 PEKS ciphertext `(r * g, H2(a, r * pair (H1(a, w)) pk))`. -/
public structure SaltedPEKSCiphertext (G₁ Tag : Type) where
  /-- Ephemeral group element `r * g` in `G1`. -/
  ephem : G₁
  /-- Pairing-derived search tag in `Tag`. -/
  tag : Tag
  deriving DecidableEq

/-- One adaptive action returned by an IND-CKA / IND$-CKA PEKS adversary with state `State`. -/
public inductive SaltedPEKSAction (W Req State : Type) : Type
  /-- Request keyword trapdoor `T_w = sk * H1(a, w)`, passing `st` to the next round. -/
  | trapdoor (w : W) (st : State)
  /-- Submit challenge request `req` (`w*` for IND$-CKA or `(w0, w1)` for IND-CKA) with state `st`.
  -/
  | challenge (req : Req) (st : State)
  /-- Output final distinguishing bit `b`. -/
  | guess (b : Bool)

/-- Per-round input delivered to an online PEKS adversary: public salt `a`, public key `pk`, and
either `none` (initial round), `some (st, Sum.inl tw)` (trapdoor reply), or
`some (st, Sum.inr ct)` (challenge ciphertext). -/
public abbrev SaltedPEKSInput (Salt G₁ Tag State : Type) : Type :=
  Salt × G₁ × Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))

/-- Online adaptive PEKS adversary callback. -/
public abbrev SaltedPEKSOnline (Salt G₁ Gₜ W Tag Req State : Type) : Type :=
  SaltedPEKSInput Salt G₁ Tag State →
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag)
      (SaltedPEKSAction W Req State)

/-- `(S, T)`-`AI-ROM` adaptive PEKS adversary. -/
public abbrev SaltedPEKSAdversary (Salt G₁ Gₜ W Tag Req State : Type) (S : ℕ) : Type :=
  AIROMAdversary (SaltedPEKSDomain Salt W Gₜ) (SaltedPEKSOut G₁ Tag) S
    (SaltedPEKSInput Salt G₁ Tag State) (SaltedPEKSAction W Req State)

/-! ### BDOP04 Salted PEKS Algorithms and Exact Correctness -/

section Scheme

variable {F G₁ Gₜ Salt W Tag : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Domain-separated salted keyword hash `H1(a, w) = (H (a, Sum.inl w)).1` in `G1`. -/
@[expose] public def peksH1 (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (a : Salt) (w : W) : G₁ :=
  (H (a, Sum.inl w)).1

/-- Domain-separated salted pairing-output hash `H2(a, t) = (H (a, Sum.inr t)).2` in `Tag`. -/
@[expose] public def peksH2 (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (a : Salt) (t : Gₜ) : Tag :=
  (H (a, Sum.inr t)).2

/-- BDOP04 keyword trapdoor `T_w = sk * H1(a, w)` in `G1`. -/
@[expose] public def peksTrapdoor (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag)
    (a : Salt) (sk : F) (w : W) : G₁ :=
  sk • peksH1 H a w

/-- BDOP04 salted PEKS encryption of keyword `w` under public salt `a`, public key `pk`, and
ephemeral scalar `r`: `(r * g, H2(a, r * pair (H1(a, w)) pk))`. -/
@[expose] public def peksEnc (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) (a : Salt) (pk : G₁) (r : F)
    (w : W) : SaltedPEKSCiphertext G₁ Tag :=
  ⟨r • g, peksH2 H a (r • pair (peksH1 H a w) pk)⟩

/-- BDOP04 salted PEKS search test: accepts iff `ct.tag = H2(a, pair tw ct.ephem)`. -/
@[expose] public def peksTest [DecidableEq Tag] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) (a : Salt) (tw : G₁)
    (ct : SaltedPEKSCiphertext G₁ Tag) : Bool :=
  decide (ct.tag = peksH2 H a (pair tw ct.ephem))

/-- Bilinearity identity relating encryption pairing `r * pair h (sk * g)` and test pairing
`pair (sk * h) (r * g)`. -/
public theorem peks_pairing_eq (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g h : G₁) (sk r : F) :
    pair (sk • h) (r • g) = r • pair h (sk • g) := by
  rw [LinearMap.map_smul₂, map_smul, map_smul, smul_comm]

/-- Nondegeneracy injectivity for scaled pairings `r * pair h (sk * g)` with nonzero `sk, r`. -/
public theorem pairing_smul_eq_iff {pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ} {g : G₁}
    (hpair : Function.Injective fun x : G₁ => pair x g) (sk r : Fˣ) (h₁ h₂ : G₁) :
    (r : F) • pair h₁ ((sk : F) • g) = (r : F) • pair h₂ ((sk : F) • g) ↔ h₁ = h₂ := by
  constructor
  · intro heq
    rw [map_smul, map_smul, ← mul_smul, ← mul_smul] at heq
    have hmul : (r : F) * (sk : F) ≠ 0 := mul_ne_zero r.ne_zero sk.ne_zero
    have h1 := congrArg (((r : F) * (sk : F))⁻¹ • ·) heq
    simp only [← mul_smul, inv_mul_cancel₀ hmul, one_smul] at h1
    exact hpair h1
  · rintro rfl
    rfl

/-- **Exact Search Correctness.** Testing an honest ciphertext `peksEnc pair g H a (sk * g) r w`
with the matching trapdoor `peksTrapdoor H a sk w` always returns `true`. -/
@[simp] public theorem peksTest_peksEnc_eq_true [DecidableEq Tag]
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) (a : Salt) (sk r : F) (w : W) :
    peksTest pair H a (peksTrapdoor H a sk w) (peksEnc pair g H a (sk • g) r w) = true := by
  simp [peksTest, peksTrapdoor, peksEnc]

/-- **Deterministic False-Positive Characterization.** Testing a ciphertext for `w` with a trapdoor
for `w'` accepts iff `H2` collides on `r * pair (H1(a, w)) (sk * g)` and
`r * pair (H1(a, w')) (sk * g)`. -/
public theorem peksTest_peksEnc_iff [DecidableEq Tag]
    (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (H : SaltedPEKSDomain Salt W Gₜ → SaltedPEKSOut G₁ Tag) (a : Salt) (sk r : F) (w w' : W) :
    peksTest pair H a (peksTrapdoor H a sk w') (peksEnc pair g H a (sk • g) r w) = true ↔
      peksH2 H a (r • pair (peksH1 H a w) (sk • g)) =
        peksH2 H a (r • pair (peksH1 H a w') (sk • g)) := by
  simp [peksTest, peksTrapdoor, peksEnc]

end Scheme

/-! ### Adaptive `q`-Trapdoor-Query Experiments and `AI-ROM` Games -/

section Experiments

variable {F G₁ Gₜ Salt W Tag Req State : Type}
  [Field F]
  [AddCommGroup G₁] [Module F G₁]
  [AddCommGroup Gₜ] [Module F Gₜ]

/-- Post-challenge adaptive trapdoor loop with remaining budget `rem`, answering every
`trapdoor w` with `forbid req w = false` and returning `false` on forbidden trapdoor queries,
duplicate challenges, or budget exhaustion. -/
@[expose] public noncomputable def saltedPEKSPostLoop
    (forbid : Req → W → Bool) (a : Salt) (sk : F) (pk : G₁)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) (req : Req) :
    ℕ → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) →
      ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool
  | 0, st => do
    match ← B (a, pk, st) with
    | .guess b => pure b
    | _ => pure false
  | rem' + 1, st => do
    match ← B (a, pk, st) with
    | .guess b => pure b
    | .challenge _ _ => pure false
    | .trapdoor w st' =>
      if forbid req w then pure false
      else do
        let h ← ProbOracleComp.query (a, Sum.inl w)
        saltedPEKSPostLoop forbid a sk pk B req rem' (some (st', .inl (sk • h.1)))

/-- Unified adaptive `rem`-trapdoor-query PEKS loop parameterized by a challenge-tag generator
`chalTag : Req -> ProbOracleComp ... Tag`, returning `(bit, chal)` where `chal = some req` records
a valid fresh challenge (`log.all (fun w => !forbid req w)`). Trapdoor queries are allowed both
before and after the challenge within the shared budget `rem`. -/
@[expose] public noncomputable def saltedPEKSTrackLoop
    (g : G₁) (forbid : Req → W → Bool)
    (chalTag : Req →
      ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Tag)
    (a : Salt) (sk r : F) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ℕ → List W → Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag)) →
      ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag)
        (Bool × Option Req)
  | rem, log, st => do
    let pk := sk • g
    match ← B (a, pk, st) with
    | .guess b => pure (b, none)
    | .challenge req stStar =>
      if log.all (fun w => !forbid req w) then do
        let tagStar ← chalTag req
        let b ← saltedPEKSPostLoop forbid a sk pk B req rem
          (some (stStar, .inr ⟨r • g, tagStar⟩))
        pure (b, some req)
      else pure (false, none)
    | .trapdoor w st' =>
      match rem with
      | 0 => pure (false, none)
      | rem' + 1 => do
        let h ← ProbOracleComp.query (a, Sum.inl w)
        saltedPEKSTrackLoop g forbid chalTag a sk r B rem' (w :: log)
          (some (st', .inl (sk • h.1)))

/-- Real challenge-tag oracle computation for selector `sel : Req -> W`. -/
@[expose] public def peksRealChalTag (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁) (sel : Req → W)
    (a : Salt) (sk r : F) (req : Req) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Tag := do
  let h ← ProbOracleComp.query (a, Sum.inl (sel req))
  let y ← ProbOracleComp.query (a, Sum.inr (r • pair h.1 (sk • g)))
  pure y.2

/-- Ideal uniform challenge-tag sampler in `Tag`. -/
@[expose] public noncomputable def peksIdealChalTag [Fintype Tag] [Nonempty Tag] (_ : Req) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Tag :=
  ProbOracleComp.sample ($ᵗ Tag)

/-- Adaptive `q`-trapdoor-query real PEKS experiment for arbitrary `(forbid, sel)`. -/
@[expose] public noncomputable def saltedPEKSRealSelExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  Prod.fst <$> saltedPEKSTrackLoop g forbid (peksRealChalTag pair g sel a (sk : F) (r : F))
    a (sk : F) (r : F) B q [] none

/-- Adaptive `q`-trapdoor-query ideal (uniform-tag) PEKS experiment for arbitrary `forbid`. -/
@[expose] public noncomputable def saltedPEKSIdealForbidExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] (g : G₁)
    (forbid : Req → W → Bool) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  Prod.fst <$> saltedPEKSTrackLoop g forbid (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ)
    (Salt := Salt) (W := W) (Tag := Tag) (Req := Req)) a (sk : F) (r : F) B q [] none

/-- Adaptive `q`-trapdoor-query `IND$-CKA` real experiment (`Req = W`, fresh `w*`). -/
@[expose] public noncomputable def saltedPEKSRealExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (q : ℕ) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool :=
  saltedPEKSRealSelExp pair g (fun (wStar w : W) => decide (w = wStar)) id q B

/-- Adaptive `q`-trapdoor-query `IND$-CKA` ideal (uniform-tag) experiment (`Req = W`). -/
@[expose] public noncomputable def saltedPEKSIdealExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] [Fintype Tag] [Nonempty Tag] (g : G₁)
    (q : ℕ) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool :=
  saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g (fun (wStar w : W) => decide (w = wStar)) q B

/-- Adaptive `q`-trapdoor-query left-vs-right `IND-CKA` experiment (`Req = W x W`, `false` left,
`true` right, forbidding trapdoor queries on both `w0` and `w1`). -/
@[expose] public noncomputable def saltedPEKSLRExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (side : Bool) (q : ℕ) (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag (W × W) State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool :=
  saltedPEKSRealSelExp pair g (fun (p : W × W) (w : W) => decide (w = p.1 ∨ w = p.2))
    (fun p => if side then p.2 else p.1) q B

/-- Adaptive pairing-hitting experiment: runs the ideal `q`-trapdoor-query PEKS loop while logging
oracle queries, and accepts iff `B` submits a valid fresh challenge `req` and queries
`(a, Sum.inr (r * pair (H1(a, sel req)) (sk * g)))` at any point (pre- or post-challenge). -/
@[expose] public noncomputable def saltedPEKSHitExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State) :
    ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let sk ← ProbOracleComp.sample ($ᵗ Fˣ)
  let r ← ProbOracleComp.sample ($ᵗ Fˣ)
  let ((_, chal), log) ← (simulateState logHandler (saltedPEKSTrackLoop g forbid
    (peksIdealChalTag (G₁ := G₁) (Gₜ := Gₜ) (Salt := Salt) (W := W) (Tag := Tag)
      (Req := Req)) a (sk : F) (r : F) B q [] none)).run []
  match chal with
  | none => pure false
  | some req => do
    let h ← ProbOracleComp.query (a, Sum.inl (sel req))
    let tStar := (r : F) • pair h.1 ((sk : F) • g)
    pure (log.any fun p => decide (p.1 = (a, Sum.inr tStar)))

section Games

variable [Fintype F] [DecidableEq F] [Fintype Salt] [Nonempty Salt] [DecidableEq Salt]
  [Fintype W] [DecidableEq W] [Fintype G₁] [Fintype Gₜ] [DecidableEq Gₜ]
  [Fintype Tag] [Nonempty Tag]

/-- The `AI-ROM` real `IND$-CKA` game for salted PEKS. -/
@[expose] public noncomputable def saltedPEKSRealGame {S : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g : G₁) (q : ℕ) (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag W State S) : Game :=
  airomGame (saltedPEKSRealExp pair g q) A

/-- The `AI-ROM` ideal (uniform-tag) `IND$-CKA` game for salted PEKS. -/
@[expose] public noncomputable def saltedPEKSIdealGame {S : ℕ} (g : G₁) (q : ℕ)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag W State S) : Game :=
  airomGame (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q) A

/-- The `AI-ROM` left-vs-right `IND-CKA` game (`false` left, `true` right) for salted PEKS. -/
@[expose] public noncomputable def saltedPEKSLRGame {S : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g : G₁) (side : Bool) (q : ℕ) (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag (W × W) State S) :
    Game :=
  airomGame (saltedPEKSLRExp pair g side q) A

/-- The `AI-ROM` adaptive pairing-hitting game for salted PEKS. -/
@[expose] public noncomputable def saltedPEKSHitGame {S : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g : G₁) (forbid : Req → W → Bool) (sel : Req → W) (q : ℕ)
    (A : SaltedPEKSAdversary Salt G₁ Gₜ W Tag Req State S) : Game :=
  airomGame (saltedPEKSHitExp pair g forbid sel q) A

end Games

/-! ### Query Bounds -/

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isQueryBounded_saltedPEKSPostLoop {T : ℕ} (forbid : Req → W → Bool) (a : Salt)
    (sk : F) (pk : G₁) {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State}
    (hB : ∀ c, (B c).IsQueryBounded T) (req : Req) :
    ∀ (rem : ℕ) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSPostLoop forbid a sk pk B req rem st).IsQueryBounded ((rem + 1) * T + rem)
  | 0, st => by
    unfold saltedPEKSPostLoop
    refine ((hB _).bind (m := 0) fun resp => ?_).mono (by simp)
    cases resp <;> exact .pure _ 0
  | rem' + 1, st => by
    unfold saltedPEKSPostLoop
    have heq : T + (1 + ((rem' + 1) * T + rem')) = (rem' + 2) * T + (rem' + 1) := by ring
    refine ((hB _).bind fun resp => ?_).mono heq.le
    cases resp with
    | guess b => exact .pure b _
    | challenge _ _ => exact .pure false _
    | trapdoor w st' =>
      by_cases hf : forbid req w
      · simpa [hf] using OracleComp.IsCostBounded.pure false (1 + ((rem' + 1) * T + rem'))
      · simpa [hf] using (IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
          SaltedPEKSOut G₁ Tag) (a, Sum.inl w)).bind fun h =>
            isQueryBounded_saltedPEKSPostLoop forbid a sk pk hB req rem'
              (some (st', .inl (sk • h.1)))

omit [AddCommGroup Gₜ] [Module F Gₜ] in
private theorem isQueryBounded_saltedPEKSTrackLoop {T c : ℕ} (g : G₁) (forbid : Req → W → Bool)
    {chalTag : Req → ProbOracleComp (fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag)
      Tag} (hChal : ∀ req, (chalTag req).IsQueryBounded c) (a : Salt) (sk r : F)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ x, (B x).IsQueryBounded T) :
    ∀ (rem : ℕ) (log : List W) (st : Option (State × (G₁ ⊕ SaltedPEKSCiphertext G₁ Tag))),
      (saltedPEKSTrackLoop g forbid chalTag a sk r B rem log st).IsQueryBounded
        ((rem + 2) * T + rem + c)
  | rem, log, st => by
    unfold saltedPEKSTrackLoop
    have heq : T + (c + ((rem + 1) * T + rem)) = (rem + 2) * T + rem + c := by ring
    refine ((hB _).bind (m := c + ((rem + 1) * T + rem)) fun resp => ?_).mono heq.le
    cases resp with
    | guess b => exact .pure _ _
    | challenge req stStar =>
      dsimp only
      by_cases hok : log.all (fun w => !forbid req w)
      · rw [ite_eq_left hok]
        exact (hChal req).bind fun tagStar =>
          ((isQueryBounded_saltedPEKSPostLoop forbid a sk (sk • g) hB req rem
            (some (stStar, .inr ⟨r • g, tagStar⟩))).bind fun b => .pure (b, some req) 0).mono
            (Nat.add_zero _).le
      · rw [ite_eq_right hok]
        exact .pure _ _
    | trapdoor w st' =>
      cases rem with
      | zero => exact .pure _ _
      | succ rem' =>
        have h1 : 1 + ((rem' + 2) * T + rem' + c) ≤ c + ((rem' + 2) * T + (rem' + 1)) := by omega
        exact ((IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
          SaltedPEKSOut G₁ Tag) (a, Sum.inl w)).bind fun h =>
            isQueryBounded_saltedPEKSTrackLoop g forbid hChal a sk r hB rem' (w :: log)
              (some (st', .inl (sk • h.1)))).mono h1

private theorem isQueryBounded_peksRealChalTag (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (sel : Req → W) (a : Salt) (sk r : F) (req : Req) :
    (peksRealChalTag (Tag := Tag) pair g sel a sk r req).IsQueryBounded 2 := by
  unfold peksRealChalTag
  exact (IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag)
    (a, Sum.inl (sel req))).bind fun h =>
      (IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ => SaltedPEKSOut G₁ Tag)
        (a, Sum.inr (r • pair h.1 (sk • g)))).bind fun y => .pure y.2 0

/-- `saltedPEKSRealSelExp` lifts a per-round `T`-query adversary to a `((q + 2) * (T + 1))`-query
experiment. -/
public theorem isQueryBounded_saltedPEKSRealSelExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSRealSelExp pair g forbid sel q B).IsQueryBounded ((q + 2) * (T + 1)) := by
  unfold saltedPEKSRealSelExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun r => by
        rw [map_eq_pure_bind]
        exact (isQueryBounded_saltedPEKSTrackLoop g forbid
          (isQueryBounded_peksRealChalTag pair g sel a (sk : F) (r : F))
          a (sk : F) (r : F) hB q [] none).bind fun p => .pure p.1 0).mono (by ring_nf; omega)

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- `saltedPEKSIdealForbidExp` lifts a per-round `T`-query adversary to a `((q + 2) * (T + 1))`-
query experiment. -/
public theorem isQueryBounded_saltedPEKSIdealForbidExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [Fintype Tag] [Nonempty Tag] {q T : ℕ} (g : G₁)
    (forbid : Req → W → Bool) {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g forbid q B).IsQueryBounded
      ((q + 2) * (T + 1)) := by
  unfold saltedPEKSIdealForbidExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun r => by
        rw [map_eq_pure_bind]
        exact (isQueryBounded_saltedPEKSTrackLoop g forbid
          (fun _ => IsQueryBounded.sample ($ᵗ Tag))
          a (sk : F) (r : F) hB q [] none).bind fun p => .pure p.1 0).mono (by ring_nf; omega)

/-- `saltedPEKSRealExp` lifts a per-round `T`-query adversary to `((q + 2) * (T + 1))` queries. -/
public theorem isQueryBounded_saltedPEKSRealExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g : G₁) {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSRealExp pair g q B).IsQueryBounded ((q + 2) * (T + 1)) :=
  isQueryBounded_saltedPEKSRealSelExp pair g _ id hB

omit [AddCommGroup Gₜ] [Module F Gₜ] in
/-- `saltedPEKSIdealExp` lifts a per-round `T`-query adversary to `((q + 2) * (T + 1))` queries. -/
public theorem isQueryBounded_saltedPEKSIdealExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] [Fintype Tag] [Nonempty Tag] {q T : ℕ}
    (g : G₁) {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag W State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSIdealExp (F := F) (Gₜ := Gₜ) g q B).IsQueryBounded ((q + 2) * (T + 1)) :=
  isQueryBounded_saltedPEKSIdealForbidExp (F := F) (Gₜ := Gₜ) g _ hB

/-- `saltedPEKSLRExp` lifts a per-round `T`-query adversary to `((q + 2) * (T + 1))` queries. -/
public theorem isQueryBounded_saltedPEKSLRExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq W] {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ)
    (g : G₁) (side : Bool) {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag (W × W) State}
    (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSLRExp pair g side q B).IsQueryBounded ((q + 2) * (T + 1)) :=
  isQueryBounded_saltedPEKSRealSelExp pair g _ _ hB

/-- `saltedPEKSHitExp` lifts a per-round `T`-query adversary to `((q + 2) * (T + 1))` queries. -/
public theorem isQueryBounded_saltedPEKSHitExp [Fintype F] [DecidableEq F]
    [Fintype Salt] [Nonempty Salt] [DecidableEq Salt] [DecidableEq W] [DecidableEq Gₜ]
    [Fintype Tag] [Nonempty Tag] {q T : ℕ} (pair : G₁ →ₗ[F] G₁ →ₗ[F] Gₜ) (g : G₁)
    (forbid : Req → W → Bool) (sel : Req → W)
    {B : SaltedPEKSOnline Salt G₁ Gₜ W Tag Req State} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPEKSHitExp pair g forbid sel q B).IsQueryBounded ((q + 2) * (T + 1)) := by
  unfold saltedPEKSHitExp
  have hlog (d : SaltedPEKSDomain Salt W Gₜ)
      (l : List (SaltedPEKSDomain Salt W Gₜ × SaltedPEKSOut G₁ Tag)) :
      (logHandler d l).IsQueryBounded 1 := by
    rw [logHandler]
    exact ((IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
      SaltedPEKSOut G₁ Tag) d).bind fun r => .pure (r, l ++ [(d, r)]) 0).mono (by omega)
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun sk =>
      (IsQueryBounded.sample ($ᵗ Fˣ)).bind fun r =>
        (simulateState_isQueryBounded logHandler hlog
          (isQueryBounded_saltedPEKSTrackLoop g forbid
            (fun _ => IsQueryBounded.sample ($ᵗ Tag))
            a (sk : F) (r : F) hB q [] none) []).bind (m := 1) fun z => by
          rcases z with ⟨⟨_, chal⟩, log⟩
          cases chal with
          | none => exact .pure false 1
          | some req =>
            exact ((IsQueryBounded.query (spec := fun _ : SaltedPEKSDomain Salt W Gₜ =>
              SaltedPEKSOut G₁ Tag) (a, Sum.inl (sel req))).bind fun h =>
              .pure _ 0).mono (by omega)).mono (by ring_nf; omega)

end Experiments

end Cslib.Crypto.AIROM.SaltedPEKS
