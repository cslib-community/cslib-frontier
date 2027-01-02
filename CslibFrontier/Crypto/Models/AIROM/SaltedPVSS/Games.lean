/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
public import CslibFrontier.Crypto.Models.AIROM.SaltedPVSS.Defs
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman

/-!
# Salted Random-Oracle PVSS: Security Experiments, Games, and Query Bounds

Defines the `BF-ROM` / `AI-ROM` adversary interfaces, soundness and IND1-secrecy security
experiments and games, trapdoor-free DDH target games, and `T + 1` experiment query bounds for
salted Schoenmakers PVSS.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDealSoundOnline`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDealSoundAdversary`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDealSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDealSoundGame`: malicious-dealer soundness interface,
  experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDecSoundOnline`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSDecSoundAdversary`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDecSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDecSoundGame`: malicious-decryptor soundness interface,
  experiment, and `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSInd1Challenge`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSInd1Online`,
  `Cslib.Crypto.AIROM.SaltedPVSS.SaltedPVSSInd1Adversary`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssInd1RealExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssInd1RandExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssInd1RealGame`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssInd1RandGame`: IND1-secrecy interface, experiments, and
  `AI-ROM` games.
* `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDDHBody`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDDHRealGame`,
  `Cslib.Crypto.AIROM.SaltedPVSS.saltedPvssDDHRandGame`: trapdoor-free DDH target games.

## Main results

* `Cslib.Crypto.AIROM.SaltedPVSS.advantage_saltedPvssDDH_const`: zero advantage for constant
  adversaries in the DDH target games.
* `Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssDealSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssDecSoundExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssInd1RealExp`,
  `Cslib.Crypto.AIROM.SaltedPVSS.isQueryBounded_saltedPvssInd1RandExp`: `T + 1` query bounds.
-/

namespace Cslib.Crypto.AIROM.SaltedPVSS

open Cslib.Probability Cslib.ProbOracleComp
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Adversary Interfaces -/

section Interfaces

/-- Online adversary callback for malicious-dealer soundness. -/
public abbrev SaltedPVSSDealSoundOnline {q : ℕ} {Salt Party G : Type}
    [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G]
    (setup : PVSS.Setup q Party G) : Type :=
  Salt → ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G setup.shamir.threshold => ZMod q)
    (PVSS.Dealing setup × SaltedPVSSDealProof Party G q)

/-- `(S, T)`-`AI-ROM` adversary for malicious-dealer soundness. -/
public abbrev SaltedPVSSDealSoundAdversary {q : ℕ} {Salt Party G : Type}
    [Fintype Party] [AddCommMonoid G] [Module (ZMod q) G]
    (setup : PVSS.Setup q Party G) (S : ℕ) : Type :=
  AIROMAdversary (SaltedPVSSDomain Salt Party G setup.shamir.threshold) (ZMod q) S
    Salt (PVSS.Dealing setup × SaltedPVSSDealProof Party G q)

/-- Online adversary callback for malicious-decryptor soundness. -/
public abbrev SaltedPVSSDecSoundOnline (q : ℕ) (Salt Party G : Type) (t : ℕ) : Type :=
  Salt → ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G t => ZMod q)
    (G × SaltedPVSSDecProof G q)

/-- `(S, T)`-`AI-ROM` adversary for malicious-decryptor soundness. -/
public abbrev SaltedPVSSDecSoundAdversary (q : ℕ) (Salt Party G : Type) (t S : ℕ) : Type :=
  AIROMAdversary (SaltedPVSSDomain Salt Party G t) (ZMod q) S Salt (G × SaltedPVSSDecProof G q)

/-- Transcript and challenge delivered to an IND1-secrecy adversary corrupting coalition `I`. -/
public structure SaltedPVSSInd1Challenge (q : ℕ) (Party G Salt : Type)
    [Fintype Party] (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) where
  /-- Public per-dealing salt. -/
  salt : Salt
  /-- Second generator `h = x * g` for public keys and reconstructed secret. -/
  h : G
  /-- Participant public keys `pk_i = sk_i * h`. -/
  pk : Party → G
  /-- Secret keys of the statically corrupt coalition `I`. -/
  corruptSk : I → (ZMod q)ˣ
  /-- Dealer polynomial commitments `C_j = a_j * g`. -/
  commit : Fin (shamir.threshold + 1) → G
  /-- Encrypted shares `Y_i = f(x_i) * pk_i`. -/
  encShare : Party → G
  /-- Parallel salted Chaum-Pedersen dealing proof. -/
  proof : SaltedPVSSDealProof Party G q
  /-- IND1 challenge group element (`s * h` in real, independent uniform `u * h` in random). -/
  secretChallenge : G

/-- Online adversary callback for IND1-secrecy against static corrupt coalition `I`. -/
public abbrev SaltedPVSSInd1Online (q : ℕ) (Party G Salt : Type)
    [Fintype Party] (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) : Type :=
  SaltedPVSSInd1Challenge q Party G Salt shamir I →
    ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G shamir.threshold => ZMod q) Bool

/-- `(S, T)`-`AI-ROM` adversary for IND1-secrecy against static corrupt coalition `I`. -/
public abbrev SaltedPVSSInd1Adversary (q : ℕ) (Party G Salt : Type)
    [Fintype Party] (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (S : ℕ) : Type :=
  AIROMAdversary (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) S
    (SaltedPVSSInd1Challenge q Party G Salt shamir I) Bool

end Interfaces

/-! ### Security Experiments, Games, and Query Bounds -/

section Experiments

variable {q : ℕ} [Fact q.Prime] {Salt Party G : Type}
  [Fintype Salt] [Nonempty Salt] [Fintype Party]
  [AddCommGroup G] [Module (ZMod q) G]

/-- Boolean acceptance predicate for `saltedPvssDealSoundExp`: every party in `s` accepts the
parallel dealing proof at challenge `c` while `not d.ValidOn pk s`. -/
@[expose] public noncomputable def saltedPvssDealSoundWin [DecidableEq G]
    (setup : PVSS.Setup q Party G) (pk : Party → G) (s : Finset Party)
    (out : PVSS.Dealing setup × SaltedPVSSDealProof Party G q) (c : ZMod q) : Bool :=
  open scoped Classical in
  decide
    ((∀ i ∈ s, PVSS.dealCheck (Function.Embedding.refl (ZMod q)) setup pk out.fst i
      ⟨out.snd.commit i, c, out.snd.response i⟩ = true) ∧
     ¬ out.fst.ValidOn pk s)

/-- Malicious-dealer soundness experiment on authorized verification set `s`: samples uniform
salt `a`, runs `B a` to obtain `(d, pi)`, queries `H` at the parallel dealing point, and accepts
iff every party in `s` accepts `d` at `c` while `not d.ValidOn pk s`. -/
@[expose] public noncomputable def saltedPvssDealSoundExp [DecidableEq G]
    (setup : PVSS.Setup q Party G) (pk : Party → G) (s : Finset Party)
    (B : SaltedPVSSDealSoundOnline (Salt := Salt) setup) :
    ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G setup.shamir.threshold => ZMod q) Bool :=
  do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let out ← B a
    let c ← ProbOracleComp.query (dealOracleInput a pk out.fst out.snd.commit)
    pure (saltedPvssDealSoundWin setup pk s out c)

/-- `AI-ROM` malicious-dealer soundness game. -/
@[expose] public noncomputable def saltedPvssDealSoundGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {S : ℕ}
    (setup : PVSS.Setup q Party G) (pk : Party → G) (s : Finset Party)
    (A : SaltedPVSSDealSoundAdversary (Salt := Salt) setup S) : Game :=
  airomGame (saltedPvssDealSoundExp setup pk s) A

/-- Malicious-decryptor soundness experiment for encrypted share `beta * pk`: samples uniform
salt `a`, runs `B a` to obtain `(decShare, pi)`, queries `H` at the decryption point, and accepts
iff `PVSS.decryptCheck` accepts while `decShare != beta * setup.h`. -/
@[expose] public noncomputable def saltedPvssDecSoundExp [DecidableEq G]
    (setup : PVSS.Setup q Party G) (pk : G) (β : ZMod q)
    (B : SaltedPVSSDecSoundOnline q Salt Party G setup.shamir.threshold) :
    ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G setup.shamir.threshold => ZMod q) Bool :=
  do
    let a ← ProbOracleComp.sample ($ᵗ Salt)
    let (decShare, π) ← B a
    let c ← ProbOracleComp.query
      (decOracleInput setup.shamir.threshold a pk (β • pk) decShare π.commit)
    return decide
      (PVSS.decryptCheck (Function.Embedding.refl (ZMod q)) setup pk (β • pk) decShare
        ⟨π.commit, c, π.response⟩ = true ∧
       decShare ≠ β • setup.h)

/-- `AI-ROM` malicious-decryptor soundness game. -/
@[expose] public noncomputable def saltedPvssDecSoundGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {S : ℕ}
    (setup : PVSS.Setup q Party G) (pk : G) (β : ZMod q)
    (A : SaltedPVSSDecSoundAdversary q Salt Party G setup.shamir.threshold S) : Game :=
  airomGame (saltedPvssDecSoundExp setup pk β) A

/-- Real IND1-secrecy experiment: samples salt `a`, second generator `h = x * g` (`x in (ZMod q)*`),
keys `sk : Party -> (ZMod q)*`, secret `s`, Shamir randomness `r`, proof nonces `w`, generates the
honest salted PVSS dealing and proof, and passes `s * h` as the challenge element. -/
@[expose] public noncomputable def saltedPvssInd1RealExp [DecidableEq Party]
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) :
    ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G shamir.threshold => ZMod q) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let sk ← ProbOracleComp.sample ($ᵗ (Party → (ZMod q)ˣ))
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let s ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness shamir)
  let w ← ProbOracleComp.sample ($ᵗ (Party → ZMod q))
  let d := PVSS.deal setup pk r s
  let t : Party → G × G := fun i => (w i • g, w i • pk i)
  let c ← ProbOracleComp.query (dealOracleInput a pk d t)
  let z : Party → ZMod q := fun i =>
    w i + c * PVSS.evalPoly shamir (PVSS.polyVec shamir r s) i
  B ⟨a, h, pk, fun i => sk i.val, d.commit, d.encShare, ⟨t, z⟩, s • h⟩

/-- Ideal/random IND1-secrecy experiment: identical to `saltedPvssInd1RealExp`, except the
challenge element is `u * h` for an independent uniform `u : ZMod q`. -/
@[expose] public noncomputable def saltedPvssInd1RandExp [DecidableEq Party]
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) :
    ProbOracleComp (fun _ : SaltedPVSSDomain Salt Party G shamir.threshold => ZMod q) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  let x ← ProbOracleComp.sample ($ᵗ (ZMod q)ˣ)
  let h : G := (x : ZMod q) • g
  let setup : PVSS.Setup q Party G := ⟨shamir, g, h⟩
  let sk ← ProbOracleComp.sample ($ᵗ (Party → (ZMod q)ˣ))
  let pk : Party → G := fun i => (sk i : ZMod q) • h
  let s ← ProbOracleComp.sample ($ᵗ ZMod q)
  let r ← ProbOracleComp.sample ($ᵗ Shamir.Randomness shamir)
  let w ← ProbOracleComp.sample ($ᵗ (Party → ZMod q))
  let u ← ProbOracleComp.sample ($ᵗ ZMod q)
  let d := PVSS.deal setup pk r s
  let t : Party → G × G := fun i => (w i • g, w i • pk i)
  let c ← ProbOracleComp.query (dealOracleInput a pk d t)
  let z : Party → ZMod q := fun i =>
    w i + c * PVSS.evalPoly shamir (PVSS.polyVec shamir r s) i
  B ⟨a, h, pk, fun i => sk i.val, d.commit, d.encShare, ⟨t, z⟩, u • h⟩

/-- Real `AI-ROM` IND1-secrecy game. -/
@[expose] public noncomputable def saltedPvssInd1RealGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {S : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    (A : SaltedPVSSInd1Adversary q Party G Salt shamir I S) : Game :=
  airomGame (saltedPvssInd1RealExp shamir I g) A

/-- Ideal/random `AI-ROM` IND1-secrecy game. -/
@[expose] public noncomputable def saltedPvssInd1RandGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {S : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    (A : SaltedPVSSInd1Adversary q Party G Salt shamir I S) : Game :=
  airomGame (saltedPvssInd1RandExp shamir I g) A

/-- Trapdoor-free DDH distinguisher body for IND1-secrecy: given only `(h, A, Z)` (no discrete
logarithms `x` or `s`), simulates keys (`sk_i * h` for `i in I`, `sk_i * g` for `i not in I`),
interpolates Feldman commitments `C` from `(A, sigma_J)`, computes consistent encrypted shares `Y`
without knowing `f(x_i)` outside `J`, simulates the parallel Chaum-Pedersen proof `(t, z)` for
uniform `(c_sim, z)`, and runs `B` against `Function.update H qStar c_sim`. -/
@[expose] public noncomputable def saltedPvssDDHBody [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) (h A Z : G) : Game :=
  (PMF.uniformOfFintype Salt).bind fun a =>
  (PMF.uniformOfFintype (Party → (ZMod q)ˣ)).bind fun sk =>
  (PMF.uniformOfFintype (J → ZMod q)).bind fun σJ =>
  (PMF.uniformOfFintype (ZMod q)).bind fun cSim =>
  (PMF.uniformOfFintype (Party → ZMod q)).bind fun z =>
  O.toPMF.bind fun H =>
    let pk : Party → G := fun i =>
      if i ∈ I then (sk i : ZMod q) • h else (sk i : ZMod q) • g
    let C := Shamir.Feldman.interpCoeffCommitOfShares shamir g J A σJ
    let Y : Party → G := fun i =>
      if hi : i ∈ J then σJ ⟨i, hi⟩ • pk i
      else (sk i : ZMod q) • Shamir.Feldman.evalCommit C (shamir.point i)
    let t : Party → G × G := fun i =>
      (z i • g - cSim • Shamir.Feldman.evalCommit C (shamir.point i),
       z i • pk i - cSim • Y i)
    let qStar : SaltedPVSSDomain Salt Party G shamir.threshold :=
      (a, Sum.inl ⟨pk, C, Y, t⟩)
    ProbComp.eval
      ((B ⟨a, h, pk, fun i => sk i.val, C, Y, ⟨t, z⟩, Z⟩).run fun q =>
        pure (Function.update H qStar cSim q))

/-- Trapdoor-free real DDH target game: runs `saltedPvssDDHBody` on
`(x * g, s * g, (x * s) * g)`. -/
@[expose] public noncomputable def saltedPvssDDHRealGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) : Game :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x =>
  (PMF.uniformOfFintype (ZMod q)).bind fun s =>
    saltedPvssDDHBody shamir I J g O B ((x : ZMod q) • g) (s • g) (((x : ZMod q) * s) • g)

/-- Trapdoor-free random DDH target game: runs `saltedPvssDDHBody` on
`(x * g, s * g, u * g)`. -/
@[expose] public noncomputable def saltedPvssDDHRandGame [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (B : SaltedPVSSInd1Online q Party G Salt shamir I) : Game :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun x =>
  (PMF.uniformOfFintype (ZMod q)).bind fun s =>
  (PMF.uniformOfFintype (ZMod q)).bind fun u =>
    saltedPvssDDHBody shamir I J g O B ((x : ZMod q) • g) (s • g) (u • g)

/-- Constant-output adversaries have exact advantage `0` in the DDH target games. -/
public theorem advantage_saltedPvssDDH_const [DecidableEq Salt] [DecidableEq Party]
    [Fintype G] [DecidableEq G] {P : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I J : Finset Party) (g : G)
    (O : BitFixingOracle (SaltedPVSSDomain Salt Party G shamir.threshold) (ZMod q) P)
    (b : Bool) :
    Game.advantage
      (saltedPvssDDHRealGame shamir I J g O fun _ => pure b)
      (saltedPvssDDHRandGame shamir I J g O fun _ => pure b) = 0 := by
  have hbody (h A Z : G) :
      saltedPvssDDHBody shamir I J g O (fun _ => pure b) h A Z = PMF.pure b := by
    simp [saltedPvssDDHBody, run_pure, ProbComp.eval_pure, PMF.bind_const]
  simp [saltedPvssDDHRealGame, saltedPvssDDHRandGame, hbody, PMF.bind_const]

/-- `saltedPvssDealSoundExp` makes at most `T + 1` oracle queries whenever `B` makes at most `T`. -/
public theorem isQueryBounded_saltedPvssDealSoundExp [DecidableEq G] {T : ℕ}
    (setup : PVSS.Setup q Party G) (pk : Party → G) (s : Finset Party)
    {B : SaltedPVSSDealSoundOnline (Salt := Salt) setup}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedPvssDealSoundExp setup pk s B).IsQueryBounded (T + 1) := by
  unfold saltedPvssDealSoundExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a => ?_).mono (by omega)
  refine (hB a).bind (m := 1) fun out => ?_
  exact ((IsQueryBounded.query (dealOracleInput a pk out.fst out.snd.commit)).bind (m := 0)
    fun _ => .pure _ 0).mono (by omega)

/-- `saltedPvssDecSoundExp` makes at most `T + 1` oracle queries whenever `B` makes at most `T`. -/
public theorem isQueryBounded_saltedPvssDecSoundExp [DecidableEq G] {T : ℕ}
    (setup : PVSS.Setup q Party G) (pk : G) (β : ZMod q)
    {B : SaltedPVSSDecSoundOnline q Salt Party G setup.shamir.threshold}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedPvssDecSoundExp setup pk β B).IsQueryBounded (T + 1) := by
  unfold saltedPvssDecSoundExp
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind (m := T + 1) fun a => ?_).mono (by omega)
  refine (hB a).bind (m := 1) fun ⟨decShare, π⟩ => ?_
  exact ((IsQueryBounded.query
    (decOracleInput setup.shamir.threshold a pk (β • pk) decShare π.commit)).bind (m := 0)
    fun _ => .pure _ 0).mono (by omega)

/-- `saltedPvssInd1RealExp` makes at most `T + 1` oracle queries whenever `B` makes at most `T`. -/
public theorem isQueryBounded_saltedPvssInd1RealExp [DecidableEq Party] {T : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    {B : SaltedPVSSInd1Online q Party G Salt shamir I} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPvssInd1RealExp shamir I g B).IsQueryBounded (T + 1) := by
  unfold saltedPvssInd1RealExp
  refine ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
    ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
      ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
        ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
          ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
            ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
              ((IsQueryBounded.query _).bind (m := T) fun _ => hB _).mono (by omega)
            ).mono (by omega)).mono (by omega)).mono (by omega)).mono (by omega)).mono
      (by omega)).mono (by omega)

/-- `saltedPvssInd1RandExp` makes at most `T + 1` oracle queries whenever `B` makes at most `T`. -/
public theorem isQueryBounded_saltedPvssInd1RandExp [DecidableEq Party] {T : ℕ}
    (shamir : Shamir.Params (ZMod q) Party) (I : Finset Party) (g : G)
    {B : SaltedPVSSInd1Online q Party G Salt shamir I} (hB : ∀ c, (B c).IsQueryBounded T) :
    (saltedPvssInd1RandExp shamir I g B).IsQueryBounded (T + 1) := by
  unfold saltedPvssInd1RandExp
  refine ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
    ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
      ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
        ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
          ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
            ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
              ((IsQueryBounded.sample _).bind (m := T + 1) fun _ =>
                ((IsQueryBounded.query _).bind (m := T) fun _ => hB _).mono (by omega)
              ).mono (by omega)).mono (by omega)).mono (by omega)).mono (by omega)).mono
      (by omega)).mono (by omega)).mono (by omega)

end Experiments

end Cslib.Crypto.AIROM.SaltedPVSS
