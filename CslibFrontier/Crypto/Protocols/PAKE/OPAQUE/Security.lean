/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PAKE.OPAQUE.Protocol
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Foundations.Algebra.Module.ZModPrimeOrder
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Pre-Compromise and Post-Compromise Information-Theoretic Security of OPAQUE

This module proves the unconditional and idealized-oracle security properties of the OPAQUE-3DH
protocol ([BourdrezKrawczykLewiWood2025], Sections 1, 5, 6, and 10; background in
[JareckiKrawczykXu2018], locator not verified), directly consuming the merged RFC 9497 OPRF
uniformity and obliviousness theorems (`RFC9497.blind_uniform_nonzero` and
`RFC9497.blind_distrib_eq_of_ne_zero`):

1. **Pre-compromise password hiding (`registrationRequestLaw_uniform_nonzero`,
   `registrationRequestLaw_distrib_eq_of_ne_zero`, `ke1Law_uniform_nonzero`,
   `ke1Law_distrib_eq_of_ne_zero`):** under uniform unit blinding scalar `r ← (ZMod q)ˣ`, uniform
   client nonce, and uniform ephemeral scalar `x_c ← (ZMod q)ˣ`, both `RegistrationRequest` and
   `KE1` are statistically independent of the client's password `pw` whenever `p.oprfH1 pw ≠ 0`.
2. **`KE2` masked-response uniformity (`maskedResponse_uniform`):** under a uniform one-time
   masking pad `pad ← Mask`, `KE2`'s `maskedResponse` is uniformly distributed on `Mask` and
   independent of `(serverPk, envelope)`, hiding the server public key and envelope from parties
   without the OPRF output (and making real and fake records of RFC 9807, Section 6.3.2.2
   statistically indistinguishable).
3. **Cross-user compromise isolation (`cross_user_compromise_isolation`):** with independent
   per-user `(oprfKey, envNonce)` pairs, compromising any subset `S` of users (`uid₂ ∉ S`) —
   leaking all of their OPRF keys, envelope nonces, and `RegistrationRecord`s — leaves user
   `uid₂`'s `(oprfKey, envNonce)` and derived `RegistrationRecord` uniformly distributed and
   statistically independent of the compromised data.
4. **Post-compromise adaptive offline dictionary bound (`offline_dictionary_hit_le`,
   `opaque_postCompromise_offline_dictionary_bound`,
   `opaque_postCompromise_offline_recovery_bound`):** for a password drawn uniformly from a
   nonempty finite dictionary `D`, any adaptive probabilistic adversary making at most `Q` black-box
   queries (`ProbOracleComp.IsQueryBounded A Q`, with unbounded private coins) to the
   `offlineVerifyRecord` oracle against a compromised `RegistrationRecord` succeeds in hitting `pw`
   with probability at most `Q / |D|` (and at most `(Q + 1) / |D|` when allowed an additional
   unverified final output guess).

## Scope

All theorems in this module are exact information-theoretic or idealized-component bounds with
zero hardness assumptions:
* Post-compromise offline bounds model the adversary's access to the compromised record strictly
  through the black-box `offlineVerifyRecord` oracle (idealized offline-oracle model, rather than
  computational inspection of the raw record in the random-oracle model).
* Cross-user isolation assumes independent per-user `(oprfKey, envNonce)` pairs; in RFC 9807's
  single-seed deployment (`oprf_seed`, Section 10.9), compromising `oprf_seed` compromises all
  derived per-user OPRF keys.
* Computational PRF/ROM reductions for KDF/MAC/3DH remain outside this module.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law`: honest client first-message distributions.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.maskedResponseLaw`: `KE2` masked-response distribution under
  a uniform one-time pad.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.UserSecrets`: per-user `(oprfKey, envNonce)` secret pair.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineSpec`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.offlineOracle`: adaptive offline dictionary-attack oracle
  interface.

## Main results

* `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.registrationRequestLaw_distrib_eq_of_ne_zero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law_uniform_nonzero`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.ke1Law_distrib_eq_of_ne_zero`: exact uniformity and
  unconditional password hiding of `RegistrationRequest` and `KE1`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.maskedResponse_uniform`: uniformity and payload independence
  of `KE2`'s `maskedResponse`.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.cross_user_compromise_isolation`: exact cross-user
  compromise isolation.
* `Cslib.Crypto.Protocols.PAKE.OPAQUE.offline_dictionary_hit_le`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_postCompromise_offline_dictionary_bound`,
  `Cslib.Crypto.Protocols.PAKE.OPAQUE.opaque_postCompromise_offline_recovery_bound`: exact `Q / |D|`
  and `(Q + 1) / |D|` adaptive post-compromise offline dictionary bounds.

## References

* [D. Bourdrez, H. Krawczyk, K. Lewi, and C. A. Wood, *The OPAQUE Augmented
  Password-Authenticated Key Exchange (aPAKE) Protocol*, IRTF RFC 9807, July 2025]
  [BourdrezKrawczykLewiWood2025], Sections 1, 5.2.1, 6.2.1, 6.3.2.2, 10.1, 10.9, and 10.11.
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IETF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023] (locator not verified).
* [S. Jarecki, H. Krawczyk, and J. Xu, *OPAQUE: An Asymmetric PAKE Protocol Secure Against
  Pre-Computation Attacks*, Cryptology ePrint Archive, Paper 2018/163][JareckiKrawczykXu2018]
  (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.OPAQUE

open Cslib.Crypto.Protocols.OPRF
open Cslib.Probability
open scoped ENNReal

section PreCompromise

variable {q : ℕ} {G PW CredId Nonce Mask Key Tag Id : Type}
variable [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]

/-! ### Pre-compromise password hiding of `RegistrationRequest` and `KE1` -/

/-- Distribution of `createRegistrationRequest p pw r` under a uniform unit blind
`r ← (ZMod q)ˣ`. -/
@[expose] noncomputable def registrationRequestLaw [NeZero q] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    PMF (Option (RegistrationRequest G)) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).map (createRegistrationRequest p pw)

/-- Distribution of the wire message `KE1` emitted by `generateKE1` under independent uniform
blinding unit `r ← (ZMod q)ˣ`, uniform `clientNonce ← Nonce`, and uniform ephemeral key scalar
`clientEphSk ← (ZMod q)ˣ`. -/
@[expose] noncomputable def ke1Law [NeZero q] [DecidableEq G] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    PMF (Option (KE1 G Nonce)) :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
    (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
      (PMF.uniformOfFintype (ZMod q)ˣ).map fun clientEphSk =>
        (generateKE1 p pw r clientNonce clientEphSk).map KE1Result.ke1

/-- **Exact uniformity of `RegistrationRequest` over `G \ {0}`:** directly consuming
`RFC9497.blind_uniform_nonzero`, when `Fintype.card G = q` (`q` prime) and `p.oprfH1 pw ≠ 0`,
`registrationRequestLaw p pw` is uniform over nonzero group elements wrapped in `some`. -/
theorem registrationRequestLaw_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    (hcard : Fintype.card G = q) (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    {pw : PW} (hpw : p.oprfH1 pw ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨p.oprfH1 pw, hpw⟩⟩
    registrationRequestLaw p pw =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y => some ⟨y.val⟩ := by
  intro _
  have hcomp : createRegistrationRequest p pw =
      Option.map RegistrationRequest.mk ∘ RFC9497.blind p.oprfH1 pw := rfl
  rw [registrationRequestLaw, hcomp, ← PMF.map_comp,
    RFC9497.blind_uniform_nonzero hcard p.oprfH1 hpw, PMF.map_comp]
  rfl

/-- **Pre-compromise registration password hiding ([BourdrezKrawczykLewiWood2025], Section 10.11):**
directly consuming `RFC9497.blind_distrib_eq_of_ne_zero`, any two passwords `pw₁, pw₂` with
`p.oprfH1 pw₁ ≠ 0` and `p.oprfH1 pw₂ ≠ 0` induce identical `RegistrationRequest` distributions. -/
theorem registrationRequestLaw_distrib_eq_of_ne_zero [Fact q.Prime] [DecidableEq G]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (hg : Function.Surjective fun c : ZMod q => c • p.envelope.generator)
    {pw₁ pw₂ : PW} (hpw₁ : p.oprfH1 pw₁ ≠ 0) (hpw₂ : p.oprfH1 pw₂ ≠ 0) :
    registrationRequestLaw p pw₁ = registrationRequestLaw p pw₂ := by
  have hcomp (pw : PW) : createRegistrationRequest p pw =
      Option.map RegistrationRequest.mk ∘ RFC9497.blind p.oprfH1 pw := rfl
  rw [registrationRequestLaw, registrationRequestLaw, hcomp pw₁, hcomp pw₂,
    ← PMF.map_comp, ← PMF.map_comp,
    RFC9497.blind_distrib_eq_of_ne_zero hg p.oprfH1 hpw₁ hpw₂]

private theorem ke1Law_eq_bind [NeZero q] [DecidableEq G] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (pw : PW) :
    ke1Law p pw =
      ((PMF.uniformOfFintype (ZMod q)ˣ).map (RFC9497.blind p.oprfH1 pw)).bind fun b? =>
        (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
          (PMF.uniformOfFintype (ZMod q)ˣ).map fun clientEphSk =>
            b?.map fun b => ⟨⟨b⟩, ⟨clientNonce, clientEphSk • p.envelope.generator⟩⟩ := by
  simp only [ke1Law, PMF.bind_map, generateKE1, Option.map_map]
  rfl

/-- **Exact uniformity of `KE1` over `(G \ {0}) × Nonce × (G \ {0})`:** directly via
`RFC9497.blind_uniform_nonzero` and prime-order scalar-action bijectivity, whenever
`p.oprfH1 pw ≠ 0` and `p.envelope.generator ≠ 0`, `ke1Law p pw` is distributed as three independent
uniform draws `(blinded, clientNonce, clientEphPk)` on `(G \ {0}) × Nonce × (G \ {0})`. -/
theorem ke1Law_uniform_nonzero [Fact q.Prime] [Fintype G] [DecidableEq G]
    [Fintype Nonce] [Nonempty Nonce]
    (hcard : Fintype.card G = q) (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    {pw : PW} (hpw : p.oprfH1 pw ≠ 0) (hg : p.envelope.generator ≠ 0) :
    let : Nonempty {y : G // y ≠ 0} := ⟨⟨p.envelope.generator, hg⟩⟩
    ke1Law p pw =
      (PMF.uniformOfFintype {y : G // y ≠ 0}).bind fun y₁ =>
        (PMF.uniformOfFintype Nonce).bind fun clientNonce =>
          (PMF.uniformOfFintype {y : G // y ≠ 0}).map fun y₂ =>
            some ⟨⟨y₁.val⟩, ⟨clientNonce, y₂.val⟩⟩ := by
  intro _
  let eG : (ZMod q)ˣ ≃ {y : G // y ≠ 0} :=
    Equiv.ofBijective _ (ZMod.units_smul_left_bijective_of_card_eq hcard hg)
  rw [ke1Law_eq_bind, RFC9497.blind_uniform_nonzero hcard p.oprfH1 hpw, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun y₁ =>
    congrArg (PMF.bind _) (funext fun clientNonce => ?_))
  relabel_uniform eG with clientEphSk

/-- **Pre-compromise `KE1` password hiding ([BourdrezKrawczykLewiWood2025], Sections 6.2.1 and
10.11):** directly consuming `RFC9497.blind_distrib_eq_of_ne_zero`, any two passwords `pw₁, pw₂`
with nonzero `p.oprfH1 pw₁` and `p.oprfH1 pw₂` induce the exact same `KE1` distribution under
uniform `r, clientEphSk ← (ZMod q)ˣ` and `clientNonce ← Nonce`. -/
theorem ke1Law_distrib_eq_of_ne_zero [Fact q.Prime] [DecidableEq G]
    [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (hg : Function.Surjective fun c : ZMod q => c • p.envelope.generator)
    {pw₁ pw₂ : PW} (hpw₁ : p.oprfH1 pw₁ ≠ 0) (hpw₂ : p.oprfH1 pw₂ ≠ 0) :
    ke1Law p pw₁ = ke1Law p pw₂ := by
  rw [ke1Law_eq_bind, ke1Law_eq_bind, RFC9497.blind_distrib_eq_of_ne_zero hg p.oprfH1 hpw₁ hpw₂]

/-! ### `KE2` masked-response uniformity (RFC 9807, Sections 6.3.2.2 and 10.9) -/

/-- Distribution of `KE2`'s `maskedResponse = pad + encodeMasked serverPk env` when the one-time
masking pad `pad` is drawn uniformly from `Mask`. -/
@[expose] noncomputable def maskedResponseLaw [Fintype Mask]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (serverPk : G)
    (env : Envelope Nonce Tag) : PMF Mask :=
  (PMF.uniformOfFintype Mask).map fun pad => pad + p.encodeMasked serverPk env

/-- **`KE2` masked-response uniformity ([BourdrezKrawczykLewiWood2025], Sections 6.3.2.2 and
10.9):** under a uniform one-time masking pad `pad ← Mask`, `maskedResponse` is uniformly
distributed on `Mask`, leaking zero information about `(serverPk, env)` without the masking key. -/
theorem maskedResponse_uniform [Fintype Mask]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id) (serverPk : G)
    (env : Envelope Nonce Tag) :
    maskedResponseLaw p serverPk env = PMF.uniformOfFintype Mask :=
  PMF.uniformOfFintype_map_add_right (p.encodeMasked serverPk env)

end PreCompromise

/-! ### Cross-user compromise isolation (RFC 9807, Sections 10.1 and 10.9) -/

section CrossUserIsolation

/-- Per-user independent secret material: unit OPRF key `oprfKey : (ZMod q)ˣ` and envelope salt
`envNonce : Nonce`. -/
@[ext] structure UserSecrets (q : ℕ) (Nonce : Type) where
  /-- Per-user nonzero OPRF key scalar. -/
  oprfKey : (ZMod q)ˣ
  /-- Per-user random envelope nonce. -/
  envNonce : Nonce
  deriving DecidableEq

instance {q : ℕ} {Nonce : Type} [NeZero q] [Fintype Nonce] : Fintype (UserSecrets q Nonce) :=
  Fintype.ofEquiv ((ZMod q)ˣ × Nonce)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun u => (u.oprfKey, u.envNonce),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance {q : ℕ} {Nonce : Type} [Nonempty Nonce] : Nonempty (UserSecrets q Nonce) :=
  ⟨⟨1, Classical.arbitrary Nonce⟩⟩

/-- **Multi-user cross-user compromise isolation ([BourdrezKrawczykLewiWood2025], Sections 10.1
and 10.9):** when per-user `(oprfKey, envNonce)` pairs are drawn independently, compromising any
subset `S : Finset CredId` of users with `uid₂ ∉ S` — revealing every compromised user's per-user
`oprfKey`, `envNonce`, and complete `RegistrationRecord` (via any function `compromisedView` of `f`
restricted to `S`) — leaves user `uid₂`'s `(oprfKey, envNonce)` and derived `RegistrationRecord`
completely independent and identically distributed to a fresh uniform draw on
`UserSecrets q Nonce`. Note the RFC 9807 Section 10.9 caveat: in a single-seed deployment using a
shared `oprf_seed`, compromising `oprf_seed` compromises all users; this theorem models independent
per-user OPRF keys (or per-user server storage). -/
theorem cross_user_compromise_isolation {q : ℕ} {G PW CredId Nonce Mask Key Tag Id View : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [NeZero q] [Fintype CredId] [DecidableEq CredId] [Fintype Nonce] [Nonempty Nonce]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (serverPk : G) (serverId? : Option Id) (clientIdOf : CredId → Option Id) (pwOf : CredId → PW)
    (S : Finset CredId) {uid₂ : CredId} (hnotmem : uid₂ ∉ S)
    (compromisedView : ({u : CredId // u ∈ S} → UserSecrets q Nonce) → View) :
    (PMF.uniformOfFintype (CredId → UserSecrets q Nonce)).map (fun f =>
        let s₂ := f uid₂
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => f u.val), s₂, reg₂.record)) =
      ((PMF.uniformOfFintype ({u : CredId // u ∈ S} → UserSecrets q Nonce)).map
          compromisedView).bind fun view =>
        (PMF.uniformOfFintype (UserSecrets q Nonce)).map fun s₂ =>
          let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
            serverId? (clientIdOf uid₂) s₂.envNonce
          (view, s₂, reg₂.record) := by
  let emb : Option {u : CredId // u ∈ S} ↪ CredId :=
    ⟨fun o => match o with | none => uid₂ | some u => u.val, by
      intro a b h
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some u =>
          dsimp only at h
          exact absurd (h ▸ u.property) hnotmem
      | some u =>
        cases b with
        | none =>
          dsimp only at h
          exact absurd (h.symm ▸ u.property) hnotmem
        | some v =>
          dsimp only at h
          exact congrArg some (Subtype.ext h)⟩
  let e : ({u : CredId // u ∈ S} → UserSecrets q Nonce) × UserSecrets q Nonce ≃
      (Option {u : CredId // u ∈ S} → UserSecrets q Nonce) := {
    toFun := fun pair o => match o with | none => pair.2 | some u => pair.1 u
    invFun := fun g => (fun u => g (some u), g none)
    left_inv := fun ⟨_, _⟩ => rfl
    right_inv := fun g => funext fun o => by cases o <;> rfl
  }
  have hcomp :
      (fun f : CredId → UserSecrets q Nonce =>
        let s₂ := f uid₂
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => f u.val), s₂, reg₂.record)) =
      (fun g : Option {u : CredId // u ∈ S} → UserSecrets q Nonce =>
        let s₂ := g none
        let reg₂ := idealRegistrationOutput p (s₂.oprfKey : ZMod q) (pwOf uid₂) serverPk
          serverId? (clientIdOf uid₂) s₂.envNonce
        (compromisedView (fun u => g (some u)), s₂, reg₂.record)) ∘ (fun f i => f (emb i)) := by
    funext f
    rfl
  rw [hcomp, ← PMF.map_comp, PMF.uniformOfFintype_pi_map_comp_embedding emb,
    ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, ← PMF.uniformOfFintype_prod,
    PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp, Function.comp_def, e, Equiv.coe_fn_mk]

end CrossUserIsolation

/-! ### Post-compromise adaptive offline dictionary guessing bound (`Q / |D|`) -/

section OfflineDictionary

variable {PW : Type}

/-- Oracle specification for offline dictionary verification against a compromised registration
record: each query supplies a candidate password `pwGuess : PW` and receives a Boolean verdict. -/
abbrev offlineSpec (PW : Type) : PW → Type := fun _ => Bool

/-- Stateful offline verification oracle wrapping a deterministic verifier `verify : PW → Bool`
while recording in its Boolean state whether any query has succeeded. -/
@[expose] noncomputable def offlineOracle (verify : PW → Bool) (g : PW) (hit : Bool) :
    PMF (Bool × Bool) :=
  let ok := verify g
  PMF.pure (ok, hit || ok)

/-- All-`false` logging oracle recording queried candidate passwords in reverse order. -/
private noncomputable def allFalseLogOracle (g : PW) (qs : List PW) : PMF (Bool × List PW) :=
  PMF.pure (false, g :: qs)

/-- Once `hit = true`, `offlineOracle` preserves `hit = true` across every continuation. -/
private theorem runWith_offlineOracle_true {α : Type} (verify : PW → Bool)
    (A : ProbOracleComp (offlineSpec PW) α) :
    (ProbOracleComp.runWith (offlineOracle verify) A true).map Prod.snd = PMF.pure true := by
  induction A using ProbOracleComp.induction with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind, ih, PMF.bind_const]
  | query_bind g cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, offlineOracle,
      Bool.true_or, PMF.pure_bind, ih]

/-- Once `pw ∈ qs`, `allFalseLogOracle` preserves `pw ∈ qs` across every continuation. -/
private theorem runWith_allFalseLog_mem [DecidableEq PW] {α : Type} {pw : PW}
    (A : ProbOracleComp (offlineSpec PW) α) {qs : List PW} (hmem : pw ∈ qs) :
    (ProbOracleComp.runWith allFalseLogOracle A qs).map (fun r => decide (pw ∈ r.2)) =
      PMF.pure true := by
  induction A using ProbOracleComp.induction generalizing qs with
  | pure a => simp [ProbOracleComp.runWith_pure, hmem]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind, ih _ hmem, PMF.bind_const]
  | query_bind g cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, allFalseLogOracle,
      PMF.pure_bind]
    exact ih false (List.mem_cons_of_mem g hmem)

/-- Exact coupling between hitting a point-equality verification oracle and membership in the
all-`false` query log. -/
private theorem runWith_offlineOracle_eq_allFalseLog [DecidableEq PW] {α : Type} {pw : PW}
    {verify : PW → Bool} (hver : ∀ g, verify g = decide (g = pw))
    (A : ProbOracleComp (offlineSpec PW) α) (qs : List PW) :
    (ProbOracleComp.runWith (offlineOracle verify) A (decide (pw ∈ qs))).map Prod.snd =
      (ProbOracleComp.runWith allFalseLogOracle A qs).map (fun r => decide (pw ∈ r.2)) := by
  induction A using ProbOracleComp.induction generalizing qs with
  | pure a => simp [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    congr 1
    funext i
    exact ih i qs
  | query_bind g cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, offlineOracle,
      allFalseLogOracle, PMF.pure_bind, hver g]
    by_cases hmem : pw ∈ qs
    · simp only [hmem, decide_true, Bool.true_or, runWith_offlineOracle_true,
        runWith_allFalseLog_mem (cont false) (List.mem_cons_of_mem g hmem)]
    · by_cases hgp : g = pw
      · subst hgp
        simp only [hmem, decide_false, decide_true, Bool.false_or, runWith_offlineOracle_true,
          runWith_allFalseLog_mem (cont false) List.mem_cons_self]
      · have hnot : pw ∉ g :: qs := by simp [Ne.symm hgp, hmem]
        have hstep := ih false (g :: qs)
        simpa only [hmem, hgp, hnot, decide_false, Bool.false_or] using hstep

/-- Every execution of a `Q`-query-bounded program against `allFalseLogOracle` appends at most `Q`
entries to the query log. -/
private theorem allFalseLog_length_le {α : Type} {A : ProbOracleComp (offlineSpec PW) α} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) (init : List PW) {a : α} {qs : List PW}
    (hmem : (a, qs) ∈ (ProbOracleComp.runWith allFalseLogOracle A init).support) :
    qs.length ≤ init.length + Q := by
  induction hQ generalizing init a qs with
  | pure b n =>
    supp_cases hmem [ProbOracleComp.runWith_pure]
    omega
  | liftBind q cont n hle ih =>
    supp_cases hmem [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
      with ⟨⟨ans, mid⟩, hfirst, hrest⟩
    cases q with
    | inl m =>
      supp_cases hfirst [OracleComp.sumHandler] with ⟨i, -, rfl, rfl⟩
      simpa only [Sum.elim_inl, add_zero] using ih i init hrest
    | inr g =>
      supp_cases hfirst [OracleComp.sumHandler, allFalseLogOracle]
      have hsub := ih false (g :: init) hrest
      simp only [List.length_cons, Sum.elim_inr] at hsub ⊢
      omega

/-- A uniformly drawn element of a nonempty finset `D` lands in a fixed list `targets` with
probability at most `targets.length / D.card`. -/
private theorem uniformOfFinset_mem_list_le [DecidableEq PW] (D : Finset PW) (hD : D.Nonempty)
    (targets : List PW) :
    ((PMF.uniformOfFinset D hD).map (fun x => decide (x ∈ targets))) true ≤
      (targets.length : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  rw [PMF.map_apply, tsum_eq_sum (s := D.filter (· ∈ targets))]
  · rw [Finset.sum_congr rfl (g := fun _ => (D.card : ℝ≥0∞)⁻¹) fun a ha => by
      obtain ⟨haD, hat⟩ := Finset.mem_filter.mp ha
      simp [hat, PMF.uniformOfFinset_apply, haD], Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    gcongr
    exact_mod_cast (Finset.card_le_card fun a ha =>
      List.mem_toFinset.mpr (Finset.mem_filter.mp ha).2).trans (List.toFinset_card_le targets)
  · intro a ha
    by_cases hmem : a ∈ targets
    · have haD : a ∉ D := fun h => ha (Finset.mem_filter.mpr ⟨h, hmem⟩)
      simp [PMF.uniformOfFinset_apply, haD]
    · simp [hmem]

/-- **Adaptive offline dictionary-guessing bound (`Q / |D|`):** for a password drawn uniformly from
a nonempty finite dictionary `D`, any adaptive probabilistic adversary `A` making at most `Q`
queries (`A.IsQueryBounded Q`, private coins free) to a point-equality offline verification oracle
hits the target password with probability at most `Q / |D|`. -/
theorem offline_dictionary_hit_le [DecidableEq PW] {α : Type}
    (D : Finset PW) (hD : D.Nonempty) (verifyOf : PW → PW → Bool)
    (hver : ∀ pw ∈ D, ∀ g, verifyOf pw g = decide (g = pw))
    (A : ProbOracleComp (offlineSpec PW) α) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      (ProbOracleComp.runWith (offlineOracle (verifyOf pw)) A false).map Prod.snd) true ≤
      (Q : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  have hrewrite :
      ((PMF.uniformOfFinset D hD).bind fun pw =>
        (ProbOracleComp.runWith (offlineOracle (verifyOf pw)) A false).map Prod.snd) =
      (ProbOracleComp.runWith allFalseLogOracle A []).bind fun r =>
        (PMF.uniformOfFinset D hD).map fun pw => decide (pw ∈ r.2) := by
    calc
      ((PMF.uniformOfFinset D hD).bind fun pw =>
          (ProbOracleComp.runWith (offlineOracle (verifyOf pw)) A false).map Prod.snd) =
        ((PMF.uniformOfFinset D hD).bind fun pw =>
          (ProbOracleComp.runWith allFalseLogOracle A []).map fun r => decide (pw ∈ r.2)) := by
        refine PMF.ext fun b => ?_
        simp only [PMF.bind_apply]
        refine tsum_congr fun pw => ?_
        by_cases hpw : pw ∈ D
        · simpa only [List.not_mem_nil, decide_false] using
            congrArg (PMF.uniformOfFinset D hD pw * · b)
              (runWith_offlineOracle_eq_allFalseLog (hver pw hpw) A [])
        · simp [PMF.uniformOfFinset_apply, hpw]
      _ = _ := by
        simp only [PMF.map, Function.comp_def]
        pmf_swap
  rw [hrewrite]
  simpa only [zero_mul, zero_add] using
    Cslib.Probability.PMF.bind_apply_le_mul_bind_apply_add_on_support
      (ProbOracleComp.runWith allFalseLogOracle A []) (g := fun _ => PMF.pure true) (c := 0)
      (ε := (Q : ℝ≥0∞) / (D.card : ℝ≥0∞)) fun r hr => by
        have hlen : r.2.length ≤ Q := by
          simpa only [List.length_nil, zero_add] using allFalseLog_length_le hQ [] hr
        simpa only [zero_mul, zero_add] using
          (uniformOfFinset_mem_list_le D hD r.2).trans
            (ENNReal.div_le_div_right (Nat.cast_le.mpr hlen) _)

/-- **Post-compromise offline dictionary bound for OPAQUE ([BourdrezKrawczykLewiWood2025],
Sections 1 and 10.11; [JareckiKrawczykXu2018], locator not verified):** in the idealized
offline-oracle model — where the adversary accesses the compromised `RegistrationRecord` and
per-user `oprfKey` strictly through the black-box `offlineVerifyRecord` oracle — when a user's
password is drawn uniformly from a nonempty finite dictionary `D`, any adaptive probabilistic
adversary making at most `Q` oracle calls hits `pw` with probability at most `Q / |D|` (assuming no
tag collisions on `D`). -/
theorem opaque_postCompromise_offline_dictionary_bound {q : ℕ}
    {G CredId Nonce Mask Key Tag Id α : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (oprfKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (D : Finset PW) (hD : D.Nonempty)
    (hH1 : ∀ pw ∈ D, p.oprfH1 pw ≠ 0)
    (hmac : Function.Injective fun inp : EnvelopeMacInput G Nonce Key Id =>
      p.envelope.mac inp.authKey inp.envelopeNonce inp.credentials)
    (hAuthInj : ∀ pw ∈ D, ∀ pwGuess, pwGuess ≠ pw →
      p.envelope.deriveAuthKey
          (p.deriveRandomizedPwd (p.oprfH2 pwGuess (oprfKey • p.oprfH1 pwGuess))) envNonce ≠
        p.envelope.deriveAuthKey
          (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw))) envNonce)
    (A : ProbOracleComp (offlineSpec PW) α) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
        A false).map Prod.snd) true ≤ (Q : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  classical
  refine offline_dictionary_hit_le D hD
    (fun pw g =>
      let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
      offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId? g)
    (fun pw hpw g => ?_) A hQ
  have hiff := offlineVerifyRecord_eq_true_iff p oprfKey pw g serverPk serverId? clientId?
    envNonce (hH1 pw hpw) hmac (hAuthInj pw hpw g)
  by_cases hgp : g = pw
  · rw [hiff.mpr hgp]
    simp [hgp]
  · have hfalse : offlineVerifyRecord p oprfKey serverPk
        (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
        serverId? clientId? g = false := by
      cases hval : offlineVerifyRecord p oprfKey serverPk
          (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
          serverId? clientId? g
      · rfl
      · exact absurd (hiff.mp hval) hgp
    simp [hfalse, hgp]

/-- **Post-compromise offline password recovery bound (`(Q + 1) / |D|`):** in the idealized
offline-oracle model — where the adversary accesses the compromised `RegistrationRecord` strictly
through the black-box `offlineVerifyRecord` oracle — allowing an additional unverified final
password output `pwOut` after at most `Q` oracle checks yields probability at most `(Q + 1) / |D|`
of either hitting `pw` in a check or outputting `pwOut = pw`. -/
theorem opaque_postCompromise_offline_recovery_bound {q : ℕ}
    {G CredId Nonce Mask Key Tag Id : Type}
    [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup Mask]
    [DecidableEq PW] [DecidableEq G] [DecidableEq Tag]
    (p : OPAQUEParams q G PW CredId Nonce Mask Key Tag Id)
    (oprfKey : ZMod q) (serverPk : G) (serverId? clientId? : Option Id) (envNonce : Nonce)
    (D : Finset PW) (hD : D.Nonempty)
    (hH1 : ∀ pw ∈ D, p.oprfH1 pw ≠ 0)
    (hmac : Function.Injective fun inp : EnvelopeMacInput G Nonce Key Id =>
      p.envelope.mac inp.authKey inp.envelopeNonce inp.credentials)
    (hAuthInj : ∀ pw ∈ D, ∀ pwGuess, pwGuess ≠ pw →
      p.envelope.deriveAuthKey
          (p.deriveRandomizedPwd (p.oprfH2 pwGuess (oprfKey • p.oprfH1 pwGuess))) envNonce ≠
        p.envelope.deriveAuthKey
          (p.deriveRandomizedPwd (p.oprfH2 pw (oprfKey • p.oprfH1 pw))) envNonce)
    (A : ProbOracleComp (offlineSpec PW) PW) {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    ((PMF.uniformOfFinset D hD).bind fun pw =>
      let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
      (ProbOracleComp.runWith
        (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
        A false).map fun r => r.2 || decide (r.1 = pw)) true ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) / (D.card : ℝ≥0∞) := by
  let A' : ProbOracleComp (offlineSpec PW) Bool := A >>= fun pwOut => ProbOracleComp.query pwOut
  have hQ' : A'.IsQueryBounded (Q + 1) :=
    hQ.bind fun pwOut =>
      OracleComp.IsCostBounded.liftBind (Sum.inr pwOut) Pure.pure 0 (fun b => .pure b 0)
  have hle := opaque_postCompromise_offline_dictionary_bound p oprfKey serverPk serverId? clientId?
    envNonce D hD hH1 hmac hAuthInj A' hQ'
  have heq :
      ((PMF.uniformOfFinset D hD).bind fun pw =>
        let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
        (ProbOracleComp.runWith
          (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
          A false).map fun r => r.2 || decide (r.1 = pw)) =
      ((PMF.uniformOfFinset D hD).bind fun pw =>
        let regOut := idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce
        (ProbOracleComp.runWith
          (offlineOracle (offlineVerifyRecord p oprfKey serverPk regOut.record serverId? clientId?))
          A' false).map Prod.snd) := by
    refine PMF.ext fun b => ?_
    simp only [PMF.bind_apply]
    refine tsum_congr fun pw => ?_
    by_cases hpw : pw ∈ D
    · congr 1
      have hiff (g : PW) : offlineVerifyRecord p oprfKey serverPk
          (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
          serverId? clientId? g = decide (g = pw) := by
        have h := offlineVerifyRecord_eq_true_iff p oprfKey pw g serverPk serverId? clientId?
          envNonce (hH1 pw hpw) hmac (hAuthInj pw hpw g)
        by_cases hgp : g = pw
        · rw [h.mpr hgp]
          simp [hgp]
        · cases hv : offlineVerifyRecord p oprfKey serverPk
              (idealRegistrationOutput p oprfKey pw serverPk serverId? clientId? envNonce).record
              serverId? clientId? g
          · simp [hgp]
          · exact absurd (h.mp hv) hgp
      simp only [A', ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, offlineOracle,
        PMF.map_bind, PMF.pure_map, hiff]
      rfl
    · simp [PMF.uniformOfFinset_apply, hpw]
  rw [heq]
  exact hle

end OfflineDictionary

end Cslib.Crypto.Protocols.PAKE.OPAQUE
