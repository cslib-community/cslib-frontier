/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.Game
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.PolyTime
public import CslibFrontier.Crypto.Computational.Encryption.StageControl
public import CslibFrontier.Crypto.Computational.Encryption.LoRCPA.Concrete
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction.PolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite-control concrete security and boundary separations for acyclic key chains

Lifts the concrete dyadic hybrid identity `Scheme.publicKeyChainHybrid_advantage_linkAdversary` and
fixed-coordinate bit-hybrid law `Scheme.eval_linkAdversaryAt`
(`CslibFrontier/Crypto/Computational/Homomorphic/KeyChain/Reduction/Game.lean`) to uniform
finite-control `Game.IndistinguishableWithin` security guarantees against
`Encryption.WithinStageControl` (`CslibFrontier/Crypto/Computational/Encryption/StageControl.lean`)
and recovers the asymptotic negligible advantage theorem when concrete IND-CPA error is negligible
on polynomially bounded stage control profiles (`#4088`, `#5285`).

All finite-control overheads `(kC, sC, cC, dC, kG, sG, cG, dG)` are constructed internally from
the uniform strict-PPT certificates of `E.keyGen`, `E.encrypt`, and the unary depth/capacity
schedules, independent of both the key-chain distinguisher and the security parameter.

It also establishes:
* Unconditional zero-advantage boundaries at zero chain depth (`depth n = 0`) and empty supported
  secret keys (`keys.2 = []`) without encryption assumptions;
* Advantage-`1` violation against the perfectly correct plaintext-revealing scheme
  `plaintextChainScheme`;
* Quantitative depth-amplification separation via `leakyChainScheme k` (using
  `Encryption.leakyBitEncrypt k`, which is not decryptable): every single-challenge IND-CPA
  adversary has base advantage at most `2⁻ᵏ`, while a fixed finite-control distinguisher
  `anyTrueLinkTest` achieves exact public key-chain advantage `1 - (1 - 2⁻ᵏ) ^ (depth n)`.

## Main definitions

* `Cslib.Crypto.Homomorphic.encKeyChainTestInput`: canonical `(1ⁿ, (pks, links))` input encoding
  for public key-chain tests.
* `Cslib.Crypto.Homomorphic.Scheme.WithinKeyChainTestControl`: finite-control `ControlProfile`
  admissibility predicate for public key-chain tests.
* `Cslib.Crypto.Homomorphic.Scheme.keyChainGuessSteps`,
  `Cslib.Crypto.Homomorphic.Scheme.linkAdversaryControlProfile`: lifted finite-control step
  schedule and `Encryption.StageControlProfile` for `Scheme.linkAdversary` and
  `Scheme.linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.anyTrueLinkTest`: deterministic `1`-pass test detecting any
  `[true]` ciphertext in the encrypted links.
* `Cslib.Crypto.Homomorphic.Scheme.plaintextChainScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.leakyChainScheme`: concrete separation schemes.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.polynomiallyBounded_keyChainGuessSteps`: polynomial closure of
  the lifted guess-stage step schedule.
* `Cslib.Crypto.Homomorphic.Scheme.exists_withinControlProfile_guessLink`,
  `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_linkAdversary`,
  `Cslib.Crypto.Homomorphic.Scheme.exists_withinStageControl_linkAdversaryAt`: adversary- and
  parameter-uniform finite-control lifts for `guessLink`, `linkAdversary`, and `linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_indistinguishableWithin`: concrete
  finite-control key-chain indistinguishability with explicit `(dyadicSize (depth n)) *
  dyadicSize (capacity n)` transfer loss.
* `Cslib.Crypto.Homomorphic.Scheme.publicKeyLinkHybrid_indistinguishableWithin`: tight `1×`
  concrete bit-hybrid indistinguishability at valid coordinates via `linkAdversaryAt`.
* `Cslib.Crypto.Homomorphic.Scheme.negligible_publicKeyChainHybrid_of_controlWithin`: asymptotic
  recovery of negligible key-chain advantage from negligible finite-control IND-CPA bounds.
* `Cslib.Crypto.Homomorphic.Scheme.eval_publicKeyChainHybrid_zero_depth`,
  `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_zero_depth_indistinguishableWithin`,
  `Cslib.Crypto.Homomorphic.Scheme.eval_publicKeyChainHybrid_of_secret_empty`,
  `Cslib.Crypto.Homomorphic.Scheme.publicKeyChainHybrid_zero_width_indistinguishableWithin`:
  unconditional zero-advantage boundaries.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_anyTrueLinkTest`,
  `Cslib.Crypto.Homomorphic.Scheme.correct_plaintextChainScheme`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_publicKeyChainHybrid_plaintext_eq_one`,
  `Cslib.Crypto.Homomorphic.Scheme.not_publicKeyChainHybrid_indistinguishableWithin_plaintext`:
  advantage-`1` concrete refutation on a perfectly correct scheme.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_leakyChainKeyGen`,
  `Cslib.Crypto.Homomorphic.Scheme.leakyChainScheme_indcpa_indistinguishableWithin`,
  `Cslib.Crypto.Homomorphic.Scheme.advantage_publicKeyChainHybrid_leaky_eq`,
  `Cslib.Crypto.Homomorphic.Scheme.not_publicKeyChainHybrid_indistinguishableWithin_leaky`:
  single-challenge `2⁻ᵏ` vs. depth-amplified `1 - (1 - 2⁻ᵏ) ^ (depth n)` concrete separation.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*][Gentry2009], Section 2.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 3.11 and 11.2.
-/

public section

namespace Cslib.Crypto.Homomorphic

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Canonical encoded input `(1ⁿ, (publicKeys, encryptedLinks))` for a public key-chain
distinguisher. -/
abbrev encKeyChainTestInput :
    ℕ × (List (List Bool) × List (List (List Bool))) ↪ List Bool :=
  encProd encUnary (encProd (encList encBits) encKeyChainLinks)

namespace Scheme

/-! ### Finite-control predicates, step schedules, and reduction profiles -/

section ControlProfiles

/-- A public key-chain distinguisher runs within finite-control profile `B : ControlProfile`
(`B.tapes`, `B.states`, and encoded-input-length step schedule `B.profile`). -/
abbrev WithinKeyChainTestControl (_n : ℕ) (B : ControlProfile)
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) : Prop :=
  WithinControlProfile encKeyChainTestInput encBool _n B fun p => test p.1 p.2

/-- Lifted halting step schedule for `Scheme.guessLink` around a key-chain test having step
schedule `tTest`, with internal simulation glue constants `(c, d)`. -/
@[expose] def keyChainGuessSteps (c d : ℕ) (tTest : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (seqTime (gluePoly c d) (Encryption.twoStageStep1 c d tTest)) (gluePoly c d)

/-- Lifted two-stage finite-control profile for `Scheme.linkAdversary` and
`Scheme.linkAdversaryAt` given key-chain test profile `B`. -/
@[expose] def linkAdversaryControlProfile (kC sC cC dC kG sG cG dG : ℕ)
    (B : ControlProfile) : Encryption.StageControlProfile where
  choose := ⟨kC, sC, gluePoly cC dC⟩
  guess := ⟨B.tapes + kG, B.states + sG, keyChainGuessSteps cG dG B.profile⟩

/-- Polynomial closure of `keyChainGuessSteps`. -/
theorem polynomiallyBounded_keyChainGuessSteps {c d : ℕ} {tTest : ℕ → ℕ}
    (ht : PolynomiallyBounded tTest) :
    PolynomiallyBounded (keyChainGuessSteps c d tTest) :=
  let hg := polynomiallyBounded_gluePoly c d
  polynomiallyBounded_seqTime
    (polynomiallyBounded_seqTime hg (Encryption.polynomiallyBounded_twoStageStep1 ht)) hg

private theorem eval_guessLink_branch {E : Scheme}
    (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool)
    (x : ℕ × List Bool × List Bool) :
    ProbComp.eval ((do
      let ctx := linkStateDecoder.decode x.2.1
      if ctx.active then
        let target := (ctx.challengePk, List.replicate ctx.predecessor.2.length false)
        let links ← E.spliceEncryptedKeyLink x.1 ctx.before ctx.predecessor target ctx.after
          ctx.bitIndex x.2.2
        pure (true, (x.1, ((ctx.before ++ ctx.predecessor :: target :: ctx.after).map Prod.fst,
          links)))
      else pure (false, (x.1, ([], [])))) >>= fun res =>
        test res.2.1 res.2.2 >>= fun b => pure (res.1 && b)) =
      ProbComp.eval (E.guessLink test x.1 x.2.1 x.2.2) := by
  dsimp only [guessLink]
  cases hact : (linkStateDecoder.decode x.2.1).active
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, PMF.bind_const]
  · have hid : Bool.and true = id := funext Bool.true_and
    simp [ProbComp.eval_bind, hid]

/-- Uniform finite-control realization of `E.guessLink test` with adversary- and
parameter-independent overheads `(kG, sG, cG, dG)`. -/
theorem exists_withinControlProfile_guessLink {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b)) :
    ∃ kG sG cG dG : ℕ, 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        WithinControlProfile Encryption.encGuessInput encBool n
          ⟨B.tapes + kG, B.states + sG, keyChainGuessSteps cG dG B.profile⟩
          (fun ⟨m, state, ct⟩ => E.guessLink test m state ct) := by
  let samp : ℕ × List Bool × List Bool →
      ProbComp (Bool × (ℕ × (List (List Bool) × List (List (List Bool))))) := fun x => do
    let ctx := linkStateDecoder.decode x.2.1
    if ctx.active then
      let target := (ctx.challengePk, List.replicate ctx.predecessor.2.length false)
      let links ← E.spliceEncryptedKeyLink x.1 ctx.before ctx.predecessor target ctx.after
        ctx.bitIndex x.2.2
      pure (true, (x.1, ((ctx.before ++ ctx.predecessor :: target :: ctx.after).map Prod.fst,
        links)))
    else pure (false, (x.1, ([], [])))
  have hsamp : IsPPTOn Encryption.encGuessInput (encProd encBool encKeyChainTestInput) samp := by
    realize_ppt [samp]
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_computesInControlTimeOn_of_isPPTOn hsamp
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := Encryption.exists_keep_prep_controlTime
    (ComputableInPolyTime.snd encBool encKeyChainTestInput)
  have hpost_ppt : ComputableInPolyTime
      (fun w : (Bool × (ℕ × (List (List Bool) × List (List (List Bool))))) × Bool =>
        w.1.1 && w.2)
      (encProd (encProd encBool encKeyChainTestInput) encBool) encBool := by realize_ppt
  obtain ⟨t₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ := exists_pure_controlTime hpost_ppt
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨t₃ + (t₂ + t₁ + 2) + 2, s₁ + s₂ + compOverheadStates + s₃ + compOverheadStates,
    c, d, by omega, by omega, fun n B test htest => ?_⟩
  have hs1 := h1.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hs2 := (h2 htest).mono le_rfl le_rfl fun _ =>
    Encryption.twoStageStep1_le (c' := c) (d' := d) (by omega) (by omega) (fun _ => le_rfl) _
  have hs12 := hs1.bind_seqTime (Encryption.twoStageStep1_mono c d B.profile) hs2
  have hs3 := h3.mono le_rfl le_rfl fun _ =>
    gluePoly_mono (c' := c) (d' := d) (by omega) (by omega) le_rfl
  have hcomb := hs12.bind_seqTime (gluePoly_mono_right c d) hs3
  refine ((hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun x => ?_)
  · dsimp only; omega
  · dsimp only; omega
  · rw [← eval_guessLink_branch (E := E) test x]
    simp [samp, ProbComp.eval_bind, ProbComp.eval_map]

private theorem exists_withinStageControl_of_dummy {E : Scheme}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {A : (ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool) →
      Encryption.Adversary}
    {choose : ℕ → List Bool → ProbComp (Encryption.ChoiceOut Bool)}
    (hA : ∀ test, A test = ⟨choose, E.guessLink test⟩)
    (hppt : ∀ dummy : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool,
      IsPPTOn encKeyChainTestInput encBool (fun p => dummy p.1 p.2) → (A dummy).IsPPT) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) (A test) := by
  let dummy : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool :=
    fun _ _ => pure false
  have hdummy : IsPPTOn encKeyChainTestInput encBool (fun p => dummy p.1 p.2) := by
    dsimp only [dummy]; realize_ppt
  have hchoose : Probability.IsPPT (Encryption.encChoiceOut encBool) choose := by
    simpa [hA dummy] using (hppt dummy hdummy).choose
  obtain ⟨kC, sC, cC, dC, hcC, hdC, hchooseCtrl⟩ :=
    exists_computesInControlTimeOn_of_isPPTOn hchoose.on
  obtain ⟨kG, sG, cG, dG, hcG, hdG, hguessCtrl⟩ := exists_withinControlProfile_guessLink hencrypt
  exact ⟨kC, sC, cC, dC, kG, sG, cG, dG, hcC, hdC, hcG, hdG, fun n B test htest => by
    rw [hA test]; exact ⟨hchooseCtrl, hguessCtrl n B test htest⟩⟩

/-- Uniform finite-control realization of `E.linkAdversary depth capacity test` with
distinguisher- and parameter-independent overheads `(kC, sC, cC, dC, kG, sG, cG, dG)`. -/
theorem exists_withinStageControl_linkAdversary {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B)
          (E.linkAdversary depth capacity test) :=
  exists_withinStageControl_of_dummy hencrypt (fun _ => rfl) fun _ hd =>
    isPPT_linkAdversary hkeyGen hencrypt hd hdepth hcapacity

/-- Uniform finite-control realization of the fixed-coordinate reduction
`E.linkAdversaryAt beforeCount afterCount bitIndex test`. -/
theorem exists_withinStageControl_linkAdversaryAt {E : Scheme}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {beforeCount afterCount bitIndex : ℕ → ℕ}
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ, 1 ≤ cC ∧ 1 ≤ dC ∧ 1 ≤ cG ∧ 1 ≤ dG ∧
      ∀ (n : ℕ) (B : ControlProfile)
        (test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool),
        WithinKeyChainTestControl n B test →
        Encryption.WithinStageControl encBool n
          (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B)
          (E.linkAdversaryAt beforeCount afterCount bitIndex test) :=
  exists_withinStageControl_of_dummy hencrypt (fun _ => rfl) fun _ hd =>
    isPPT_linkAdversaryAt hkeyGen hencrypt hd hbefore hafter hindex

end ControlProfiles

/-! ### Concrete finite-control key-chain indistinguishability and asymptotic recovery -/

section ConcreteSecurity

/-- **Concrete finite-control key-chain security.** If base `INDCPA` holds concretely against
`Encryption.WithinStageControl encBool` at error surface `ε`, `E.keyGen` and `E.encrypt` are
uniform strict PPT, supported base secrets share length `width n ≤ capacity n`, and `depth` and
`capacity` are polynomial-time unary schedules, then fixed adversary-independent overheads lift `ε`
to concrete `WithinKeyChainTestControl` indistinguishability of real vs. zero-link public key
chains with explicit `(dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n)` transfer loss. -/
theorem publicKeyChainHybrid_indistinguishableWithin {E : Scheme}
    {width depth capacity : ℕ → ℕ} {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hcapacity_le : ∀ n, width n ≤ capacity n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
        (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
        WithinKeyChainTestControl
        fun n B =>
          (dyadicSize (depth n) : ℝ≥0) * dyadicSize (capacity n) *
            ε n (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, -, -, -, -, hwrap⟩ :=
    exists_withinStageControl_linkAdversary hkeyGen hencrypt hdepth hcapacity
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, fun n B test htest => ?_⟩
  rw [E.publicKeyChainHybrid_advantage_linkAdversary depth capacity test n (width n)
    (hwidth n) (hcapacity_le n)]
  exact mul_le_mul_of_nonneg_left
    (hcpa n _ (E.linkAdversary depth capacity test) (hwrap n B test htest)) zero_le

/-- **Tight `1×` concrete bit-hybrid indistinguishability.** At any polynomial-time coordinate
`(beforeCount n, afterCount n, bitIndex n)` with `bitIndex n < width n`, adjacent bit hybrids of
`publicKeyLinkHybrid` are indistinguishable within `1 × ε n (linkAdversaryControlProfile ... B)`. -/
theorem publicKeyLinkHybrid_indistinguishableWithin {E : Scheme}
    {width beforeCount afterCount bitIndex : ℕ → ℕ}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hbit : ∀ n, bitIndex n < width n)
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    ∃ kC sC cC dC kG sG cG dG : ℕ,
      Game.IndistinguishableWithin
        (fun test n =>
          ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n) >>=
            test n))
        (fun test n =>
          ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n)
            (bitIndex n + 1) >>= test n))
        WithinKeyChainTestControl
        fun n B => ε n (linkAdversaryControlProfile kC sC cC dC kG sG cG dG B) := by
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, -, -, -, -, hwrap⟩ :=
    exists_withinStageControl_linkAdversaryAt hkeyGen hencrypt hbefore hafter hindex
  refine ⟨kC, sC, cC, dC, kG, sG, cG, dG, fun n B test htest => ?_⟩
  have hf := E.eval_linkAdversaryAt beforeCount afterCount bitIndex test n (width n) false
    (hwidth n)
  have ht := E.eval_linkAdversaryAt beforeCount afterCount bitIndex test n (width n) true
    (hwidth n)
  simp only [hbit n, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hf ht
  have hadv : Game.advantage
      (ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n) >>=
        test n))
      (ProbComp.eval (E.publicKeyLinkHybrid n (beforeCount n) (afterCount n) (bitIndex n + 1) >>=
        test n)) =
      Encryption.advantage
        (Encryption.game E.keyGen E.encrypt
          (E.linkAdversaryAt beforeCount afterCount bitIndex test)) n := by
    rw [Encryption.advantage, hf, ht]
  rw [hadv]
  exact hcpa n _ _ (hwrap n B test htest)

/-- Recover uniform strict-PPT asymptotic key-chain indistinguishability
(`Scheme.negligible_publicKeyChainHybrid` conclusion) from concrete finite-control base IND-CPA
security whose error surface is negligible along every polynomially bounded
`StageControlProfile`. -/
theorem negligible_publicKeyChainHybrid_of_controlWithin {E : Scheme}
    {ε : ℕ → Encryption.StageControlProfile → ℝ≥0}
    (hcpa : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A false n))
      (fun A n => ProbComp.eval (Encryption.game E.keyGen E.encrypt A true n))
      (Encryption.WithinStageControl encBool) ε)
    (hneg : ∀ S : Encryption.StageControlProfile,
      PolynomiallyBounded S.choose.profile → PolynomiallyBounded S.guess.profile →
        Negligible fun n => ε n S)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => E.encrypt n pk b))
    {width depth : ℕ → ℕ}
    (hwidth : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2.length = width n)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
    (htest : IsPPTOn encKeyChainTestInput encBool (fun p => test p.1 p.2)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))) := by
  obtain ⟨c, d, hcapacity, hbound⟩ := Encryption.exists_keyLength_bound hkeyGen
  have hwidth_le (n : ℕ) : width n ≤ c * (n + 1) ^ d := by
    obtain ⟨keys, hkeys⟩ := (ProbComp.eval (E.keyGen n)).support_nonempty
    exact (Nat.le_add_left _ _).trans (hwidth n keys hkeys ▸ hbound n keys hkeys)
  obtain ⟨kC, sC, cC, dC, kG, sG, cG, dG, hconc⟩ :=
    publicKeyChainHybrid_indistinguishableWithin hcpa hkeyGen hencrypt hwidth hwidth_le hdepth
      hcapacity
  obtain ⟨B, hBpoly, hBwithin⟩ := exists_withinControlProfile_of_isPPTOn htest
  let prof := linkAdversaryControlProfile kC sC cC dC kG sG cG dG B
  have hchoosePoly : PolynomiallyBounded prof.choose.profile := polynomiallyBounded_gluePoly cC dC
  have hguessPoly : PolynomiallyBounded prof.guess.profile :=
    polynomiallyBounded_keyChainGuessSteps hBpoly
  have _ := hneg prof hchoosePoly hguessPoly
  have hd : PolynomiallyBounded (fun n => dyadicSize (depth n)) :=
    dyadicSize_polynomiallyBounded.comp hdepth.polynomiallyBounded
  have hc : PolynomiallyBounded (fun n => dyadicSize (c * (n + 1) ^ d)) :=
    dyadicSize_polynomiallyBounded.comp hcapacity.polynomiallyBounded
  negligible using fun n => hconc n B test (hBwithin n)

end ConcreteSecurity

/-! ### Unconditional zero boundaries and concrete depth-amplification separations -/

section BoundariesAndSeparations

/-- At depth `0`, there are no encrypted links (`keys` has length `1`), so `publicKeyChainHybrid n 0
cut` and `publicKeyChainHybrid n 0 0` coincide identically for every `Scheme` and `cut`. -/
theorem eval_publicKeyChainHybrid_zero_depth (E : Scheme) (n cut : ℕ) :
    ProbComp.eval (E.publicKeyChainHybrid n 0 cut) =
      ProbComp.eval (E.publicKeyChainHybrid n 0 0) := by
  simp only [publicKeyChainHybrid, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hlen := ((E.mem_support_generateKeys_iff n 0 keys).mp hkeys).1
  rw [E.encryptKeyLinksHybrid_of_length_le_succ n cut keys (by omega), encryptKeyLinksHybrid_zero]
  match keys, hlen with
  | [k], _ => simp [encryptKeyLinks, encryptZeroKeyLinks]

/-- Whenever `depth n = 0` for all `n`, real vs. zero key chains are unconditionally
`0`-indistinguishable for every `Scheme`, with no IND-CPA or efficiency hypotheses. -/
theorem publicKeyChainHybrid_zero_depth_indistinguishableWithin (E : Scheme) {depth : ℕ → ℕ}
    (hzero : ∀ n, depth n = 0) :
    Game.IndistinguishableWithin
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
      WithinKeyChainTestControl (fun _ _ => 0) := by
  intro n _ test _
  simp only [hzero n, ProbComp.eval_bind]
  rw [E.eval_publicKeyChainHybrid_zero_depth n 0]
  simp

private theorem mapM_encryptBits_empty {E : Scheme} {n : ℕ} {α : Type*}
    (f : α → List Bool × List Bool) (g : α → List Bool) (l : List α)
    (hf : ∀ a ∈ l, (f a).2 = []) :
    (l.mapM fun a => E.encryptBits n (g a) (f a).2) = pure (List.replicate l.length []) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha : (f a).2 = [] := hf a List.mem_cons_self
    rw [List.mapM_cons, ha, ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]
    simp [Scheme.encryptBits, List.mapM_nil, List.replicate_succ]

private theorem encryptKeyLinksHybrid_of_secret_empty (E : Scheme) (n cut : ℕ)
    (keys : List (List Bool × List Bool)) (hempty : ∀ k ∈ keys, k.2 = []) :
    E.encryptKeyLinksHybrid n cut keys = pure (List.replicate (keys.length - 1) []) := by
  simp only [encryptKeyLinksHybrid, encryptKeyLinks, encryptZeroKeyLinks]
  have hf := mapM_encryptBits_empty (E := E) (n := n)
    (fun e : (List Bool × List Bool) × (List Bool × List Bool) => e.1) (fun e => e.2.1)
    ((keys.take (cut + 1)).zip (keys.take (cut + 1)).tail) fun e he =>
      hempty e.1 (List.mem_of_mem_take (List.of_mem_zip he).1)
  have hb := mapM_encryptBits_empty (E := E) (n := n)
    (fun e : (List Bool × List Bool) × (List Bool × List Bool) =>
      ([], List.replicate e.1.2.length false)) (fun e => e.2.1)
    ((keys.drop cut).zip (keys.drop cut).tail) fun e he => by
      simp [hempty e.1 (List.mem_of_mem_drop (List.of_mem_zip he).1)]
  simp only [List.length_zip, List.length_tail, List.length_take, List.length_drop,
    Nat.min_eq_right (Nat.sub_le _ _)] at hf hb
  rw [hf, hb]
  simp only [bind_pure_comp, map_pure, ← List.replicate_add]
  congr 2
  simp only [Nat.min_def]
  split_ifs <;> omega

/-- If every supported secret key at `n` is empty, every `publicKeyChainHybrid n depth cut` has
the exact same distribution as the zero-link hybrid `publicKeyChainHybrid n depth 0`. -/
theorem eval_publicKeyChainHybrid_of_secret_empty (E : Scheme) (n depth cut : ℕ)
    (hempty : ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support, keys.2 = []) :
    ProbComp.eval (E.publicKeyChainHybrid n depth cut) =
      ProbComp.eval (E.publicKeyChainHybrid n depth 0) := by
  simp only [publicKeyChainHybrid, ProbComp.eval_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  have hk := ((E.mem_support_generateKeys_iff n depth keys).mp hkeys).2
  rw [encryptKeyLinksHybrid_of_secret_empty E n cut keys (fun k h => hempty k (hk k h)),
    encryptKeyLinksHybrid_of_secret_empty E n 0 keys (fun k h => hempty k (hk k h))]

/-- When every supported secret key is empty, real vs. zero key chains are unconditionally
`0`-indistinguishable regardless of encryption security or adversary runtime. -/
theorem publicKeyChainHybrid_zero_width_indistinguishableWithin (E : Scheme) (depth : ℕ → ℕ)
    (hempty : ∀ n keys, keys ∈ (ProbComp.eval (E.keyGen n)).support → keys.2 = []) :
    Game.IndistinguishableWithin
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) (depth n) >>= test n))
      (fun test n => ProbComp.eval (E.publicKeyChainHybrid n (depth n) 0 >>= test n))
      WithinKeyChainTestControl (fun _ _ => 0) := by
  intro n _ test _
  have heq := E.eval_publicKeyChainHybrid_of_secret_empty n (depth n) (depth n) (hempty n)
  simp only [ProbComp.eval_bind, heq]
  simp

/-- Simple deterministic public key-chain distinguisher returning `true` iff any encrypted link
contains `[true]`. -/
@[expose] def anyTrueLinkTest :
    ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool :=
  fun _ artifact => pure (artifact.2.any fun link => link.contains [true])

/-- `anyTrueLinkTest` is uniformly strict PPT on `encKeyChainTestInput`. -/
theorem isPPTOn_anyTrueLinkTest :
    IsPPTOn encKeyChainTestInput encBool (fun p => anyTrueLinkTest p.1 p.2) := by
  unfold anyTrueLinkTest
  realize_ppt

/-- Perfectly correct deterministic counterexample scheme with `1`-bit secret key `[true]` and
plaintext-revealing encryption `[bit]`. -/
@[expose] def plaintextChainScheme : Scheme where
  keyGen _ := pure ([], [true])
  encrypt _ _ bit := pure [bit]
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

/-- `plaintextChainScheme` satisfies full `Scheme.Correct`. -/
theorem correct_plaintextChainScheme : plaintextChainScheme.Correct where
  decrypt_encrypt _ _ _ b c hc := by
    simp only [plaintextChainScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hc
    subst hc
    rfl
  decrypt_evaluate _ _ _ _ hperm := False.elim hperm

private theorem eval_generateKeys_const_true (E : Scheme)
    (hkg : ∀ n, E.keyGen n = pure ([], [true])) (n depth : ℕ) :
    ProbComp.eval (E.generateKeys n depth) =
      PMF.pure (List.replicate (depth + 1) ([], [true])) := by
  simp only [generateKeys, hkg]
  clear hkg
  induction depth + 1 with
  | zero => rfl
  | succ m ih =>
    simp only [OracleComp.replicate_succ, List.replicate_succ, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind, ProbComp.eval_map, ih, PMF.pure_map]

private theorem list_replicate_zip_tail {α : Type*} (x : α) (m : ℕ) :
    (List.replicate (m + 1) x).zip (List.replicate (m + 1) x).tail = List.replicate m (x, x) := by
  induction m with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih

private theorem mapM_replicate_pure {α β : Type*} (m : ℕ) (x : α) (f : α → ProbComp β)
    (y : β) (hf : f x = pure y) :
    (List.replicate m x).mapM f = pure (List.replicate m y) := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, List.mapM_cons, hf, ih]

/-- For any positive depth `1 ≤ D`, `anyTrueLinkTest` distinguishes real vs. zero key chains of
`plaintextChainScheme` with advantage `1`. -/
theorem advantage_publicKeyChainHybrid_plaintext_eq_one (n D : ℕ) (hD : 1 ≤ D) :
    Game.advantage
      (ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid n D D >>= anyTrueLinkTest n))
      (ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid n D 0 >>= anyTrueLinkTest n)) =
      1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hkg := eval_generateKeys_const_true plaintextChainScheme (fun _ => rfl) n (d + 1)
  have hreal : ProbComp.eval
      (plaintextChainScheme.publicKeyChainHybrid n (d + 1) (d + 1) >>= anyTrueLinkTest n) =
      PMF.pure true := by
    rw [ProbComp.eval_bind, eval_publicKeyChainHybrid_depth]
    have hl := mapM_replicate_pure (d + 1) (([], [true]), ([], [true]))
      (fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
        plaintextChainScheme.encryptBits n x.2.1 x.1.2)
      [[true]] rfl
    simp only [generateKeyChain, ProbComp.eval_bind, hkg, PMF.pure_bind, PMF.map_bind,
      encryptKeyLinks, list_replicate_zip_tail]
    rw [hl]
    simp [anyTrueLinkTest, List.replicate_succ]
  have hzero : ProbComp.eval
      (plaintextChainScheme.publicKeyChainHybrid n (d + 1) 0 >>= anyTrueLinkTest n) =
      PMF.pure false := by
    simp only [publicKeyChainHybrid_zero, ProbComp.eval_bind, hkg, PMF.pure_bind,
      encryptZeroKeyLinks, list_replicate_zip_tail]
    have hl := mapM_replicate_pure (d + 1) (([], [true]), ([], [true]))
      (fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
        plaintextChainScheme.encryptBits n x.2.1 (List.replicate x.1.2.length false))
      [[false]] rfl
    simp [hl, anyTrueLinkTest]
  rw [hreal, hzero]
  simp [Game.advantage, Game.succProbability]

/-- Any concrete `WithinKeyChainTestControl` bound strictly below `1` fails on the perfectly
correct `plaintextChainScheme` whenever `1 ≤ depth n`. -/
theorem not_publicKeyChainHybrid_indistinguishableWithin_plaintext
    {depth : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ) (hD : 1 ≤ depth n)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile → ε n B < 1) :
    ¬ Game.IndistinguishableWithin
      (fun test m =>
        ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid m (depth m) (depth m) >>= test m))
      (fun test m =>
        ProbComp.eval (plaintextChainScheme.publicKeyChainHybrid m (depth m) 0 >>= test m))
      WithinKeyChainTestControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_anyTrueLinkTest
  refine Game.IndistinguishableWithin.not_of_lt n B anyTrueLinkTest (hw n) ?_
  rw [advantage_publicKeyChainHybrid_plaintext_eq_one n (depth n) hD]
  exact hε B hB

/-- Partial-leakage separation scheme with fixed `1`-bit secret `[true]` and
`Encryption.leakyBitEncrypt k` (which leaks `[bit]` with probability `2⁻ᵏ` and returns `[]`
otherwise; like `Encryption.leakyBitEncrypt`, it is not decryptable). -/
@[expose] noncomputable def leakyChainScheme (k : ℕ) : Scheme where
  keyGen _ := pure ([], [true])
  encrypt := Encryption.leakyBitEncrypt k
  decrypt _ _ ct := ct.headD false
  evaluate _ _ _ _ := pure []
  permitted _ _ := False

/-- Uniform strict PPT certificate for `(leakyChainScheme k).keyGen`. -/
theorem isPPTOn_leakyChainKeyGen (k : ℕ) :
    IsPPTOn encUnary (encProd encBits encBits) (leakyChainScheme k).keyGen := by
  dsimp only [leakyChainScheme]
  realize_ppt

/-- Every finite-control adversary has single-challenge IND-CPA advantage at most `2⁻ᵏ` against
`leakyChainScheme k`. -/
theorem leakyChainScheme_indcpa_indistinguishableWithin (k : ℕ) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A false n))
      (fun A n => ProbComp.eval
        (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A true n))
      (Encryption.WithinStageControl encBool) fun _ _ => ((2 : ℝ≥0) ^ k)⁻¹ := by
  intro n _ A _
  have hbase := Encryption.leakyBitEncrypt_singleChallenge_indistinguishableWithin k
    (fun _ _ _ _ => true) n () A trivial
  have hcongr (bit : Bool) :
      ProbComp.eval
          (Encryption.game (leakyChainScheme k).keyGen (leakyChainScheme k).encrypt A bit n) =
        ProbComp.eval
          (Encryption.game Encryption.leakyKeyGen (Encryption.leakyBitEncrypt k) A bit n) := by
    simp only [Encryption.game, Encryption.eval_gameOn, leakyChainScheme,
      Encryption.leakyKeyGen, ProbComp.eval_pure, PMF.pure_map]
  simpa only [hcongr false, hcongr true] using hbase

private theorem forall₂_replicate_left {α β : Type*} {R : α → β → Prop} {x : α} :
    ∀ {D : ℕ} {l : List β}, List.Forall₂ R (List.replicate D x) l → ∀ y ∈ l, R x y
  | 0, [], .nil, _, h => by simp at h
  | _ + 1, _ :: _, .cons hxy hrest, _, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hxy
    · exact forall₂_replicate_left hrest _ hy'

private theorem eval_leakyChainLinks_zero (k n D : ℕ) :
    ((ProbComp.eval ((leakyChainScheme k).encryptZeroKeyLinks n
      (List.replicate (D + 1) ([], [true])))).map
        (fun links => links.any fun link => link.contains [true])) true = 0 := by
  rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨links, hlinks, htrue⟩
  rw [encryptZeroKeyLinks, list_replicate_zip_tail, ProbComp.mem_support_mapM_iff] at hlinks
  obtain ⟨link, hl, hct⟩ := List.any_eq_true.mp htrue
  have hlink := forall₂_replicate_left hlinks link hl
  dsimp only at hlink
  rw [List.length_singleton, List.replicate_one, mem_support_encryptBits_iff, FreshInputs] at hlink
  rcases hlink with _ | ⟨hc, hnil⟩
  cases hnil
  simp only [leakyChainScheme, Encryption.leakyBitEncrypt] at hc
  supp_cases hc
  split_ifs at hct <;> simp at hct

private theorem leakyBitEncrypt_true_false_mass (k n : ℕ) :
    ((ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map
      (fun ct => decide (ct = [true]))) false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
  have htrue : ((ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map
        fun ct => decide (ct = [true])) true = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
    rw [Encryption.leakyBitEncrypt, ProbComp.eval_bind, BitString.eval_sampleList,
      BitString.uniformList, PMF.map_bind, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (fun _ : Fin k => false) (fun r _ hr => by
        have hne : List.ofFn r ≠ List.replicate k false := fun h =>
          hr (List.ofFn_injective (by simpa using h))
        simp [hne]) (by simp)]
    simp [PMF.uniformOfFintype_apply]
  have htot := ((ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map
    fun ct => decide (ct = [true])).tsum_coe
  rw [tsum_fintype, Fintype.sum_bool, add_comm, htrue] at htot
  simpa [ENNReal.coe_sub, ENNReal.coe_inv (pow_ne_zero k two_ne_zero)] using
    (ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr (pow_ne_zero k two_ne_zero)) htot.symm).symm

private theorem eval_leakyChainLinks_real_miss (k n D : ℕ) :
    ((ProbComp.eval ((leakyChainScheme k).encryptKeyLinks n
      (List.replicate (D + 1) ([], [true])))).map
        (fun links => links.any fun link => link.contains [true])) false =
      (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ D : ℝ≥0) : ℝ≥0∞) := by
  rw [encryptKeyLinks, list_replicate_zip_tail]
  induction D with
  | zero => simp [List.mapM_nil]
  | succ m ih =>
    let tailProg := (List.replicate m (([], [true]), ([], [true]))).mapM
      fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
        (leakyChainScheme k).encryptBits n x.2.1 x.1.2
    have hstep : (List.replicate (m + 1) (([], [true]), ([], [true]))).mapM
          (fun x : (List Bool × List Bool) × (List Bool × List Bool) =>
            (leakyChainScheme k).encryptBits n x.2.1 x.1.2) = (do
          let link ← (fun c => [c]) <$> Encryption.leakyBitEncrypt k n [] true
          let rest ← tailProg
          pure (link :: rest)) := by
      simp [tailProg, List.replicate_succ, List.mapM_cons, leakyChainScheme, encryptBits,
        List.mapM_nil, bind_pure_comp]
    rw [hstep, ProbComp.eval_bind, PMF.map_bind, ProbComp.eval_map, PMF.bind_map, PMF.bind_apply]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_apply, List.any_cons, Function.comp_def]
    have hsplit (c : List Bool) :
        (∑' rest : List (List (List Bool)), (ProbComp.eval tailProg) rest *
            (PMF.pure (([c].contains [true]) || rest.any fun link => link.contains [true])) false) =
          (if c = [true] then (0 : ℝ≥0∞) else 1) * ((ProbComp.eval tailProg).map
            fun links => links.any fun link => link.contains [true]) false := by
      by_cases hc : c = [true]
      · simp [hc]
      · have hbeq : ([c].contains [true]) = false := by simp [ne_comm, hc]
        simp only [hbeq, Bool.false_or, PMF.map_apply, hc, ↓reduceIte, one_mul, PMF.pure_apply]
        exact tsum_congr fun rest => by
          cases rest.any fun link => link.contains [true] <;> simp
    refine Eq.trans (tsum_congr fun c => congrArg (_ * ·) (hsplit c)) ?_
    simp_rw [← mul_assoc]
    rw [ENNReal.tsum_mul_right, ih, show
        (∑' c : List Bool, (ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)) c *
          (if c = [true] then (0 : ℝ≥0∞) else 1)) =
          ((ProbComp.eval (Encryption.leakyBitEncrypt k n [] true)).map
            fun ct => decide (ct = [true])) false by
        simp only [PMF.map_apply]
        exact tsum_congr fun c => by by_cases hc : c = [true] <;> simp [hc],
      leakyBitEncrypt_true_false_mass, ← ENNReal.coe_mul, ← pow_succ']

/-- Exact key-chain advantage achieved by `anyTrueLinkTest` against `leakyChainScheme k` at
depth `depth n`: `1 - (1 - 2⁻ᵏ) ^ (depth n)`. -/
theorem advantage_publicKeyChainHybrid_leaky_eq (k : ℕ) (depth : ℕ → ℕ) (n : ℕ) :
    Game.advantage
      (ProbComp.eval
        ((leakyChainScheme k).publicKeyChainHybrid n (depth n) (depth n) >>= anyTrueLinkTest n))
      (ProbComp.eval
        ((leakyChainScheme k).publicKeyChainHybrid n (depth n) 0 >>= anyTrueLinkTest n)) =
      1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ depth n := by
  let p0 : Game := ProbComp.eval
    ((leakyChainScheme k).publicKeyChainHybrid n (depth n) (depth n) >>= anyTrueLinkTest n)
  let p1 : Game := ProbComp.eval
    ((leakyChainScheme k).publicKeyChainHybrid n (depth n) 0 >>= anyTrueLinkTest n)
  have hkg := eval_generateKeys_const_true (leakyChainScheme k) (fun _ => rfl) n (depth n)
  have hp0_succ : p0.succProbability = 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ depth n := by
    have hp0_false : p0 false = (((1 - ((2 : ℝ≥0) ^ k)⁻¹ : ℝ≥0) ^ depth n : ℝ≥0) : ℝ≥0∞) := by
      dsimp only [p0]; rw [ProbComp.eval_bind, eval_publicKeyChainHybrid_depth]
      simp only [generateKeyChain, ProbComp.eval_bind, hkg, PMF.pure_bind, PMF.map_bind,
        anyTrueLinkTest]
      simpa [PMF.map_comp, Function.comp_def] using eval_leakyChainLinks_real_miss k n (depth n)
    have hp0_fail : p0.failProbability = (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ depth n := by
      rw [Game.failProbability, hp0_false, ENNReal.toNNReal_coe]
    exact hp0_fail ▸ eq_tsub_of_add_eq (Game.succProbability_add_failProbability p0)
  have hp1_succ : p1.succProbability = 0 := by
    have hp1_true : p1 true = 0 := by
      dsimp only [p1]
      simp only [publicKeyChainHybrid_zero, ProbComp.eval_bind, hkg, PMF.pure_bind,
        anyTrueLinkTest]
      simpa [PMF.map_comp, Function.comp_def] using eval_leakyChainLinks_zero k n (depth n)
    simp [Game.succProbability, hp1_true]
  change Game.advantage p0 p1 = _
  rw [← NNReal.coe_inj, Game.coe_advantage, hp0_succ, hp1_succ, NNReal.coe_zero, sub_zero,
    abs_of_nonneg (NNReal.coe_nonneg _)]

/-- Any concrete `WithinKeyChainTestControl` bound strictly below `1 - (1 - 2⁻ᵏ) ^ (depth n)`
fails on `leakyChainScheme k`, even though every single-challenge IND-CPA adversary has base
advantage at most `2⁻ᵏ`. -/
theorem not_publicKeyChainHybrid_indistinguishableWithin_leaky (k : ℕ)
    {depth : ℕ → ℕ} {ε : ℕ → ControlProfile → ℝ≥0} (n : ℕ)
    (hε : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ε n B < 1 - (1 - ((2 : ℝ≥0) ^ k)⁻¹) ^ depth n) :
    ¬ Game.IndistinguishableWithin
      (fun test m =>
        ProbComp.eval
          ((leakyChainScheme k).publicKeyChainHybrid m (depth m) (depth m) >>= test m))
      (fun test m =>
        ProbComp.eval ((leakyChainScheme k).publicKeyChainHybrid m (depth m) 0 >>= test m))
      WithinKeyChainTestControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPTOn_anyTrueLinkTest
  refine Game.IndistinguishableWithin.not_of_lt n B anyTrueLinkTest (hw n) ?_
  rw [advantage_publicKeyChainHybrid_leaky_eq k depth n]
  exact hε B hB

end BoundariesAndSeparations

end Scheme

end Cslib.Crypto.Homomorphic
